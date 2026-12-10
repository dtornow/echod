//! The node: the state a node keeps about the membership, its cache and
//! the deadline keys it armed, and the decisions it takes from it, as
//! executable Rust with its specification.
//!
//! Every function here is a pure step: it reads and updates this state and
//! nothing else, and its `ensures` says it computes the specification in
//! `node_spec`. What stays outside, trusted: the control flow in the rest
//! of this crate, which calls these functions in order against the bucket,
//! and the bucket itself.

use alloc::collections::BTreeMap;
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Ordering;
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::std_specs::cmp::{OrdSpecImpl, PartialEqSpecImpl, PartialOrdSpecImpl};

use crate::concrete::store::before;
use super::table::Viewed;
use super::text::text;

#[cfg(verus_keep_ghost)]
use echod_concrete_spec::handler::spec_before;
#[cfg(verus_keep_ghost)]
pub use super::node_spec::*;

verus! {

/// `String::clone`, with its meaning stated.
#[verifier::external_body]
pub fn clone_string(s: &String) -> (r: String)
    ensures r@ == s@,
{
    s.clone()
}

/// `str == str`, with its meaning stated.
#[verifier::external_body]
pub fn str_eq(a: &str, b: &str) -> (r: bool)
    ensures r == (a@ == b@),
{
    a == b
}

/// FNV-1a over the bytes. The concrete model's `fnv1a` is this function.
/// Trusted to be a function of the string, and to compute `hash`.
#[verifier::external_body]
pub fn fnv1a(s: &str) -> (r: u64)
    ensures r as nat == hash(s@),
{
    let mut h: u64 = 0xcbf2_9ce4_8422_2325;
    for b in s.as_bytes() {
        h ^= *b as u64;
        h = h.wrapping_mul(0x0000_0100_0000_01b3);
    }
    h
}

// ---------------------------------------------------------------------------
// Ordered origin map (`BTreeMap` without `std` or `external_body`)
// ---------------------------------------------------------------------------

#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct OriginKey(pub String);

#[cfg(verus_keep_ghost)]
impl DeepView for OriginKey {
    type V = Seq<char>;
    open spec fn deep_view(&self) -> Seq<char> { self.0@ }
}

#[cfg(verus_keep_ghost)]
impl View for OriginKey {
    type V = Seq<char>;
    open spec fn view(&self) -> Seq<char> { self.0@ }
}

pub open spec fn origin_key_order(a: Seq<char>, b: Seq<char>) -> Ordering {
    if a == b { Ordering::Equal }
    else if spec_before(a, b) { Ordering::Less }
    else { Ordering::Greater }
}

proof fn origin_order_pair(a: Seq<char>, b: Seq<char>)
    ensures
        (origin_key_order(a, b) == Ordering::Less) == (origin_key_order(b, a) == Ordering::Greater),
        (origin_key_order(a, b) == Ordering::Equal) == (a == b),
{
    use echod_concrete_spec::property_proof::{
        lemma_before_irreflexive, lemma_before_total, lemma_before_transitive,
    };
    lemma_before_irreflexive(a);
    if a != b {
        lemma_before_total(a, b);
    }
    if spec_before(a, b) && spec_before(b, a) {
        lemma_before_transitive(a, b, a);
    }
}

proof fn origin_order_transitive(a: Seq<char>, b: Seq<char>, c: Seq<char>)
    requires origin_key_order(a, b) == Ordering::Less, origin_key_order(b, c) == Ordering::Less,
    ensures origin_key_order(a, c) == Ordering::Less,
{
    echod_concrete_spec::property_proof::lemma_before_transitive(a, b, c);
    echod_concrete_spec::property_proof::lemma_before_irreflexive(a);
}

proof fn origin_key_obeys_order()
    ensures vstd::laws_cmp::obeys_cmp::<OriginKey>(),
{
    use vstd::laws_cmp::*;
    use vstd::laws_eq::*;
    reveal(obeys_eq_spec_properties);
    reveal(obeys_partial_cmp_spec_properties);
    reveal(obeys_cmp_partial_ord);
    reveal(obeys_cmp_ord);
    assert forall|a: OriginKey, b: OriginKey|
        #[trigger] origin_key_order(a.deep_view(), b.deep_view()) == Ordering::Less
        <==> origin_key_order(b.deep_view(), a.deep_view()) == Ordering::Greater by {
        origin_order_pair(a.deep_view(), b.deep_view());
    };
    assert forall|a: OriginKey, b: OriginKey, c: OriginKey|
        #[trigger] origin_key_order(a.deep_view(), b.deep_view()) == Ordering::Less
        && #[trigger] origin_key_order(b.deep_view(), c.deep_view()) == Ordering::Less
        implies origin_key_order(a.deep_view(), c.deep_view()) == Ordering::Less by {
        origin_order_transitive(a.deep_view(), b.deep_view(), c.deep_view());
    };
    assert forall|a: OriginKey, b: OriginKey, c: OriginKey|
        #[trigger] origin_key_order(a.deep_view(), b.deep_view()) == Ordering::Greater
        && #[trigger] origin_key_order(b.deep_view(), c.deep_view()) == Ordering::Greater
        implies origin_key_order(a.deep_view(), c.deep_view()) == Ordering::Greater by {
        origin_order_pair(b.deep_view(), a.deep_view());
        origin_order_pair(c.deep_view(), b.deep_view());
        origin_order_transitive(c.deep_view(), b.deep_view(), a.deep_view());
        origin_order_pair(c.deep_view(), a.deep_view());
    };
}

proof fn origin_key_injective()
    ensures vstd::relations::injective(|k: OriginKey| k.deep_view()),
{
    let f = |k: OriginKey| k.deep_view();
    assert forall|a: OriginKey, b: OriginKey| #[trigger] f(a) == #[trigger] f(b) implies a == b by {
        echod_types::common::axiom_string_ext(a.0, b.0);
    };
}

fn compare_origin_keys(a: &OriginKey, b: &OriginKey) -> (order: Ordering)
    ensures order == origin_key_order(a.deep_view(), b.deep_view()),
{
    if str_eq(a.0.as_str(), b.0.as_str()) {
        Ordering::Equal
    } else if before(&a.0, &b.0) {
        Ordering::Less
    } else {
        Ordering::Greater
    }
}

#[cfg(verus_keep_ghost)]
impl PartialEqSpecImpl for OriginKey {
    open spec fn obeys_eq_spec() -> bool { true }
    open spec fn eq_spec(&self, other: &Self) -> bool {
        self.deep_view() == other.deep_view()
    }
}

impl PartialEq for OriginKey {
    fn eq(&self, other: &Self) -> (same: bool)
        ensures same == (self.deep_view() == other.deep_view()),
    {
        str_eq(self.0.as_str(), other.0.as_str())
    }
}

impl Eq for OriginKey {}

#[cfg(verus_keep_ghost)]
impl OrdSpecImpl for OriginKey {
    open spec fn obeys_cmp_spec() -> bool { true }
    open spec fn cmp_spec(&self, other: &Self) -> Ordering {
        origin_key_order(self.deep_view(), other.deep_view())
    }
}

impl Ord for OriginKey {
    fn cmp(&self, other: &Self) -> (order: Ordering)
        ensures order == origin_key_order(self.deep_view(), other.deep_view()),
    {
        compare_origin_keys(self, other)
    }
}

#[cfg(verus_keep_ghost)]
impl PartialOrdSpecImpl for OriginKey {
    open spec fn obeys_partial_cmp_spec() -> bool { true }
    open spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
        Some(origin_key_order(self.deep_view(), other.deep_view()))
    }
}

impl PartialOrd for OriginKey {
    fn partial_cmp(&self, other: &Self) -> (order: Option<Ordering>)
        ensures order == Some(origin_key_order(self.deep_view(), other.deep_view())),
    {
        Some(compare_origin_keys(self, other))
    }
}

pub struct OriginMap<V> {
    inner: BTreeMap<OriginKey, V>,
}

#[cfg(verus_keep_ghost)]
impl<V: DeepView> View for OriginMap<V> {
    type V = Map<Seq<char>, V::V>;
    closed spec fn view(&self) -> Self::V {
        self.inner.deep_view()
    }
}

impl<V: Viewed> OriginMap<V> {
    pub fn new() -> (m: Self)
        ensures m@ == Map::<Seq<char>, V::V>::empty(),
    {
        let inner = BTreeMap::new();
        let m = Self { inner };
        proof {
            vstd::std_specs::btree::lemma_btree_map_deepview_dom(m.inner);
            assert(m@.dom() =~= Set::<Seq<char>>::empty());
            assert(m@ =~= Map::<Seq<char>, V::V>::empty());
        }
        m
    }

    pub fn get(&self, o: &str) -> (r: Option<&V>)
        ensures
            match r {
                Some(v) => self@.contains_key(o@) && v.deep_view() == self@[o@],
                None => !self@.contains_key(o@),
            },
    {
        let k = OriginKey(text(o));
        proof {
            origin_key_obeys_order();
            origin_key_injective();
            broadcast use vstd::std_specs::btree::group_btree_axioms;
            vstd::std_specs::btree::lemma_btree_map_deepview_properties(self.inner);
        }
        let r = self.inner.get(&k);
        proof {
            broadcast use vstd::std_specs::btree::group_btree_axioms;
            match r {
                Some(v) => {
                    assert(self.inner@.contains_key(k) && self.inner@[k] == *v);
                    assert(self@.contains_key(o@) && self@[o@] == v.deep_view());
                }
                None => {
                    assert(!self.inner@.contains_key(k));
                    if self@.contains_key(o@) {
                        let k2 = choose|k2: OriginKey|
                            k2.deep_view() == o@ && #[trigger] self.inner@.contains_key(k2);
                        echod_types::common::axiom_string_ext(k.0, k2.0);
                        assert(k == k2);
                    }
                }
            }
        }
        r
    }

    pub fn insert(&mut self, o: &str, v: V)
        ensures final(self)@ == old(self)@.insert(o@, v.deep_view()),
    {
        let ghost before = self@;
        let ghost old_inner = self.inner;
        let k = OriginKey(text(o));
        proof {
            origin_key_obeys_order();
            origin_key_injective();
            broadcast use vstd::std_specs::btree::group_btree_axioms;
        }
        self.inner.insert(k, v);
        proof {
            origin_key_injective();
            broadcast use vstd::std_specs::btree::group_btree_axioms;
            vstd::std_specs::btree::lemma_btree_map_deepview_properties(old_inner);
            vstd::std_specs::btree::lemma_btree_map_deepview_properties(self.inner);
            let target = before.insert(o@, v.deep_view());
            assert forall|s: Seq<char>| #[trigger] self@.contains_key(s) <==> target.contains_key(s) by {
                if self@.contains_key(s) {
                    let ks = choose|ks: OriginKey|
                        ks.deep_view() == s && #[trigger] self.inner@.contains_key(ks);
                    if ks != k {
                        assert(old_inner@.contains_key(ks));
                    }
                }
                if target.contains_key(s) {
                    if s == o@ {
                        assert(self.inner@.contains_key(k));
                    } else {
                        let ks = choose|ks: OriginKey|
                            ks.deep_view() == s && #[trigger] old_inner@.contains_key(ks);
                        assert(ks != k);
                        assert(self.inner@.contains_key(ks));
                    }
                }
            };
            assert forall|s: Seq<char>| #[trigger] self@.contains_key(s)
                implies self@[s] == target[s] by {
                let ks = choose|ks: OriginKey|
                    ks.deep_view() == s && #[trigger] self.inner@.contains_key(ks);
                if s == o@ {
                    echod_types::common::axiom_string_ext(ks.0, k.0);
                    assert(ks == k);
                    assert(self.inner@[k] == v);
                } else {
                    assert(ks != k);
                    assert(old_inner@.contains_key(ks));
                    assert(self.inner@[ks] == old_inner@[ks]);
                }
            };
            assert(self@ =~= target);
        }
    }

    pub fn remove(&mut self, o: &str)
        ensures final(self)@ == old(self)@.remove(o@),
    {
        let ghost before = self@;
        let ghost old_inner = self.inner;
        let k = OriginKey(text(o));
        proof {
            origin_key_obeys_order();
            origin_key_injective();
            broadcast use vstd::std_specs::btree::group_btree_axioms;
        }
        self.inner.remove(&k);
        proof {
            origin_key_injective();
            broadcast use vstd::std_specs::btree::group_btree_axioms;
            assert(self.inner@ == old_inner@.remove(k));
            vstd::std_specs::btree::lemma_btree_map_deepview_properties(old_inner);
            vstd::std_specs::btree::lemma_btree_map_deepview_properties(self.inner);
            let target = before.remove(o@);
            assert forall|s: Seq<char>| #[trigger] self@.contains_key(s) <==> target.contains_key(s) by {
                if self@.contains_key(s) {
                    let ks = choose|ks: OriginKey|
                        ks.deep_view() == s && #[trigger] self.inner@.contains_key(ks);
                    assert(ks != k);
                    if s == o@ {
                        echod_types::common::axiom_string_ext(ks.0, k.0);
                    }
                    assert(old_inner@.contains_key(ks));
                }
                if target.contains_key(s) {
                    let ks = choose|ks: OriginKey|
                        ks.deep_view() == s && #[trigger] old_inner@.contains_key(ks);
                    assert(ks != k);
                    assert(self.inner@.contains_key(ks));
                }
            };
            assert forall|s: Seq<char>| #[trigger] self@.contains_key(s)
                implies self@[s] == target[s] by {
                let ks = choose|ks: OriginKey|
                    ks.deep_view() == s && #[trigger] self.inner@.contains_key(ks);
                assert(ks != k);
                if s == o@ {
                    echod_types::common::axiom_string_ext(ks.0, k.0);
                }
                assert(old_inner@.contains_key(ks));
                assert(self.inner@[ks] == old_inner@[ks]);
            };
            assert(self@ =~= target);
        }
    }
}

// ---------------------------------------------------------------------------
// The state and its view
// ---------------------------------------------------------------------------

/// A deadline key in the bucket: what is due for which origin, and a token
/// drawn per arm, so no two arms name one key.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug, PartialEq, Eq))]
pub struct Key {
    pub origin: String,
    pub at: u64,
    pub token: u64,
}

#[cfg(verus_keep_ghost)]
impl View for Key {
    type V = AKey;
    open spec fn view(&self) -> AKey {
        AKey { origin: self.origin@, at: self.at as nat, token: self.token as nat }
    }
}

#[cfg(verus_keep_ghost)]
impl DeepView for Key {
    type V = AKey;
    open spec fn deep_view(&self) -> AKey {
        self.view()
    }
}

#[cfg(verus_keep_ghost)]
impl DeepView for NodeCore {
    type V = ANode;
    open spec fn deep_view(&self) -> ANode {
        self.view()
    }
}

pub open spec fn opt_key(o: Option<Key>) -> Option<AKey> {
    match o {
        Some(k) => Some(k@),
        None => None,
    }
}

pub fn key_eq(a: &Key, b: &Key) -> (r: bool)
    ensures r == (a@ == b@),
{
    str_eq(a.origin.as_str(), b.origin.as_str()) && a.at == b.at && a.token == b.token
}

pub fn clone_key(k: &Key) -> (r: Key)
    ensures r@ == k@,
{
    Key { origin: clone_string(&k.origin), at: k.at, token: k.token }
}

/// The key a node remembers for an origin, and the version of the document
/// it wrote with it. The key is relied on only while the document is still
/// that version: any later write, by anyone, may have replaced the key.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct Armed {
    pub key: Key,
    pub etag: String,
}

#[cfg(verus_keep_ghost)]
impl View for Armed {
    type V = AArmed;
    open spec fn view(&self) -> AArmed {
        AArmed { key: self.key@, etag: self.etag@ }
    }
}

#[cfg(verus_keep_ghost)]
impl DeepView for Armed {
    type V = AArmed;
    open spec fn deep_view(&self) -> AArmed {
        self.view()
    }
}

/// A cache entry's identity: the version, and when it was filled. The body
/// held for it is used only once a conditional read has confirmed the
/// version is the bucket's.
#[cfg_attr(not(verus_keep_ghost), derive(Clone, Debug))]
pub struct Entry {
    pub etag: String,
    pub filled_at: u64,
}

#[cfg(verus_keep_ghost)]
impl View for Entry {
    type V = AEntry;
    open spec fn view(&self) -> AEntry {
        AEntry { etag: self.etag@, filled_at: self.filled_at as nat }
    }
}

#[cfg(verus_keep_ghost)]
impl DeepView for Entry {
    type V = AEntry;
    open spec fn deep_view(&self) -> AEntry {
        self.view()
    }
}

pub struct NodeCore {
    pub id: String,
    pub ttl: u64,
    pub read_any: bool,
    pub epoch: u64,
    pub members: Vec<String>,
    /// The node's clock at its last read of the configuration.
    pub last_read: u64,
    pub cache: OriginMap<Entry>,
    /// The deadline key this node last armed for each origin, with the
    /// version it wrote, so a commit on that version removes exactly that one.
    pub armed: OriginMap<Armed>,
}

#[cfg(verus_keep_ghost)]
impl View for NodeCore {
    type V = ANode;
    open spec fn view(&self) -> ANode {
        ANode {
            id: self.id@,
            ttl: self.ttl as nat,
            read_any: self.read_any,
            epoch: self.epoch as nat,
            members: self.members.deep_view(),
            last_read: self.last_read as nat,
            cache: self.cache@,
            armed: self.armed@,
        }
    }
}

pub open spec fn opt_armed(o: Option<Armed>) -> Option<AArmed> {
    match o {
        Some(a) => Some(a@),
        None => None,
    }
}

// ---------------------------------------------------------------------------
// The executable node, step for step
// ---------------------------------------------------------------------------

impl NodeCore {
    pub fn new(id: String, ttl: u64) -> (n: NodeCore)
        ensures
            n@ == (ANode {
                id: id@, ttl: ttl as nat, read_any: false, epoch: 0,
                members: Seq::empty(), last_read: 0, cache: Map::empty(), armed: Map::empty(),
            }),
    {
        let n = NodeCore { id, ttl, read_any: false, epoch: 0, members: Vec::new(), last_read: 0, cache: OriginMap::new(), armed: OriginMap::new() };
        assert(n@.members =~= Seq::<Id>::empty());
        n
    }

    /// The member that owns `o`, by the members this node holds.
    pub fn owner(&self, o: &str) -> (r: Option<String>)
        ensures r.deep_view() == spec_owner(self@.members, o@),
    {
        if self.members.len() == 0 {
            None
        } else {
            let i = (fnv1a(o) % self.members.len() as u64) as usize;
            assert(i < self.members.len());
            Some(self.members[i].clone())
        }
    }

    pub fn fresh(&self, now: u64) -> (r: bool)
        ensures r == spec_fresh(self@, now as nat),
    {
        self.read_any && self.last_read as u128 + self.ttl as u128 >= now as u128
    }

    pub fn acts(&self, o: &str, now: u64) -> (r: bool)
        ensures r == spec_acts(self@, o@, now as nat),
    {
        if !self.fresh(now) {
            return false;
        }
        match self.owner(o) {
            Some(id) => str_eq(id.as_str(), self.id.as_str()),
            None => false,
        }
    }

    /// Take on the configuration read at `now`.
    pub fn read_config(&mut self, now: u64, epoch: u64, members: Vec<String>)
        ensures final(self)@ == spec_read_config(old(self)@, now as nat, epoch as nat, members.deep_view()),
    {
        self.read_any = true;
        self.epoch = epoch;
        self.members = members;
        self.last_read = now;
    }

    /// Remember the version of `o` read from, or written to, the bucket at `now`.
    pub fn filled(&mut self, o: &str, etag: String, now: u64)
        ensures final(self)@ == spec_filled(old(self)@, o@, etag@, now as nat),
    {
        let ghost before = self@;
        self.cache.insert(o, Entry { etag, filled_at: now });
        assert(self@.cache =~= before.cache.insert(o@, AEntry { etag: etag@, filled_at: now as nat }));
    }

    /// Drop what is remembered of `o`.
    pub fn forget(&mut self, o: &str)
        ensures final(self)@ == spec_forget(old(self)@, o@),
    {
        let ghost before = self@;
        self.cache.remove(o);
        assert(self@.cache =~= before.cache.remove(o@));
    }

    /// Remember the key armed for `o` and the version written with it, or
    /// that none is.
    pub fn set_armed(&mut self, o: &str, a: Option<Armed>)
        ensures final(self)@ == spec_set_armed(old(self)@, o@, opt_armed(a)),
    {
        let ghost before = self@;
        match a {
            Some(a) => {
                let ghost aa = a@;
                self.armed.insert(o, a);
                assert(self@.armed =~= before.armed.insert(o@, aa));
            }
            None => {
                self.armed.remove(o);
                assert(self@.armed =~= before.armed.remove(o@));
            }
        }
    }

    /// A fired key was collected: if it is the one remembered for `o`, forget it.
    pub fn collected(&mut self, o: &str, k: &Key)
        ensures final(self)@ == spec_collected(old(self)@, o@, k@),
    {
        let ghost before = self@;
        let same = match self.armed.get(o) {
            Some(p) => key_eq(&p.key, k),
            None => false,
        };
        if same {
            self.armed.remove(o);
            assert(self@.armed =~= before.armed.remove(o@));
        }
    }

    /// The key remembered for `o`, if any, with the version written with it.
    pub fn armed_for(&self, o: &str) -> (r: Option<&Armed>)
        ensures
            match r {
                Some(k) => self@.armed.contains_key(o@) && k@ == self@.armed[o@],
                None => !self@.armed.contains_key(o@),
            },
    {
        self.armed.get(o)
    }

    /// What is remembered of `o`, if anything.
    pub fn entry(&self, o: &str) -> (r: Option<&Entry>)
        ensures
            match r {
                Some(e) => self@.cache.contains_key(o@) && e@ == self@.cache[o@],
                None => !self@.cache.contains_key(o@),
            },
    {
        self.cache.get(o)
    }
}

} // verus!
