//! The next supported occurrence of a schedule, without synthetic deadlines.
//! Five-field expressions have an implicit zero seconds field. Calendar
//! support follows the cron engine (1970 through 2100, inclusive).

#![no_std]

#[cfg(test)]
extern crate std;

const MIN_YEAR: u32 = 1970;
const MAX_YEAR: u32 = 2100;

/// Minimum `after_ms` accepted by `chrono::DateTime::from_timestamp_millis`
/// (`chrono::DateTime::<chrono::Utc>::MIN_UTC.timestamp_millis()`).
const MIN_TIMESTAMP_MS: i64 = -8_334_601_228_800_000;
/// Final supported whole-second timestamp (`2100-12-31T23:59:59.000Z`).
const MAX_CRON_MS: i64 = 4_133_980_799_000;

const ALL_SECONDS: u64 = (1u64 << 60) - 1;
const ALL_MINUTES: u64 = (1u64 << 60) - 1;
const ALL_HOURS: u32 = (1u32 << 24) - 1;
const ALL_DOM: u32 = ((1u64 << 32) - 2) as u32;
const ALL_MONTHS: u16 = ((1u32 << 13) - 2) as u16;
const ALL_DOW: u8 = 0xFE;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct YearSet([u128; 2]);

impl YearSet {
    const fn empty() -> Self {
        Self([0, 0])
    }

    const fn all() -> Self {
        // 131 years: 1970..=2100 -> indices 0..=130 (128 bits in [0], 3 bits in [1]).
        Self([u128::MAX, 0b111])
    }

    fn insert(&mut self, year: u32) {
        let idx = (year - MIN_YEAR) as usize;
        if idx < 128 {
            self.0[0] |= 1u128 << idx;
        } else {
            self.0[1] |= 1u128 << (idx - 128);
        }
    }

    fn next_from(&self, min_year: u32) -> Option<u32> {
        let start = min_year.max(MIN_YEAR);
        if start > MAX_YEAR {
            return None;
        }
        let idx = (start - MIN_YEAR) as usize;
        if idx < 128 {
            let low = self.0[0] >> idx;
            if low != 0 {
                return Some(start + low.trailing_zeros());
            }
            if self.0[1] != 0 {
                return Some(MIN_YEAR + 128 + self.0[1].trailing_zeros());
            }
            None
        } else {
            let high = self.0[1] >> (idx - 128);
            if high != 0 {
                Some(start + high.trailing_zeros())
            } else {
                None
            }
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Schedule {
    seconds: u64,
    minutes: u64,
    hours: u32,
    days_of_month: u32,
    months: u16,
    days_of_week: u8,
    years: YearSet,
}

#[derive(Clone, Copy)]
struct Input<'a> {
    head: &'a [u8],
    tail: &'a [u8],
}

impl<'a> Input<'a> {
    fn new(expr: &'a str) -> Self {
        let trimmed = expr.trim();
        if expr.split_whitespace().count() == 5 {
            Self { head: b"0 ", tail: trimmed.as_bytes() }
        } else {
            Self { head: b"", tail: trimmed.as_bytes() }
        }
    }

    fn is_empty(&self) -> bool {
        self.head.is_empty() && self.tail.is_empty()
    }

    fn peek(&self) -> Option<u8> {
        if let Some((&b, _)) = self.head.split_first() {
            Some(b)
        } else {
            self.tail.first().copied()
        }
    }

    fn bump(&mut self) {
        if let Some((_, rest)) = self.head.split_first() {
            self.head = rest;
        } else if let Some((_, rest)) = self.tail.split_first() {
            self.tail = rest;
        }
    }

    fn skip_multispace0(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.bump();
        }
    }

    fn eat_tag(&mut self, tag: &[u8]) -> bool {
        let saved = *self;
        for &expected in tag {
            if self.peek() == Some(expected) {
                self.bump();
            } else {
                *self = saved;
                return false;
            }
        }
        true
    }

    fn parse_ordinal(&mut self) -> Option<u32> {
        let saved = *self;
        self.skip_multispace0();
        let mut val: u32 = 0;
        let mut saw_digit = false;
        while let Some(b @ b'0'..=b'9') = self.peek() {
            saw_digit = true;
            self.bump();
            val = match val.checked_mul(10).and_then(|v| v.checked_add((b - b'0') as u32)) {
                Some(v) => v,
                None => {
                    *self = saved;
                    return None;
                }
            };
        }
        if !saw_digit {
            *self = saved;
            return None;
        }
        self.skip_multispace0();
        Some(val)
    }

    fn parse_name(&mut self) -> Option<NameBuf> {
        let saved = *self;
        self.skip_multispace0();
        let mut buf = [0u8; 12];
        let mut len: usize = 0;
        let mut saw_alpha = false;
        while let Some(b) = self.peek() {
            if b.is_ascii_alphabetic() {
                saw_alpha = true;
                self.bump();
                if len < buf.len() {
                    buf[len] = b.to_ascii_lowercase();
                    len += 1;
                }
            } else {
                break;
            }
        }
        if !saw_alpha {
            *self = saved;
            return None;
        }
        self.skip_multispace0();
        Some(NameBuf { buf, len: len as u8 })
    }
}

#[derive(Clone, Copy)]
struct NameBuf {
    buf: [u8; 12],
    len: u8,
}

impl NameBuf {
    fn as_bytes(&self) -> &[u8] {
        &self.buf[..self.len as usize]
    }
}

#[derive(Clone, Copy)]
enum Spec {
    All,
    Point(u32),
    Range(u32, u32),
    NamedRange(NameBuf, NameBuf),
}

#[derive(Clone, Copy)]
enum RootSpec {
    Spec(Spec),
    Period(Spec, u32),
    NamedPoint(NameBuf),
}

#[derive(Clone, Copy)]
enum UnitKind {
    Seconds,
    Minutes,
    Hours,
    DaysOfMonth,
    Months,
    DaysOfWeek,
    Years,
}

impl UnitKind {
    fn bounds(self) -> (u32, u32) {
        match self {
            Self::Seconds | Self::Minutes => (0, 59),
            Self::Hours => (0, 23),
            Self::DaysOfMonth => (1, 31),
            Self::Months => (1, 12),
            Self::DaysOfWeek => (1, 7),
            Self::Years => (MIN_YEAR, MAX_YEAR),
        }
    }

    fn allow_any(self) -> bool {
        matches!(self, Self::DaysOfMonth | Self::DaysOfWeek)
    }

    fn ordinal_from_name(self, name: &NameBuf) -> Option<u32> {
        match self {
            Self::Months => match name.as_bytes() {
                b"jan" | b"january" => Some(1),
                b"feb" | b"february" => Some(2),
                b"mar" | b"march" => Some(3),
                b"apr" | b"april" => Some(4),
                b"may" => Some(5),
                b"jun" | b"june" => Some(6),
                b"jul" | b"july" => Some(7),
                b"aug" | b"august" => Some(8),
                b"sep" | b"september" => Some(9),
                b"oct" | b"october" => Some(10),
                b"nov" | b"november" => Some(11),
                b"dec" | b"december" => Some(12),
                _ => None,
            },
            Self::DaysOfWeek => match name.as_bytes() {
                b"sun" | b"sunday" => Some(1),
                b"mon" | b"monday" => Some(2),
                b"tue" | b"tues" | b"tuesday" => Some(3),
                b"wed" | b"wednesday" => Some(4),
                b"thu" | b"thurs" | b"thursday" => Some(5),
                b"fri" | b"friday" => Some(6),
                b"sat" | b"saturday" => Some(7),
                _ => None,
            },
            _ => None,
        }
    }

    fn validate(self, v: u32) -> Option<u32> {
        let (min, max) = self.bounds();
        if (min..=max).contains(&v) { Some(v) } else { None }
    }

    fn spec_range(self, spec: Spec) -> Option<(u32, u32)> {
        let (min, max) = self.bounds();
        match spec {
            Spec::All => Some((min, max)),
            Spec::Point(v) => {
                let v = self.validate(v)?;
                Some((v, v))
            }
            Spec::Range(a, b) => {
                let a = self.validate(a)?;
                let b = self.validate(b)?;
                if a <= b { Some((a, b)) } else { None }
            }
            Spec::NamedRange(na, nb) => {
                let a = self.validate(self.ordinal_from_name(&na)?)?;
                let b = self.validate(self.ordinal_from_name(&nb)?)?;
                if a <= b { Some((a, b)) } else { None }
            }
        }
    }

    fn root_range_step(self, root: RootSpec) -> Option<(u32, u32, u32)> {
        let (_, max) = self.bounds();
        match root {
            RootSpec::Spec(spec) => {
                let (lo, hi) = self.spec_range(spec)?;
                Some((lo, hi, 1))
            }
            RootSpec::Period(_, 0) => None,
            RootSpec::Period(Spec::Point(start), step) => {
                let start = self.validate(start)?;
                Some((start, max, step))
            }
            RootSpec::Period(spec, step) => {
                let (lo, hi) = self.spec_range(spec)?;
                Some((lo, hi, step))
            }
            RootSpec::NamedPoint(name) => {
                let v = self.validate(self.ordinal_from_name(&name)?)?;
                Some((v, v, 1))
            }
        }
    }
}

fn parse_specifier(input: &mut Input<'_>, allow_any: bool) -> Option<Spec> {
    if allow_any && input.eat_tag(b"?") {
        return Some(Spec::All);
    }
    if input.eat_tag(b"*") {
        return Some(Spec::All);
    }
    let saved = *input;
    if let Some(a) = input.parse_ordinal() {
        if input.eat_tag(b"-") {
            if let Some(b) = input.parse_ordinal() {
                return Some(Spec::Range(a, b));
            }
        }
        *input = saved;
    }
    if let Some(a) = input.parse_ordinal() {
        return Some(Spec::Point(a));
    }
    let saved = *input;
    if let Some(na) = input.parse_name() {
        if input.eat_tag(b"-") {
            if let Some(nb) = input.parse_name() {
                return Some(Spec::NamedRange(na, nb));
            }
        }
        *input = saved;
    }
    None
}

fn parse_root_specifier(input: &mut Input<'_>, allow_any: bool) -> Option<RootSpec> {
    let saved = *input;
    if let Some(spec) = parse_specifier(input, allow_any) {
        if input.eat_tag(b"/") {
            if let Some(step) = input.parse_ordinal() {
                return Some(RootSpec::Period(spec, step));
            }
        }
        *input = saved;
    }
    if let Some(spec) = parse_specifier(input, allow_any) {
        return Some(RootSpec::Spec(spec));
    }
    input.parse_name().map(RootSpec::NamedPoint)
}

fn parse_field<F: FnMut(u32)>(input: &mut Input<'_>, kind: UnitKind, mut insert: F) -> Option<()> {
    let saved = *input;
    input.skip_multispace0();
    let first = match parse_root_specifier(input, kind.allow_any()) {
        Some(r) => r,
        None => {
            *input = saved;
            return None;
        }
    };
    let (lo, hi, step) = match kind.root_range_step(first) {
        Some(r) => r,
        None => {
            *input = saved;
            return None;
        }
    };
    let mut v = lo;
    while v <= hi {
        insert(v);
        match v.checked_add(step) {
            Some(next) => v = next,
            None => break,
        }
    }

    loop {
        let before_comma = *input;
        if !input.eat_tag(b",") {
            break;
        }
        let Some(next_spec) = parse_root_specifier(input, kind.allow_any()) else {
            *input = before_comma;
            break;
        };
        let Some((lo, hi, step)) = kind.root_range_step(next_spec) else {
            *input = saved;
            return None;
        };
        let mut v = lo;
        while v <= hi {
            insert(v);
            match v.checked_add(step) {
                Some(next) => v = next,
                None => break,
            }
        }
    }

    input.skip_multispace0();
    Some(())
}

fn parse_shorthand(input: &mut Input<'_>) -> Option<Schedule> {
    let saved = *input;
    input.skip_multispace0();
    let sched = if input.eat_tag(b"@yearly") {
        Schedule {
            seconds: 1 << 0,
            minutes: 1 << 0,
            hours: 1 << 0,
            days_of_month: 1 << 1,
            months: 1 << 1,
            days_of_week: ALL_DOW,
            years: YearSet::all(),
        }
    } else if input.eat_tag(b"@monthly") {
        Schedule {
            seconds: 1 << 0,
            minutes: 1 << 0,
            hours: 1 << 0,
            days_of_month: 1 << 1,
            months: ALL_MONTHS,
            days_of_week: ALL_DOW,
            years: YearSet::all(),
        }
    } else if input.eat_tag(b"@weekly") {
        Schedule {
            seconds: 1 << 0,
            minutes: 1 << 0,
            hours: 1 << 0,
            days_of_month: ALL_DOM,
            months: ALL_MONTHS,
            days_of_week: 1 << 1,
            years: YearSet::all(),
        }
    } else if input.eat_tag(b"@daily") {
        Schedule {
            seconds: 1 << 0,
            minutes: 1 << 0,
            hours: 1 << 0,
            days_of_month: ALL_DOM,
            months: ALL_MONTHS,
            days_of_week: ALL_DOW,
            years: YearSet::all(),
        }
    } else if input.eat_tag(b"@hourly") {
        Schedule {
            seconds: 1 << 0,
            minutes: 1 << 0,
            hours: ALL_HOURS,
            days_of_month: ALL_DOM,
            months: ALL_MONTHS,
            days_of_week: ALL_DOW,
            years: YearSet::all(),
        }
    } else {
        *input = saved;
        return None;
    };
    input.skip_multispace0();
    if input.is_empty() {
        Some(sched)
    } else {
        *input = saved;
        None
    }
}

fn parse_schedule(expr: &str) -> Option<Schedule> {
    let mut input = Input::new(expr);
    if let Some(sched) = parse_shorthand(&mut input) {
        return Some(sched);
    }

    let mut seconds = 0u64;
    let mut minutes = 0u64;
    let mut hours = 0u32;
    let mut days_of_month = 0u32;
    let mut months = 0u16;
    let mut days_of_week = 0u8;

    parse_field(&mut input, UnitKind::Seconds, |v| seconds |= 1u64 << v)?;
    parse_field(&mut input, UnitKind::Minutes, |v| minutes |= 1u64 << v)?;
    parse_field(&mut input, UnitKind::Hours, |v| hours |= 1u32 << v)?;
    parse_field(&mut input, UnitKind::DaysOfMonth, |v| days_of_month |= 1u32 << v)?;
    parse_field(&mut input, UnitKind::Months, |v| months |= 1u16 << v)?;
    parse_field(&mut input, UnitKind::DaysOfWeek, |v| days_of_week |= 1u8 << v)?;

    let years = if input.is_empty() {
        YearSet::all()
    } else {
        let mut y = YearSet::empty();
        parse_field(&mut input, UnitKind::Years, |v| y.insert(v))?;
        y
    };

    if !input.is_empty() {
        return None;
    }

    Some(Schedule {
        seconds: seconds & ALL_SECONDS,
        minutes: minutes & ALL_MINUTES,
        hours: hours & ALL_HOURS,
        days_of_month: days_of_month & ALL_DOM,
        months: months & ALL_MONTHS,
        days_of_week: days_of_week & ALL_DOW,
        years,
    })
}

const fn is_leap_year(year: u32) -> bool {
    (year % 4 == 0) && ((year % 100 != 0) || (year % 400 == 0))
}

const fn days_in_month(year: u32, month: u32) -> u32 {
    match month {
        4 | 6 | 9 | 11 => 30,
        2 if is_leap_year(year) => 29,
        2 => 28,
        _ => 31,
    }
}

/// Days since `1970-01-01` (proleptic Gregorian calendar).
const fn days_from_civil(year: u32, month: u32, day: u32) -> i64 {
    let y = (year as i64) - if month <= 2 { 1 } else { 0 };
    let era = y.div_euclid(400);
    let yoe = y.rem_euclid(400);
    let m = month as i64;
    let d = day as i64;
    let doy = (153 * (m + if m > 2 { -3 } else { 9 }) + 2) / 5 + d - 1;
    let doe = yoe * 365 + yoe / 4 - yoe / 100 + doy;
    era * 146_097 + doe - 719_468
}

/// `(year, month, day)` from days since `1970-01-01`.
const fn civil_from_days(days: i64) -> (u32, u32, u32) {
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let y = yoe + era * 400;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = y + if m <= 2 { 1 } else { 0 };
    (y as u32, m as u32, d as u32)
}

/// `1 = Sunday ..= 7 = Saturday` (`1970-01-01` was Thursday = 5).
const fn weekday_from_sunday(days_since_epoch: i64) -> u32 {
    (days_since_epoch + 4).rem_euclid(7) as u32 + 1
}

fn next_u64_bit(mask: u64, min_bit: u32) -> Option<u32> {
    if min_bit >= 64 {
        return None;
    }
    let shifted = mask >> min_bit;
    if shifted == 0 {
        None
    } else {
        Some(min_bit + shifted.trailing_zeros())
    }
}

fn next_u32_bit(mask: u32, min_bit: u32) -> Option<u32> {
    if min_bit >= 32 {
        return None;
    }
    let shifted = mask >> min_bit;
    if shifted == 0 {
        None
    } else {
        Some(min_bit + shifted.trailing_zeros())
    }
}

fn next_u16_bit(mask: u16, min_bit: u32) -> Option<u32> {
    if min_bit >= 16 {
        return None;
    }
    let shifted = mask >> min_bit;
    if shifted == 0 {
        None
    } else {
        Some(min_bit + shifted.trailing_zeros())
    }
}

impl Schedule {
    fn first_time_on_or_after(&self, min_h: u32, min_m: u32, min_s: u32) -> Option<(u32, u32, u32)> {
        let mut h = self.next_hour(min_h)?;
        loop {
            let m_floor = if h == min_h { min_m } else { 0 };
            if let Some(mut m) = next_u64_bit(self.minutes, m_floor) {
                loop {
                    let s_floor = if h == min_h && m == min_m { min_s } else { 0 };
                    if let Some(s) = next_u64_bit(self.seconds, s_floor) {
                        return Some((h, m, s));
                    }
                    let Some(next_m) = next_u64_bit(self.minutes, m + 1) else {
                        break;
                    };
                    m = next_m;
                }
            }
            h = self.next_hour(h + 1)?;
        }
    }

    fn next_hour(&self, min_h: u32) -> Option<u32> {
        next_u32_bit(self.hours, min_h)
    }

    fn next_after_sec(&self, min_sec: i64) -> Option<i64> {
        if self.seconds == 0
            || self.minutes == 0
            || self.hours == 0
            || self.days_of_month == 0
            || self.months == 0
            || self.days_of_week == 0
        {
            return None;
        }

        let init_days = min_sec.div_euclid(86_400);
        let init_sod = min_sec.rem_euclid(86_400) as u32;
        let (init_y, init_m, init_d) = civil_from_days(init_days);
        let init_h = init_sod / 3_600;
        let init_min = (init_sod % 3_600) / 60;
        let init_s = init_sod % 60;

        let mut y = self.years.next_from(init_y)?;
        loop {
            let m_floor = if y == init_y { init_m } else { 1 };
            let mut m_opt = next_u16_bit(self.months, m_floor);
            while let Some(m) = m_opt {
                let max_d = days_in_month(y, m);
                let month_dom_mask = self.days_of_month & (((1u64 << (max_d + 1)) - 1) as u32);
                let d_floor = if y == init_y && m == init_m { init_d } else { 1 };
                let mut d_opt = next_u32_bit(month_dom_mask, d_floor);
                while let Some(d) = d_opt {
                    let days = days_from_civil(y, m, d);
                    let dow = weekday_from_sunday(days);
                    if (self.days_of_week & (1u8 << dow)) != 0 {
                        let (h_floor, min_floor, s_floor) = if y == init_y && m == init_m && d == init_d {
                            (init_h, init_min, init_s)
                        } else {
                            (0, 0, 0)
                        };
                        if let Some((h, min, s)) = self.first_time_on_or_after(h_floor, min_floor, s_floor) {
                            let sec = days * 86_400 + (h as i64) * 3_600 + (min as i64) * 60 + (s as i64);
                            return Some(sec * 1_000);
                        }
                    }
                    d_opt = next_u32_bit(month_dom_mask, d + 1);
                }
                m_opt = next_u16_bit(self.months, m + 1);
            }
            y = self.years.next_from(y + 1)?;
        }
    }
}

pub fn valid(expr: &str) -> bool {
    parse_schedule(expr).is_some()
}

/// None means no supported future occurrence, including invalid input.
pub fn next_after(expr: &str, after_ms: i64) -> Option<i64> {
    if !(MIN_TIMESTAMP_MS..MAX_CRON_MS).contains(&after_ms) {
        return None;
    }
    let schedule = parse_schedule(expr)?;
    let min_sec = (after_ms.div_euclid(1_000) + 1).max(0);
    schedule.next_after_sec(min_sec)
}

pub fn next_run_at(expr: &str, after_ms: u64) -> Option<u64> {
    let after = i64::try_from(after_ms).ok()?;
    u64::try_from(next_after(expr, after)?).ok().filter(|next| *next > after_ms)
}

#[cfg(test)]
mod tests {
    use super::*;
    use chrono::{Datelike, TimeZone};
    use cron::TimeUnitSpec;
    use std::str::FromStr;
    use std::string::{String, ToString};

    fn reference_normalize(expr: &str) -> String {
        if expr.split_whitespace().count() == 5 {
            std::format!("0 {}", expr.trim())
        } else {
            expr.trim().to_string()
        }
    }

    fn reference_valid(expr: &str) -> bool {
        cron::Schedule::from_str(&reference_normalize(expr)).is_ok()
    }

    fn reference_next_after(expr: &str, after_ms: i64) -> Option<i64> {
        let schedule = cron::Schedule::from_str(&reference_normalize(expr)).ok()?;
        let after = chrono::DateTime::from_timestamp_millis(after_ms)?;
        let year = schedule.years().iter().find(|year| *year as i32 >= after.year())?;
        let cursor = if year as i32 > after.year() {
            chrono::Utc
                .with_ymd_and_hms(year as i32, 1, 1, 0, 0, 0)
                .single()?
                .checked_sub_signed(chrono::Duration::milliseconds(1))?
        } else {
            after
        };
        schedule.after(&cursor).next().map(|next| next.timestamp_millis())
    }

    fn instant(value: &str) -> i64 {
        chrono::DateTime::parse_from_rfc3339(value).unwrap().timestamp_millis()
    }

    #[test]
    fn invalid_and_impossible_expressions_have_no_occurrence() {
        let now = instant("2026-01-01T00:00:00Z");
        assert_eq!(next_after("", now), None);
        assert_eq!(next_after("not a cron", now), None);
        assert!(valid("0 0 30 2 *"));
        assert_eq!(next_after("0 0 30 2 *", now), None);
    }

    #[test]
    fn finite_year_expires_at_its_final_occurrence() {
        let final_run = instant("2020-01-01T00:00:00Z");
        let cron = "0 0 0 1 1 * 2020";
        for offset in [1, 10_000, 86_400_000, 31 * 86_400_000, 366 * 86_400_000] {
            assert_eq!(next_after(cron, final_run - offset), Some(final_run));
        }
        assert_eq!(next_after(cron, final_run), None);
        assert_eq!(next_after(cron, final_run + 1), None);
        assert_eq!(next_after(cron, instant("2200-01-01T00:00:00Z")), None);
    }

    #[test]
    fn jumping_to_a_later_allowed_year_resets_calendar_bounds() {
        let at = instant("2026-01-01T00:00:00Z");
        assert_eq!(next_run_at("0 0 0 1 1 * 2026", (at - 10_000) as u64), Some(at as u64));
        assert_eq!(
            next_after("0 0 0 1 1 * 2026,2028", instant("2027-12-31T23:59:50Z")),
            Some(instant("2028-01-01T00:00:00Z")),
        );
        assert_eq!(
            next_after("0 0 0 1 1 * 2026,2028", at),
            Some(instant("2028-01-01T00:00:00Z")),
        );
    }

    #[test]
    fn year_2100_is_supported_without_remapping() {
        let at = instant("2100-01-01T00:00:00Z");
        assert_eq!(next_after("0 0 0 1 1 * 2100", at - 1), Some(at));
        assert_eq!(next_after("0 0 0 1 1 * 2100", at), None);
        assert_eq!(next_after("0 0 1 1 *", at - 1), Some(at));
        assert_eq!(next_after("0 0 1 1 *", at), None);
    }

    #[test]
    fn ordinary_schedules_are_strictly_future() {
        let at = instant("2026-01-01T00:00:00Z");
        assert_eq!(next_after("* * * * *", at), Some(at + 60_000));
        assert_eq!(next_after("* * * * * *", at + 999), Some(at + 1_000));
        assert_eq!(next_run_at("* * * * * *", at as u64), Some(at as u64 + 1_000));
    }

    #[test]
    fn leap_days_follow_the_calendar() {
        assert_eq!(
            next_after("0 0 29 2 *", instant("2026-01-01T00:00:00Z")),
            Some(instant("2028-02-29T00:00:00Z")),
        );
        assert_eq!(next_after("0 0 29 2 *", instant("2096-02-29T00:00:00Z")), None);
    }

    #[test]
    fn unrepresentable_instants_have_no_occurrence() {
        assert_eq!(next_after("* * * * * *", i64::MAX), None);
        assert_eq!(next_after("* * * * * *", i64::MIN), None);
        assert_eq!(next_run_at("* * * * * *", u64::MAX), None);
    }

    #[test]
    fn calendar_matches_chrono_for_every_supported_day() {
        let total_days = days_from_civil(2100, 12, 31);
        assert_eq!(total_days, 47_846);
        for d in 0..=total_days {
            let dt = chrono::DateTime::from_timestamp(d * 86_400, 0).unwrap();
            let (y, m, day) = civil_from_days(d);
            assert_eq!((y, m, day), (dt.year() as u32, dt.month(), dt.day()));
            assert_eq!(days_from_civil(y, m, day), d);
            assert_eq!(weekday_from_sunday(d), dt.weekday().number_from_sunday());
        }
    }

    #[test]
    fn differential_parity_against_cron_0_12() {
        let corpus = [
            "",
            "*",
            "* * * *",
            "* * * * *",
            "* * * * * *",
            "* * * * * * *",
            "* * * * * * * *",
            "@yearly",
            " @monthly ",
            "@weekly",
            "@daily",
            "@hourly",
            "@annually",
            "@midnight",
            "@dailyBla",
            "*/15 0,30 9-17 * * MON-FRI",
            "0 */5 8-18/2 1,15 Jan-Dec/3 ?",
            "5,10,15 20/15 0 ? February-November/2 Mon-Thurs/2 2024-2100/4",
            "0 0 0 29 2 *",
            "0 0 0 29 FEB ? 2096,2100",
            "0 0 12 13 * FRI",
            "59 59 23 31 12 SAT 2100",
            "0 0 0 1 1 SUN 1970",
            "0 0 0 1 1 0",
            "0 0 0 1 1 7",
            "0 0 0 1 1 8",
            "? * * * * *",
            "* ? * * * *",
            "* * ? * * *",
            "* * * ? * ?",
            "* * * * ? *",
            "* * * * * * ?",
            "*/0 * * * * *",
            "10/0 * * * * *",
            "10-5 * * * * *",
            "FRI-MON * * * * *",
            "* * * * * FRI-MON",
            "* * * * * Wed/2",
            "* * * * February/2 *",
            "* * * ?/2 * *",
            "* * * * * ?/3",
            "0, 30 * * * * *",
            "*, * * * * * *",
            ",1,2 * * * * *",
            "1,2, * * * * *",
            "0 0 31 4 *",
            "0 0 30 2 *",
            "99999999999999999999 * * * * *",
        ];

        let instants = [
            i64::MIN,
            MIN_TIMESTAMP_MS - 1,
            MIN_TIMESTAMP_MS,
            -86_400_000,
            -1_000,
            -999,
            -1,
            0,
            1,
            999,
            1_000,
            instant("1972-02-28T23:59:59Z"),
            instant("2000-02-28T23:59:59.500Z"),
            instant("2026-01-01T00:00:00Z"),
            instant("2026-01-01T12:30:00Z"),
            instant("2027-12-31T23:59:59.999Z"),
            instant("2096-02-28T23:59:59.999Z"),
            instant("2096-02-29T00:00:00Z"),
            instant("2100-02-28T23:59:59Z"),
            instant("2100-12-31T23:59:58.999Z"),
            instant("2100-12-31T23:59:59.000Z"),
            i64::MAX,
        ];

        for expr in corpus {
            assert_eq!(valid(expr), reference_valid(expr), "valid mismatch on {expr:?}");
            for &t in &instants {
                assert_eq!(
                    next_after(expr, t),
                    reference_next_after(expr, t),
                    "next_after mismatch on {expr:?} at {t}",
                );
            }
        }
    }

    #[test]
    fn differential_seeded_fuzz_against_cron_0_12() {
        fn next_u64(state: &mut u64) -> u64 {
            *state ^= *state << 13;
            *state ^= *state >> 7;
            *state ^= *state << 17;
            *state
        }

        let sec_tokens = ["*", "0", "30", "*/10", "5-25/5", "0,15,45", "59", "60", "?"];
        let min_tokens = ["*", "0", "*/15", "10-20", "5/20", "59"];
        let hour_tokens = ["*", "0", "12", "8-17/3", "23", "24"];
        let dom_tokens = ["*", "?", "1", "15", "29", "30", "31", "1-10/3", "?/5", "1,15,28"];
        let mon_tokens = ["*", "1", "2", "Feb", "Jan-Dec/2", "April-November/3", "12", "sept"];
        let dow_tokens = ["*", "?", "1", "7", "MON", "MON-FRI", "Sun-Sat/2", "Tues", "0", "Wed/2"];
        let year_tokens = ["", "*", "2026", "2026,2028", "1970-2100/10", "2096-2100", "2101"];

        let mut rng = 0x9E37_79B9_7F4A_7C15u64;
        for case in 0..2_000 {
            let five_field = (next_u64(&mut rng) & 3) == 0;
            let s = sec_tokens[(next_u64(&mut rng) as usize) % sec_tokens.len()];
            let m = min_tokens[(next_u64(&mut rng) as usize) % min_tokens.len()];
            let h = hour_tokens[(next_u64(&mut rng) as usize) % hour_tokens.len()];
            let dom = dom_tokens[(next_u64(&mut rng) as usize) % dom_tokens.len()];
            let mon = mon_tokens[(next_u64(&mut rng) as usize) % mon_tokens.len()];
            let dow = dow_tokens[(next_u64(&mut rng) as usize) % dow_tokens.len()];
            let yr = year_tokens[(next_u64(&mut rng) as usize) % year_tokens.len()];

            let expr = if five_field {
                std::format!("{m} {h} {dom} {mon} {dow}")
            } else if yr.is_empty() {
                std::format!("{s} {m} {h} {dom} {mon} {dow}")
            } else {
                std::format!("{s} {m} {h} {dom} {mon} {dow} {yr}")
            };

            let is_valid = valid(&expr);
            assert_eq!(is_valid, reference_valid(&expr), "case {case}: valid({expr:?})");

            for _ in 0..4 {
                let raw = (next_u64(&mut rng) % (MAX_CRON_MS as u64 + 10_000_000)) as i64 - 5_000_000;
                assert_eq!(
                    next_after(&expr, raw),
                    reference_next_after(&expr, raw),
                    "case {case}: next_after({expr:?}, {raw})",
                );
            }
        }
    }
}
