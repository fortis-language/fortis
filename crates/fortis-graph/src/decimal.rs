//! Exact decimal number representation.

/// Decimal value stored as integer units and a base-10 scale: `units / 10^scale`.
///
/// `19.99` is `1999` with scale `2`. There is no binary floating-point
/// representation, so `0.10 + 0.20` equals `0.30` exactly.
#[derive(Debug, Clone, Copy, Eq)]
pub struct Decimal {
    units: i128,
    scale: u32,
}

/// Maximum supported number of fractional digits.
///
/// The mantissa lives in `i128` (roughly 38 decimal digits), so 28 fractional
/// digits still leave 10 integer digits in the worst case.
pub const MAX_SCALE: u32 = 28;

/// Minimum fractional digits shown when formatting, matching conventional
/// two-decimal currency output.
const MIN_PRINT_SCALE: u32 = 2;

impl Decimal {
    /// Parses a decimal literal such as `19.99`, `7`, `0.001`, or `-1.5`.
    pub fn parse(text: &str) -> Option<Decimal> {
        let (sign, text) = match text.strip_prefix('-') {
            Some(rest) => (-1i128, rest),
            None => (1i128, text),
        };
        let (int_part, frac_part) = match text.find('.') {
            Some(i) => (&text[..i], &text[i + 1..]),
            None => (text, ""),
        };
        let mut units: i128 = 0;
        for c in int_part.chars().chain(frac_part.chars()) {
            let d = c.to_digit(10)? as i128;
            units = units
                .checked_mul(10)?
                .checked_add(d.checked_mul(sign)?)?;
        }
        let scale = frac_part.chars().count() as u32;
        if scale > MAX_SCALE {
            return None;
        }
        Some(Decimal { units, scale })
    }

    pub fn from_int(v: i128) -> Decimal {
        Decimal { units: v, scale: 0 }
    }

    /// Returns `(units, scale)` matching the machine representation.
    pub fn parts(self) -> (i128, u32) {
        (self.units, self.scale)
    }

    /// Aligns two decimals to the larger of their two scales.
    ///
    /// Scaling up appends zeros without losing precision, whereas scaling down
    /// would drop digits.
    fn align(self, other: Decimal) -> Option<(i128, i128, u32)> {
        let scale = self.scale.max(other.scale);
        Some((
            self.rescale(scale)?.units,
            other.rescale(scale)?.units,
            scale,
        ))
    }

    fn rescale(self, target: u32) -> Option<Decimal> {
        if target < self.scale {
            return None;
        }
        let factor = pow10(target - self.scale)?;
        Some(Decimal {
            units: self.units.checked_mul(factor)?,
            scale: target,
        })
    }

    pub fn add(self, other: Decimal) -> Option<Decimal> {
        let (a, b, scale) = self.align(other)?;
        Some(Decimal {
            units: a.checked_add(b)?,
            scale,
        })
    }

    pub fn sub(self, other: Decimal) -> Option<Decimal> {
        let (a, b, scale) = self.align(other)?;
        Some(Decimal {
            units: a.checked_sub(b)?,
            scale,
        })
    }

    /// Exact multiplication: scales add, unlike division.
    pub fn mul(self, other: Decimal) -> Option<Decimal> {
        let scale = self.scale + other.scale;
        if scale > MAX_SCALE {
            return None;
        }
        Some(Decimal {
            units: self.units.checked_mul(other.units)?,
            scale,
        })
    }

    /// Exact remainder whose sign matches the dividend, as with integers.
    ///
    /// Both operands are aligned to the common scale and the integer remainder is
    /// taken with no rounding: the remainder either fits in the common scale or
    /// overflows.
    pub fn rem(self, other: Decimal) -> Option<Decimal> {
        if other.units == 0 {
            return None;
        }
        let (a, b, scale) = self.align(other)?;
        Some(Decimal {
            units: a.checked_rem(b)?,
            scale,
        })
    }

    /// Division, the only inexact decimal operation (e.g. `1/3` has no finite
    /// decimal representation).
    ///
    /// Computed with eight guard digits and rounded half away from zero.
    pub fn div(self, other: Decimal) -> Option<Decimal> {
        if other.units == 0 {
            return None;
        }
        let guard = 8;
        let scale =
            (self.scale.max(other.scale) + guard).min(MAX_SCALE);
        let (a, b, _) = self.align(other)?;
        let factor = pow10(scale)?;
        let numerator = a.checked_mul(factor)?;
        let quotient = numerator / b;
        let remainder = numerator % b;
        let negative = (numerator < 0) != (b < 0);
        let left = remainder.checked_abs()?;
        let whole = b.checked_abs()?;
        let bump = if left >= whole - left {
            if negative {
                -1
            } else {
                1
            }
        } else {
            0
        };
        Some(Decimal {
            units: quotient + bump,
            scale,
        })
    }

    /// Checked equality that aligns scales the same way as ordering.
    pub fn checked_eq(self, other: Decimal) -> Option<bool> {
        let (a, b, _) = self.align(other)?;
        Some(a == b)
    }

    /// Canonical form: trailing decimal zeros removed, zero becomes `(0, 0)`.
    pub fn canon(self) -> Decimal {
        let (mut units, mut scale) = (self.units, self.scale);
        while scale > 0 && units % 10 == 0 {
            units /= 10;
            scale -= 1;
        }
        Decimal { units, scale }
    }

    /// Map-key equality: alignment overflow means "not equal", never a trap.
    pub fn key_eq(self, other: Decimal) -> bool {
        self.align(other).is_some_and(|(a, b, _)| a == b)
    }

    /// Total map-key order: alignment overflow compares magnitudes by sign.
    pub fn key_cmp(self, other: Decimal) -> std::cmp::Ordering {
        match self.align(other) {
            Some((a, b, _)) => a.cmp(&b),
            None if self.scale < other.scale => self.units.cmp(&0),
            None => 0.cmp(&other.units),
        }
    }

    pub fn is_zero(self) -> bool {
        self.units == 0
    }
}

fn pow10(n: u32) -> Option<i128> {
    if n > 38 {
        return None;
    }
    let mut r: i128 = 1;
    for _ in 0..n {
        r = r.checked_mul(10)?;
    }
    Some(r)
}

/// Value equality rather than representation equality.
///
/// `1` and `1.00` represent the same number with different scales, so a
/// derived `PartialEq` comparing `(units, scale)` would treat them as unequal.
impl PartialEq for Decimal {
    fn eq(&self, other: &Decimal) -> bool {
        self.checked_eq(*other).unwrap_or(false)
    }
}

/// Value ordering with scale alignment.
///
/// Aligning scales ensures `1.5` and `1.50` compare equal. Returns `None`
/// when alignment overflows on values with distant scales rather than
/// producing an incorrect answer.
impl PartialOrd for Decimal {
    fn partial_cmp(
        &self,
        other: &Decimal,
    ) -> Option<std::cmp::Ordering> {
        let (a, b, _) = self.align(*other)?;
        Some(a.cmp(&b))
    }
}

impl std::fmt::Display for Decimal {
    fn fmt(
        &self,
        f: &mut std::fmt::Formatter<'_>,
    ) -> std::fmt::Result {
        let sign = if self.units < 0 { "-" } else { "" };
        let digits = self.units.unsigned_abs().to_string();
        let scale = self.scale as usize;
        let want = MIN_PRINT_SCALE as usize;
        if scale == 0 {
            let zeros = "0".repeat(want);
            return write!(f, "{sign}{digits}.{zeros}");
        }
        let padded = format!("{:0>width$}", digits, width = scale + 1);
        let split = padded.len() - scale;
        let tail =
            format!("{:0<width$}", &padded[split..], width = want);
        write!(f, "{sign}{}.{}", &padded[..split], tail)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn d(text: &str) -> Decimal {
        Decimal::parse(text).expect("разбирается")
    }

    #[test]
    fn key_order_handles_distant_scales() {
        use std::cmp::Ordering;
        assert_eq!(d("1.0").key_cmp(d("1.00")), Ordering::Equal);
        assert_eq!(d("0.1").key_cmp(d("0.01")), Ordering::Greater);
        assert_eq!(d("-0.1").key_cmp(d("0.01")), Ordering::Less);
        let big = Decimal { units: i128::MAX, scale: 0 };
        let tiny = Decimal { units: 1, scale: 28 };
        assert_eq!(big.key_cmp(tiny), Ordering::Greater);
        assert_eq!(tiny.key_cmp(big), Ordering::Less);
    }

    #[test]
    fn tenth_plus_fifth_is_exactly_three_tenths() {
        assert_eq!(d("0.10").add(d("0.20")).unwrap(), d("0.30"));
        assert!(0.1_f64 + 0.2_f64 != 0.3_f64);
    }

    #[test]
    fn equality_ignores_the_scale() {
        assert_eq!(Decimal::from_int(1), d("1.00"));
        assert_eq!(d("2.5"), d("2.500"));
        assert_ne!(d("1.00"), d("1.01"));
    }

    #[test]
    fn multiplication_adds_the_scales() {
        assert_eq!(
            d("19.99").mul(Decimal::from_int(3)).unwrap(),
            d("59.97")
        );
        assert_eq!(d("1.5").mul(d("1.5")).unwrap(), d("2.25"));
    }

    #[test]
    fn division_rounds_half_away_from_zero() {
        assert_eq!(d("10.00").div(d("4.00")).unwrap(), d("2.50"));
        let third = d("10.00").div(d("3.00")).unwrap();
        assert_eq!(third.to_string(), "3.3333333333");
    }

    #[test]
    fn division_by_zero_has_no_answer() {
        assert!(d("1.00").div(d("0.00")).is_none());
    }

    #[test]
    fn printing_shows_at_least_two_places() {
        assert_eq!(Decimal::from_int(19).to_string(), "19.00");
        assert_eq!(d("0.5").to_string(), "0.50");
        assert_eq!(d("-1.5").to_string(), "-1.50");
        assert_eq!(d("0.001").to_string(), "0.001");
    }

    #[test]
    fn a_thousand_prices_stay_exact() {
        let mut total = Decimal::from_int(0);
        for _ in 0..1000 {
            total = total.add(d("9.99")).unwrap();
        }
        assert_eq!(total, d("9990.00"));
    }
    #[test]
    fn the_largest_number_still_shows_its_cents() {
        let big =
            Decimal::parse("170141183460469231731687303715884105727")
                .expect("разбирается");
        assert_eq!(
            big.to_string(),
            "170141183460469231731687303715884105727.00"
        );
        let low =
            Decimal::parse("-170141183460469231731687303715884105728")
                .expect("разбирается");
        assert_eq!(
            low.to_string(),
            "-170141183460469231731687303715884105728.00"
        );
    }
}
