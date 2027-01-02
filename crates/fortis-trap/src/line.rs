//! One message on its way to standard error.
//!
//! A [`Line`] collects the pieces of a message in a fixed buffer, so a message
//! that fits leaves in a single write and no heap memory is used.
//!
//! Compiled code keeps a `Line` in the frame of the function that writes:
//! [`LINE_BYTES`] bytes aligned to 8. Its address is passed where a text sink
//! is expected; the second word of a `Line` is negative, the second word of a
//! text sink (its capacity) never is. [`open`](Line::open) answers `false` for
//! an entry below the threshold: nothing else may be called for it then.
//! The interpreter uses the same calls and sends the bytes to its own output.

use std::mem::MaybeUninit;
use std::ptr::{addr_of_mut, null};
use std::sync::atomic::{AtomicI32, Ordering};
use std::time::{SystemTime, UNIX_EPOCH};

/// Room for one line in a frame of compiled code.
pub const LINE_BYTES: usize = 4128;

const ROOM: usize = 4096;

const _: () = assert!(size_of::<Line>() <= LINE_BYTES && align_of::<Line>() == 8);

/// What a line is for.
#[repr(i32)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    /// Text without a line end.
    Write,
    /// Text and a line end.
    Print,
    /// Place in the source and escaped text.
    Debug,
    Error,
    Warn,
    Info,
}

impl Kind {
    /// The kind behind its number in compiled code.
    pub fn of(number: i32) -> Option<Self> {
        use Kind::{Debug, Error, Info, Print, Warn, Write};
        [Write, Print, Debug, Error, Warn, Info]
            .into_iter()
            .find(|k| *k as i32 == number)
    }

    fn level(self) -> Option<&'static [u8]> {
        match self {
            Kind::Error => Some(b"ERROR "),
            Kind::Warn => Some(b"WARN  "),
            Kind::Info => Some(b"INFO  "),
            _ => None,
        }
    }

    fn escaped(self) -> bool {
        !matches!(self, Kind::Write | Kind::Print)
    }
}

/// Where the bytes go.
pub type Out<'a> = &'a mut dyn FnMut(&[u8]) -> std::io::Result<()>;

/// The least urgent kind of log entry that is written.
static THRESHOLD: AtomicI32 = AtomicI32::new(Kind::Info as i32);

/// Reads `FORTIS_LOG`. The error is the value that names no level.
pub fn read_level() -> Result<(), std::ffi::OsString> {
    let value = std::env::var_os("FORTIS_LOG").unwrap_or_default();
    let level = match value.to_str() {
        Some("" | "info") => Kind::Info,
        Some("warn") => Kind::Warn,
        Some("error") => Kind::Error,
        _ => return Err(value),
    };
    THRESHOLD.store(level as i32, Ordering::Relaxed);
    Ok(())
}

#[repr(C)]
pub struct Line {
    head: *const (),
    mark: i64,
    len: usize,
    kind: Kind,
    buf: [MaybeUninit<u8>; ROOM],
}

impl Line {
    /// Starts a line in `line`. `false` means the entry is not written.
    pub fn open<'a>(
        line: &'a mut MaybeUninit<Line>,
        kind: Kind,
        place: &[u8],
        out: Out,
    ) -> std::io::Result<Option<&'a mut Line>> {
        if kind.level().is_some() && kind as i32 > THRESHOLD.load(Ordering::Relaxed) {
            return Ok(None);
        }
        let at = line.as_mut_ptr();
        // SAFETY: every field but the buffer is written here, and the buffer
        // may stay uninitialized.
        let line = unsafe {
            addr_of_mut!((*at).head).write(null());
            addr_of_mut!((*at).mark).write(-1);
            addr_of_mut!((*at).len).write(0);
            addr_of_mut!((*at).kind).write(kind);
            &mut *at
        };
        if kind == Kind::Debug {
            line.raw(place, out)?;
            line.raw(b": ", out)?;
        }
        if let Some(level) = kind.level() {
            line.raw(&stamp(SystemTime::now()), out)?;
            line.raw(b" ", out)?;
            line.raw(level, out)?;
        }
        Ok(Some(line))
    }

    /// Adds a piece of the text. A piece holds whole characters.
    pub fn put(&mut self, text: &[u8], out: Out) -> std::io::Result<()> {
        if !self.kind.escaped() {
            return self.raw(text, out);
        }
        let mut from = 0;
        let mut at = 0;
        while at < text.len() {
            let (code, width) = special(&text[at..]);
            if let Some(code) = code {
                self.raw(&text[from..at], out)?;
                self.escape(code, out)?;
                from = at + width;
            }
            at += width;
        }
        self.raw(&text[from..], out)
    }

    /// Ends the line and sends what is left.
    pub fn close(&mut self, out: Out) -> std::io::Result<()> {
        if self.kind != Kind::Write {
            self.raw(b"\n", out)?;
        }
        self.send(out)
    }

    fn raw(&mut self, mut bytes: &[u8], out: Out) -> std::io::Result<()> {
        while !bytes.is_empty() {
            if self.len == ROOM {
                self.send(out)?;
            }
            let (now, later) = bytes.split_at(bytes.len().min(ROOM - self.len));
            for (to, from) in self.buf[self.len..].iter_mut().zip(now) {
                to.write(*from);
            }
            self.len += now.len();
            bytes = later;
        }
        Ok(())
    }

    fn send(&mut self, out: Out) -> std::io::Result<()> {
        if self.len == 0 {
            return Ok(());
        }
        // SAFETY: the first `len` bytes of the buffer are written.
        let ready = unsafe { std::slice::from_raw_parts(self.buf.as_ptr().cast::<u8>(), self.len) };
        self.len = 0;
        out(ready)
    }

    fn escape(&mut self, code: u32, out: Out) -> std::io::Result<()> {
        let short: &[u8] = match code {
            0x5c => br"\\",
            0x0a => br"\n",
            0x0d => br"\r",
            0x09 => br"\t",
            0x00 => br"\0",
            _ => b"",
        };
        if !short.is_empty() {
            return self.raw(short, out);
        }
        self.raw(br"\u{", out)?;
        let digits = (32 - code.leading_zeros()).div_ceil(4);
        for digit in (0..digits).rev() {
            let digit = (code >> (digit * 4) & 15) as usize;
            self.raw(&b"0123456789abcdef"[digit..=digit], out)?;
        }
        self.raw(b"}", out)
    }
}

/// The character at the start of `text` if it must be escaped, and its width.
/// Only ASCII, two-byte and three-byte characters can need it.
fn special(text: &[u8]) -> (Option<u32>, usize) {
    let low = |at: usize| text.get(at).map_or(0, |b| u32::from(b & 63));
    let first = u32::from(text[0]);
    let (code, width) = match first {
        0..=0x7f => (first, 1),
        0xc0..=0xdf => ((first & 31) << 6 | low(1), 2),
        0xe0..=0xef => ((first & 15) << 12 | low(1) << 6 | low(2), 3),
        0xf0..=0xff => return (None, 4),
        _ => return (None, 1),
    };
    let refused = matches!(code,
        0..=0x1f | 0x5c | 0x7f..=0x9f | 0x2028..=0x202e | 0x2066..=0x2069);
    (refused.then_some(code), width)
}

/// UTC time of an entry, to the millisecond.
fn stamp(now: SystemTime) -> [u8; 24] {
    let millis = match now.duration_since(UNIX_EPOCH) {
        Ok(after) => i128::try_from(after.as_millis()).unwrap_or(i128::MAX),
        // Rounded down, as after the epoch.
        Err(before) => -(before.duration().as_nanos().div_ceil(1_000_000) as i128),
    };
    let mut out = *b"????-??-??T??:??:??.???Z";
    let days = millis.div_euclid(86_400_000);
    let Some((year, month, day)) = date(days) else {
        return out;
    };
    let rest = millis.rem_euclid(86_400_000);
    for (at, width, value) in [
        (0, 4, year),
        (5, 2, month),
        (8, 2, day),
        (11, 2, rest / 3_600_000),
        (14, 2, rest / 60_000 % 60),
        (17, 2, rest / 1000 % 60),
        (20, 3, rest % 1000),
    ] {
        let mut left = value;
        for digit in out[at..at + width].iter_mut().rev() {
            *digit = b'0' + (left % 10) as u8;
            left /= 10;
        }
    }
    out
}

/// Date of a day counted from 1970-01-01, for the years 0 to 9999.
fn date(days: i128) -> Option<(i128, i128, i128)> {
    // Days are counted from 0000-03-01, so a leap day ends its year.
    let days = days + 719_468;
    let era = days.div_euclid(146_097);
    let day = days.rem_euclid(146_097);
    let year = (day - day / 1460 + day / 36_524 - day / 146_096) / 365;
    let day = day - (365 * year + year / 4 - year / 100);
    let shifted = (5 * day + 2) / 153;
    let month = if shifted < 10 { shifted + 3 } else { shifted - 9 };
    let year = year + era * 400 + i128::from(month <= 2);
    (0..=9999).contains(&year).then_some((year, month, day - (153 * shifted + 2) / 5 + 1))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::time::Duration;

    fn written(kind: Kind, pieces: &[&[u8]]) -> Vec<Vec<u8>> {
        let mut sent = Vec::new();
        let mut out = |bytes: &[u8]| {
            sent.push(bytes.to_vec());
            Ok(())
        };
        let mut room = MaybeUninit::uninit();
        let line = Line::open(&mut room, kind, b"main.ft:12", &mut out).unwrap().unwrap();
        for piece in pieces {
            line.put(piece, &mut out).unwrap();
        }
        line.close(&mut out).unwrap();
        sent
    }

    fn one(kind: Kind, text: &str) -> String {
        let sent = written(kind, &[text.as_bytes()]);
        assert_eq!(sent.len(), 1);
        String::from_utf8(sent[0].clone()).unwrap()
    }

    fn at(seconds: i64, millis: u64) -> String {
        let whole = Duration::from_secs(seconds.unsigned_abs());
        let base = if seconds < 0 { UNIX_EPOCH - whole } else { UNIX_EPOCH + whole };
        String::from_utf8(stamp(base + Duration::from_millis(millis)).to_vec()).unwrap()
    }

    #[test]
    fn a_kind_decides_what_surrounds_the_text() {
        assert_eq!(one(Kind::Write, "a\nb\\"), "a\nb\\");
        assert_eq!(one(Kind::Print, "a\nb\\"), "a\nb\\\n");
        assert_eq!(one(Kind::Debug, "x = 5"), "main.ft:12: x = 5\n");
        assert_eq!(one(Kind::Print, ""), "\n");
        assert!(written(Kind::Write, &[b""]).is_empty());
        for (kind, level) in [(Kind::Error, "ERROR "), (Kind::Warn, "WARN  "), (Kind::Info, "INFO  ")] {
            let said = one(kind, "текст");
            assert_eq!(&said[24..], format!(" {level}текст\n"));
        }
    }

    #[test]
    fn different_texts_stay_different_and_on_one_line() {
        let text = "\\n\n\r\t\0\u{1b}[2K\u{7f}\u{85}\u{9f}\u{a0}\u{2027}\u{2028}\u{2029}\u{202a}\u{202e}\u{202f}\u{2066}\u{2069}\u{206a}я😀";
        assert_eq!(
            one(Kind::Debug, text),
            "main.ft:12: \\\\n\\n\\r\\t\\0\\u{1b}[2K\\u{7f}\\u{85}\\u{9f}\u{a0}\u{2027}\\u{2028}\\u{2029}\\u{202a}\\u{202e}\u{202f}\\u{2066}\\u{2069}\u{206a}я😀\n"
        );
    }

    #[test]
    fn a_line_that_fits_is_sent_once() {
        for (size, sends) in [(4095, 1), (4096, 2), (4097, 2), (10_000, 3)] {
            let text = vec![b'a'; size];
            let sent = written(Kind::Print, &[&text]);
            assert_eq!(sent.len(), sends, "{size}");
            assert_eq!(sent.concat(), [&text[..], b"\n"].concat());
        }
        let text = "яё😀\n".repeat(2000);
        let pieces: Vec<_> = text.split_inclusive('\n').map(str::as_bytes).collect();
        let said = String::from_utf8(written(Kind::Debug, &pieces).concat()).unwrap();
        assert_eq!(said, format!("main.ft:12: {}\n", "яё😀\\n".repeat(2000)));
    }

    #[test]
    fn a_failed_write_is_reported() {
        let mut room = MaybeUninit::uninit();
        let mut out = |_: &[u8]| Err(std::io::ErrorKind::BrokenPipe.into());
        let line = Line::open(&mut room, Kind::Print, b"", &mut out).unwrap().unwrap();
        assert!(line.put(b"a", &mut out).is_ok());
        assert!(line.close(&mut out).is_err());
    }

    #[test]
    fn time_is_utc_rounded_down() {
        assert_eq!(at(0, 0), "1970-01-01T00:00:00.000Z");
        assert_eq!(at(-1, 999), "1969-12-31T23:59:59.999Z");
        assert_eq!(at(951_782_400, 7), "2000-02-29T00:00:00.007Z");
        assert_eq!(at(1_798_898_645, 123), "2027-01-02T14:04:05.123Z");
        assert_eq!(at(4_107_542_399, 0), "2100-02-28T23:59:59.000Z");
        assert_eq!(at(4_107_542_400, 0), "2100-03-01T00:00:00.000Z");
        let early = stamp(UNIX_EPOCH - Duration::from_nanos(100));
        assert_eq!(&early, b"1969-12-31T23:59:59.999Z");
    }

    #[test]
    fn dates_outside_four_digits_are_not_named() {
        assert_eq!(date(-719_528), Some((0, 1, 1)));
        assert_eq!(date(-719_529), None);
        assert_eq!(date(2_932_896), Some((9999, 12, 31)));
        assert_eq!(date(2_932_897), None);
        let mut expected = (1970, 1, 1);
        for day in 0..200_000 {
            assert_eq!(date(day), Some(expected));
            let (y, m, d) = expected;
            let leap = y % 4 == 0 && (y % 100 != 0 || y % 400 == 0);
            let last = match m {
                2 if leap => 29,
                2 => 28,
                4 | 6 | 9 | 11 => 30,
                _ => 31,
            };
            expected = match (d == last, m) {
                (false, _) => (y, m, d + 1),
                (true, 12) => (y + 1, 1, 1),
                (true, _) => (y, m + 1, 1),
            };
        }
    }

    #[test]
    fn numbers_name_the_kinds() {
        for number in 0..6 {
            assert_eq!(Kind::of(number).map(|k| k as i32), Some(number));
        }
        assert_eq!(Kind::of(6), None);
    }
}
