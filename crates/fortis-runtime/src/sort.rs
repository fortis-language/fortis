/// Longest chain of pending merges. The larger part of a split waits while the
/// smaller one is merged, so `log2(n) + 1` entries are enough for any length.
const PENDING: usize = 64;

/// A stable in-place merge sort that asks for comparisons one at a time.
///
/// The caller evaluates keys, so one state machine drives both the virtual
/// machine and native code, and both compare in the same order.
#[repr(C)]
#[derive(Clone, Copy)]
pub struct SortState {
    len: usize,
    width: usize,
    /// Start of the next pair of runs to merge.
    next: usize,
    /// Merges `[a, m)` with `[m, b)` that still wait, as `(a, m, b)`.
    pending: [(usize, usize, usize); PENDING],
    depth: usize,
    now: (usize, usize, usize),
    /// Bounds of the running binary search.
    lo: usize,
    hi: usize,
    step: Step,
}

#[repr(C)]
#[derive(Clone, Copy, PartialEq)]
enum Step {
    /// Nothing is asked.
    Idle,
    /// Asked whether the right run starts below the end of the left one.
    Edge,
    /// Looks in the right run for the middle of the left one.
    Right,
    /// Looks in the left run for the middle of the right one.
    Left,
}

impl SortState {
    pub fn new(len: usize) -> Self {
        Self {
            len,
            width: 1,
            next: 0,
            pending: [(0, 0, 0); PENDING],
            depth: 0,
            now: (0, 0, 0),
            lo: 0,
            hi: 0,
            step: Step::Idle,
        }
    }

    /// Takes the answer to the previous question and returns the next one:
    /// `(x, y)` asks whether item `x` goes strictly before item `y`. `None`
    /// means the list is sorted. `rotate(a, m, b)` swaps the neighbouring
    /// blocks `[a, m)` and `[m, b)`.
    pub fn next(
        &mut self,
        before: bool,
        mut rotate: impl FnMut(usize, usize, usize),
    ) -> Option<(usize, usize)> {
        let (a, m, b) = self.now;
        let (left, right) = (m - a, b - m);
        match self.step {
            Step::Idle => {}
            Step::Edge if !before => {}
            Step::Edge if left == 1 && right == 1 => rotate(a, m, b),
            Step::Edge if left > right => {
                (self.lo, self.hi) = (m, b);
                self.step = Step::Right;
                return Some(self.ask());
            }
            Step::Edge => {
                (self.lo, self.hi) = (a, m);
                self.step = Step::Left;
                return Some(self.ask());
            }
            Step::Right | Step::Left => {
                let mid = self.lo + (self.hi - self.lo) / 2;
                if before == (self.step == Step::Right) {
                    self.lo = mid + 1;
                } else {
                    self.hi = mid;
                }
                if self.lo < self.hi {
                    return Some(self.ask());
                }
                let (from, to) = if self.step == Step::Right {
                    (a + left / 2, self.lo)
                } else {
                    (self.lo, m + right / 2)
                };
                rotate(from, m, to);
                let middle = from + (to - m);
                let parts = [(a, from, middle), (middle, to, b)];
                let first = usize::from(middle - a <= b - middle);
                self.push(parts[first]);
                self.push(parts[1 - first]);
            }
        }
        loop {
            while self.depth > 0 {
                self.depth -= 1;
                let (a, m, b) = self.pending[self.depth];
                if a < m && m < b {
                    self.now = (a, m, b);
                    self.step = Step::Edge;
                    return Some((m, m - 1));
                }
            }
            if self.width >= self.len {
                self.step = Step::Idle;
                return None;
            }
            let m = self.next.saturating_add(self.width);
            if m >= self.len {
                self.next = 0;
                self.width = self.width.saturating_mul(2);
                continue;
            }
            let b = m.saturating_add(self.width).min(self.len);
            self.push((self.next, m, b));
            self.next = b;
        }
    }

    fn push(&mut self, part: (usize, usize, usize)) {
        self.pending[self.depth] = part;
        self.depth += 1;
    }

    fn ask(&self) -> (usize, usize) {
        let (a, m, b) = self.now;
        let mid = self.lo + (self.hi - self.lo) / 2;
        if self.step == Step::Right {
            (mid, a + (m - a) / 2)
        } else {
            (m + (b - m) / 2, mid)
        }
    }
}

/// One sort execution. `phase` records which of the two indices of the current
/// question was handed out last: 1 after `x`, 2 after `y`.
#[repr(C)]
pub struct SortRun {
    state: SortState,
    len: usize,
    pair: (usize, usize),
    phase: u8,
}

/// Bytes reserved by generated code for one `SortRun`.
pub const SORT_RUN_BYTES: usize = 1648;

const _: () = assert!(core::mem::size_of::<SortRun>() <= SORT_RUN_BYTES);

impl SortRun {
    pub fn new(len: usize) -> Self {
        Self {
            state: SortState::new(len),
            len,
            pair: (0, 0),
            phase: 0,
        }
    }

    pub fn next(
        &mut self,
        len: usize,
        at: i64,
        before: bool,
        mut rotate: impl FnMut(usize, usize, usize),
    ) -> i64 {
        if at < 0 || self.phase == 0 || self.len != len {
            self.state = SortState::new(len);
            self.len = len;
            return self.start(&mut rotate);
        }
        if self.phase == 1 {
            self.phase = 2;
            return self.pair.1 as i64;
        }
        match self.state.next(before, &mut rotate) {
            Some(pair) => {
                self.pair = pair;
                self.phase = 1;
                pair.0 as i64
            }
            None => {
                self.phase = 0;
                -1
            }
        }
    }

    fn start(&mut self, rotate: &mut impl FnMut(usize, usize, usize)) -> i64 {
        match self.state.next(false, rotate) {
            Some(pair) => {
                self.pair = pair;
                self.phase = 1;
                pair.0 as i64
            }
            None => {
                self.phase = 0;
                -1
            }
        }
    }
}

/// One native sort step. `state` points to a `SortRun` reserved in the caller's
/// stack frame, `data` to `len` elements of `stride` bytes each.
#[unsafe(no_mangle)]
pub extern "C" fn fortis_sort_next(
    state: *mut SortRun,
    data: *mut u8,
    len: u64,
    stride: u64,
    at: i64,
    before: bool,
) -> i64 {
    let len = len as usize;
    let stride = stride as usize;
    if at < 0 {
        unsafe { state.write(SortRun::new(len)); }
    }
    let run = unsafe { &mut *state };
    let bytes = unsafe {
        if len == 0 || stride == 0 {
            &mut [][..]
        } else {
            core::slice::from_raw_parts_mut(data, len * stride)
        }
    };
    run.next(len, at, before, |a, m, b| {
        if stride > 0 {
            bytes[a * stride..b * stride].rotate_left((m - a) * stride);
        }
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sort(keys: &[(u8, usize)], descending: bool) -> Vec<usize> {
        let mut items = keys.to_vec();
        let mut state = SortState::new(items.len());
        let mut answer = false;
        while let Some((x, y)) = state.next(answer, |a, m, b| {
            items[a..b].rotate_left(m - a);
        }) {
            let (kx, ky) = (items[x].0, items[y].0);
            answer = if descending { kx > ky } else { kx < ky };
        }
        items.into_iter().map(|(_, p)| p).collect()
    }

    #[test]
    fn sort_state_matches_stable_sort() {
        for len in 0..=7usize {
            let total = 4usize.pow(len as u32);
            for mut code in 0..total {
                let mut keys = Vec::with_capacity(len);
                for _ in 0..len {
                    keys.push((code % 4) as u8);
                    code /= 4;
                }
                let base: Vec<(u8, usize)> = keys
                    .iter()
                    .copied()
                    .enumerate()
                    .map(|(i, k)| (k, i))
                    .collect();
                let mut asc = base.clone();
                asc.sort_by_key(|x| x.0);
                assert_eq!(
                    sort(&base, false),
                    asc.iter().map(|x| x.1).collect::<Vec<_>>()
                );
                let mut desc = base.clone();
                desc.sort_by(|a, b| b.0.cmp(&a.0).then(a.1.cmp(&b.1)));
                assert_eq!(
                    sort(&base, true),
                    desc.iter().map(|x| x.1).collect::<Vec<_>>()
                );
            }
        }
    }

    #[test]
    fn wrapper_answers_two_indices_then_rotates() {
        let mut run = SortRun::new(3);
        let mut values = vec![3, 1, 2];
        let mut at = -1;
        let mut before = false;
        let mut first = true;
        let mut x = 0usize;
        for _ in 0..100 {
            let idx = {
                let mut rotate = |a: usize, m: usize, b: usize| {
                    values[a..b].rotate_left(m - a);
                };
                run.next(3, at, before, &mut rotate)
            };
            if idx < 0 {
                break;
            }
            at = idx;
            if first {
                x = idx as usize;
                first = false;
            } else {
                let y = idx as usize;
                before = values[x] > values[y];
                first = true;
            }
        }
        assert_eq!(values, vec![3, 2, 1]);
    }
}
