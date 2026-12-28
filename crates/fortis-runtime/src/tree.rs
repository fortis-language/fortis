//! Counted B-tree of packed entry slots: the storage behind `TreeMap`.
//!
//! An entry is `stride` opaque bytes (`K` then `V`, no padding), and the tree
//! only moves them with `memcpy`. Generated code writes, copies, and drops the
//! contents; it addresses entries by rank, the position in key order.

use std::ffi::c_void;
use std::ptr::{copy, copy_nonoverlapping, null_mut};

use crate::{fortis_alloc, fortis_free};

/// Minimum degree: every node except the root holds `T - 1 ..= MAX` entries.
const T: usize = 8;
const MAX: usize = 2 * T - 1;

/// `len` comes first, as in lists and maps. `root` is null when `len == 0`.
#[repr(C)]
pub struct Tree {
    len: u64,
    root: *mut Node,
}

/// Followed by `MAX + 1` child pointers in inner nodes, then `MAX` entries.
#[repr(C)]
struct Node {
    /// Entries in the whole subtree.
    total: u64,
    /// Entries in this node.
    count: u32,
    leaf: u32,
}

const HEAD: usize = size_of::<Node>();
const KIDS: usize = (MAX + 1) * size_of::<*mut Node>();

unsafe fn node(leaf: bool, stride: usize) -> *mut Node {
    let bytes = HEAD + if leaf { 0 } else { KIDS } + MAX * stride;
    let new = fortis_alloc(bytes as u64).cast::<Node>();
    unsafe { new.write(Node { total: 0, count: 0, leaf: u32::from(leaf) }) };
    new
}

unsafe fn entry(n: *mut Node, i: usize, stride: usize) -> *mut u8 {
    unsafe {
        let kids = if (*n).leaf == 1 { 0 } else { KIDS };
        n.cast::<u8>().add(HEAD + kids + i * stride)
    }
}

unsafe fn kid(n: *mut Node, i: usize) -> *mut *mut Node {
    unsafe { n.cast::<u8>().add(HEAD).cast::<*mut Node>().add(i) }
}

unsafe fn total(n: *mut Node, i: usize) -> u64 {
    unsafe { (**kid(n, i)).total }
}

/// Moves entries `from..count` of `n` to start at `to`.
unsafe fn slide(n: *mut Node, from: usize, to: usize, stride: usize) {
    unsafe {
        let left = (*n).count as usize - from;
        copy(entry(n, from, stride), entry(n, to, stride), left * stride);
    }
}

/// Moves children `from..=count` of `n` to start at `to`.
unsafe fn slide_kids(n: *mut Node, from: usize, to: usize) {
    unsafe { copy(kid(n, from), kid(n, to), (*n).count as usize + 1 - from) }
}

/// Child that holds `rank`, and the rank inside it. A rank equal to the child's
/// total names entry `i` of `n` itself.
unsafe fn child_at(n: *mut Node, mut rank: u64) -> (usize, u64) {
    let mut i = 0;
    unsafe {
        while rank > total(n, i) {
            rank -= total(n, i) + 1;
            i += 1;
        }
    }
    (i, rank)
}

/// Splits the full child `i` of `n`; its middle entry moves up into `n`.
unsafe fn split(n: *mut Node, i: usize, stride: usize) {
    unsafe {
        let left = *kid(n, i);
        let right = node((*left).leaf == 1, stride);
        (*right).total = T as u64 - 1;
        copy_nonoverlapping(entry(left, T, stride), entry(right, 0, stride), (T - 1) * stride);
        if (*left).leaf == 0 {
            copy_nonoverlapping(kid(left, T), kid(right, 0), T);
            (*right).total += (0..T).map(|k| total(right, k)).sum::<u64>();
        }
        (*right).count = T as u32 - 1;
        (*left).count = T as u32 - 1;
        (*left).total -= (*right).total + 1;
        slide(n, i, i + 1, stride);
        slide_kids(n, i + 1, i + 2);
        copy_nonoverlapping(entry(left, T - 1, stride), entry(n, i, stride), stride);
        *kid(n, i + 1) = right;
        (*n).count += 1;
    }
}

/// Joins child `i`, entry `i`, and child `i + 1` of `n` into child `i`.
unsafe fn merge(n: *mut Node, i: usize, stride: usize) {
    unsafe {
        let (left, right) = (*kid(n, i), *kid(n, i + 1));
        let (a, b) = ((*left).count as usize, (*right).count as usize);
        copy_nonoverlapping(entry(n, i, stride), entry(left, a, stride), stride);
        copy_nonoverlapping(entry(right, 0, stride), entry(left, a + 1, stride), b * stride);
        if (*left).leaf == 0 {
            copy_nonoverlapping(kid(right, 0), kid(left, a + 1), b + 1);
        }
        (*left).count = (a + b + 1) as u32;
        (*left).total += (*right).total + 1;
        slide(n, i + 1, i, stride);
        slide_kids(n, i + 2, i + 1);
        (*n).count -= 1;
        fortis_free(right.cast());
    }
}

/// Moves one entry from child `i - 1` through `n` into child `i`.
/// Returns how many entries child `i` gained in front.
unsafe fn from_left(n: *mut Node, i: usize, stride: usize) -> u64 {
    unsafe {
        let (left, to) = (*kid(n, i - 1), *kid(n, i));
        let last = (*left).count as usize - 1;
        slide(to, 0, 1, stride);
        copy_nonoverlapping(entry(n, i - 1, stride), entry(to, 0, stride), stride);
        copy_nonoverlapping(entry(left, last, stride), entry(n, i - 1, stride), stride);
        let mut moved = 1;
        if (*to).leaf == 0 {
            slide_kids(to, 0, 1);
            *kid(to, 0) = *kid(left, last + 1);
            moved += total(to, 0);
        }
        (*left).count -= 1;
        (*left).total -= moved;
        (*to).count += 1;
        (*to).total += moved;
        moved
    }
}

/// Moves one entry from child `i + 1` through `n` into child `i`.
unsafe fn from_right(n: *mut Node, i: usize, stride: usize) {
    unsafe {
        let (to, right) = (*kid(n, i), *kid(n, i + 1));
        let end = (*to).count as usize;
        copy_nonoverlapping(entry(n, i, stride), entry(to, end, stride), stride);
        copy_nonoverlapping(entry(right, 0, stride), entry(n, i, stride), stride);
        slide(right, 1, 0, stride);
        let mut moved = 1;
        if (*to).leaf == 0 {
            *kid(to, end + 1) = *kid(right, 0);
            slide_kids(right, 1, 0);
            moved += total(to, end + 1);
        }
        (*right).count -= 1;
        (*right).total -= moved;
        (*to).count += 1;
        (*to).total += moved;
    }
}

/// Rank of the key equal to `key`, or `!rank` of the place it would take.
///
/// # Safety
///
/// `tree` is a live tree of `stride`-byte entries, `key` and every entry start
/// with a key that `cmp` can read, and `cmp` is a total order that never traps.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_tree_find(
    tree: *const Tree,
    key: *const u8,
    stride: u64,
    cmp: unsafe extern "C" fn(*const u8, *const u8) -> i32,
) -> i64 {
    unsafe {
        let mut n = (*tree).root;
        let mut rank = 0;
        while !n.is_null() {
            let (mut low, mut high, mut found) = (0, (*n).count as usize, false);
            while low < high && !found {
                let mid = (low + high) / 2;
                match cmp(key, entry(n, mid, stride as usize)) {
                    0 => (low, found) = (mid, true),
                    c if c < 0 => high = mid,
                    _ => low = mid + 1,
                }
            }
            rank += low as u64;
            if (*n).leaf == 1 {
                return if found { rank as i64 } else { !(rank as i64) };
            }
            rank += (0..low).map(|i| total(n, i)).sum::<u64>();
            if found {
                return (rank + total(n, low)) as i64;
            }
            n = *kid(n, low);
        }
        !(rank as i64)
    }
}

/// Address of the entry at `rank`, or null when there is none.
///
/// # Safety
///
/// `tree` is a live tree of `stride`-byte entries. The address is valid until
/// the next insertion or removal.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_tree_at(tree: *const Tree, mut rank: u64, stride: u64) -> *mut u8 {
    unsafe {
        if rank >= (*tree).len {
            return null_mut();
        }
        let mut n = (*tree).root;
        while (*n).leaf == 0 {
            let (i, inside) = child_at(n, rank);
            if inside == total(n, i) {
                return entry(n, i, stride as usize);
            }
            (n, rank) = (*kid(n, i), inside);
        }
        entry(n, rank as usize, stride as usize)
    }
}

/// Opens an uninitialized entry at `rank <= len` and returns its address.
///
/// # Safety
///
/// `tree` is a live tree of `stride`-byte entries. The caller fills the entry
/// before any other call on this tree.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_tree_insert(tree: *mut Tree, mut rank: u64, stride: u64) -> *mut u8 {
    let stride = stride as usize;
    unsafe {
        if (*tree).root.is_null() {
            (*tree).root = node(true, stride);
        }
        let mut n = (*tree).root;
        if (*n).count as usize == MAX {
            let top = node(false, stride);
            (*top).total = (*n).total;
            *kid(top, 0) = n;
            split(top, 0, stride);
            (*tree).root = top;
            n = top;
        }
        (*tree).len += 1;
        loop {
            (*n).total += 1;
            if (*n).leaf == 1 {
                let at = rank as usize;
                slide(n, at, at + 1, stride);
                (*n).count += 1;
                return entry(n, at, stride);
            }
            let (mut i, mut inside) = child_at(n, rank);
            if (**kid(n, i)).count as usize == MAX {
                split(n, i, stride);
                if inside > total(n, i) {
                    inside -= total(n, i) + 1;
                    i += 1;
                }
            }
            (n, rank) = (*kid(n, i), inside);
        }
    }
}

/// Closes the entry at `rank < len`. Its bytes are discarded, not dropped, and
/// nothing is allocated.
///
/// # Safety
///
/// `tree` is a live tree of `stride`-byte entries, and the caller has already
/// moved out or dropped the key and value at `rank`.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_tree_remove(tree: *mut Tree, mut rank: u64, stride: u64) {
    let stride = stride as usize;
    unsafe {
        (*tree).len -= 1;
        let mut n = (*tree).root;
        // Every node entered below the root holds at least `T` entries.
        loop {
            (*n).total -= 1;
            if (*n).leaf == 1 {
                let at = rank as usize;
                slide(n, at + 1, at, stride);
                (*n).count -= 1;
                break;
            }
            let (mut i, mut inside) = child_at(n, rank);
            let rich = |i: usize| (**kid(n, i)).count as usize >= T;
            let last = (*n).count as usize;
            if inside == total(n, i) && rich(i) {
                inside -= 1;
                let mut end = *kid(n, i);
                while (*end).leaf == 0 {
                    end = *kid(end, (*end).count as usize);
                }
                let from = entry(end, (*end).count as usize - 1, stride);
                copy_nonoverlapping(from, entry(n, i, stride), stride);
            } else if inside == total(n, i) && rich(i + 1) {
                let mut end = *kid(n, i + 1);
                while (*end).leaf == 0 {
                    end = *kid(end, 0);
                }
                copy_nonoverlapping(entry(end, 0, stride), entry(n, i, stride), stride);
                (i, inside) = (i + 1, 0);
            } else if inside == total(n, i) {
                merge(n, i, stride);
            } else if !rich(i) {
                if i > 0 && rich(i - 1) {
                    inside += from_left(n, i, stride);
                } else if i < last && rich(i + 1) {
                    from_right(n, i, stride);
                } else if i < last {
                    merge(n, i, stride);
                } else {
                    i -= 1;
                    inside += total(n, i) + 1;
                    merge(n, i, stride);
                }
            }
            (n, rank) = (*kid(n, i), inside);
        }
        let top = (*tree).root;
        if (*top).count == 0 {
            (*tree).root = if (*top).leaf == 1 { null_mut() } else { *kid(top, 0) };
            fortis_free(top.cast());
        }
    }
}

/// Frees the nodes and the header. Entry contents are already dropped.
///
/// # Safety
///
/// `tree` is a live tree and is not used afterwards.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn fortis_tree_free(tree: *mut Tree) {
    // Depth is the height of the tree, at most 21 levels for 2^63 entries.
    unsafe fn free(n: *mut Node) {
        unsafe {
            if (*n).leaf == 0 {
                (0..=(*n).count as usize).for_each(|i| free(*kid(n, i)));
            }
            fortis_free(n.cast::<c_void>());
        }
    }
    unsafe {
        if !(*tree).root.is_null() {
            free((*tree).root);
        }
        fortis_free(tree.cast());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::outstanding;

    const STRIDE: u64 = 12;

    unsafe extern "C" fn cmp(a: *const u8, b: *const u8) -> i32 {
        let (a, b) = unsafe { (a.cast::<i64>().read_unaligned(), b.cast::<i64>().read_unaligned()) };
        a.cmp(&b) as i32
    }

    fn new() -> *mut Tree {
        let tree = fortis_alloc(16).cast::<Tree>();
        unsafe { tree.write(Tree { len: 0, root: null_mut() }) };
        tree
    }

    unsafe fn find(tree: *mut Tree, key: i64) -> i64 {
        unsafe { fortis_tree_find(tree, (&raw const key).cast(), STRIDE, cmp) }
    }

    unsafe fn put(tree: *mut Tree, key: i64, value: u32) {
        unsafe {
            let rank = find(tree, key);
            let at = if rank < 0 {
                fortis_tree_insert(tree, !rank as u64, STRIDE)
            } else {
                fortis_tree_at(tree, rank as u64, STRIDE)
            };
            at.cast::<i64>().write_unaligned(key);
            at.add(8).cast::<u32>().write_unaligned(value);
        }
    }

    unsafe fn read(tree: *mut Tree, rank: u64) -> (i64, u32) {
        unsafe {
            let at = fortis_tree_at(tree, rank, STRIDE);
            (at.cast::<i64>().read_unaligned(), at.add(8).cast::<u32>().read_unaligned())
        }
    }

    /// Checks counts, fill, and equal leaf depth; returns the height.
    unsafe fn check(n: *mut Node, root: bool) -> usize {
        unsafe {
            let count = (*n).count as usize;
            assert!(count <= MAX && count >= if root { 1 } else { T - 1 });
            if (*n).leaf == 1 {
                assert_eq!((*n).total, count as u64);
                return 1;
            }
            let kids: u64 = (0..=count).map(|i| total(n, i)).sum();
            assert_eq!((*n).total, kids + count as u64);
            let depth = check(*kid(n, 0), false);
            assert!((1..=count).all(|i| check(*kid(n, i), false) == depth));
            depth + 1
        }
    }

    unsafe fn same(tree: *mut Tree, model: &std::collections::BTreeMap<i64, u32>) {
        unsafe {
            assert_eq!((*tree).len, model.len() as u64);
            assert_eq!((*tree).root.is_null(), model.is_empty());
            if !model.is_empty() {
                assert_eq!((*(*tree).root).total, (*tree).len);
                let height = check((*tree).root, true);
                let bound = 1.0 + ((model.len() as f64 + 1.0) / 2.0).log(T as f64);
                assert!(height as f64 <= bound + 1e-9, "{height} > {bound}");
            }
            for (rank, (k, v)) in model.iter().enumerate() {
                assert_eq!(read(tree, rank as u64), (*k, *v));
                assert_eq!(find(tree, *k), rank as i64);
            }
            assert!(fortis_tree_at(tree, model.len() as u64, STRIDE).is_null());
            assert!(fortis_tree_at(tree, u64::MAX, STRIDE).is_null());
        }
    }

    #[test]
    fn a_tree_matches_an_ordered_map() {
        let before = outstanding();
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut random = move || {
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            seed
        };
        unsafe {
            for range in [3i64, 40, 500, 5000] {
                let tree = new();
                let mut model = std::collections::BTreeMap::new();
                for step in 0..40_000u32 {
                    let key = (random() % range as u64) as i64 - range / 2;
                    // Alternate between growing and shrinking phases.
                    if random() % 10 < if step / 5000 % 2 == 0 { 7 } else { 3 } {
                        put(tree, key, step);
                        model.insert(key, step);
                    } else {
                        let rank = find(tree, key);
                        assert_eq!(rank >= 0, model.remove(&key).is_some());
                        if rank >= 0 {
                            fortis_tree_remove(tree, rank as u64, STRIDE);
                        } else {
                            assert_eq!(!rank, model.range(..key).count() as i64);
                        }
                    }
                    if step % 997 == 0 {
                        same(tree, &model);
                    }
                }
                same(tree, &model);
                fortis_tree_free(tree);
            }
        }
        assert_eq!(outstanding(), before);
    }

    #[test]
    fn ordered_fills_and_drains_leave_nothing() {
        let before = outstanding();
        unsafe {
            for (up, front) in [(true, true), (true, false), (false, true), (false, false)] {
                let tree = new();
                let mut model = std::collections::BTreeMap::new();
                for i in 0..10_000i64 {
                    let key = if up { i } else { -i };
                    put(tree, key, i as u32);
                    model.insert(key, i as u32);
                }
                same(tree, &model);
                while (*tree).len > 0 {
                    let rank = if front { 0 } else { (*tree).len - 1 };
                    fortis_tree_remove(tree, rank, STRIDE);
                    if front { model.pop_first() } else { model.pop_last() };
                    if (*tree).len % 1111 == 0 {
                        same(tree, &model);
                    }
                }
                assert!((*tree).root.is_null());
                assert_eq!(outstanding(), before + 1);
                fortis_tree_free(tree);
            }
        }
        assert_eq!(outstanding(), before);
    }
}
