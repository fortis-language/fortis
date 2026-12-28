use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Counting;

static ALLOCS: AtomicUsize = AtomicUsize::new(0);

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.realloc(ptr, layout, new_size) }
    }

    unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
        ALLOCS.fetch_add(1, Ordering::Relaxed);
        unsafe { System.alloc_zeroed(layout) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

#[test]
fn decimal_conversion_does_not_allocate() {
    let _ = fortis_runtime::fortis_decimal_to_f64(1, 0, 0, 64);
    let _ = fortis_runtime::fortis_decimal_to_f64(1, 0, 0, 32);
    let before = ALLOCS.load(Ordering::SeqCst);
    let mut bits = 0u64;
    for i in 0..64u64 {
        let lo = 3908098321120974922u64.wrapping_add(i);
        let hi = i as i64 - 32;
        let scale = (i % 29) as u32;
        bits ^= fortis_runtime::fortis_decimal_to_f64(lo, hi, scale, 64).to_bits();
        bits ^= fortis_runtime::fortis_decimal_to_f64(lo, hi, scale, 32).to_bits();
    }
    let data = [1u8, 2, 3, 4, 5, 6, 7, 8, 9];
    let _ = fortis_runtime::fortis_hash(7, data.as_ptr(), data.len() as u64);
    let before_hash = ALLOCS.load(Ordering::SeqCst);
    let mut state = 0u64;
    for i in 0..64u64 {
        state = fortis_runtime::fortis_hash(
            state.wrapping_add(i),
            if i % 2 == 0 { std::ptr::null() } else { data.as_ptr() },
            (i % 10) as u64,
        );
        state ^= fortis_runtime::fortis_hash(i, data.as_ptr(), data.len() as u64);
    }
    let after = ALLOCS.load(Ordering::SeqCst);
    assert_eq!(after - before_hash, 0, "state {state:#x}");
    assert_eq!(after - before, 0, "bits {bits:#x}");
}
