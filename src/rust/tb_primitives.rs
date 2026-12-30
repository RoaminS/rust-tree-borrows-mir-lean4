// Copyright 2026 Romain Kocupyr. SPDX-License-Identifier: Apache-2.0
//! Rust implementations for differential testing of the allocation model.

use std::cell::UnsafeCell;
use std::marker::PhantomData;
use std::ptr::NonNull;

/// Safe wrapper over unsafe raw-pointer slice splitting (`slice::split_at_mut` pattern).
/// Under Tree Borrows, `left` and `right` derive from disjoint byte ranges of the same allocation.
pub fn vc_split_at_mut<T>(slice: &mut [T], mid: usize) -> Option<(&mut [T], &mut [T])> {
    let len = slice.len();
    if mid > len {
        return None;
    }
    let ptr = slice.as_mut_ptr();
    // SAFETY: `mid <= len`, so `[0, mid)` and `[mid, len)` are disjoint in-bounds sub-ranges.
    unsafe {
        let left = std::slice::from_raw_parts_mut(ptr, mid);
        let right = std::slice::from_raw_parts_mut(ptr.add(mid), len - mid);
        Some((left, right))
    }
}

/// Unsafe swap on two disjoint element pointers inside a slice (checked bounds & distinct indices).
pub fn vc_swap_indices(slice: &mut [u32], i: usize, j: usize) -> bool {
    if i >= slice.len() || j >= slice.len() {
        return false;
    }
    if i == j {
        return true;
    }
    let base = slice.as_mut_ptr();
    // SAFETY: `i != j` and both are `< slice.len()`, so `p` and `q` point to distinct elements.
    unsafe {
        let p = base.add(i);
        let q = base.add(j);
        let tmp = *p;
        *p = *q;
        *q = tmp;
    }
    true
}

/// Bounded `NonNull` ring cursor with explicit capacity invariant.
pub struct VcRingCursor<'a> {
    backing: PhantomData<&'a mut [u32]>,
    buf: NonNull<u32>,
    cap: usize,
    head: usize,
    len: usize,
}

impl<'a> VcRingCursor<'a> {
    pub fn from_slice(backing: &'a mut [u32]) -> Option<Self> {
        let cap = backing.len();
        if cap == 0 {
            return None;
        }
        let buf = NonNull::new(backing.as_mut_ptr())?;
        Some(Self {
            backing: PhantomData,
            buf,
            cap,
            head: 0,
            len: 0,
        })
    }

    pub fn push(&mut self, val: u32) -> bool {
        if self.len >= self.cap {
            return false;
        }
        let tail = (self.head + self.len) % self.cap;
        // SAFETY: `tail < self.cap`, within backing allocation.
        unsafe {
            self.buf.as_ptr().add(tail).write(val);
        }
        self.len += 1;
        true
    }

    pub fn pop(&mut self) -> Option<u32> {
        if self.len == 0 {
            return None;
        }
        // SAFETY: `self.head < self.cap`, initialized by prior `push`.
        let val = unsafe { self.buf.as_ptr().add(self.head).read() };
        self.head = (self.head + 1) % self.cap;
        self.len -= 1;
        Some(val)
    }
}

/// Interior mutability cell (analogous to Anneal's Stop 6 `MyCell` under Tree Borrows).
pub struct VcMyCell {
    inner: UnsafeCell<u32>,
}

impl VcMyCell {
    pub fn new(v: u32) -> Self {
        Self {
            inner: UnsafeCell::new(v),
        }
    }

    pub fn set_and_get(&self, v: u32) -> u32 {
        // SAFETY: Single-threaded interior mutability behind `UnsafeCell` (`!Freeze`).
        unsafe {
            *self.inner.get() = v;
            *self.inner.get()
        }
    }
}

#[cfg(not(differential))]
fn main() {
    // 1. split_at_mut
    let mut data = [10u32, 20, 30, 40, 50];
    let (l, r) = vc_split_at_mut(&mut data, 2).expect("valid split");
    l[1] += 5;
    r[0] += 7;
    assert_eq!(data, [10, 25, 37, 40, 50]);
    assert!(vc_split_at_mut(&mut data, 6).is_none());

    // 2. swap_indices
    assert!(vc_swap_indices(&mut data, 0, 4));
    assert_eq!(data, [50, 25, 37, 40, 10]);
    assert!(vc_swap_indices(&mut data, 2, 2));
    assert!(!vc_swap_indices(&mut data, 0, 5));

    // 3. NonNull ring cursor
    let mut backing = [0u32; 3];
    let mut rc = VcRingCursor::from_slice(&mut backing).expect("non-empty");
    assert_eq!(rc.pop(), None);
    assert!(rc.push(101));
    assert!(rc.push(202));
    assert!(rc.push(303));
    assert!(!rc.push(404));
    assert_eq!(rc.pop(), Some(101));
    assert!(rc.push(404));
    assert_eq!(rc.pop(), Some(202));
    assert_eq!(rc.pop(), Some(303));
    assert_eq!(rc.pop(), Some(404));
    assert_eq!(rc.pop(), None);

    // 4. UnsafeCell MyCell
    let cell = VcMyCell::new(10);
    assert_eq!(cell.set_and_get(42), 42);
    assert_eq!(cell.set_and_get(99), 99);

    println!("VC02_RUST_DRIVER_PASS");
}
