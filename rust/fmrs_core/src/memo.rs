use std::sync::atomic::{AtomicU16, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::OnceLock;

pub trait MemoTrait {
    fn contains_key(&self, digest: &u64) -> bool;
    fn contains_or_insert(&mut self, digest: u64, step: u16) -> bool;
    fn get(&self, digest: &u64) -> Option<u16>;
    fn len(&self) -> usize;
    fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

#[derive(Debug, Default)]
pub struct MemoStub;

impl MemoTrait for MemoStub {
    #[inline]
    fn contains_key(&self, _digest: &u64) -> bool {
        unimplemented!()
    }

    #[inline]
    fn contains_or_insert(&mut self, _digest: u64, _step: u16) -> bool {
        unimplemented!()
    }

    #[inline]
    fn get(&self, _digest: &u64) -> Option<u16> {
        unimplemented!()
    }

    #[inline]
    fn len(&self) -> usize {
        unimplemented!()
    }
}

#[inline(always)]
fn mix64(digest: u64) -> u64 {
    (digest ^ (digest >> 32)).wrapping_mul(0x9E37_79B9_7F4A_7C15)
}

#[derive(Default, Clone, Copy, Debug)]
pub struct MixHasher(u64);

impl std::hash::Hasher for MixHasher {
    #[inline(always)]
    fn finish(&self) -> u64 {
        self.0
    }
    fn write(&mut self, _bytes: &[u8]) {
        unimplemented!()
    }
    #[inline(always)]
    fn write_u64(&mut self, i: u64) {
        self.0 = mix64(i);
    }
}

#[derive(Default, Clone, Copy, Debug)]
pub struct BuildMixHasher;

impl std::hash::BuildHasher for BuildMixHasher {
    type Hasher = MixHasher;
    #[inline(always)]
    fn build_hasher(&self) -> Self::Hasher {
        MixHasher(0)
    }
}

#[derive(Debug, Clone, Default)]
pub struct Memo {
    steps: std::collections::HashMap<u64, u16, BuildMixHasher>,
}

impl Memo {
    pub fn clear(&mut self) {
        if !self.steps.is_empty() {
            self.steps.clear();
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        Self {
            steps: std::collections::HashMap::with_capacity_and_hasher(capacity, BuildMixHasher),
        }
    }

    #[inline(always)]
    pub fn prefetch(&self, _digest: u64) {}
}

impl MemoTrait for Memo {
    #[inline]
    fn contains_key(&self, digest: &u64) -> bool {
        self.steps.contains_key(digest)
    }

    #[inline(always)]
    fn contains_or_insert(&mut self, digest: u64, step: u16) -> bool {
        use std::collections::hash_map::Entry;
        match self.steps.entry(digest) {
            Entry::Occupied(_) => true,
            Entry::Vacant(v) => {
                v.insert(step);
                false
            }
        }
    }

    #[inline]
    fn get(&self, digest: &u64) -> Option<u16> {
        self.steps.get(digest).copied()
    }

    #[inline]
    fn len(&self) -> usize {
        self.steps.len()
    }
}

const NUM_LEVELS: usize = 12;
const BASE_LEVEL_BITS: u32 = 16; // 65,536 slots = 640 KB at Level 0, x4 per level
const MAX_PROBE: usize = 64;

#[repr(align(64))]
#[derive(Debug, Default)]
struct PaddedCounter(AtomicUsize);

#[derive(Debug)]
struct AtomicLevel {
    keys: Box<[AtomicU64]>,
    steps: Box<[AtomicU16]>,
    mask: usize,
    shift: u32,
    shard_counts: Box<[PaddedCounter; 64]>,
    shard_limit: usize,
}

impl AtomicLevel {
    fn new(bits: u32) -> Self {
        let cap = 1usize << bits;
        let keys = (0..cap)
            .map(|_| AtomicU64::new(0))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let steps = (0..cap)
            .map(|_| AtomicU16::new(0))
            .collect::<Vec<_>>()
            .into_boxed_slice();
        let shard_counts = Box::new(std::array::from_fn(|_| PaddedCounter::default()));
        Self {
            keys,
            steps,
            mask: cap - 1,
            shift: 64 - bits,
            shard_counts,
            shard_limit: ((cap / 64) * 5) / 8,
        }
    }
}

#[derive(Debug)]
pub struct DashMemo {
    levels: [OnceLock<AtomicLevel>; NUM_LEVELS],
    max_level: AtomicUsize,
    zero_step: AtomicU32,
}

impl Default for DashMemo {
    fn default() -> Self {
        Self {
            levels: std::array::from_fn(|_| OnceLock::new()),
            max_level: AtomicUsize::new(0),
            zero_step: AtomicU32::new(u32::MAX),
        }
    }
}

impl MemoTrait for DashMemo {
    fn contains_key(&self, digest: &u64) -> bool {
        self.get(digest).is_some()
    }

    fn contains_or_insert(&mut self, digest: u64, step: u16) -> bool {
        self.par_contains_or_insert(digest, step)
    }

    fn get(&self, digest: &u64) -> Option<u16> {
        let d = *digest;
        if d == 0 {
            let z = self.zero_step.load(Ordering::Acquire);
            return (z != u32::MAX).then_some(z as u16);
        }
        let h = mix64(d);
        let top = self.max_level.load(Ordering::Acquire);
        for l in 0..=top {
            if let Some(lvl) = self.levels[l].get() {
                let base = (h >> lvl.shift) as usize;
                for p in 0..MAX_PROBE {
                    let slot = (base + p) & lvl.mask;
                    let k = unsafe { lvl.keys.get_unchecked(slot) }.load(Ordering::Acquire);
                    if k == d {
                        return Some(
                            unsafe { lvl.steps.get_unchecked(slot) }.load(Ordering::Acquire),
                        );
                    }
                    if k == 0 {
                        break;
                    }
                }
            }
        }
        None
    }

    fn len(&self) -> usize {
        DashMemo::len(self)
    }
}

impl DashMemo {
    #[inline]
    fn get_or_init_level(&self, l: usize) -> &AtomicLevel {
        self.levels[l].get_or_init(|| AtomicLevel::new(BASE_LEVEL_BITS + (l as u32) * 2))
    }

    #[cold]
    #[inline(never)]
    fn advance_to(&self, next_l: usize) {
        if next_l < NUM_LEVELS {
            let _ = self.get_or_init_level(next_l);
            self.max_level.fetch_max(next_l, Ordering::Release);
        }
    }

    pub fn insert(&mut self, digest: u64, step: u16) {
        let _ = self.par_contains_or_insert(digest, step);
    }

    #[inline(always)]
    pub fn prefetch(&self, digest: u64) {
        #[cfg(target_arch = "x86_64")]
        if digest != 0 {
            let top = self.max_level.load(Ordering::Relaxed);
            if let Some(lvl) = self.levels[top].get() {
                let idx = (mix64(digest) >> lvl.shift) as usize;
                unsafe {
                    core::arch::x86_64::_mm_prefetch(
                        lvl.keys.as_ptr().add(idx) as *const i8,
                        core::arch::x86_64::_MM_HINT_T0,
                    );
                }
            }
        }
        #[cfg(not(target_arch = "x86_64"))]
        let _ = digest;
    }

    /// Lock-free thread-safe lookup/insert: returns `true` if already present, `false` if newly inserted.
    #[inline]
    pub fn par_contains_or_insert(&self, digest: u64, step: u16) -> bool {
        if digest == 0 {
            return self
                .zero_step
                .compare_exchange(u32::MAX, step as u32, Ordering::AcqRel, Ordering::Acquire)
                .is_err();
        }
        let h = mix64(digest);
        let cur_max = self.max_level.load(Ordering::Acquire);

        for l in 0..cur_max {
            if let Some(lvl) = self.levels[l].get() {
                let base = (h >> lvl.shift) as usize;
                for p in 0..MAX_PROBE {
                    let slot = (base + p) & lvl.mask;
                    let k = unsafe { lvl.keys.get_unchecked(slot) }.load(Ordering::Acquire);
                    if k == digest {
                        return true;
                    }
                    if k == 0 {
                        break;
                    }
                }
            }
        }

        let mut l = cur_max;
        loop {
            let lvl = self.get_or_init_level(l);
            let base = (h >> lvl.shift) as usize;
            for p in 0..MAX_PROBE {
                let slot = (base + p) & lvl.mask;
                let key_slot = unsafe { lvl.keys.get_unchecked(slot) };
                let k = key_slot.load(Ordering::Acquire);
                if k == digest {
                    return true;
                }
                if k == 0 {
                    match key_slot.compare_exchange(0, digest, Ordering::AcqRel, Ordering::Acquire)
                    {
                        Ok(_) => {
                            unsafe { lvl.steps.get_unchecked(slot) }.store(step, Ordering::Release);
                            let shard = (base >> 6) & 63;
                            let c = unsafe { &lvl.shard_counts.get_unchecked(shard).0 }
                                .fetch_add(1, Ordering::Relaxed)
                                + 1;
                            if c >= lvl.shard_limit && l + 1 < NUM_LEVELS {
                                self.advance_to(l + 1);
                            }
                            return false;
                        }
                        Err(actual) => {
                            if actual == digest {
                                return true;
                            }
                        }
                    }
                }
            }
            assert!(l + 1 < NUM_LEVELS, "DashMemo exhausted all levels");
            self.advance_to(l + 1);
            l += 1;
        }
    }

    pub fn len(&self) -> usize {
        let mut total = usize::from(self.zero_step.load(Ordering::Acquire) != u32::MAX);
        let top = self.max_level.load(Ordering::Acquire);
        for l in 0..=top {
            if let Some(lvl) = self.levels[l].get() {
                for sc in lvl.shard_counts.iter() {
                    total += sc.0.load(Ordering::Relaxed);
                }
            }
        }
        total
    }

    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_memo_basic_and_zero() {
        let mut m = Memo::default();
        assert!(!m.contains_or_insert(0, 3));
        assert!(m.contains_or_insert(0, 5));
        assert_eq!(m.get(&0), Some(3));

        for i in 1..10_000u64 {
            let k = i.wrapping_mul(0x1234_5678_9ABC_DEF1);
            assert!(!m.contains_or_insert(k, (i % 500) as u16));
            assert!(m.contains_or_insert(k, 999));
            assert_eq!(m.get(&k), Some((i % 500) as u16));
        }
        assert_eq!(m.len(), 10_000);
    }

    #[test]
    fn test_dash_memo_parallel() {
        use rayon::prelude::*;
        let dm = DashMemo::default();
        assert!(!dm.par_contains_or_insert(0, 7));
        assert!(dm.par_contains_or_insert(0, 9));
        assert_eq!(dm.get(&0), Some(7));

        let inserted: usize = (1..200_000u64)
            .into_par_iter()
            .map(|i| {
                let k = (i / 2) + 1;
                usize::from(!dm.par_contains_or_insert(k, (k % 1000) as u16))
            })
            .sum();
        assert_eq!(inserted, 100_000);
        for k in 1..=100_000u64 {
            assert_eq!(dm.get(&k), Some((k % 1000) as u16));
        }
    }
}
