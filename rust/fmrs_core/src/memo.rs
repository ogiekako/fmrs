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

#[repr(C, align(64))]
#[derive(Debug, Clone, Copy)]
struct Bucket64 {
    keys: [u64; 6],
    steps: [u16; 6],
    _pad: [u16; 2],
}

impl Bucket64 {
    const EMPTY: Self = Self {
        keys: [0; 6],
        steps: [0; 6],
        _pad: [0; 2],
    };
}

const _: () = assert!(std::mem::size_of::<Bucket64>() == 64);

#[derive(Debug, Clone)]
pub struct Memo {
    buckets: Vec<Bucket64>,
    mask: usize,
    len: usize,
    grow_at: usize,
    zero_step: Option<u16>,
}

impl Default for Memo {
    fn default() -> Self {
        Self {
            buckets: Vec::new(),
            mask: 0,
            len: 0,
            grow_at: 0,
            zero_step: None,
        }
    }
}

impl Memo {
    pub fn clear(&mut self) {
        if self.len > 0 {
            self.buckets.fill(Bucket64::EMPTY);
            self.len = 0;
            self.zero_step = None;
        }
    }

    pub fn with_capacity(capacity: usize) -> Self {
        let min_slots = capacity.max(6) * 16 / 11 + 6;
        let num_buckets = min_slots.div_ceil(6).next_power_of_two().max(4);
        let buckets = vec![Bucket64::EMPTY; num_buckets];
        let total_slots = num_buckets * 6;
        Self {
            buckets,
            mask: num_buckets - 1,
            len: 0,
            grow_at: (total_slots * 11) / 16,
            zero_step: None,
        }
    }

    #[cold]
    #[inline(never)]
    fn grow(&mut self) {
        let new_num_buckets = if self.buckets.is_empty() {
            64
        } else {
            self.buckets.len() * 2
        };
        let mut new_buckets = vec![Bucket64::EMPTY; new_num_buckets];
        let new_mask = new_num_buckets - 1;

        for old_b in &self.buckets {
            for i in 0..6 {
                let k = old_b.keys[i];
                if k == 0 {
                    break;
                }
                let step = old_b.steps[i];
                let mut idx = (mix64(k) as usize) & new_mask;
                'place: loop {
                    // SAFETY: idx <= new_mask < new_buckets.len()
                    let dst = unsafe { new_buckets.get_unchecked_mut(idx) };
                    for j in 0..6 {
                        if dst.keys[j] == 0 {
                            dst.keys[j] = k;
                            dst.steps[j] = step;
                            break 'place;
                        }
                    }
                    idx = (idx + 1) & new_mask;
                }
            }
        }

        self.buckets = new_buckets;
        self.mask = new_mask;
        self.grow_at = (new_num_buckets * 6 * 11) / 16;
    }

    #[inline(always)]
    pub fn prefetch(&self, digest: u64) {
        #[cfg(target_arch = "x86_64")]
        if !self.buckets.is_empty() {
            let idx = (mix64(digest) as usize) & self.mask;
            // SAFETY: idx <= self.mask < self.buckets.len()
            let ptr = unsafe { self.buckets.as_ptr().add(idx) as *const i8 };
            unsafe {
                std::arch::x86_64::_mm_prefetch::<{ std::arch::x86_64::_MM_HINT_T0 }>(ptr);
            }
        }
        #[cfg(not(target_arch = "x86_64"))]
        let _ = digest;
    }
}

impl MemoTrait for Memo {
    #[inline]
    fn contains_key(&self, digest: &u64) -> bool {
        self.get(digest).is_some()
    }

    #[inline(always)]
    fn contains_or_insert(&mut self, digest: u64, step: u16) -> bool {
        if digest == 0 {
            if self.zero_step.is_some() {
                return true;
            }
            self.zero_step = Some(step);
            self.len += 1;
            return false;
        }
        if self.len >= self.grow_at {
            self.grow();
        }
        let mask = self.mask;
        let mut idx = (mix64(digest) as usize) & mask;
        loop {
            // SAFETY: idx <= mask < self.buckets.len()
            let b = unsafe { self.buckets.get_unchecked_mut(idx) };
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            unsafe {
                use std::arch::x86_64::*;
                let ptr = b.keys.as_ptr();
                let v0 = _mm256_load_si256(ptr as *const __m256i);
                let v1 = _mm256_loadu_si256(ptr.add(2) as *const __m256i);
                let target = _mm256_set1_epi64x(digest as i64);
                let eq0 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v0, target)));
                let eq1 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v1, target)));
                if (eq0 | eq1) != 0 {
                    return true;
                }
                let zero = _mm256_setzero_si256();
                let z0 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v0, zero)));
                let z1 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v1, zero)));
                let zmask = (z0 as u32) | ((z1 as u32) << 2);
                if zmask != 0 {
                    let slot = zmask.trailing_zeros() as usize;
                    *b.keys.get_unchecked_mut(slot) = digest;
                    *b.steps.get_unchecked_mut(slot) = step;
                    self.len += 1;
                    return false;
                }
            }
            #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
            for i in 0..6 {
                let k = b.keys[i];
                if k == digest {
                    return true;
                }
                if k == 0 {
                    b.keys[i] = digest;
                    b.steps[i] = step;
                    self.len += 1;
                    return false;
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline(always)]
    fn get(&self, digest: &u64) -> Option<u16> {
        let d = *digest;
        if d == 0 {
            return self.zero_step;
        }
        if self.buckets.is_empty() {
            return None;
        }
        let mask = self.mask;
        let mut idx = (mix64(d) as usize) & mask;
        loop {
            // SAFETY: idx <= mask < self.buckets.len()
            let b = unsafe { self.buckets.get_unchecked(idx) };
            #[cfg(all(target_arch = "x86_64", target_feature = "avx2"))]
            unsafe {
                use std::arch::x86_64::*;
                let ptr = b.keys.as_ptr();
                let v0 = _mm256_load_si256(ptr as *const __m256i);
                let v1 = _mm256_loadu_si256(ptr.add(2) as *const __m256i);
                let target = _mm256_set1_epi64x(d as i64);
                let eq0 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v0, target)));
                let eq1 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v1, target)));
                let eqmask = (eq0 as u32) | ((eq1 as u32) << 2);
                if eqmask != 0 {
                    return Some(*b.steps.get_unchecked(eqmask.trailing_zeros() as usize));
                }
                let zero = _mm256_setzero_si256();
                let z0 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v0, zero)));
                let z1 = _mm256_movemask_pd(_mm256_castsi256_pd(_mm256_cmpeq_epi64(v1, zero)));
                if (z0 | z1) != 0 {
                    return None;
                }
            }
            #[cfg(not(all(target_arch = "x86_64", target_feature = "avx2")))]
            for i in 0..6 {
                let k = b.keys[i];
                if k == d {
                    return Some(b.steps[i]);
                }
                if k == 0 {
                    return None;
                }
            }
            idx = (idx + 1) & mask;
        }
    }

    #[inline]
    fn len(&self) -> usize {
        self.len
    }
}

const NUM_LEVELS: usize = 12;
const BASE_BUCKET_BITS: u32 = 14; // 16,384 buckets * 6 = 98,304 slots = 1 MB at Level 0, x4 per level
const MAX_BUCKET_PROBE: usize = 16; // 16 buckets = 96 slots

#[repr(align(64))]
#[derive(Debug, Default)]
struct PaddedCounter(AtomicUsize);

#[repr(C, align(64))]
#[derive(Debug)]
struct AtomicBucket64 {
    keys: [AtomicU64; 6],
    steps: [AtomicU16; 6],
    _pad: [u16; 2],
}

const _: () = assert!(std::mem::size_of::<AtomicBucket64>() == 64);

fn alloc_zeroed_atomic_buckets(num_buckets: usize) -> Box<[AtomicBucket64]> {
    debug_assert!(num_buckets > 0);
    let layout = std::alloc::Layout::array::<AtomicBucket64>(num_buckets).unwrap();
    // SAFETY: AtomicBucket64 is #[repr(C, align(64))] containing only AtomicU64, AtomicU16, u16,
    // for which all-zero bytes is a valid representation (keys=0, steps=0, pad=0).
    unsafe {
        let ptr = std::alloc::alloc_zeroed(layout) as *mut AtomicBucket64;
        if ptr.is_null() {
            std::alloc::handle_alloc_error(layout);
        }
        Box::from_raw(std::ptr::slice_from_raw_parts_mut(ptr, num_buckets))
    }
}

#[derive(Debug)]
struct AtomicLevel {
    buckets: Box<[AtomicBucket64]>,
    mask: usize,
    shard_counts: Box<[PaddedCounter; 64]>,
    shard_limit: usize,
}

impl AtomicLevel {
    fn new_with_buckets(num_buckets: usize) -> Self {
        debug_assert!(num_buckets.is_power_of_two());
        let buckets = alloc_zeroed_atomic_buckets(num_buckets);
        let shard_counts = Box::new(std::array::from_fn(|_| PaddedCounter::default()));
        let total_slots = num_buckets * 6;
        Self {
            buckets,
            mask: num_buckets - 1,
            shard_counts,
            shard_limit: ((total_slots / 64) * 11) / 16,
        }
    }

    fn new(bucket_bits: u32) -> Self {
        Self::new_with_buckets(1usize << bucket_bits)
    }

    #[inline(always)]
    fn total_slots(&self) -> usize {
        self.buckets.len() * 6
    }

    #[inline(always)]
    fn lookup(&self, digest: u64, h: u64) -> Option<u16> {
        let mask = self.mask;
        let base = (h as usize) & mask;
        for p in 0..MAX_BUCKET_PROBE {
            let b = unsafe { self.buckets.get_unchecked((base + p) & mask) };
            for i in 0..6 {
                let k = b.keys[i].load(Ordering::Acquire);
                if k == digest {
                    return Some(b.steps[i].load(Ordering::Acquire));
                }
                if k == 0 {
                    return None;
                }
            }
        }
        None
    }

    #[inline(always)]
    fn contains(&self, digest: u64, h: u64) -> bool {
        let mask = self.mask;
        let base = (h as usize) & mask;
        for p in 0..MAX_BUCKET_PROBE {
            let b = unsafe { self.buckets.get_unchecked((base + p) & mask) };
            for i in 0..6 {
                let k = b.keys[i].load(Ordering::Relaxed);
                if k == digest {
                    return true;
                }
                if k == 0 {
                    return false;
                }
            }
        }
        false
    }

    /// Returns `Some(already_present)` if resolved within `MAX_BUCKET_PROBE`,
    /// or `None` if all probed buckets are full.
    #[inline(always)]
    fn try_contains_or_insert(&self, digest: u64, h: u64, step: u16) -> Option<(bool, bool)> {
        let mask = self.mask;
        let base = (h as usize) & mask;
        for p in 0..MAX_BUCKET_PROBE {
            let b = unsafe { self.buckets.get_unchecked((base + p) & mask) };
            for i in 0..6 {
                let k = b.keys[i].load(Ordering::Relaxed);
                if k == digest {
                    return Some((true, false));
                }
                if k == 0 {
                    match b.keys[i].compare_exchange(0, digest, Ordering::AcqRel, Ordering::Acquire)
                    {
                        Ok(_) => {
                            b.steps[i].store(step, Ordering::Release);
                            let shard = (base >> 4) & 63;
                            let c = unsafe { &self.shard_counts.get_unchecked(shard).0 }
                                .fetch_add(1, Ordering::Relaxed)
                                + 1;
                            return Some((false, c >= self.shard_limit));
                        }
                        Err(actual) => {
                            if actual == digest {
                                return Some((true, false));
                            }
                        }
                    }
                }
            }
        }
        None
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
        if top == 0 {
            return self.levels[0].get().and_then(|lvl| lvl.lookup(d, h));
        }
        for l in 0..=top {
            if let Some(lvl) = self.levels[l].get() {
                if let Some(step) = lvl.lookup(d, h) {
                    return Some(step);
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
        self.levels[l].get_or_init(|| AtomicLevel::new(BASE_BUCKET_BITS + (l as u32) * 2))
    }

    #[cold]
    #[inline(never)]
    fn advance_to(&self, next_l: usize) {
        if next_l < NUM_LEVELS {
            let _ = self.get_or_init_level(next_l);
            self.max_level.fetch_max(next_l, Ordering::Release);
        }
    }

    /// ステップ間の排他アクセス (`&mut self`) でテーブルを単一フラット表へ統合・拡張する。
    /// これにより並列展開中のほぼ全参照が 1 レベル (1 キャッシュライン) で完結する。
    pub fn ensure_capacity(&mut self, estimated_additional: usize) {
        let top = *self.max_level.get_mut();
        let cur_len = self.len();
        let needed = cur_len.saturating_add(estimated_additional);
        if top == 0 {
            if let Some(lvl0) = self.levels[0].get() {
                if needed <= (lvl0.total_slots() * 10) / 16 {
                    return;
                }
            } else if needed == 0 {
                return;
            }
        }

        let target_slots = needed.max(16_384) * 16 / 9;
        let new_num_buckets = target_slots
            .div_ceil(6)
            .next_power_of_two()
            .max(1usize << BASE_BUCKET_BITS);
        let new_lvl = AtomicLevel::new_with_buckets(new_num_buckets);

        #[cfg(not(target_arch = "wasm32"))]
        {
            use rayon::prelude::*;
            for l in 0..=top {
                if let Some(old_lvl) = self.levels[l].get() {
                    old_lvl.buckets.par_chunks(1024).for_each(|chunk| {
                        for b in chunk {
                            for i in 0..6 {
                                let k = b.keys[i].load(Ordering::Relaxed);
                                if k == 0 {
                                    break;
                                }
                                let step = b.steps[i].load(Ordering::Relaxed);
                                let h = mix64(k);
                                let _ = new_lvl.try_contains_or_insert(k, h, step);
                            }
                        }
                    });
                }
            }
        }
        #[cfg(target_arch = "wasm32")]
        {
            for l in 0..=top {
                if let Some(old_lvl) = self.levels[l].get() {
                    for b in old_lvl.buckets.iter() {
                        for i in 0..6 {
                            let k = b.keys[i].load(Ordering::Relaxed);
                            if k == 0 {
                                break;
                            }
                            let step = b.steps[i].load(Ordering::Relaxed);
                            let h = mix64(k);
                            let _ = new_lvl.try_contains_or_insert(k, h, step);
                        }
                    }
                }
            }
        }

        let new_lock = OnceLock::new();
        let _ = new_lock.set(new_lvl);
        self.levels[0] = new_lock;
        for l in 1..NUM_LEVELS {
            self.levels[l] = OnceLock::new();
        }
        *self.max_level.get_mut() = 0;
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
                let idx = (mix64(digest) as usize) & lvl.mask;
                unsafe {
                    core::arch::x86_64::_mm_prefetch(
                        lvl.buckets.as_ptr().add(idx) as *const i8,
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

        if cur_max == 0 {
            let lvl0 = self.get_or_init_level(0);
            if let Some((present, should_grow)) = lvl0.try_contains_or_insert(digest, h, step) {
                if should_grow {
                    self.advance_to(1);
                }
                return present;
            }
            self.advance_to(1);
        } else {
            for l in 0..cur_max {
                if let Some(lvl) = self.levels[l].get() {
                    if lvl.contains(digest, h) {
                        return true;
                    }
                }
            }
        }

        let mut l = cur_max.max(usize::from(cur_max == 0));
        loop {
            let lvl = self.get_or_init_level(l);
            if let Some((present, should_grow)) = lvl.try_contains_or_insert(digest, h, step) {
                if should_grow && l + 1 < NUM_LEVELS {
                    self.advance_to(l + 1);
                }
                return present;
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
