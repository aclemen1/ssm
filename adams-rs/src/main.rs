// High-performance sparse/bitset Mod-2 & C-Motivic Bousfield-Kan Lambda Algebra Engine
//   * Compact stack-allocated monomials (Copy, zero heap allocation, binary search on sorted Vec)
//   * Ripser-style sparse filtration-preserving column reduction (Curtis/Barannikov persistence)
//   * Dual Persistence Theorem:
//       - Increasing first entry i_1  -> UASS E_2(S^n) for all spheres + exact Curtis EHP table
//       - Decreasing motivic weight w -> C(tau) =~ E_2^{ANSS}, exact tau-Bockstein SS d_r^tau
//         (detecting tau^1, tau^2, tau^3, ... torsion!), and full C-motivic Ext_{A^{mot}}
//   * Explicit cocycles, multiplicative structure, Massey products <a,b,c>, and motivic d_2!

use std::cmp::Reverse;
use std::collections::{BinaryHeap, HashMap};
use std::env;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

mod massey_ext;
mod minres_p3;
mod monad_campaign;
mod spt_bordism;
mod odd_lambda;
mod proof_handler;
mod steenrod_ext;
mod tau2_inspect;
mod unstable_d2;

const MAX_LEN: usize = 20;

/// Compact stack-allocated admissible monomial lambda_{i_1} ... lambda_{i_s}.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
pub(crate) struct Mono {
    len: u8,
    idx: [u8; MAX_LEN],
}

impl Mono {
    #[inline]
    pub(crate) fn empty() -> Self {
        Mono { len: 0, idx: [0; MAX_LEN] }
    }

    #[inline]
    pub(crate) fn from_slice(s: &[u8]) -> Self {
        let mut idx = [0u8; MAX_LEN];
        let n = s.len();
        idx[..n].copy_from_slice(s);
        Mono { len: n as u8, idx }
    }

    #[inline]
    pub(crate) fn as_slice(&self) -> &[u8] {
        &self.idx[..self.len as usize]
    }

    #[inline]
    pub(crate) fn first_sphere(&self) -> usize {
        if self.len == 0 { 1 } else { self.idx[0] as usize + 1 }
    }

    #[inline]
    pub(crate) fn weight(&self) -> u16 {
        let mut w: u16 = 0;
        for &x in self.as_slice() {
            w += ((x as u16) + 1) >> 1;
        }
        w
    }

    pub(crate) fn fmt_str(&self) -> String {
        if self.len == 0 {
            "1".to_string()
        } else {
            let parts: Vec<String> = self.as_slice().iter().map(|x| x.to_string()).collect();
            format!("[{}]", parts.join(","))
        }
    }
}

#[inline]
fn binom_mod2(n: usize, k: usize) -> bool {
    k <= n && (k & n) == k
}

#[inline]
fn gen_weight(i: usize) -> usize {
    (i + 1) >> 1
}

/// Precomputed Adem relations (with motivic tau exponent delta in {0, 1}) and d(lambda_m).
pub(crate) struct Tables {
    max_g: usize,
    /// adem_mot[a * stride + b] = list of (delta_tau, a', b') for b > 2*a
    adem_mot: Vec<Vec<(u8, u8, u8)>>,
    /// diff_gen[m] = list of (m - k, k - 1) where binom(m-k, k) == 1 mod 2
    diff_gen: Vec<Vec<(u8, u8)>>,
}

impl Tables {
    pub(crate) fn new(max_g: usize) -> Self {
        let stride = max_g + 1;
        let mut adem_mot = vec![Vec::new(); stride * stride];
        for a in 0..=max_g {
            for b in (2 * a + 1)..=max_g {
                let m = b - 2 * a - 1;
                let w0 = gen_weight(a) + gen_weight(b);
                let mut v = Vec::new();
                if m > 0 {
                    for k in 0..=((m - 1) / 2) {
                        if binom_mod2(m - 1 - k, k) {
                            let a2 = a + m - k;
                            let b2 = 2 * a + 1 + k;
                            let delta = gen_weight(a2) + gen_weight(b2) - w0;
                            v.push((delta as u8, a2 as u8, b2 as u8));
                        }
                    }
                }
                adem_mot[a * stride + b] = v;
            }
        }
        let mut diff_gen = vec![Vec::new(); stride];
        for m in 0..=max_g {
            let mut v = Vec::new();
            for k in 1..=(m / 2) {
                if binom_mod2(m - k, k) {
                    v.push(((m - k) as u8, (k - 1) as u8));
                }
            }
            diff_gen[m] = v;
        }
        Tables { max_g, adem_mot, diff_gen }
    }

    #[inline]
    fn adem(&self, a: u8, b: u8) -> &[(u8, u8, u8)] {
        let stride = self.max_g + 1;
        &self.adem_mot[(a as usize) * stride + (b as usize)]
    }

    /// Reduce a monomial (starting at cursor `pos` where `buf[..pos]` is already admissible)
    /// and push every resulting admissible monomial (with its accumulated tau exponent) into `out`.
    /// When `ctau_only = true`, drops any branch with tau_exp > 0 immediately.
    pub(crate) fn reduce_into(
        &self,
        init_buf: &[u8],
        init_pos: usize,
        init_tau: u8,
        ctau_only: bool,
        stack: &mut Vec<(u8, usize, Mono)>,
        out: &mut Vec<(u8, Mono)>,
    ) {
        stack.clear();
        stack.push((init_tau, init_pos, Mono::from_slice(init_buf)));
        while let Some((tau_e, mut pos, mon)) = stack.pop() {
            let n = mon.len as usize;
            let mut split = false;
            while pos + 1 < n {
                let a = mon.idx[pos];
                let b = mon.idx[pos + 1];
                if (b as usize) <= 2 * (a as usize) {
                    pos += 1;
                } else {
                    let pairs = self.adem(a, b);
                    let next_pos = pos.saturating_sub(1);
                    for &(d_tau, a2, b2) in pairs {
                        let e2 = tau_e + d_tau;
                        if ctau_only && e2 > 0 {
                            continue;
                        }
                        let mut m2 = mon;
                        m2.idx[pos] = a2;
                        m2.idx[pos + 1] = b2;
                        stack.push((e2, next_pos, m2));
                    }
                    split = true;
                    break;
                }
            }
            if !split {
                out.push((tau_e, mon));
            }
        }
    }

    /// Direct Leibniz differential of an admissible monomial `mon` (zero tau-factor in d(lambda_m)!).
    /// Emits un-deduplicated target terms (tau_exp, target_mono) into `out` (duplicates cancel mod 2!).
    fn diff_leibniz(
        &self,
        mon: &Mono,
        ctau_only: bool,
        stack: &mut Vec<(u8, usize, Mono)>,
        out: &mut Vec<(u8, Mono)>,
    ) {
        out.clear();
        let n = mon.len as usize;
        if n == 0 {
            return;
        }
        let s = mon.as_slice();
        let mut buf = [0u8; MAX_LEN];
        for j in 0..n {
            let pairs = &self.diff_gen[s[j] as usize];
            if pairs.is_empty() {
                continue;
            }
            // Copy prefix s[..j] and suffix s[j+1..n] shifted by +1
            buf[..j].copy_from_slice(&s[..j]);
            buf[j + 2..n + 1].copy_from_slice(&s[j + 1..n]);
            let start_pos = j.saturating_sub(1);
            for &(a, b) in pairs {
                buf[j] = a;
                buf[j + 1] = b;
                self.reduce_into(&buf[..n + 1], start_pos, 0, ctau_only, stack, out);
            }
        }
    }
}

/// Generate all admissible monomials of filtration `s`, stem `k`, and first entry < `n_bound`
/// in strictly increasing lexicographical order (hence increasing first entry i_1!).
pub(crate) fn admissible_basis(n_bound: usize, s: usize, k: usize) -> Vec<Mono> {
    let mut out = Vec::new();
    if s == 0 {
        if k == 0 {
            out.push(Mono::empty());
        }
        return out;
    }
    if n_bound == 0 {
        return out;
    }
    let mut cur = [0u8; MAX_LEN];
    fn rec(
        max_first: usize,
        rem_s: usize,
        rem_k: usize,
        depth: usize,
        cur: &mut [u8; MAX_LEN],
        out: &mut Vec<Mono>,
    ) {
        if rem_s == 0 {
            if rem_k == 0 {
                out.push(Mono::from_slice(&cur[..depth]));
            }
            return;
        }
        // Pruning: max stem achievable from max_first in rem_s admissible steps is max_first * (2^rem_s - 1)
        if rem_s <= 20 && (max_first as u64) * ((1u64 << rem_s) - 1) < (rem_k as u64) {
            return;
        }
        let lim = max_first.min(rem_k);
        for i in 0..=lim {
            cur[depth] = i as u8;
            rec(2 * i, rem_s - 1, rem_k - i, depth + 1, cur, out);
        }
    }
    rec(n_bound - 1, s, k, 0, &mut cur, &mut out);
    out
}

/// Ripser-style hybrid sparse/dense filtration-preserving column reduction over F_2!
/// Columns are processed strictly left-to-right (0..n_cols), always choosing the HIGHEST
/// surviving row index as pivot.
/// Automatically upgrades a dense pivot column to a bitset (Vec<u64>) when its support exceeds
/// DENSE_THRESH entries, giving blazing speed on both sparse and fill-in-heavy matrices while
/// keeping RAM minimal!
enum PivotCol {
    Sparse(Vec<u32>),
    Dense(Vec<u64>),
}

const DENSE_THRESH: usize = 384;

/// Pop the highest surviving (odd-multiplicity) element from a max-heap.
#[inline]
fn pop_pivot(heap: &mut BinaryHeap<u32>) -> Option<u32> {
    while let Some(top) = heap.pop() {
        if let Some(&nxt) = heap.peek() {
            if nxt == top {
                heap.pop();
                continue;
            }
        }
        return Some(top);
    }
    None
}

/// Reduce columns produced by `col_gen(c_idx, &mut col_buf)` in order 0..n_cols.
/// Returns `pairs: Vec<(u32, u32)>` = `(col_idx, pivot_row_idx)`!
fn reduce_filtered_streaming<F>(
    n_cols: usize,
    n_rows: usize,
    mut col_gen: F,
) -> Vec<(u32, u32)>
where
    F: FnMut(usize, &mut Vec<u32>),
{
    if n_cols == 0 || n_rows == 0 {
        return Vec::new();
    }
    let n_words = (n_rows + 63) / 64;
    let mut pivots: Vec<Option<(u32, PivotCol)>> = Vec::with_capacity(n_rows);
    pivots.resize_with(n_rows, || None);

    let mut col_buf: Vec<u32> = Vec::with_capacity(64);
    let mut heap: BinaryHeap<u32> = BinaryHeap::with_capacity(256);
    let mut dense_buf: Vec<u64> = Vec::new();
    let mut pairs: Vec<(u32, u32)> = Vec::new();

    for c_idx in 0..n_cols {
        col_buf.clear();
        col_gen(c_idx, &mut col_buf);
        if col_buf.is_empty() {
            continue;
        }
        // Fast sparse phase using BinaryHeap
        heap.clear();
        for &r in &col_buf {
            heap.push(r);
        }
        let mut switched_dense = false;
        let mut dense_top: usize = 0;

        loop {
            let Some(r) = pop_pivot(&mut heap) else {
                break;
            };
            let ru = r as usize;
            if pivots[ru].is_none() {
                // Collect remaining reduced column into Sparse (or Dense if large)
                let mut vec = Vec::new();
                vec.push(r);
                while let Some(x) = pop_pivot(&mut heap) {
                    vec.push(x);
                }
                if vec.len() > DENSE_THRESH && n_rows > 1024 {
                    let mut words = vec![0u64; (ru / 64) + 1];
                    for &x in &vec {
                        let xu = x as usize;
                        words[xu >> 6] ^= 1u64 << (xu & 63);
                    }
                    pivots[ru] = Some((c_idx as u32, PivotCol::Dense(words)));
                } else {
                    pivots[ru] = Some((c_idx as u32, PivotCol::Sparse(vec)));
                }
                pairs.push((c_idx as u32, r));
                break;
            }
            // Pivot exists at row `ru`
            match &pivots[ru].as_ref().unwrap().1 {
                PivotCol::Sparse(pvec) => {
                    // Push all elements except the leading r (which cancels r!)
                    for &x in &pvec[1..] {
                        heap.push(x);
                    }
                    if heap.len() > DENSE_THRESH * 4 && n_rows > 1024 {
                        // Switch this column to dense bitset mode!
                        if dense_buf.len() < n_words {
                            dense_buf.resize(n_words, 0);
                        } else {
                            dense_buf[..(ru / 64) + 1].fill(0);
                        }
                        while let Some(x) = heap.pop() {
                            let xu = x as usize;
                            dense_buf[xu >> 6] ^= 1u64 << (xu & 63);
                        }
                        dense_top = ru >> 6;
                        switched_dense = true;
                        break;
                    }
                }
                PivotCol::Dense(words) => {
                    // Immediately switch to dense bitset mode and XOR!
                    if dense_buf.len() < n_words {
                        dense_buf.resize(n_words, 0);
                    } else {
                        dense_buf[..(ru / 64) + 1].fill(0);
                    }
                    dense_buf[ru >> 6] ^= 1u64 << (ru & 63);
                    while let Some(x) = heap.pop() {
                        let xu = x as usize;
                        dense_buf[xu >> 6] ^= 1u64 << (xu & 63);
                    }
                    for (dst, &src) in dense_buf.iter_mut().zip(words.iter()) {
                        *dst ^= src;
                    }
                    dense_top = ru >> 6;
                    switched_dense = true;
                    break;
                }
            }
        }

        if switched_dense {
            loop {
                // Find highest non-zero word <= dense_top
                while dense_top > 0 && dense_buf[dense_top] == 0 {
                    dense_top -= 1;
                }
                let w = dense_buf[dense_top];
                if w == 0 {
                    break;
                }
                let bit_pos = 63 - w.leading_zeros() as usize;
                let ru = (dense_top << 6) + bit_pos;
                if pivots[ru].is_none() {
                    // Count popcount to choose Sparse vs Dense storage
                    let mut cnt: usize = 0;
                    for &ww in &dense_buf[..=dense_top] {
                        cnt += ww.count_ones() as usize;
                    }
                    if cnt <= DENSE_THRESH {
                        let mut vec = Vec::with_capacity(cnt);
                        for wi in (0..=dense_top).rev() {
                            let mut ww = dense_buf[wi];
                            while ww != 0 {
                                let bp = 63 - ww.leading_zeros() as usize;
                                vec.push(((wi << 6) + bp) as u32);
                                ww ^= 1u64 << bp;
                            }
                        }
                        pivots[ru] = Some((c_idx as u32, PivotCol::Sparse(vec)));
                    } else {
                        let words = dense_buf[..=dense_top].to_vec();
                        pivots[ru] = Some((c_idx as u32, PivotCol::Dense(words)));
                    }
                    pairs.push((c_idx as u32, ru as u32));
                    break;
                }
                match &pivots[ru].as_ref().unwrap().1 {
                    PivotCol::Sparse(pvec) => {
                        for &x in pvec {
                            let xu = x as usize;
                            dense_buf[xu >> 6] ^= 1u64 << (xu & 63);
                        }
                    }
                    PivotCol::Dense(words) => {
                        for (dst, &src) in dense_buf.iter_mut().zip(words.iter()) {
                            *dst ^= src;
                        }
                    }
                }
            }
        }
    }

    pairs
}

/// Verify d^2 = 0, weight homogeneity, and Lambda(n) stability on all stems 0..=max_stem.
fn verify_axioms(tbl: &Tables, max_stem: usize) -> usize {
    let mut stack = Vec::new();
    let mut d1 = Vec::new();
    let mut d2 = Vec::new();
    let mut total = 0usize;
    for k in 0..=max_stem {
        for s in 1..=(k + 1) {
            for m in admissible_basis(k + 1, s, k) {
                total += 1;
                let w0 = m.weight();
                let sp0 = m.first_sphere();
                tbl.diff_leibniz(&m, false, &mut stack, &mut d1);
                // Deduplicate d1 mod 2
                d1.sort_unstable();
                let mut d1_red: Vec<(u8, Mono)> = Vec::new();
                let mut i = 0;
                while i < d1.len() {
                    if i + 1 < d1.len() && d1[i] == d1[i + 1] {
                        i += 2;
                    } else {
                        let (e, m1) = d1[i];
                        assert_eq!(m1.weight(), w0 + e as u16, "Weight violation on {:?}", m);
                        assert!(m1.first_sphere() <= sp0, "Lambda(n) violation on {:?}", m);
                        d1_red.push((e, m1));
                        i += 1;
                    }
                }
                // Check d^2 = 0
                let mut dd: Vec<(u8, Mono)> = Vec::new();
                for (e1, m1) in d1_red {
                    tbl.diff_leibniz(&m1, false, &mut stack, &mut d2);
                    for &(e2, m2) in &d2 {
                        dd.push((e1 + e2, m2));
                    }
                }
                dd.sort_unstable();
                let mut j = 0;
                while j < dd.len() {
                    if j + 1 < dd.len() && dd[j] == dd[j + 1] {
                        j += 2;
                    } else {
                        panic!("d^2 != 0 on {:?}: residual {:?}", m, dd[j]);
                    }
                }
            }
        }
    }
    total
}

/// Contiguous slice ranges per weight in a basis sorted by (Reverse(weight), mono).
/// Accelerates binary search by ~8-10x in the hot motivic reduction loop!
struct WeightIndex {
    ranges: Vec<(usize, usize)>,
}

impl WeightIndex {
    fn build(bas: &[Mono]) -> Self {
        let max_w = bas.first().map_or(0, |m| m.weight() as usize);
        let mut ranges = vec![(0usize, 0usize); max_w + 1];
        let mut i = 0;
        while i < bas.len() {
            let w = bas[i].weight() as usize;
            let start = i;
            while i < bas.len() && bas[i].weight() as usize == w {
                i += 1;
            }
            ranges[w] = (start, i);
        }
        WeightIndex { ranges }
    }

    #[inline]
    fn find(&self, bas: &[Mono], m: &Mono) -> usize {
        let w = m.weight() as usize;
        let (start, end) = self.ranges[w];
        start + bas[start..end].binary_search(m).expect("motivic: missing target")
    }
}

/// Run exact One-Pass Curtis Persistence Algorithm (UASS E_2 for ALL spheres + Curtis EHP table),
/// parallelized across stems k per slice s via std::thread::scope!
fn run_curtis(max_stem: usize, max_s: usize, num_threads: usize) {
    let t0 = Instant::now();
    let tbl = Tables::new(max_stem + 3);
    let n_check = max_stem.min(12);
    let n_ver = verify_axioms(&tbl, n_check);
    println!("  [OK] Motivic & classical Lambda axioms verified on {} monomials (stems 0..{}, threads={})", n_ver, n_check, num_threads);

    let n_max = max_stem + 3;

    let mut perm_map: HashMap<(usize, usize), Vec<(usize, Mono)>> = HashMap::new();
    let mut ehp_map: HashMap<(usize, usize), Vec<(usize, usize, Mono, Mono)>> = HashMap::new();
    let mut in_by_k: Vec<HashMap<u32, Mono>> = vec![HashMap::new(); max_stem + 1];

    for s in 0..=max_s {
        let ts = Instant::now();
        // Prepare stems k in descending order (heaviest first) for dynamic load balancing!
        let max_k_task = if s < max_s { max_stem + 1 } else { max_stem };
        let tasks: Vec<usize> = (0..=max_k_task).rev().collect();
        let cursor = AtomicUsize::new(0);

        let out_results: Mutex<Vec<(usize, Vec<Mono>, Vec<bool>, HashMap<u32, Mono>)>> =
            Mutex::new(Vec::with_capacity(tasks.len()));

        let n_workers = num_threads.max(1).min(tasks.len().max(1));
        thread::scope(|scope| {
            for _ in 0..n_workers {
                scope.spawn(|| {
                    let mut stack = Vec::new();
                    let mut diff_out = Vec::new();
                    loop {
                        let idx = cursor.fetch_add(1, Ordering::Relaxed);
                        if idx >= tasks.len() {
                            break;
                        }
                        let k = tasks[idx];
                        let bas = admissible_basis(n_max, s, k);
                        let mut out_cols = vec![false; bas.len()];
                        let mut rows_for_km1 = HashMap::new();
                        if k >= 1 {
                            let tgt = admissible_basis(n_max, s + 1, k - 1);
                            let pairs = reduce_filtered_streaming(bas.len(), tgt.len(), |c_idx, col_buf| {
                                tbl.diff_leibniz(&bas[c_idx], false, &mut stack, &mut diff_out);
                                for &(_, m2) in &diff_out {
                                    let r = tgt.binary_search(&m2).expect("curtis: missing target");
                                    col_buf.push(r as u32);
                                }
                            });
                            for (c, r) in pairs {
                                out_cols[c as usize] = true;
                                if s < max_s {
                                    rows_for_km1.insert(r, bas[c as usize]);
                                }
                            }
                        }
                        let keep_bas = if k <= max_stem { bas } else { Vec::new() };
                        let keep_out = if k <= max_stem { out_cols } else { Vec::new() };
                        out_results.lock().unwrap().push((k, keep_bas, keep_out, rows_for_km1));
                    }
                });
            }
        });

        let mut next_in: Vec<HashMap<u32, Mono>> = vec![HashMap::new(); max_stem + 1];
        for (k, bas, out_cols, rows_for_km1) in out_results.into_inner().unwrap() {
            if k >= 1 && s < max_s {
                next_in[k - 1] = rows_for_km1;
            }
            if k > max_stem {
                continue;
            }
            let in_rows = &in_by_k[k];
            let mut perms = Vec::new();
            let mut diffs = Vec::new();
            for (idx, &m) in bas.iter().enumerate() {
                if out_cols[idx] {
                    continue;
                }
                match in_rows.get(&(idx as u32)) {
                    None => perms.push((m.first_sphere(), m)),
                    Some(&m_src) => {
                        let sp_src = m_src.first_sphere();
                        let sp_tgt = m.first_sphere();
                        if sp_src > sp_tgt {
                            diffs.push((sp_tgt, sp_src, m, m_src));
                        }
                    }
                }
            }
            perms.sort_by_key(|&(sp, m)| (sp, m));
            diffs.sort_by_key(|&(st, ss, m, _)| (st, ss, m));
            perm_map.insert((s, k), perms);
            ehp_map.insert((s, k), diffs);
        }
        in_by_k = next_in;
        eprintln!("  [curtis] slice s={:2} done ({:.2}s)", s, ts.elapsed().as_secs_f64());
    }

    let uass_dim = |n: usize, s: usize, k: usize| -> usize {
        let np = perm_map.get(&(s, k)).map_or(0, |v| v.iter().filter(|&&(o, _)| o <= n).count());
        let nb = ehp_map.get(&(s, k)).map_or(0, |v| v.iter().filter(|&&(st, ss, _, _)| st <= n && n < ss).count());
        np + nb
    };

    for &(lbl, n_b) in &[("S^2", 2usize), ("S^3", 3), ("S^4", 4), ("S^5", 5), ("S^0 (stable)", n_max)] {
        println!("\n=== UASS E_2^{{s, n+k}}({}) = H^{{s, k}}(Lambda({})) [stems 0..{}, s <= {}] ===", lbl, n_b, max_stem, max_s);
        for k in 0..=max_stem {
            let mut entries = Vec::new();
            for s in 0..=max_s {
                let d = uass_dim(n_b, s, k);
                if d > 0 {
                    entries.push(format!("s={}:{}", s, d));
                }
            }
            println!("  stem {:2} : {}", k, if entries.is_empty() { "0".to_string() } else { entries.join(", ") });
        }
    }

    println!("\n=== Exact Curtis Table : Permanent Cycles & EHP Differentials (stems 1..{}, s <= {}) ===", max_stem, max_s);
    for k in 1..=max_stem {
        let mut ps = Vec::new();
        let mut ds = Vec::new();
        for s in 1..=max_s {
            if let Some(v) = perm_map.get(&(s, k)) {
                for &(orig, m) in v {
                    ps.push(format!("s={}:{}@S^{}", s, m.fmt_str(), orig));
                }
            }
            if let Some(v) = ehp_map.get(&(s, k)) {
                for &(st, ss, mt, ms) in v {
                    ds.push(format!("s={}:{}@S^{}->{}@S^{}", s, ms.fmt_str(), ss, mt.fmt_str(), st));
                }
            }
        }
        let d_show = if ds.is_empty() {
            "none".to_string()
        } else if ds.len() <= 6 {
            ds.join("; ")
        } else {
            format!("{} ... (+{} more)", ds[..6].join("; "), ds.len() - 6)
        };
        println!("  stem {:2} | stable({:2}): {}", k, ps.len(), if ps.is_empty() { "none".to_string() } else { ps.join(", ") });
        println!("          | EHP({:4})  : {}", ds.len(), d_show);
    }
    println!("[CURTIS TOTAL TIME: {:.2}s]", t0.elapsed().as_secs_f64());
}

/// Run exact One-Pass Dual Persistence tau-Bockstein Spectral Sequence on Lambda^{mot}(n_bound),
/// parallelized across stems k per slice s via std::thread::scope + WeightIndex fast lookup!
fn run_motivic(max_stem: usize, max_s: usize, n_bound_opt: Option<usize>, num_threads: usize) {
    let t0 = Instant::now();
    let tbl = Tables::new(max_stem + 3);
    let n_check = max_stem.min(12);
    let n_ver = verify_axioms(&tbl, n_check);
    println!("  [OK] Motivic Lambda^{{mot}} axioms verified on {} monomials (stems 0..{}, threads={})", n_ver, n_check, num_threads);

    let n_bound = n_bound_opt.unwrap_or(max_stem + 3);

    let mut free_map: HashMap<(usize, usize), Vec<(u16, Mono)>> = HashMap::new();
    let mut diff_map: HashMap<(usize, usize), Vec<(u16, u16, u16, Mono, Mono)>> = HashMap::new();
    let mut src_map: HashMap<(usize, usize), Vec<(u16, u16)>> = HashMap::new();
    let mut in_by_k: Vec<HashMap<u32, Mono>> = vec![HashMap::new(); max_stem + 1];

    let sorted_by_desc_w = |s: usize, k: usize| -> Vec<Mono> {
        let mut bas = admissible_basis(n_bound, s, k);
        bas.sort_unstable_by_key(|m| (Reverse(m.weight()), *m));
        bas
    };

    for s in 0..=max_s {
        let ts = Instant::now();
        let max_k_task = if s < max_s { max_stem + 1 } else { max_stem };
        let tasks: Vec<usize> = (0..=max_k_task).rev().collect();
        let cursor = AtomicUsize::new(0);

        let out_results: Mutex<Vec<(usize, Vec<Mono>, Vec<bool>, Vec<(u16, u16)>, HashMap<u32, Mono>)>> =
            Mutex::new(Vec::with_capacity(tasks.len()));

        let n_workers = num_threads.max(1).min(tasks.len().max(1));
        thread::scope(|scope| {
            for _ in 0..n_workers {
                scope.spawn(|| {
                    let mut stack = Vec::new();
                    let mut diff_out = Vec::new();
                    loop {
                        let idx = cursor.fetch_add(1, Ordering::Relaxed);
                        if idx >= tasks.len() {
                            break;
                        }
                        let k = tasks[idx];
                        let bas = sorted_by_desc_w(s, k);
                        let mut out_cols = vec![false; bas.len()];
                        let mut src_recs = Vec::new();
                        let mut rows_for_km1 = HashMap::new();
                        if k >= 1 {
                            let tgt = sorted_by_desc_w(s + 1, k - 1);
                            let widx = WeightIndex::build(&tgt);
                            let pairs = reduce_filtered_streaming(bas.len(), tgt.len(), |c_idx, col_buf| {
                                tbl.diff_leibniz(&bas[c_idx], false, &mut stack, &mut diff_out);
                                for &(_, m2) in &diff_out {
                                    let r = widx.find(&tgt, &m2);
                                    col_buf.push(r as u32);
                                }
                            });
                            for (c, r) in pairs {
                                let m_src = bas[c as usize];
                                let m_tgt = tgt[r as usize];
                                let w_s = m_src.weight();
                                let w_t = m_tgt.weight();
                                assert!(w_t >= w_s, "Weight monotonicity violated!");
                                out_cols[c as usize] = true;
                                if s < max_s {
                                    rows_for_km1.insert(r, m_src);
                                }
                                if w_t > w_s {
                                    let ord = w_t - w_s;
                                    if ord >= 2 {
                                        eprintln!("    [!!] LIVE tau^{}-TORSION FOUND: d_{}^tau: (s={},k={},w={})->(s={},k={},w={}) {}",
                                            ord, ord, s, k, w_s, s + 1, k - 1, w_t, m_tgt.fmt_str());
                                    }
                                    src_recs.push((w_s, ord));
                                }
                            }
                        }
                        let keep_bas = if k <= max_stem { bas } else { Vec::new() };
                        let keep_out = if k <= max_stem { out_cols } else { Vec::new() };
                        out_results.lock().unwrap().push((k, keep_bas, keep_out, src_recs, rows_for_km1));
                    }
                });
            }
        });

        let mut next_in: Vec<HashMap<u32, Mono>> = vec![HashMap::new(); max_stem + 1];
        for (k, bas, out_cols, src_recs, rows_for_km1) in out_results.into_inner().unwrap() {
            if k >= 1 && s < max_s {
                next_in[k - 1] = rows_for_km1;
            }
            if k > max_stem {
                continue;
            }
            let in_rows = &in_by_k[k];
            let mut frees = Vec::new();
            let mut diffs = Vec::new();
            for (idx, &m) in bas.iter().enumerate() {
                if out_cols[idx] {
                    continue;
                }
                let w_tgt = m.weight();
                match in_rows.get(&(idx as u32)) {
                    None => frees.push((w_tgt, m)),
                    Some(&m_src) => {
                        let w_src = m_src.weight();
                        let ord = w_tgt - w_src;
                        if ord > 0 {
                            diffs.push((ord, w_tgt, w_src, m, m_src));
                        }
                    }
                }
            }
            frees.sort_by_key(|&(w, m)| (w, m));
            diffs.sort_by_key(|&(ord, wt, _, m, _)| (ord, wt, m));
            free_map.insert((s, k), frees);
            diff_map.insert((s, k), diffs);
            src_map.insert((s, k), src_recs);
        }
        in_by_k = next_in;
        eprintln!("  [motivic] slice s={:2} done ({:.2}s)", s, ts.elapsed().as_secs_f64());
    }

    let ctau_dim = |s: usize, k: usize, w: u16| -> usize {
        let nf = free_map.get(&(s, k)).map_or(0, |v| v.iter().filter(|&&(bw, _)| bw == w).count());
        let nt = diff_map.get(&(s, k)).map_or(0, |v| v.iter().filter(|&&(_, tw, _, _, _)| tw == w).count());
        let ns = src_map.get(&(s, k)).map_or(0, |v| v.iter().filter(|&&(sw, _)| sw == w).count());
        nf + nt + ns
    };

    let scope = match n_bound_opt {
        None => "stable S^{0,0}".to_string(),
        Some(n) => format!("unstable S^{}", n),
    };

    println!("\n=== 1. Cofiber of tau ({}) : H^{{s,k,w}}(Lambda^{{mot}}/(tau)) =~ E_2^{{ANSS}} [stems 0..{}, s <= {}] ===",
        scope, max_stem, max_s);
    for k in 0..=max_stem {
        let mut entries = Vec::new();
        for s in 0..=max_s {
            for w in 0..=(k as u16 + 2) {
                let d = ctau_dim(s, k, w);
                if d > 0 {
                    entries.push(format!("(s={},w={}):{}", s, w, d));
                }
            }
        }
        println!("  stem {:2} : {}", k, if entries.is_empty() { "0".to_string() } else { entries.join(", ") });
    }

    println!("\n=== 2. Exact tau-Bockstein Spectral Sequence ({}) : d_r^tau [stems 1..{}, s <= {}] ===",
        scope, max_stem, max_s);
    let mut total_tb = 0usize;
    let mut max_ord: u16 = 0;
    let mut high_list: Vec<String> = Vec::new();
    for k in 1..=max_stem {
        let mut notes = Vec::new();
        for s in 1..=max_s {
            if let Some(ds) = diff_map.get(&(s, k)) {
                for &(ord, wt, ws, mt, _) in ds {
                    total_tb += 1;
                    if ord > max_ord { max_ord = ord; }
                    let tag = format!(
                        "d_{}^tau: (s={},k={},w={})->(s={},w={}) [tau^{}-tor {}]",
                        ord, s - 1, k + 1, ws, s, wt, ord, mt.fmt_str()
                    );
                    if ord >= 2 {
                        high_list.push(format!("stem {}: {}", k, tag));
                    }
                    notes.push(tag);
                }
            }
        }
        if !notes.is_empty() {
            println!("  tgt stem {:2} : {}", k, notes.join("; "));
        }
    }
    println!("  Summary: {} total tau-Bockstein differentials (max order r = {}; {} with r >= 2!)",
        total_tb, max_ord, high_list.len());
    for h in &high_list {
        println!("    [!!] HIGHER TORSION: {}", h);
    }

    println!("\n=== 3. Full C-Motivic Adams E_2 ({}) over F_2[tau] [tau-free birth weights & tau^r-torsion] ===", scope);
    for k in 0..=max_stem {
        let mut fs = Vec::new();
        let mut ts = Vec::new();
        for s in 0..=max_s {
            if let Some(v) = free_map.get(&(s, k)) {
                for &(bw, _) in v {
                    fs.push(format!("s={}(w={})", s, bw));
                }
            }
            if let Some(v) = diff_map.get(&(s, k)) {
                for &(ord, wt, _, _, _) in v {
                    ts.push(format!("s={},w={}(tau^{})", s, wt, ord));
                }
            }
        }
        println!(
            "  stem {:2} | tau-free({:2}): {:44} | tau-torsion: {}",
            k,
            fs.len(),
            if fs.is_empty() { "0".to_string() } else { fs.join(", ") },
            if ts.is_empty() { "-".to_string() } else { ts.join("; ") }
        );
    }
    println!("[MOTIVIC TOTAL TIME: {:.2}s]", t0.elapsed().as_secs_f64());
}

/// XOR two strictly sorted Vec<u32> in O(a.len() + b.len()).
fn xor_sorted(a: &[u32], b: &[u32]) -> Vec<u32> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

/// XOR two strictly sorted Vec<Mono> in O(a.len() + b.len()).
pub(crate) fn xor_sorted_mono(a: &[Mono], b: &[Mono]) -> Vec<Mono> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        match a[i].cmp(&b[j]) {
            std::cmp::Ordering::Less => {
                out.push(a[i]);
                i += 1;
            }
            std::cmp::Ordering::Greater => {
                out.push(b[j]);
                j += 1;
            }
            std::cmp::Ordering::Equal => {
                i += 1;
                j += 1;
            }
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

/// Deduplicate a Vec<Mono> mod 2 (returns sorted Vec<Mono>).
fn dedup_mod2_mono(mut v: Vec<Mono>) -> Vec<Mono> {
    v.sort_unstable();
    let mut out = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        if i + 1 < v.len() && v[i] == v[i + 1] {
            i += 2;
        } else {
            out.push(v[i]);
            i += 1;
        }
    }
    out
}

/// Deduplicate a Vec<u32> mod 2 (returns sorted Vec<u32>).
fn dedup_mod2_u32(mut v: Vec<u32>) -> Vec<u32> {
    v.sort_unstable();
    let mut out = Vec::with_capacity(v.len());
    let mut i = 0;
    while i < v.len() {
        if i + 1 < v.len() && v[i] == v[i + 1] {
            i += 2;
        } else {
            out.push(v[i]);
            i += 1;
        }
    }
    out
}

/// Reduction of d : Lambda^{mot}_{s, k, w} -> Lambda^{mot}_{s+1, k-1, w}
/// storing both kernel basis (in source index coordinates) and image pivots with preimages!
struct DiffData {
    kernel: Vec<Vec<u32>>,
    /// pivot_row -> (reduced image col sorted asc, preimage in source basis sorted asc)
    im_pivots: HashMap<u32, (Vec<u32>, Vec<u32>)>,
}

/// Full cohomology data at tridegree (s, k, w) of Lambda^{mot}.
struct CohomData {
    /// Explicit cocycle representatives (each sorted Vec<Mono>) for basis of H^{s,k,w}.
    reps: Vec<Vec<Mono>>,
    /// Unified echelon table on basis V_{s,k,w} for B (+) H:
    /// pivot_idx -> (sorted asc vector in V_{s,k,w}, coord bitmask in H (0 for B, 1<<j for H_j))
    echelon: HashMap<u32, (Vec<u32>, u64)>,
}

/// Lazy cached algebra engine for Lambda^{mot} over F_2[tau]:
/// explicit cocycles, exact products, coboundary solver, Massey products <a,b,c>, and d_2.
pub(crate) struct MotivicAlgebra {
    tbl: Tables,
    n_bound: usize,
    bases: HashMap<(usize, usize, u16), Vec<Mono>>,
    diffs: HashMap<(usize, usize, u16), DiffData>,
    cohoms: HashMap<(usize, usize, u16), CohomData>,
}

impl MotivicAlgebra {
    pub(crate) fn new(max_g: usize, n_bound: usize) -> Self {
        MotivicAlgebra {
            tbl: Tables::new(max_g),
            n_bound,
            bases: HashMap::new(),
            diffs: HashMap::new(),
            cohoms: HashMap::new(),
        }
    }

    fn basis(&mut self, s: usize, k: usize, w: u16) -> &[Mono] {
        let n_bound = self.n_bound;
        self.bases.entry((s, k, w)).or_insert_with(|| {
            let mut bas = admissible_basis(n_bound, s, k);
            bas.retain(|m| m.weight() >= w);
            bas
        })
    }

    /// Multiply two homogeneous cochains in Lambda^{mot} (representing tau^{w(m)-w} * m).
    pub(crate) fn mul_cochains(&self, a: &[Mono], b: &[Mono]) -> Vec<Mono> {
        let mut stack = Vec::new();
        let mut out_pairs = Vec::new();
        let mut acc = Vec::new();
        let mut buf = [0u8; MAX_LEN];
        for ma in a {
            let sa = ma.as_slice();
            let na = sa.len();
            buf[..na].copy_from_slice(sa);
            let start_pos = na.saturating_sub(1);
            for mb in b {
                let sb = mb.as_slice();
                let nb = sb.len();
                buf[na..na + nb].copy_from_slice(sb);
                out_pairs.clear();
                self.tbl.reduce_into(&buf[..na + nb], start_pos, 0, false, &mut stack, &mut out_pairs);
                for &(_, m_res) in &out_pairs {
                    acc.push(m_res);
                }
            }
        }
        dedup_mod2_mono(acc)
    }

    /// Compute d(x) for any cochain x in Lambda^{mot}.
    pub(crate) fn diff_cochain(&self, x: &[Mono]) -> Vec<Mono> {
        let mut stack = Vec::new();
        let mut out_pairs = Vec::new();
        let mut acc = Vec::new();
        for m in x {
            self.tbl.diff_leibniz(m, false, &mut stack, &mut out_pairs);
            for &(_, m2) in &out_pairs {
                acc.push(m2);
            }
        }
        dedup_mod2_mono(acc)
    }

    fn ensure_diff(&mut self, s: usize, k: usize, w: u16) {
        if self.diffs.contains_key(&(s, k, w)) {
            return;
        }
        let src = self.basis(s, k, w).to_vec();
        if k == 0 || src.is_empty() {
            let kernel = (0..src.len()).map(|i| vec![i as u32]).collect();
            self.diffs.insert((s, k, w), DiffData { kernel, im_pivots: HashMap::new() });
            return;
        }
        let tgt = self.basis(s + 1, k - 1, w).to_vec();
        let mut stack = Vec::new();
        let mut diff_out = Vec::new();
        let mut im_pivots: HashMap<u32, (Vec<u32>, Vec<u32>)> = HashMap::new();
        let mut kernel: Vec<Vec<u32>> = Vec::new();

        for (c_idx, m) in src.iter().enumerate() {
            self.tbl.diff_leibniz(m, false, &mut stack, &mut diff_out);
            let mut raw = Vec::with_capacity(diff_out.len());
            for &(_, m2) in &diff_out {
                let r = tgt.binary_search(&m2).expect("ensure_diff: missing target");
                raw.push(r as u32);
            }
            let mut col = dedup_mod2_u32(raw);
            let mut pre = vec![c_idx as u32];
            while let Some(&piv) = col.last() {
                if let Some((p_col, p_pre)) = im_pivots.get(&piv) {
                    col = xor_sorted(&col, p_col);
                    pre = xor_sorted(&pre, p_pre);
                } else {
                    im_pivots.insert(piv, (col, pre));
                    col = Vec::new();
                    pre = Vec::new();
                    break;
                }
            }
            if !pre.is_empty() {
                kernel.push(pre);
            }
        }
        self.diffs.insert((s, k, w), DiffData { kernel, im_pivots });
    }

    fn ensure_cohom(&mut self, s: usize, k: usize, w: u16) {
        if self.cohoms.contains_key(&(s, k, w)) {
            return;
        }
        self.ensure_diff(s, k, w);
        if s > 0 {
            self.ensure_diff(s - 1, k + 1, w);
        }
        let bas = self.basis(s, k, w).to_vec();
        let mut echelon: HashMap<u32, (Vec<u32>, u64)> = HashMap::new();
        if s > 0 {
            let in_diff = self.diffs.get(&(s - 1, k + 1, w)).unwrap();
            for (&piv, (col, _)) in &in_diff.im_pivots {
                echelon.insert(piv, (col.clone(), 0u64));
            }
        }
        let ker = self.diffs.get(&(s, k, w)).unwrap().kernel.clone();
        let mut reps: Vec<Vec<Mono>> = Vec::new();
        for z in ker {
            let mut rem = z;
            while let Some(&piv) = rem.last() {
                if let Some((p_vec, _)) = echelon.get(&piv) {
                    rem = xor_sorted(&rem, p_vec);
                } else {
                    let j = reps.len();
                    assert!(j < 64, "dim H^{{{},{},{}}} >= 64!", s, k, w);
                    let rep_mono: Vec<Mono> = rem.iter().map(|&idx| bas[idx as usize]).collect();
                    reps.push(rep_mono);
                    echelon.insert(piv, (rem, 1u64 << j));
                    break;
                }
            }
        }
        self.cohoms.insert((s, k, w), CohomData { reps, echelon });
    }

    pub(crate) fn cohom_dim(&mut self, s: usize, k: usize, w: u16) -> usize {
        self.ensure_cohom(s, k, w);
        self.cohoms.get(&(s, k, w)).unwrap().reps.len()
    }

    pub(crate) fn cohom_reps(&mut self, s: usize, k: usize, w: u16) -> Vec<Vec<Mono>> {
        self.ensure_cohom(s, k, w);
        self.cohoms.get(&(s, k, w)).unwrap().reps.clone()
    }

    /// Convert a sorted Vec<Mono> into sorted index vector in basis(s, k, w).
    fn to_indices(&mut self, s: usize, k: usize, w: u16, x: &[Mono]) -> Vec<u32> {
        let bas = self.basis(s, k, w);
        let mut idxs = Vec::with_capacity(x.len());
        for m in x {
            let pos = bas.binary_search(m).expect("cochain monomial not in tridegree basis");
            idxs.push(pos as u32);
        }
        idxs
    }

    /// Decompose a cocycle x in Lambda^{mot}_{s,k,w} into its exact coordinate bitmask in H^{s,k,w}.
    /// Verifies that x is indeed a cocycle (reduces to 0 mod B (+) H)!
    pub(crate) fn decompose_cocycle(&mut self, s: usize, k: usize, w: u16, x: &[Mono]) -> u64 {
        self.ensure_cohom(s, k, w);
        let mut rem = self.to_indices(s, k, w, x);
        let coh = self.cohoms.get(&(s, k, w)).unwrap();
        let mut coords: u64 = 0;
        while let Some(&piv) = rem.last() {
            let (p_vec, tag) = coh
                .echelon
                .get(&piv)
                .unwrap_or_else(|| panic!("decompose_cocycle: element at ({},{},{}) is NOT a cocycle!", s, k, w));
            rem = xor_sorted(&rem, p_vec);
            coords ^= *tag;
        }
        coords
    }

    /// Find an explicit preimage u in Lambda^{mot}_{s-1, k+1, w} such that d(u) = y,
    /// or return None if [y] != 0 in H^{s, k, w}.
    pub(crate) fn find_coboundary(&mut self, s: usize, k: usize, w: u16, y: &[Mono]) -> Option<Vec<Mono>> {
        if y.is_empty() {
            return Some(Vec::new());
        }
        if s == 0 {
            return None;
        }
        self.ensure_diff(s - 1, k + 1, w);
        let mut rem = self.to_indices(s, k, w, y);
        let mut pre_idxs: Vec<u32> = Vec::new();
        {
            let in_diff = self.diffs.get(&(s - 1, k + 1, w)).unwrap();
            while let Some(&piv) = rem.last() {
                if let Some((p_col, p_pre)) = in_diff.im_pivots.get(&piv) {
                    rem = xor_sorted(&rem, p_col);
                    pre_idxs = xor_sorted(&pre_idxs, p_pre);
                } else {
                    return None;
                }
            }
        }
        let src_bas = self.basis(s - 1, k + 1, w);
        let u: Vec<Mono> = pre_idxs.iter().map(|&idx| src_bas[idx as usize]).collect();
        // Self-verify d(u) == y!
        debug_assert_eq!(self.diff_cochain(&u), y, "find_coboundary verification failed!");
        Some(u)
    }

    /// Exact triple Massey product <a, b, c> in H^{s_a+s_b+s_c-1, k_a+k_b+k_c+1, w_a+w_b+w_c}:
    /// Returns Some((val_coords, ind_basis, cocycle_z, u, v)) if ab = 0 and bc = 0 in cohomology.
    pub(crate) fn massey_triple(
        &mut self,
        a: ((usize, usize, u16), &[Mono]),
        b: ((usize, usize, u16), &[Mono]),
        c: ((usize, usize, u16), &[Mono]),
    ) -> Option<(u64, Vec<u64>, Vec<Mono>, Vec<Mono>, Vec<Mono>)> {
        let ((sa, ka, wa), ca) = a;
        let ((sb, kb, wb), cb) = b;
        let ((sc, kc, wc), cc) = c;

        let ab = self.mul_cochains(ca, cb);
        let u = self.find_coboundary(sa + sb, ka + kb, wa + wb, &ab)?;
        let bc = self.mul_cochains(cb, cc);
        let v = self.find_coboundary(sb + sc, kb + kc, wb + wc, &bc)?;

        let uc = self.mul_cochains(&u, cc);
        let av = self.mul_cochains(ca, &v);
        let z = xor_sorted_mono(&uc, &av);

        let (st, kt, wt) = (sa + sb + sc - 1, ka + kb + kc + 1, wa + wb + wc);
        // Verify d(z) == 0 explicitly!
        assert!(self.diff_cochain(&z).is_empty(), "Massey cocycle d(uc+av) != 0!");
        let val = self.decompose_cocycle(st, kt, wt, &z);

        // Exact indeterminacy subgroup: a * H^{sb+sc-1, kb+kc+1, wb+wc} + H^{sa+sb-1, ka+kb+1, wa+wb} * c
        let mut ind_gens: Vec<u64> = Vec::new();
        let reps_bc = self.cohom_reps(sb + sc - 1, kb + kc + 1, wb + wc);
        for x in &reps_bc {
            let ax = self.mul_cochains(ca, x);
            let crd = self.decompose_cocycle(st, kt, wt, &ax);
            if crd != 0 {
                ind_gens.push(crd);
            }
        }
        let reps_ab = self.cohom_reps(sa + sb - 1, ka + kb + 1, wa + wb);
        for y in &reps_ab {
            let yc = self.mul_cochains(y, cc);
            let crd = self.decompose_cocycle(st, kt, wt, &yc);
            if crd != 0 {
                ind_gens.push(crd);
            }
        }
        let ind_basis = reduce_f2_masks(&ind_gens);
        Some((val, ind_basis, z, u, v))
    }
}

/// Gaussian elimination over F_2 for a list of u64 coordinate masks (highest bit pivot).
pub(crate) fn reduce_f2_masks(vecs: &[u64]) -> Vec<u64> {
    let mut basis: Vec<u64> = Vec::new();
    for &v0 in vecs {
        let mut v = v0;
        for &b in &basis {
            let hb = 63 - b.leading_zeros();
            if (v >> hb) & 1 == 1 {
                v ^= b;
            }
        }
        if v != 0 {
            basis.push(v);
            basis.sort_by(|x, y| y.cmp(x));
        }
    }
    basis
}

/// Reduce a coordinate mask modulo an F_2 subspace basis.
pub(crate) fn mod_subspace(mut v: u64, basis: &[u64]) -> u64 {
    for &b in basis {
        let hb = 63 - b.leading_zeros();
        if (v >> hb) & 1 == 1 {
            v ^= b;
        }
    }
    v
}

pub(crate) fn fmt_cochain(x: &[Mono], w: u16) -> String {
    if x.is_empty() {
        return "0".to_string();
    }
    let parts: Vec<String> = x
        .iter()
        .map(|m| {
            let e = m.weight() - w;
            if e == 0 {
                m.fmt_str()
            } else if e == 1 {
                format!("tau*{}", m.fmt_str())
            } else {
                format!("tau^{}*{}", e, m.fmt_str())
            }
        })
        .collect();
    if parts.len() <= 6 {
        parts.join(" + ")
    } else {
        format!("{} + ... ({} terms)", parts[..4].join(" + "), parts.len())
    }
}

#[derive(Clone)]
pub(crate) struct NamedClass {
    pub(crate) name: String,
    pub(crate) s: usize,
    pub(crate) k: usize,
    pub(crate) w: u16,
    pub(crate) cochain: Vec<Mono>,
    pub(crate) coords: u64,
}

pub(crate) struct Registry {
    pub(crate) max_stem: usize,
    pub(crate) max_s: usize,
    pub(crate) classes: Vec<NamedClass>,
    pub(crate) by_name: HashMap<String, usize>,
    pub(crate) by_trideg: HashMap<(usize, usize, u16), Vec<usize>>,
}

impl Registry {
    pub(crate) fn new(max_stem: usize, max_s: usize) -> Self {
        Registry {
            max_stem,
            max_s,
            classes: Vec::new(),
            by_name: HashMap::new(),
            by_trideg: HashMap::new(),
        }
    }

    pub(crate) fn reg_cocycle(&mut self, alg: &mut MotivicAlgebra, name: &str, s: usize, k: usize, w: u16, cochain: Vec<Mono>) -> Option<usize> {
        if k > self.max_stem || s > self.max_s {
            return None;
        }
        assert!(alg.diff_cochain(&cochain).is_empty(), "Named class {} is not a cocycle!", name);
        let coords = alg.decompose_cocycle(s, k, w, &cochain);
        if coords == 0 {
            return None;
        }
        let idx = self.classes.len();
        self.classes.push(NamedClass { name: name.to_string(), s, k, w, cochain, coords });
        self.by_name.insert(name.to_string(), idx);
        self.by_trideg.entry((s, k, w)).or_default().push(idx);
        Some(idx)
    }

    pub(crate) fn reg_unique(&mut self, alg: &mut MotivicAlgebra, name: &str, s: usize, k: usize, w: u16) -> Option<usize> {
        if k > self.max_stem || s > self.max_s {
            return None;
        }
        let reps = alg.cohom_reps(s, k, w);
        if reps.len() != 1 {
            eprintln!("  [warn] expected dim=1 for {} at ({},{},{}), got {}", name, s, k, w, reps.len());
            return None;
        }
        self.reg_cocycle(alg, name, s, k, w, reps[0].clone())
    }

    pub(crate) fn reg_prod(&mut self, alg: &mut MotivicAlgebra, name: &str, n1: &str, n2: &str) -> Option<usize> {
        let (&i1, &i2) = (self.by_name.get(n1)?, self.by_name.get(n2)?);
        let (s1, k1, w1, c1) = (self.classes[i1].s, self.classes[i1].k, self.classes[i1].w, self.classes[i1].cochain.clone());
        let (s2, k2, w2, c2) = (self.classes[i2].s, self.classes[i2].k, self.classes[i2].w, self.classes[i2].cochain.clone());
        if s1 + s2 > self.max_s || k1 + k2 > self.max_stem {
            return None;
        }
        let prod = alg.mul_cochains(&c1, &c2);
        self.reg_cocycle(alg, name, s1 + s2, k1 + k2, w1 + w2, prod)
    }

    pub(crate) fn reg_tau(&mut self, alg: &mut MotivicAlgebra, name: &str, n1: &str) -> Option<usize> {
        let &i1 = self.by_name.get(n1)?;
        let (s1, k1, w1, c1) = (self.classes[i1].s, self.classes[i1].k, self.classes[i1].w, self.classes[i1].cochain.clone());
        if w1 == 0 {
            return None;
        }
        self.reg_cocycle(alg, name, s1, k1, w1 - 1, c1)
    }
}

/// Run exact C-motivic cocycles, multiplicative relations, triple Massey products <a,b,c>,
/// and motivic Adams d_2 propagation!
fn run_massey(max_stem: usize, max_s: usize) {
    let t0 = Instant::now();
    let n_bound = max_stem + 4;
    let mut alg = MotivicAlgebra::new(max_stem + 4, n_bound);
    let mut reg = Registry::new(max_stem, max_s);

    println!("=== 1. Explicit C-Motivic Cocycles & Basis Registration (stems 0..{}, s <= {}) ===", max_stem, max_s);
    // Hopf elements h_0, h_1, h_2, h_3, h_4
    reg.reg_cocycle(&mut alg, "h0", 1, 0, 0, vec![Mono::from_slice(&[0])]);
    reg.reg_cocycle(&mut alg, "h1", 1, 1, 1, vec![Mono::from_slice(&[1])]);
    reg.reg_cocycle(&mut alg, "h2", 1, 3, 2, vec![Mono::from_slice(&[3])]);
    reg.reg_cocycle(&mut alg, "h3", 1, 7, 4, vec![Mono::from_slice(&[7])]);
    reg.reg_cocycle(&mut alg, "h4", 1, 15, 8, vec![Mono::from_slice(&[15])]);

    // Powers and products of Hopf elements
    reg.reg_prod(&mut alg, "h0^2", "h0", "h0");
    reg.reg_prod(&mut alg, "h0^3", "h0^2", "h0");
    reg.reg_prod(&mut alg, "h1^2", "h1", "h1");
    reg.reg_tau(&mut alg, "tau*h1^2", "h1^2");
    reg.reg_prod(&mut alg, "h1^3", "h1^2", "h1");
    reg.reg_tau(&mut alg, "tau*h1^3", "h1^3");
    reg.reg_prod(&mut alg, "h1^4", "h1^3", "h1");
    reg.reg_prod(&mut alg, "h0*h2", "h0", "h2");
    reg.reg_prod(&mut alg, "h0^2*h2", "h0^2", "h2");
    reg.reg_prod(&mut alg, "h2^2", "h2", "h2");
    reg.reg_prod(&mut alg, "h2^3", "h2^2", "h2");
    reg.reg_prod(&mut alg, "h0*h3", "h0", "h3");
    reg.reg_prod(&mut alg, "h0^2*h3", "h0^2", "h3");
    reg.reg_prod(&mut alg, "h0^3*h3", "h0^3", "h3");
    reg.reg_prod(&mut alg, "h1*h3", "h1", "h3");
    reg.reg_prod(&mut alg, "h1^2*h3", "h1^2", "h3");
    reg.reg_prod(&mut alg, "h3^2", "h3", "h3");
    reg.reg_prod(&mut alg, "h0*h3^2", "h0", "h3^2");
    reg.reg_prod(&mut alg, "h1*h3^2", "h1", "h3^2");
    reg.reg_prod(&mut alg, "h2*h3^2", "h2", "h3^2");
    reg.reg_prod(&mut alg, "h0*h4", "h0", "h4");
    reg.reg_prod(&mut alg, "h1*h4", "h1", "h4");
    reg.reg_prod(&mut alg, "h1^2*h4", "h1^2", "h4");
    reg.reg_prod(&mut alg, "h1^3*h4", "h1^3", "h4");
    reg.reg_tau(&mut alg, "tau*h1^3*h4", "h1^3*h4");
    reg.reg_prod(&mut alg, "h2*h4", "h2", "h4");
    reg.reg_prod(&mut alg, "h0^2*h2*h4", "h0^2*h2", "h4");

    // Indecomposable motivic generators (unique in their (s, k, w) tridegrees!)
    reg.reg_unique(&mut alg, "c0", 3, 8, 5);
    reg.reg_prod(&mut alg, "h1*c0", "h1", "c0");
    reg.reg_tau(&mut alg, "tau*h1*c0", "h1*c0");
    reg.reg_prod(&mut alg, "h1^2*c0", "h1^2", "c0");
    reg.reg_unique(&mut alg, "Ph1", 5, 9, 5);
    reg.reg_prod(&mut alg, "h1*Ph1", "h1", "Ph1");
    reg.reg_tau(&mut alg, "tau*h1*Ph1", "h1*Ph1");
    reg.reg_unique(&mut alg, "Ph2", 5, 11, 6);
    reg.reg_prod(&mut alg, "h0*Ph2", "h0", "Ph2");
    reg.reg_unique(&mut alg, "d0", 4, 14, 8);
    reg.reg_prod(&mut alg, "h0*d0", "h0", "d0");
    reg.reg_prod(&mut alg, "h0^2*d0", "h0^2", "d0");
    reg.reg_prod(&mut alg, "h1*d0", "h1", "d0");
    reg.reg_prod(&mut alg, "h1^2*d0", "h1^2", "d0");
    reg.reg_prod(&mut alg, "h1^3*d0", "h1^3", "d0");
    reg.reg_tau(&mut alg, "tau*h1^3*d0", "h1^3*d0");
    reg.reg_prod(&mut alg, "h2*d0", "h2", "d0");
    reg.reg_prod(&mut alg, "h0*h2*d0", "h0", "h2*d0");
    reg.reg_unique(&mut alg, "e0", 4, 17, 10);
    reg.reg_prod(&mut alg, "h0*e0", "h0", "e0");
    reg.reg_prod(&mut alg, "h0^2*e0", "h0^2", "e0");
    reg.reg_prod(&mut alg, "h0^3*e0", "h0^3", "e0");
    reg.reg_prod(&mut alg, "h1*e0", "h1", "e0");
    reg.reg_tau(&mut alg, "tau*h1*e0", "h1*e0");
    reg.reg_prod(&mut alg, "h1^2*e0", "h1^2", "e0");
    reg.reg_prod(&mut alg, "h2*e0", "h2", "e0");
    // f0 lives in (4, 18, 10), where H^{4,18,10} has dim=2: {tau*h1^3*h4, f0}
    // f0 is uniquely characterized (mod tau*h1^3*h4) by h0*f0 == tau*h1*e0 != 0!
    if 18 <= max_stem && 4 <= max_s {
        let reps = alg.cohom_reps(4, 18, 10);
        let h0_c = reg.classes[reg.by_name["h0"]].cochain.clone();
        for rep in reps {
            let p = alg.mul_cochains(&h0_c, &rep);
            if alg.decompose_cocycle(5, 18, 10, &p) != 0 {
                reg.reg_cocycle(&mut alg, "f0", 4, 18, 10, rep);
                break;
            }
        }
    }
    reg.reg_prod(&mut alg, "h0*f0", "h0", "f0");
    reg.reg_prod(&mut alg, "h1*f0", "h1", "f0");
    reg.reg_unique(&mut alg, "c1", 3, 19, 11);
    reg.reg_prod(&mut alg, "h1*c1", "h1", "c1");
    reg.reg_unique(&mut alg, "tau*g", 4, 20, 11);
    reg.reg_prod(&mut alg, "h0*(tau*g)", "h0", "tau*g");
    reg.reg_unique(&mut alg, "h0*g", 5, 20, 12);
    reg.reg_tau(&mut alg, "tau*(h0*g)", "h0*g");
    reg.reg_prod(&mut alg, "h0^2*g", "h0", "h0*g");
    reg.reg_prod(&mut alg, "h2^2*d0", "h2^2", "d0");
    reg.reg_prod(&mut alg, "h1*(tau*g)", "h1", "tau*g");
    reg.reg_unique(&mut alg, "Pc0", 7, 16, 9);
    reg.reg_unique(&mut alg, "h0*Pc0_or_Pd0_6_16_9", 6, 16, 9);

    let Registry { classes, by_name, by_trideg, .. } = reg;

    for nm in &["c0", "Ph1", "Ph2", "d0", "e0", "f0", "h1^3*h4", "c1", "tau*g", "h0*g"] {
        if let Some(&idx) = by_name.get(*nm) {
            let cl = &classes[idx];
            println!("  {:7} in (s={}, k={:2}, w={:2}) : {}", cl.name, cl.s, cl.k, cl.w, fmt_cochain(&cl.cochain, cl.w));
        }
    }

    // Helper to label a coordinate mask at tridegree (s, k, w)
    let format_class = |s: usize, k: usize, w: u16, mask: u64, dim: usize| -> String {
        if mask == 0 {
            return "0".to_string();
        }
        if let Some(idxs) = by_trideg.get(&(s, k, w)) {
            for &i in idxs {
                if classes[i].coords == mask {
                    return classes[i].name.clone();
                }
            }
            // Check pairwise sums of known classes in same tridegree
            for a in 0..idxs.len() {
                for b in (a + 1)..idxs.len() {
                    if (classes[idxs[a]].coords ^ classes[idxs[b]].coords) == mask {
                        return format!("{} + {}", classes[idxs[a]].name, classes[idxs[b]].name);
                    }
                }
            }
        }
        format!("gen[0x{:x}/dim={}]@({},{},{})", mask, dim, s, k, w)
    };

    println!("\n=== 2. Exact C-Motivic Multiplicative Relations Verified on Cochains ===");
    let rel_checks: &[(&str, &str)] = &[
        ("h0^2*h2", "tau*h1^3"),
        ("h2^3", "h1^2*h3"),
        ("h0^2*h2*h4", "tau*h1^3*h4"),
        ("h0*f0", "tau*h1*e0"),
        ("h0^3*e0", "tau*h1^3*d0"),
        ("h0*(tau*g)", "tau*(h0*g)"),
        ("h0^2*g", "h2^2*d0"),
        ("h0*h2*d0", "h0^2*e0"),
    ];
    for &(n1, n2) in rel_checks {
        if let (Some(&i1), Some(&i2)) = (by_name.get(n1), by_name.get(n2)) {
            let (c1, c2) = (&classes[i1], &classes[i2]);
            if (c1.s, c1.k, c1.w) == (c2.s, c2.k, c2.w) {
                let eq = c1.coords == c2.coords;
                println!("  ({},{:2},{:2}) : {:12} {} {:12}", c1.s, c1.k, c1.w, n1, if eq { "==" } else { "!=" }, n2);
            } else {
                println!("  [weight/deg diff] {}@({},{},{}) vs {}@({},{},{})",
                    n1, c1.s, c1.k, c1.w, n2, c2.s, c2.k, c2.w);
            }
        }
    }
    // Also verify key vanishings directly on cochains!
    let zero_checks: &[(&str, &str, bool)] = &[
        ("h0", "h1", false),
        ("h1", "h2", false),
        ("h2", "h3", false),
        ("h3", "h4", false),
        ("h1", "h1^3", true), // tau * h1^4 == 0!
        ("h0", "c0", false),
        ("h2", "c0", false),
        ("h0^2", "h3^2", false),
        ("h0", "h1*h4", false),
    ];
    for &(n1, n2, with_tau) in zero_checks {
        if let (Some(&i1), Some(&i2)) = (by_name.get(n1), by_name.get(n2)) {
            let (s1, k1, w1, c1) = (classes[i1].s, classes[i1].k, classes[i1].w, classes[i1].cochain.clone());
            let (s2, k2, w2, c2) = (classes[i2].s, classes[i2].k, classes[i2].w, classes[i2].cochain.clone());
            if s1 + s2 <= max_s && k1 + k2 <= max_stem {
                let p = alg.mul_cochains(&c1, &c2);
                let wt = if with_tau { w1 + w2 - 1 } else { w1 + w2 };
                let crd = alg.decompose_cocycle(s1 + s2, k1 + k2, wt, &p);
                let lbl = if with_tau { format!("tau*({}*{})", n1, n2) } else { format!("{}*{}", n1, n2) };
                println!("  ({},{:2},{:2}) : {:16} == {}", s1 + s2, k1 + k2, wt, lbl, if crd == 0 { "0  [VERIFIED]" } else { "NONZERO!" });
            }
        }
    }

    println!("\n=== 3. Exact C-Motivic Triple Massey Products <a, b, c> (with exact indeterminacy) ===");
    let mut massey_results: Vec<(String, String, String, usize, usize, u16, u64, Vec<u64>)> = Vec::new();
    let curated: &[(&str, &str, &str)] = &[
        ("h0", "h1", "h0"),
        ("h1", "h0", "h1"),
        ("h1", "h2", "h1"),
        ("h2", "h1", "h2"),
        ("h1", "h0", "h2^2"),
        ("h2^2", "h0", "h1"),
        ("h0", "h1^2", "h2"),
        ("h2", "h1^2", "h0"),
        ("h0^3", "h2", "h1"),
        ("h1", "h0^3", "h2"),
        ("h1", "h2", "h0^3"),
        ("h0", "h1", "c0"),
        ("h1", "h2", "c0"),
        ("h0", "c0", "h2"),
        ("h2", "h3", "h2"),
        ("h3", "h2", "h3"),
        ("h1", "h0", "h3^2"),
        ("h2", "h1", "h3^2"),
        ("h2", "h0^2", "h3^2"),
        ("h0", "h2^2", "c0"),
        ("h0", "h1", "d0"),
        ("h2", "h0", "c0"),
        ("h2^2", "h1", "h2^2"),
        ("h1^2", "h2", "h1^2"),
        ("h0", "h1^3", "h0"),
        ("h0", "tau*h1^3", "h0"),
        ("h0", "h2", "h1"),
        ("h1", "h2", "h3"),
        ("h2", "h3", "h4"),
        ("h1", "h0^2", "h3^2"),
        ("h0^2", "h3^2", "h1"),
        ("h1", "h2^2", "h3"),
        ("h0", "h1", "e0"),
        ("h0", "h1", "f0"),
        ("h2", "h1", "e0"),
        ("h1", "h0", "h2*d0"),
    ];

    let mut seen_triples = std::collections::HashSet::new();
    for &(na, nb, nc) in curated {
        if !seen_triples.insert((na.to_string(), nb.to_string(), nc.to_string())) {
            continue;
        }
        let (Some(&ia), Some(&ib), Some(&ic)) = (by_name.get(na), by_name.get(nb), by_name.get(nc)) else {
            continue;
        };
        let (ca, cb, cc) = (classes[ia].clone(), classes[ib].clone(), classes[ic].clone());
        let (st, kt, wt) = (ca.s + cb.s + cc.s - 1, ca.k + cb.k + cc.k + 1, ca.w + cb.w + cc.w);
        if st > max_s || kt > max_stem {
            continue;
        }
        if let Some((val, ind, z, u, v)) = alg.massey_triple(
            ((ca.s, ca.k, ca.w), &ca.cochain),
            ((cb.s, cb.k, cb.w), &cb.cochain),
            ((cc.s, cc.k, cc.w), &cc.cochain),
        ) {
            let dim = alg.cohom_dim(st, kt, wt);
            let strict_nz = mod_subspace(val, &ind) != 0;
            let val_str = format_class(st, kt, wt, val, dim);
            let ind_str = if ind.is_empty() {
                "0".to_string()
            } else {
                let parts: Vec<String> = ind.iter().map(|&m| format_class(st, kt, wt, m, dim)).collect();
                format!("<{}>", parts.join(", "))
            };
            if strict_nz {
                println!("  [STRICT != 0] <{}, {}, {}> = {}  (mod Ind={})  at (s={}, k={:2}, w={:2})",
                    na, nb, nc, val_str, ind_str, st, kt, wt);
                if (na, nb, nc) == ("h0", "h1", "h0")
                    || (na, nb, nc) == ("h1", "h2", "h1")
                    || (na, nb, nc) == ("h1", "h0", "h2^2")
                {
                    println!("      witness u (d(u)=ab): {}", fmt_cochain(&u, ca.w + cb.w));
                    println!("      witness v (d(v)=bc): {}", fmt_cochain(&v, cb.w + cc.w));
                    println!("      cocycle z=uc+av    : {}", fmt_cochain(&z, wt));
                }
                massey_results.push((na.to_string(), nb.to_string(), nc.to_string(), st, kt, wt, val, ind));
            } else if dim > 0 {
                println!("  [contains 0 ] <{}, {}, {}> ni 0  (val={}, Ind={})  at (s={}, k={:2}, w={:2})",
                    na, nb, nc, val_str, ind_str, st, kt, wt);
            }
        }
    }

    // Automatic discovery scan over a compact pool of base generators!
    println!("\n  --- Automated Massey Discovery Scan (strictly nonzero <a, b, c> in pool) ---");
    let pool_names: Vec<&str> = vec![
        "h0", "h0^2", "h0^3", "h1", "h1^2", "h1^3", "h2", "h2^2", "h3", "h3^2", "h4",
        "c0", "Ph1", "Ph2", "d0", "e0", "f0", "c1",
    ];
    let pool: Vec<usize> = pool_names.iter().filter_map(|nm| by_name.get(*nm).copied()).collect();
    let mut found_extra = 0usize;
    for &ia in &pool {
        for &ib in &pool {
            let (ca, cb) = (classes[ia].clone(), classes[ib].clone());
            if ca.s + cb.s > max_s + 1 || ca.k + cb.k > max_stem {
                continue;
            }
            // Quick pre-check ab == 0 in cohomology
            let ab = alg.mul_cochains(&ca.cochain, &cb.cochain);
            if alg.decompose_cocycle(ca.s + cb.s, ca.k + cb.k, ca.w + cb.w, &ab) != 0 {
                continue;
            }
            for &ic in &pool {
                let cc = classes[ic].clone();
                let (st, kt, wt) = (ca.s + cb.s + cc.s - 1, ca.k + cb.k + cc.k + 1, ca.w + cb.w + cc.w);
                if st > max_s || kt > max_stem {
                    continue;
                }
                if seen_triples.contains(&(ca.name.clone(), cb.name.clone(), cc.name.clone())) {
                    continue;
                }
                if alg.cohom_dim(st, kt, wt) == 0 {
                    continue;
                }
                let bc = alg.mul_cochains(&cb.cochain, &cc.cochain);
                if alg.decompose_cocycle(cb.s + cc.s, cb.k + cc.k, cb.w + cc.w, &bc) != 0 {
                    continue;
                }
                if let Some((val, ind, _, _, _)) = alg.massey_triple(
                    ((ca.s, ca.k, ca.w), &ca.cochain),
                    ((cb.s, cb.k, cb.w), &cb.cochain),
                    ((cc.s, cc.k, cc.w), &cc.cochain),
                ) {
                    if mod_subspace(val, &ind) != 0 {
                        let dim = alg.cohom_dim(st, kt, wt);
                        let val_str = format_class(st, kt, wt, val, dim);
                        let ind_str = if ind.is_empty() {
                            "0".to_string()
                        } else {
                            let parts: Vec<String> = ind.iter().map(|&m| format_class(st, kt, wt, m, dim)).collect();
                            format!("<{}>", parts.join(", "))
                        };
                        println!("  [DISCOVERED ] <{}, {}, {}> = {}  (mod Ind={})  at (s={}, k={:2}, w={:2})",
                            ca.name, cb.name, cc.name, val_str, ind_str, st, kt, wt);
                        found_extra += 1;
                    }
                }
            }
        }
    }
    println!("  Total strictly nonzero Massey products found: {} curated + {} discovered", massey_results.len(), found_extra);

    println!("\n=== 4. C-Motivic Adams d_2 Solver (Strict Weight Preservation Delta w = 0 + Leibniz + tau-Linearity) ===");
    // Step 4a: Pure weight-obstruction check: for each named class x in (s, k, w), inspect H^{s+2, k-1, w}!
    let mut forced_zero = 0usize;
    let mut open_targets: Vec<(&str, usize, usize, u16, usize)> = Vec::new();
    for cl in &classes {
        if cl.k == 0 || cl.s + 2 > max_s {
            continue;
        }
        let d_tgt = alg.cohom_dim(cl.s + 2, cl.k - 1, cl.w);
        if d_tgt == 0 {
            forced_zero += 1;
        } else {
            open_targets.push((&cl.name, cl.s, cl.k, cl.w, d_tgt));
        }
    }
    println!("  Weight-forced d_2(x) = 0 (target H^{{s+2,k-1,w}} = 0): {} named classes", forced_zero);
    println!("  Classes with non-empty d_2 target H^{{s+2,k-1,w}} != 0 ({} classes):", open_targets.len());
    for &(nm, s, k, w, dt) in &open_targets {
        let mut tgt_lbls = Vec::new();
        for bit in 0..dt {
            tgt_lbls.push(format_class(s + 2, k - 1, w, 1u64 << bit, dt));
        }
        println!("    {:12} ({},{:2},{:2})  -->  H^{{{},{:2},{:2}}} (dim={}) : [{}]",
            nm, s, k, w, s + 2, k - 1, w, dt, tgt_lbls.join(", "));
    }

    // Step 4b: Leibniz & tau-linearity propagation from the minimal geometric seeds:
    //   Seed 1: d_2(h_4) = h_0 h_3^2  (Adams Hopf Invariant One, unique nonzero target in (3,14,8)!)
    //   Seed 2: d_2(e_0) = h_1^2 d_0  (unique nonzero target in (6,16,10)!)
    println!("\n  --- Leibniz + tau-Linearity Propagation from Seeds d_2(h4) = h0*h3^2, d_2(e0) = h1^2*d0 ---");
    let mut d2_known: HashMap<String, (usize, usize, u16, Vec<Mono>)> = HashMap::new();
    // Seed zeros (all Hopf elements h0..h3, c0, d0, Ph1, Ph2, c1, tau*g have zero target or known permanent)
    for &z_nm in &["h0", "h1", "h2", "h3", "c0", "Ph1", "Ph2", "d0", "c1"] {
        if let Some(&i) = by_name.get(z_nm) {
            let cl = &classes[i];
            d2_known.insert(z_nm.to_string(), (cl.s + 2, cl.k.saturating_sub(1), cl.w, Vec::new()));
        }
    }
    if let (Some(&i_h4), Some(&i_t)) = (by_name.get("h4"), by_name.get("h0*h3^2")) {
        let (cl, tgt) = (&classes[i_h4], &classes[i_t]);
        assert_eq!((cl.s + 2, cl.k - 1, cl.w), (tgt.s, tgt.k, tgt.w));
        d2_known.insert("h4".to_string(), (tgt.s, tgt.k, tgt.w, tgt.cochain.clone()));
    }
    if let (Some(&i_e0), Some(&i_t)) = (by_name.get("e0"), by_name.get("h1^2*d0")) {
        let (cl, tgt) = (&classes[i_e0], &classes[i_t]);
        assert_eq!((cl.s + 2, cl.k - 1, cl.w), (tgt.s, tgt.k, tgt.w));
        d2_known.insert("e0".to_string(), (tgt.s, tgt.k, tgt.w, tgt.cochain.clone()));
    }

    // Propagate Leibniz on products (a, b) where d2(a) and d2(b) are known:
    let leibniz_pairs: &[(&str, &str, &str)] = &[
        ("h0", "h4", "h0*h4"),
        ("h1", "h4", "h1*h4"),
        ("h2", "h4", "h2*h4"),
        ("h0", "e0", "h0*e0"),
        ("h1", "e0", "h1*e0"),
        ("h2", "e0", "h2*e0"),
    ];
    for &(na, nb, np) in leibniz_pairs {
        let (Some(&ia), Some(&ib)) = (by_name.get(na), by_name.get(nb)) else { continue };
        let (Some(da), Some(db)) = (d2_known.get(na).cloned(), d2_known.get(nb).cloned()) else { continue };
        let (ca, cb) = (&classes[ia], &classes[ib]);
        let (st, kt, wt) = (ca.s + cb.s + 2, ca.k + cb.k - 1, ca.w + cb.w);
        if st > max_s || kt > max_stem {
            continue;
        }
        let term1 = if da.3.is_empty() { Vec::new() } else { alg.mul_cochains(&da.3, &cb.cochain) };
        let term2 = if db.3.is_empty() { Vec::new() } else { alg.mul_cochains(&ca.cochain, &db.3) };
        let res = xor_sorted_mono(&term1, &term2);
        let dim = alg.cohom_dim(st, kt, wt);
        let crd = alg.decompose_cocycle(st, kt, wt, &res);
        let res_str = format_class(st, kt, wt, crd, dim);
        println!("    Leibniz: d_2({:8}) = {}   [in ({},{:2},{:2})]", np, res_str, st, kt, wt);
        d2_known.insert(np.to_string(), (st, kt, wt, res));
    }

    // Forced deduction check for f0 (4, 18, 10) via relation h0*f0 == tau*h1*e0!
    if let (Some(&i_f0), Some(&i_h0), Some(&i_h0f0), Some(&i_th1e0)) =
        (by_name.get("f0"), by_name.get("h0"), by_name.get("h0*f0"), by_name.get("tau*h1*e0"))
    {
        if classes[i_h0f0].coords == classes[i_th1e0].coords {
            if let Some((_, _, _, d_h1e0)) = d2_known.get("h1*e0").cloned() {
                let cf0 = &classes[i_f0];
                let ch0 = &classes[i_h0];
                let (st, kt, wt) = (cf0.s + 2, cf0.k - 1, cf0.w);
                let dt = alg.cohom_dim(st, kt, wt);
                let reps_t = alg.cohom_reps(st, kt, wt);
                let (st2, kt2, wt2) = (st + 1, kt, wt);
                let crd_rhs = alg.decompose_cocycle(st2, kt2, wt2, &d_h1e0);
                println!("    [FORCED DEDUCTION] Since h0*f0 == tau*h1*e0, h0 * d_2(f0) MUST equal tau * d_2(h1*e0) = {}:",
                    format_class(st2, kt2, wt2, crd_rhs, alg.cohom_dim(st2, kt2, wt2)));
                for (j, rep) in reps_t.iter().enumerate() {
                    let h0_rep = alg.mul_cochains(&ch0.cochain, rep);
                    let c_lhs = alg.decompose_cocycle(st2, kt2, wt2, &h0_rep);
                    println!("      candidate {} -> h0 * cand = {} {}",
                        format_class(st, kt, wt, 1u64 << j, dt),
                        format_class(st2, kt2, wt2, c_lhs, alg.cohom_dim(st2, kt2, wt2)),
                        if c_lhs == crd_rhs { "<== FORCED d_2(f0)!" } else { "" });
                }
            }
        }
    }

    println!("[MASSEY + d_2 TOTAL TIME: {:.2}s]", t0.elapsed().as_secs_f64());
}

/// Parallel Ripser-bitset single-bidegree probe for Conjecture 3:
/// Runs S^3..S^7 at (10,46)->(11,45) AND S^3/S^4/S^5 high-stem d_3^tau/d_4^tau targets in parallel!
fn run_d3_probe(num_threads: usize) {
    let t0 = Instant::now();
    let tbl = Tables::new(56);
    eprintln!("=== Conjecture 3: Parallel Ripser-Bitset d_3^tau Cascade & d_4^tau Probe (threads={}) ===", num_threads);

    // 1. Exact birth/death of (s=10,k=46)->(s=11,k=45) across S^3..S^7 in parallel!
    let target_45_expected = Mono::from_slice(&[2, 3, 4, 7, 3, 3, 5, 9, 3, 3, 3]);
    let jobs: Vec<(&str, usize, usize, usize)> = vec![
        ("cascade-45", 3, 10, 46),
        ("cascade-45", 4, 10, 46),
        ("cascade-45", 5, 10, 46),
        ("cascade-45", 6, 10, 46),
        ("cascade-45", 7, 10, 46),
        // Targeted S^3 high-stem d_3^tau / d_4^tau hunt (fast: ~25s each on S^3!)
        ("hunt-S3", 3, 10, 47),
        ("hunt-S3", 3, 10, 48),
        ("hunt-S3", 3, 10, 49),
        ("hunt-S3", 3, 10, 50),
        ("hunt-S3", 3, 10, 51),
        ("hunt-S3", 3, 10, 52),
        // Targeted S^5 stem 47..48 (looking for d_3^tau / d_4^tau at s=10->11!)
        ("hunt-S5", 5, 10, 47),
        ("hunt-S5", 5, 10, 48),
    ];

    let cursor = AtomicUsize::new(0);
    let n_workers = num_threads.clamp(1, 6); // cap at 6 threads so RAM stays < 10 GiB
    thread::scope(|scope| {
        for _ in 0..n_workers {
            scope.spawn(|| {
                let mut stack = Vec::new();
                let mut diff_out = Vec::new();
                loop {
                    let idx = cursor.fetch_add(1, Ordering::Relaxed);
                    if idx >= jobs.len() { break; }
                    let (tag, n_bound, s_src, k_src) = jobs[idx];
                    let tj = Instant::now();
                    let mut bas = admissible_basis(n_bound, s_src, k_src);
                    bas.sort_unstable_by_key(|m| (Reverse(m.weight()), *m));
                    let mut tgt = admissible_basis(n_bound, s_src + 1, k_src - 1);
                    tgt.sort_unstable_by_key(|m| (Reverse(m.weight()), *m));
                    let widx = WeightIndex::build(&tgt);
                    let pairs = reduce_filtered_streaming(bas.len(), tgt.len(), |c_idx, col_buf| {
                        tbl.diff_leibniz(&bas[c_idx], false, &mut stack, &mut diff_out);
                        for &(_, m2) in &diff_out {
                            col_buf.push(widx.find(&tgt, &m2) as u32);
                        }
                    });
                    let mut d2 = 0usize;
                    let mut hi_lines = Vec::new();
                    let mut killer_msg = String::new();
                    for (c, r) in pairs {
                        let ms = bas[c as usize];
                        let mt = tgt[r as usize];
                        let ws = ms.weight();
                        let wt = mt.weight();
                        if k_src == 46 && mt == target_45_expected {
                            killer_msg = format!(" | tgt45 {} (w={}) killed by {}@S^{} (w={}, r=d_{}^tau)",
                                mt.fmt_str(), wt, ms.fmt_str(), ms.first_sphere(), ws, wt - ws);
                        }
                        if wt == ws + 2 {
                            d2 += 1;
                        } else if wt >= ws + 3 {
                            hi_lines.push(format!("    [HIT d_{}^tau] S^{} ({},{},w={})->({},{},w={}) src={} tgt={}",
                                wt - ws, n_bound, s_src, k_src, ws, s_src + 1, k_src - 1, wt, ms.fmt_str(), mt.fmt_str()));
                        }
                    }
                    eprintln!("  [{}] S^{} ({},{})->({},{}) ({}x{}): d2={}, d>=3={} ({:.1}s){}",
                        tag, n_bound, s_src, k_src, s_src + 1, k_src - 1,
                        bas.len(), tgt.len(), d2, hi_lines.len(), tj.elapsed().as_secs_f64(), killer_msg);
                    for l in hi_lines {
                        eprintln!("{}", l);
                    }
                }
            });
        }
    });
    eprintln!("[PARALLEL D3-PROBE DONE in {:.1}s]", t0.elapsed().as_secs_f64());
}

fn main() {
    let raw_args: Vec<String> = env::args().collect();
    let mut num_threads: usize = 6;
    let mut args: Vec<String> = Vec::new();
    for a in raw_args {
        if let Some(rest) = a.strip_prefix("--threads=") {
            if let Ok(n) = rest.parse::<usize>() {
                num_threads = n.max(1);
            }
        } else {
            args.push(a);
        }
    }
    match args.get(1).map(|s| s.as_str()) {
        Some("curtis") => {
            let max_stem: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(22);
            let max_s: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(13);
            run_curtis(max_stem, max_s, num_threads);
        }
        Some("motivic") => {
            let max_stem: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(22);
            let max_s: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(13);
            let n_opt: Option<usize> = args.get(4).and_then(|s| s.parse().ok());
            run_motivic(max_stem, max_s, n_opt, num_threads);
        }
        Some("massey") => {
            let max_stem: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(20);
            let max_s: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(7);
            run_massey(max_stem, max_s);
        }
        Some("quad") => {
            let max_stem: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(20);
            let max_s: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(8);
            massey_ext::run_quad_and_spectral(max_stem, max_s);
        }
        Some("unstable-massey") => {
            massey_ext::run_unstable_massey();
        }
        Some("odd") => {
            let p: u8 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(5);
            let max_stem: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(100);
            let max_s: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(16);
            let max_n: Option<usize> = args.get(5).and_then(|s| s.parse().ok());
            odd_lambda::run_odd(p, max_stem, max_s, max_n, num_threads);
        }
        Some("minres") => {
            let p: u8 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(3);
            let max_k: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(88);
            let max_s: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(31);
            let spheres: Vec<usize> = args
                .get(5)
                .map(|s| s.split(',').filter_map(|x| x.parse::<usize>().ok()).collect())
                .filter(|v: &Vec<usize>| !v.is_empty())
                .unwrap_or_else(|| vec![3, 5, 7]);
            minres_p3::run_minres(p, max_k, max_s, &spheres);
        }
        Some("tau2-inspect") => {
            tau2_inspect::run_tau2_inspect();
        }
        Some("d3-probe") => {
            run_d3_probe(num_threads);
        }
        Some("proof-traces") => {
            let out_json = args.get(2).map(|s| s.as_str()).unwrap_or("adams_proof_traces.json");
            let out_md = args.get(3).map(|s| s.as_str());
            proof_handler::run_proof_traces(out_json, out_md);
        }
        Some("steenrod-d2") => {
            let max_stem: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(32);
            let max_s: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(8);
            steenrod_ext::run_steenrod_d2(max_stem, max_s);
        }
        Some("unstable-d2") => {
            unstable_d2::run_unstable_d2();
        }
        Some("odd-e3") => {
            let p: u8 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(5);
            let max_k: usize = args.get(3).and_then(|s| s.parse().ok()).unwrap_or(240);
            let max_s: usize = args.get(4).and_then(|s| s.parse().ok()).unwrap_or(37);
            let spheres: Vec<usize> = args
                .get(5)
                .map(|s| s.split(',').filter_map(|x| x.parse::<usize>().ok()).collect())
                .filter(|v: &Vec<usize>| !v.is_empty())
                .unwrap_or_else(|| vec![3, 5, 7]);
            minres_p3::run_odd_e3(p, max_k, max_s, &spheres);
        }
        Some("prove-beyond-toda") => {
            minres_p3::run_prove_beyond_toda();
        }
        Some("campaign") => {
            let only_prime: Option<u8> = args.get(2).and_then(|s| s.parse().ok());
            monad_campaign::run_campaign(num_threads, only_prime);
        }
        Some("spt-bordism") => {
            spt_bordism::run_spt_bordism();
        }
        _ => {
            eprintln!("Usage:");
            eprintln!("  adams-rs curtis          <maxStem> <maxS> [--threads=N]");
            eprintln!("  adams-rs motivic         <maxStem> <maxS> [unstableSphereN] [--threads=N]");
            eprintln!("  adams-rs massey          <maxStem> <maxS>");
            eprintln!("  adams-rs quad            <maxStem> <maxS>");
            eprintln!("  adams-rs unstable-massey");
            eprintln!("  adams-rs odd             <p> <maxStem> <maxS> [maxOddN] [--threads=N]");
            eprintln!("  adams-rs minres          <p> <maxStem> <maxS> [commaSpheres]");
            std::process::exit(1);
        }
    }
}
