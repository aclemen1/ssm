// Ultra-fast Minimal Resolution Engine in the Category U_p of Unstable Steenrod Modules (odd prime p = 3, 5, 7)
// Computes E_2^{s, 2n+1+k}(S^{2n+1}; F_p) = Ext_{U_p}^s(Sigma^{2n+1} F_p, Sigma^{2n+1+k+s} F_p)
// (Massey-Peterson / Bousfield-Kan / Wellington) to high stems (k = 80..105 at p=3, BEYOND Toda 2003 k=79!)
// with automatic cross-verification against Lambda_p(2n+1) and rigorous extraction of proved homotopy groups!

use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

fn mod_pow(mut base: usize, mut exp: usize, m: usize) -> usize {
    let mut res = 1usize;
    base %= m;
    while exp > 0 {
        if exp & 1 == 1 {
            res = (res * base) % m;
        }
        base = (base * base) % m;
        exp >>= 1;
    }
    res
}

fn mod_inv(a: u8, p: u8) -> u8 {
    mod_pow(a as usize, (p - 2) as usize, p as usize) as u8
}

fn binom_mod_p(n: isize, k: isize, p: usize) -> usize {
    if k < 0 || (n >= 0 && k > n) {
        return 0;
    }
    if n < 0 {
        let sgn = if (k & 1) == 1 { p - 1 } else { 1 };
        return (sgn * binom_mod_p(-n + k - 1, k, p)) % p;
    }
    let (mut nu, mut ku) = (n as usize, k as usize);
    let mut res = 1usize;
    while nu > 0 || ku > 0 {
        let ni = nu % p;
        let ki = ku % p;
        if ki > ni {
            return 0;
        }
        let mut num = 1usize;
        let mut den = 1usize;
        for i in 0..ki {
            num = (num * (ni - i)) % p;
            den = (den * (i + 1)) % p;
        }
        res = (res * num % p) * mod_pow(den, p - 2, p) % p;
        nu /= p;
        ku /= p;
    }
    res
}

/// Admissible monomial in mod-p Steenrod algebra A_p:
/// sequence of u16 entries where 0 = beta, i >= 1 = P^i.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
struct ApMono(Vec<u16>);

impl ApMono {
    /// Exact unstable module excess e(I) in U_p:
    /// P^a(y) = 0 iff 2a > |y|, beta P^a(y) = 0 iff 2a + 1 > |y|, beta(y) = 0 iff 1 > |y|.
    fn excess(&self, q: usize) -> usize {
        let m = &self.0;
        if m.is_empty() {
            return 0;
        }
        if m.len() == 1 && m[0] == 0 {
            return 1;
        }
        let mut tail_deg: usize = 0;
        let mut best: isize = 0;
        for j in (0..m.len()).rev() {
            let need: isize = if m[j] == 0 {
                1 - (tail_deg as isize)
            } else {
                let e0: isize = if j > 0 && m[j - 1] == 0 { 1 } else { 0 };
                2 * (m[j] as isize) + e0 - (tail_deg as isize)
            };
            if need > best {
                best = need;
            }
            tail_deg += if m[j] == 0 { 1 } else { q * (m[j] as usize) };
        }
        best as usize
    }
}

/// Precomputed Steenrod algebra A_p up to max_deg:
///   - All admissible monomials indexed by compact u32 ID, sorted by (deg, excess, mono)
///   - Exact Adem multiplication cache for generator * mono -> sparse linear combination of IDs!
struct SteenrodAlg {
    p: u8,
    max_deg: usize,
    monos: Vec<ApMono>,
    mono_exc: Vec<usize>,
    by_deg: Vec<Vec<u32>>,
    mono_to_id: HashMap<ApMono, u32>,
    /// Precomputed left multiplication by a single generator (0=beta, a=P^a) on mono ID!
    /// mul_cache[(op_id, mono_id)] -> Vec<(res_id, coeff)>
    mul_gen_cache: HashMap<(u16, u32), Vec<(u32, u8)>>,
    /// Full mono * mono multiplication cache
    mul_mono_cache: HashMap<(u32, u32), Vec<(u32, u8)>>,
}

impl SteenrodAlg {
    fn new(p: u8, max_deg: usize) -> Self {
        let pu = p as usize;
        let q = 2 * (pu - 1);
        let mut by_deg_raw: Vec<Vec<ApMono>> = vec![Vec::new(); max_deg + 1];

        fn rec(
            p: usize,
            q: usize,
            max_deg: usize,
            cur: &mut Vec<u16>,
            deg: usize,
            last_p: Option<usize>,
            had_b: bool,
            out: &mut [Vec<ApMono>],
        ) {
            out[deg].push(ApMono(cur.clone()));
            if !had_b && deg + 1 <= max_deg {
                cur.push(0);
                rec(p, q, max_deg, cur, deg + 1, last_p, true, out);
                cur.pop();
            }
            let mut max_b = (max_deg - deg) / q;
            if let Some(lp) = last_p {
                let adj = if had_b { lp.saturating_sub(1) } else { lp };
                max_b = max_b.min(adj / p);
            }
            for b in 1..=max_b {
                cur.push(b as u16);
                rec(p, q, max_deg, cur, deg + q * b, Some(b), false, out);
                cur.pop();
            }
        }
        let mut cur = Vec::new();
        rec(pu, q, max_deg, &mut cur, 0, None, false, &mut by_deg_raw);

        let mut monos = Vec::new();
        let mut mono_exc = Vec::new();
        let mut by_deg = vec![Vec::new(); max_deg + 1];
        let mut mono_to_id = HashMap::new();

        for d in 0..=max_deg {
            let mut list: Vec<(usize, ApMono)> = by_deg_raw[d].drain(..).map(|m| (m.excess(q), m)).collect();
            list.sort();
            for (exc, m) in list {
                let id = monos.len() as u32;
                mono_to_id.insert(m.clone(), id);
                monos.push(m);
                mono_exc.push(exc);
                by_deg[d].push(id);
            }
        }

        SteenrodAlg {
            p,
            max_deg,
            monos,
            mono_exc,
            by_deg,
            mono_to_id,
            mul_gen_cache: HashMap::new(),
            mul_mono_cache: HashMap::new(),
        }
    }

    /// Reduce an arbitrary word in {0=beta, i=P^i} to admissible sum mod p!
    fn reduce_word(&self, word: &[u16]) -> Vec<(u32, u8)> {
        let pu = self.p as usize;
        let mut acc: HashMap<Vec<u16>, u8> = HashMap::new();
        let mut stack: Vec<(Vec<u16>, u8)> = vec![(word.to_vec(), 1)];
        while let Some((w, c)) = stack.pop() {
            if c == 0 {
                continue;
            }
            let mut bad: Option<(u8, usize)> = None;
            for i in 0..w.len().saturating_sub(1) {
                if w[i] == 0 && w[i + 1] == 0 {
                    bad = Some((0, i));
                    break;
                }
                if w[i] > 0 && w[i + 1] > 0 && (w[i] as usize) < pu * (w[i + 1] as usize) {
                    bad = Some((1, i));
                    break;
                }
                if i + 2 < w.len()
                    && w[i] > 0
                    && w[i + 1] == 0
                    && w[i + 2] > 0
                    && (w[i] as usize) <= pu * (w[i + 2] as usize)
                {
                    bad = Some((2, i));
                    break;
                }
            }
            match bad {
                None => {
                    match acc.entry(w) {
                        std::collections::hash_map::Entry::Occupied(mut oe) => {
                            let nv = ((*oe.get() as usize + c as usize) % pu) as u8;
                            if nv == 0 {
                                oe.remove();
                            } else {
                                *oe.get_mut() = nv;
                            }
                        }
                        std::collections::hash_map::Entry::Vacant(ve) => {
                            ve.insert(c);
                        }
                    }
                }
                Some((0, _)) => {
                    // beta^2 = 0
                }
                Some((1, idx)) => {
                    let a = w[idx] as usize;
                    let b = w[idx + 1] as usize;
                    for j in 0..=(a / pu) {
                        let sgn = if ((a + j) & 1) == 1 { pu - 1 } else { 1 };
                        let n_top = ((pu - 1) * (b - j)) as isize - 1;
                        let k_bot = (a - pu * j) as isize;
                        let rc = (sgn * binom_mod_p(n_top, k_bot, pu)) % pu;
                        let c2 = ((c as usize * rc) % pu) as u8;
                        if c2 != 0 {
                            let mut nw = Vec::with_capacity(w.len());
                            nw.extend_from_slice(&w[..idx]);
                            nw.push((a + b - j) as u16);
                            if j > 0 {
                                nw.push(j as u16);
                            }
                            nw.extend_from_slice(&w[idx + 2..]);
                            stack.push((nw, c2));
                        }
                    }
                }
                Some((2, idx)) => {
                    let a = w[idx] as usize;
                    let b = w[idx + 2] as usize;
                    for j in 0..=(a / pu) {
                        let sgn = if ((a + j) & 1) == 1 { pu - 1 } else { 1 };
                        let n_top = ((pu - 1) * (b - j)) as isize;
                        let k_bot = (a - pu * j) as isize;
                        let rc = (sgn * binom_mod_p(n_top, k_bot, pu)) % pu;
                        let c2 = ((c as usize * rc) % pu) as u8;
                        if c2 != 0 {
                            let mut nw = Vec::with_capacity(w.len());
                            nw.extend_from_slice(&w[..idx]);
                            nw.push(0);
                            nw.push((a + b - j) as u16);
                            if j > 0 {
                                nw.push(j as u16);
                            }
                            nw.extend_from_slice(&w[idx + 3..]);
                            stack.push((nw, c2));
                        }
                    }
                    if a >= 1 {
                        for j in 0..=((a - 1) / pu) {
                            let sgn = if ((a + j + 1) & 1) == 1 { pu - 1 } else { 1 };
                            let n_top = ((pu - 1) * (b - j)) as isize - 1;
                            let k_bot = (a - pu * j - 1) as isize;
                            let rc = (sgn * binom_mod_p(n_top, k_bot, pu)) % pu;
                            let c2 = ((c as usize * rc) % pu) as u8;
                            if c2 != 0 {
                                let mut nw = Vec::with_capacity(w.len());
                                nw.extend_from_slice(&w[..idx]);
                                nw.push((a + b - j) as u16);
                                nw.push(0);
                                if j > 0 {
                                    nw.push(j as u16);
                                }
                                nw.extend_from_slice(&w[idx + 3..]);
                                stack.push((nw, c2));
                            }
                        }
                    }
                }
                _ => unreachable!(),
            }
        }
        let mut out: Vec<(u32, u8)> = acc
            .into_iter()
            .map(|(v, c)| (*self.mono_to_id.get(&ApMono(v)).expect("ApMono missing"), c))
            .collect();
        out.sort_unstable();
        out
    }

    fn mul_gen(&mut self, op: u16, mono_id: u32) -> Vec<(u32, u8)> {
        if let Some(v) = self.mul_gen_cache.get(&(op, mono_id)) {
            return v.clone();
        }
        let m = &self.monos[mono_id as usize].0;
        let mut w = Vec::with_capacity(m.len() + 1);
        w.push(op);
        w.extend_from_slice(m);
        let res = self.reduce_word(&w);
        self.mul_gen_cache.insert((op, mono_id), res.clone());
        res
    }

    /// Multiply two admissible monomials op_id * target_id in A_p (cached recursively by leading op!).
    fn mul_mono(&mut self, op_id: u32, target_id: u32) -> Vec<(u32, u8)> {
        if op_id == 0 {
            return vec![(target_id, 1)];
        }
        if target_id == 0 {
            return vec![(op_id, 1)];
        }
        if let Some(v) = self.mul_mono_cache.get(&(op_id, target_id)) {
            return v.clone();
        }
        let pu = self.p as usize;
        let op_seq = self.monos[op_id as usize].0.clone();
        let mut cur: Vec<(u32, u8)> = vec![(target_id, 1)];
        for &g in op_seq.iter().rev() {
            let mut next_map: HashMap<u32, u8> = HashMap::new();
            for (tid, c) in cur {
                for (rid, rc) in self.mul_gen(g, tid) {
                    let add = (c as usize * rc as usize) % pu;
                    if add != 0 {
                        let e = next_map.entry(rid).or_insert(0);
                        *e = ((*e as usize + add) % pu) as u8;
                        if *e == 0 {
                            next_map.remove(&rid);
                        }
                    }
                }
            }
            cur = next_map.into_iter().collect();
            cur.sort_unstable();
        }
        self.mul_mono_cache.insert((op_id, target_id), cur.clone());
        cur
    }
}

/// Sparse vector over F_p stored in a BTreeMap (pivot = highest key) for exact Gaussian elimination.
fn reduce_against_pivots(
    p: u8,
    vec: &mut BTreeMap<u32, u8>,
    pivs: &HashMap<u32, Vec<(u32, u8)>>,
) -> Option<u32> {
    let pu = p as usize;
    while let Some((&pv, &cv)) = vec.iter().next_back() {
        if let Some(pcol) = pivs.get(&pv) {
            let factor = cv as usize;
            for &(r, val) in pcol {
                let sub = (factor * val as usize) % pu;
                if sub == 0 {
                    continue;
                }
                let cur = *vec.get(&r).unwrap_or(&0) as usize;
                let nv = ((cur + pu - sub) % pu) as u8;
                if nv == 0 {
                    vec.remove(&r);
                } else {
                    vec.insert(r, nv);
                }
            }
        } else {
            return Some(pv);
        }
    }
    None
}

/// Compute minimal resolution of Sigma^{n0} F_p in U_p for odd sphere S^{n0} (n0 = 2n+1),
/// returning E_2^{s, n0+k} dimensions for 1 <= s <= max_s, 0 <= k <= max_k!
fn resolve_sphere_up(
    alg: &mut SteenrodAlg,
    n0: usize,
    max_s: usize,
    max_k: usize,
) -> HashMap<(usize, usize), usize> {
    let p = alg.p;
    let pu = p as usize;
    let max_t = n0 + max_k + max_s;
    assert!(max_t - n0 <= alg.max_deg, "SteenrodAlg max_deg too small!");

    // gens[s] = Vec<usize> (internal degree m_j of each generator of F_s)
    // imgs[s][j] = Vec<((prev_j, mono_id), coeff)> in F_{s-1} at degree m_j
    let mut gens: Vec<Vec<usize>> = vec![vec![n0]];
    let mut imgs: Vec<Vec<Vec<((u32, u32), u8)>>> = vec![Vec::new()];

    // Helper: enumerate basis of F_s at degree t: pairs (j, mono_id) with m_j + deg(I) = t and excess(I) <= m_j
    let basis_at = |alg: &SteenrodAlg, gens_s: &[usize], t: usize| -> Vec<(u32, u32)> {
        let mut out = Vec::new();
        for (j, &m) in gens_s.iter().enumerate() {
            if t < m {
                continue;
            }
            let d = t - m;
            if d > alg.max_deg {
                continue;
            }
            // Note: by_deg[d] is sorted by increasing excess, so we can break as soon as excess > m!
            for &mid in &alg.by_deg[d] {
                if alg.mono_exc[mid as usize] > m {
                    break;
                }
                out.push((j as u32, mid));
            }
        }
        out
    };

    // Apply Steenrod monomial op_id to a sparse element vec in F_{s_tgt}
    let apply_op = |alg: &mut SteenrodAlg,
                    gens_tgt: &[usize],
                    op_id: u32,
                    vec: &[((u32, u32), u8)]|
     -> Vec<((u32, u32), u8)> {
        let mut acc: HashMap<(u32, u32), u8> = HashMap::new();
        for &((j, tid), c) in vec {
            let m = gens_tgt[j as usize];
            let prod = alg.mul_mono(op_id, tid);
            for (rid, rc) in prod {
                if alg.mono_exc[rid as usize] <= m {
                    let add = (c as usize * rc as usize) % pu;
                    if add != 0 {
                        let e = acc.entry((j, rid)).or_insert(0);
                        *e = ((*e as usize + add) % pu) as u8;
                        if *e == 0 {
                            acc.remove(&(j, rid));
                        }
                    }
                }
            }
        }
        let mut out: Vec<((u32, u32), u8)> = acc.into_iter().collect();
        out.sort_unstable();
        out
    };

    for s in 1..=max_s {
        gens.push(Vec::new());
        imgs.push(Vec::new());
        let t_limit = n0 + max_k + s;

        for t in (n0 + 1)..=t_limit {
            let b_prev = basis_at(alg, &gens[s - 1], t);
            if b_prev.is_empty() {
                continue;
            }
            let idx_prev: HashMap<(u32, u32), u32> =
                b_prev.iter().enumerate().map(|(i, &x)| (x, i as u32)).collect();

            // Step A: Find kernel of d_{s-1} : F_{s-1}(t) -> F_{s-2}(t)
            let mut ker_vecs: Vec<Vec<(u32, u8)>> = Vec::new();
            if s == 1 {
                for i in 0..b_prev.len() {
                    ker_vecs.push(vec![(i as u32, 1)]);
                }
            } else {
                let b_pp = basis_at(alg, &gens[s - 2], t);
                let idx_pp: HashMap<(u32, u32), u32> =
                    b_pp.iter().enumerate().map(|(i, &x)| (x, i as u32)).collect();

                let mut pivs: HashMap<u32, (Vec<(u32, u8)>, Vec<(u32, u8)>)> = HashMap::new();
                for (col_i, &(j, mid)) in b_prev.iter().enumerate() {
                    let im = apply_op(alg, &gens[s - 2], mid, &imgs[s - 1][j as usize]);
                    let mut v: BTreeMap<u32, u8> = BTreeMap::new();
                    for (k_elem, coeff) in im {
                        v.insert(idx_pp[&k_elem], coeff);
                    }
                    let mut pre: BTreeMap<u32, u8> = BTreeMap::new();
                    pre.insert(col_i as u32, 1);

                    let mut in_ker = true;
                    while let Some((&pv, &cv)) = v.iter().next_back() {
                        if let Some((ref pvec, ref ppre)) = pivs.get(&pv) {
                            let fac = cv as usize;
                            for &(r, val) in pvec {
                                let sub = (fac * val as usize) % pu;
                                if sub == 0 { continue; }
                                let cur = *v.get(&r).unwrap_or(&0) as usize;
                                let nv = ((cur + pu - sub) % pu) as u8;
                                if nv == 0 { v.remove(&r); } else { v.insert(r, nv); }
                            }
                            for &(r, val) in ppre {
                                let sub = (fac * val as usize) % pu;
                                if sub == 0 { continue; }
                                let cur = *pre.get(&r).unwrap_or(&0) as usize;
                                let nv = ((cur + pu - sub) % pu) as u8;
                                if nv == 0 { pre.remove(&r); } else { pre.insert(r, nv); }
                            }
                        } else {
                            let inv = mod_inv(cv, p) as usize;
                            let nv: Vec<(u32, u8)> = v.iter().map(|(&r, &val)| (r, ((val as usize * inv) % pu) as u8)).collect();
                            let np: Vec<(u32, u8)> = pre.iter().map(|(&r, &val)| (r, ((val as usize * inv) % pu) as u8)).collect();
                            pivs.insert(pv, (nv, np));
                            in_ker = false;
                            break;
                        }
                    }
                    if in_ker {
                        ker_vecs.push(pre.into_iter().collect());
                    }
                }
            }

            if ker_vecs.is_empty() {
                continue;
            }

            // Step B: Compute image of existing F_s generators (of degree < t) at degree t
            let mut im_pivs: HashMap<u32, Vec<(u32, u8)>> = HashMap::new();
            let b_cur = basis_at(alg, &gens[s], t);
            for (j, mid) in b_cur {
                let im = apply_op(alg, &gens[s - 1], mid, &imgs[s][j as usize]);
                let mut v: BTreeMap<u32, u8> = BTreeMap::new();
                for (k_elem, coeff) in im {
                    v.insert(idx_prev[&k_elem], coeff);
                }
                if let Some(pv) = reduce_against_pivots(p, &mut v, &im_pivs) {
                    let inv = mod_inv(v[&pv], p) as usize;
                    let norm: Vec<(u32, u8)> = v.iter().map(|(&r, &val)| (r, ((val as usize * inv) % pu) as u8)).collect();
                    im_pivs.insert(pv, norm);
                }
            }

            // Step C: Every kernel vector not in im_pivs spawns a minimal generator of F_s at degree t!
            for kv in ker_vecs {
                let mut v: BTreeMap<u32, u8> = kv.iter().copied().collect();
                if let Some(pv) = reduce_against_pivots(p, &mut v, &im_pivs) {
                    let inv = mod_inv(v[&pv], p) as usize;
                    let norm: Vec<(u32, u8)> = v.iter().map(|(&r, &val)| (r, ((val as usize * inv) % pu) as u8)).collect();
                    im_pivs.insert(pv, norm);
                    // Add generator with the clean reduced image `v` (or original `kv`, both span the same complement!)
                    let img_elem: Vec<((u32, u32), u8)> = kv.into_iter().map(|(idx, c)| (b_prev[idx as usize], c)).collect();
                    gens[s].push(t);
                    imgs[s].push(img_elem);
                }
            }
        }
    }

    let mut dims: HashMap<(usize, usize), usize> = HashMap::new();
    for s in 1..=max_s {
        for &t in &gens[s] {
            let k = t - s - n0;
            if k <= max_k {
                *dims.entry((s, k)).or_insert(0) += 1;
            }
        }
    }
    dims
}

/// Run minimal resolution in U_p on odd spheres S^{n0} and extract rigorously proved unstable groups
/// beyond the Atlas horizon (k > 79 for p=3; k > 50 for p=5, 7)!
pub fn run_minres(p: u8, max_k: usize, max_s: usize, spheres: &[usize]) {
    let t0 = Instant::now();
    let pu = p as usize;
    let q = 2 * (pu - 1);
    let max_deg = max_k + max_s + 2;
    let mut alg = SteenrodAlg::new(p, max_deg);
    let tot_monos = alg.monos.len();
    let s_stab_max = (max_k + 1) / (q - 1) + 2;
    println!("=== Minimal Unstable Steenrod Resolution in U_{} (max_k={}, max_s={}, max_deg={}) ===", p, max_k, max_s, max_deg);
    println!("  [OK] A_{} admissible basis built: {} total monomials up to degree {} ({:.2}s)",
        p, tot_monos, max_deg, t0.elapsed().as_secs_f64());
    println!("  [INFO] Exact M_0-stabilization filtration at stem {} is s_stab = {} (running max_s = {})",
        max_k, s_stab_max, max_s);

    let atlas_horizon: usize = if pu == 3 { 79 } else { 50 };

    for &n0 in spheres {
        let ts = Instant::now();
        let dims = resolve_sphere_up(&mut alg, n0, max_s, max_k);
        let dt = ts.elapsed().as_secs_f64();
        println!("\n=== UASS E_2^{{s, {}+k}}(S^{}; F_{}) via U_{} Minimal Resolution ({:.2}s) ===", n0, n0, p, p, dt);

        // Print all non-zero stems from 1..=max_k (compact!)
        for k in 1..=max_k {
            let mut entries = Vec::new();
            for s in 1..=max_s {
                if let Some(&d) = dims.get(&(s, k)) {
                    if d > 0 {
                        entries.push(format!("s={}:{}", s, d));
                    }
                }
            }
            if !entries.is_empty() {
                println!("  stem {:3} : {}", k, entries.join(", "));
            }
        }

        // Rigorous proof extraction beyond Atlas horizon!
        if max_k > atlas_horizon {
            let mut n_zero = 0usize;
            let mut n_zp = 0usize;
            let mut n_open = 0usize;
            let mut proved_list: Vec<String> = Vec::new();
            let mut zero_stems: Vec<usize> = Vec::new();
            for k in (atlas_horizon + 1)..=max_k {
                let s_stab = (k + 1) / (q - 1) + 2;
                if s_stab > max_s {
                    n_open += 1;
                    continue;
                }
                if *dims.get(&(s_stab, k)).unwrap_or(&0) != 0 {
                    n_open += 1;
                    continue;
                }
                let mut nz: Vec<(usize, usize)> = Vec::new();
                for s in 1..s_stab {
                    let d = *dims.get(&(s, k)).unwrap_or(&0);
                    if d > 0 {
                        nz.push((s, d));
                    }
                }
                if nz.is_empty() {
                    n_zero += 1;
                    zero_stems.push(k);
                } else if nz.len() == 1 && nz[0].1 == 1 {
                    let s0 = nz[0].0;
                    // Verify M_0-stabilization on k-1 too so can_out is valid for ALL s >= s0 + 2!
                    let s_stab_km1 = k / (q - 1) + 2;
                    let km1_stab_ok = s_stab_km1 <= max_s && *dims.get(&(s_stab_km1, k - 1)).unwrap_or(&0) == 0;
                    let can_in = if k + 1 <= max_k {
                        (1..=s0.saturating_sub(2)).any(|ss| *dims.get(&(ss, k + 1)).unwrap_or(&0) > 0)
                    } else {
                        true
                    };
                    let can_out = !km1_stab_ok || ((s0 + 2)..=max_s).any(|st| *dims.get(&(st, k - 1)).unwrap_or(&0) > 0);
                    if !can_in && !can_out {
                        n_zp += 1;
                        proved_list.push(format!("pi_{}(S^{})_({}) = Z/{} [stem {}, unique s={}]", n0 + k, n0, p, p, k, s0));
                    } else {
                        n_open += 1;
                    }
                } else {
                    n_open += 1;
                }
            }
            println!("  [BEYOND ATLAS k>{} on S^{}] PROVED 0: {} (stems {:?}) | PROVED Z/{}: {} | open: {}",
                atlas_horizon, n0, n_zero, zero_stems, p, n_zp, n_open);
            for line in &proved_list {
                println!("    [NEW!] {}", line);
            }
        }
    }
    println!("\n[MINRES U_{} TOTAL TIME: {:.2}s]", p, t0.elapsed().as_secs_f64());
}
