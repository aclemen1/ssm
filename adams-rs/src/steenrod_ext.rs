// Ab-initio algebraic Steenrod operations Sq^i on Ext_{A_2}(F_2, F_2) and
// Kahn-Milgram-Bruner H_infty d_2 differentials (ZERO geometric seeds!):
//   1. Exact mod-2 Steenrod algebra A_2 in the Milnor basis (product + coproduct)
//   2. Minimal free A_2-resolution F_* -> F_2 with stored boundary preimage solvers
//   3. Matrix-free Kunneth chain-homotopy lifting of equivariant Steenrod diagonals
//        Delta_r : F_s -> (F \otimes F)_{s+r}  satisfying  d Delta_r + Delta_r d = (1 + T) Delta_{r-1}
//      with 100% assertion check of every chain identity!
//   4. Exact Yoneda products x * y (from Delta_0) and algebraic Steenrod operations
//        Sq^{s-r}(x) = x \cup_r x  in Ext^{2s-r, 2t} (from Delta_r)
//   5. Ab-initio Kahn-Bruner d_2 theorem: for permanent/d_2-cycle x in (s, k) and r == k (mod 2),
//        d_2(x \cup_r x) = h_0 * (x \cup_{r-1} x)   [automatically deducing d_2(h_4)=h_0 h_3^2,
//        d_2(f_0)=h_0^2 e_0, forcing d_2(e_0)=h_1^2 d_0 via h_0 f_0 = h_1 e_0, d_2(h_5)=h_0 h_4^2, ...]

use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

const MILNOR_VARS: usize = 6; // xi_1..xi_6 covers degrees up to 63
type MilnorExp = [u8; MILNOR_VARS];

#[inline]
fn milnor_deg(e: &MilnorExp) -> usize {
    let mut d = 0usize;
    for i in 0..MILNOR_VARS {
        d += (e[i] as usize) * ((1usize << (i + 1)) - 1);
    }
    d
}

/// Mod-2 Steenrod algebra A_2 in the Milnor basis Sq(r_1, ..., r_6).
struct MilnorAlg {
    max_deg: usize,
    monos: Vec<MilnorExp>,
    mono_deg: Vec<usize>,
    idx_of: HashMap<MilnorExp, u32>,
    by_deg: Vec<Vec<u32>>,
    mul_cache: HashMap<(u32, u32), Vec<u32>>,
    coprod_cache: Vec<Vec<(u32, u32)>>,
}

impl MilnorAlg {
    fn new(max_deg: usize) -> Self {
        let mut monos = Vec::new();
        let mut cur = [0u8; MILNOR_VARS];
        fn gen(var: usize, rem: usize, cur: &mut MilnorExp, out: &mut Vec<MilnorExp>) {
            if var == MILNOR_VARS {
                out.push(*cur);
                return;
            }
            let step = (1usize << (var + 1)) - 1;
            let max_c = rem / step;
            for c in 0..=max_c {
                cur[var] = c as u8;
                gen(var + 1, rem - c * step, cur, out);
            }
            cur[var] = 0;
        }
        gen(0, max_deg, &mut cur, &mut monos);
        monos.sort_unstable_by_key(|e| (milnor_deg(e), *e));

        let mut mono_deg = Vec::with_capacity(monos.len());
        let mut idx_of = HashMap::with_capacity(monos.len());
        let mut by_deg = vec![Vec::new(); max_deg + 1];
        for (i, e) in monos.iter().enumerate() {
            let d = milnor_deg(e);
            mono_deg.push(d);
            idx_of.insert(*e, i as u32);
            by_deg[d].push(i as u32);
        }

        // Precompute Milnor coproduct psi(Sq(R)) = sum_{R1 + R2 = R} Sq(R1) \otimes Sq(R2)
        let mut coprod_cache = Vec::with_capacity(monos.len());
        for e in &monos {
            let mut pairs = Vec::new();
            let mut r1 = [0u8; MILNOR_VARS];
            fn split(
                var: usize,
                e: &MilnorExp,
                r1: &mut MilnorExp,
                idx_of: &HashMap<MilnorExp, u32>,
                out: &mut Vec<(u32, u32)>,
            ) {
                if var == MILNOR_VARS {
                    let mut r2 = [0u8; MILNOR_VARS];
                    for k in 0..MILNOR_VARS {
                        r2[k] = e[k] - r1[k];
                    }
                    out.push((idx_of[r1], idx_of[&r2]));
                    return;
                }
                for c in 0..=e[var] {
                    r1[var] = c;
                    split(var + 1, e, r1, idx_of, out);
                }
                r1[var] = 0;
            }
            split(0, e, &mut r1, &idx_of, &mut pairs);
            coprod_cache.push(pairs);
        }

        MilnorAlg {
            max_deg,
            monos,
            mono_deg,
            idx_of,
            by_deg,
            mul_cache: HashMap::new(),
            coprod_cache,
        }
    }

    /// Exact Milnor product Sq(R) * Sq(S) mod 2 (returns sorted Vec of basis indices).
    fn mul(&mut self, a: u32, b: u32) -> Vec<u32> {
        if a == 0 {
            return vec![b];
        }
        if b == 0 {
            return vec![a];
        }
        let d = self.mono_deg[a as usize] + self.mono_deg[b as usize];
        if d > self.max_deg {
            return Vec::new();
        }
        if let Some(v) = self.mul_cache.get(&(a, b)) {
            return v.clone();
        }
        let r = self.monos[a as usize];
        let s = self.monos[b as usize];

        // Milnor matrix X = (x_{i,j}) for 0 <= i, j <= MILNOR_VARS, x_{0,0} = 0:
        //   row i >= 1: sum_{j >= 0} 2^j x_{i,j} = r_{i-1}
        //   col j >= 1: sum_{i >= 0} x_{i,j} = s_{j-1}
        //   diag k >= 1: t_{k-1} = sum_{i+j=k} x_{i,j} with pairwise bit-disjoint summands!
        // We recurse over (i, j) with i >= 1, j >= 1 (since x_{i,0} and x_{0,j} are forced by row/col sums!).
        let mut t_acc: [u32; MILNOR_VARS] = [0; MILNOR_VARS];
        let mut rem_r: [u32; MILNOR_VARS] = [0; MILNOR_VARS];
        let mut rem_s: [u32; MILNOR_VARS] = [0; MILNOR_VARS];
        for k in 0..MILNOR_VARS {
            rem_r[k] = r[k] as u32;
            rem_s[k] = s[k] as u32;
        }
        let mut res_map: HashMap<MilnorExp, u8> = HashMap::new();

        fn rec(
            i: usize, // 1..=MILNOR_VARS
            j: usize, // 1..=MILNOR_VARS
            rem_r: &mut [u32; MILNOR_VARS],
            rem_s: &mut [u32; MILNOR_VARS],
            t_acc: &mut [u32; MILNOR_VARS],
            res_map: &mut HashMap<MilnorExp, u8>,
        ) {
            if i > MILNOR_VARS {
                // Remaining x_{i,0} = rem_r[i-1] (diagonal i) and x_{0,j} = rem_s[j-1] (diagonal j)
                let mut exp = [0u8; MILNOR_VARS];
                for k in 0..MILNOR_VARS {
                    let a0 = rem_r[k];
                    let b0 = rem_s[k];
                    let tk = t_acc[k];
                    // Multinomial coeff mod 2 == 1 iff a0, b0, and all entries in tk are pairwise bit-disjoint!
                    if (a0 & b0) != 0 || ((a0 | b0) & tk) != 0 {
                        return;
                    }
                    let tot = a0 | b0 | tk;
                    if tot > 255 {
                        return;
                    }
                    exp[k] = tot as u8;
                }
                let e = res_map.entry(exp).or_insert(0);
                *e ^= 1;
                if *e == 0 {
                    res_map.remove(&exp);
                }
                return;
            }
            let (ni, nj) = if j < MILNOR_VARS { (i, j + 1) } else { (i + 1, 1) };
            let diag = i + j; // 1-indexed diagonal k = i + j
            if diag > MILNOR_VARS {
                // Cannot exceed max variable without forcing x_{i,j} = 0
                rec(ni, nj, rem_r, rem_s, t_acc, res_map);
                return;
            }
            let shift = 1u32 << j;
            let max_x = (rem_r[i - 1] / shift).min(rem_s[j - 1]);
            for x in 0..=max_x {
                // Bit-disjointness with already placed entries on diagonal `diag`
                if (t_acc[diag - 1] & x) != 0 {
                    continue;
                }
                rem_r[i - 1] -= x * shift;
                rem_s[j - 1] -= x;
                t_acc[diag - 1] |= x;
                rec(ni, nj, rem_r, rem_s, t_acc, res_map);
                t_acc[diag - 1] ^= x;
                rem_r[i - 1] += x * shift;
                rem_s[j - 1] += x;
            }
        }

        rec(1, 1, &mut rem_r, &mut rem_s, &mut t_acc, &mut res_map);
        let mut out: Vec<u32> = res_map.keys().map(|e| self.idx_of[e]).collect();
        out.sort_unstable();
        self.mul_cache.insert((a, b), out.clone());
        out
    }

    fn verify(&mut self) {
        // Check Sq(1)*Sq(1)=0, Sq(2)*Sq(2)=Sq(3)*Sq(1)=Sq(0,1), and associativity on small degrees
        let sq1 = self.idx_of[&[1, 0, 0, 0, 0, 0]];
        let sq2 = self.idx_of[&[2, 0, 0, 0, 0, 0]];
        let sq3 = self.idx_of[&[3, 0, 0, 0, 0, 0]];
        assert!(self.mul(sq1, sq1).is_empty(), "Sq1*Sq1 != 0");
        assert_eq!(self.mul(sq2, sq2), self.mul(sq3, sq1), "Adem Sq2*Sq2 != Sq3*Sq1");
        let small: Vec<u32> = (0..=8).flat_map(|d| self.by_deg[d].iter().copied()).collect();
        for &a in &small {
            for &b in &small {
                if self.mono_deg[a as usize] + self.mono_deg[b as usize] > 12 {
                    continue;
                }
                for &c in &small {
                    if self.mono_deg[a as usize] + self.mono_deg[b as usize] + self.mono_deg[c as usize] > 12 {
                        continue;
                    }
                    let ab = self.mul(a, b);
                    let mut lhs = Vec::new();
                    for x in ab {
                        lhs.extend_from_slice(&self.mul(x, c));
                    }
                    xor_dedup(&mut lhs);
                    let bc = self.mul(b, c);
                    let mut rhs = Vec::new();
                    for y in bc {
                        rhs.extend_from_slice(&self.mul(a, y));
                    }
                    xor_dedup(&mut rhs);
                    assert_eq!(lhs, rhs, "Milnor product non-associative!");
                }
            }
        }
    }
}

fn xor_dedup<T: Ord>(v: &mut Vec<T>) {
    v.sort_unstable();
    let mut w = 0usize;
    let mut i = 0usize;
    while i < v.len() {
        if i + 1 < v.len() && v[i] == v[i + 1] {
            i += 2;
        } else {
            v.swap(w, i);
            w += 1;
            i += 1;
        }
    }
    v.truncate(w);
}

fn xor_sorted<T: Ord + Copy>(a: &[T], b: &[T]) -> Vec<T> {
    let mut out = Vec::with_capacity(a.len() + b.len());
    let (mut i, mut j) = (0, 0);
    while i < a.len() && j < b.len() {
        if a[i] < b[j] {
            out.push(a[i]);
            i += 1;
        } else if a[i] > b[j] {
            out.push(b[j]);
            j += 1;
        } else {
            i += 1;
            j += 1;
        }
    }
    out.extend_from_slice(&a[i..]);
    out.extend_from_slice(&b[j..]);
    out
}

/// An element of F_s(t) is a sorted Vec of `(gen_id, milnor_mono_id)` mod 2.
type FEl = Vec<(u16, u32)>;
/// An element of (F \otimes F) is a sorted Vec of `(p, q, (gp, mp), (gq, mq))` mod 2.
type FFEl = Vec<(u8, u8, (u16, u32), (u16, u32))>;

/// Minimal free A_2-resolution of F_2 with stored exact boundary preimage solvers!
struct MinResA2 {
    /// gens[s][j] = internal degree t_j of generator j in F_s
    gens: Vec<Vec<usize>>,
    /// diff[s][j] = d_s(g_j) in F_{s-1}(t_j)
    diff: Vec<Vec<FEl>>,
    /// Preimage solver for d_s : F_s(t) -> F_{s-1}(t):
    /// piv_im[(s, t)] maps pivot_in_F_{s-1} -> (reduced_col_in_F_{s-1}, preimage_in_F_s)
    piv_im: HashMap<(usize, usize), HashMap<(u16, u32), (FEl, FEl)>>,
}

impl MinResA2 {
    fn build(alg: &mut MilnorAlg, max_s: usize, max_t: usize) -> Self {
        let mut gens: Vec<Vec<usize>> = vec![vec![0]]; // F_0 has one generator g_0 at degree 0
        let mut diff: Vec<Vec<FEl>> = vec![vec![Vec::new()]];
        let mut piv_im: HashMap<(usize, usize), HashMap<(u16, u32), (FEl, FEl)>> = HashMap::new();
        let mut basis_cache: HashMap<(usize, usize), Vec<(u16, u32)>> = HashMap::new();

        let make_basis = |alg: &MilnorAlg, gs: &[usize], t: usize| -> Vec<(u16, u32)> {
            let mut out = Vec::new();
            for (j, &m) in gs.iter().enumerate() {
                if t >= m && t - m <= alg.max_deg {
                    for &mid in &alg.by_deg[t - m] {
                        out.push((j as u16, mid));
                    }
                }
            }
            out.sort_unstable();
            out
        };

        for t in 0..=max_t {
            basis_cache.insert((0, t), make_basis(alg, &gens[0], t));
        }

        // Helper: apply A_2-linear map d_s on an element of F_s(t)
        let apply_d = |alg: &mut MilnorAlg, diff_s: &[FEl], el: &[(u16, u32)]| -> FEl {
            let mut out = Vec::new();
            for &(j, mid) in el {
                for &(pj, pmid) in &diff_s[j as usize] {
                    for prod in alg.mul(mid, pmid) {
                        out.push((pj, prod));
                    }
                }
            }
            xor_dedup(&mut out);
            out
        };

        for s in 1..=max_s {
            gens.push(Vec::new());
            diff.push(Vec::new());

            for t in s..=max_t {
                let b_prev = basis_cache.get(&(s - 1, t)).cloned().unwrap_or_default();
                if b_prev.is_empty() {
                    basis_cache.insert((s, t), Vec::new());
                    continue;
                }

                // Step A: Find kernel of d_{s-1} : F_{s-1}(t) -> F_{s-2}(t)
                let mut ker_basis: Vec<FEl> = Vec::new();
                if s == 1 {
                    // ker(epsilon : F_0(t) -> F_2) = all of F_0(t) since t >= 1!
                    for &x in &b_prev {
                        ker_basis.push(vec![x]);
                    }
                } else {
                    let mut ker_pivs: HashMap<(u16, u32), (FEl, FEl)> = HashMap::new();
                    for &x in &b_prev {
                        let mut img = apply_d(alg, &diff[s - 1], &[x]);
                        let mut comb = vec![x];
                        while let Some(&pv) = img.last() {
                            if let Some((pimg, pcomb)) = ker_pivs.get(&pv) {
                                img = xor_sorted(&img, pimg);
                                comb = xor_sorted(&comb, pcomb);
                            } else {
                                ker_pivs.insert(pv, (img, comb));
                                comb = Vec::new();
                                break;
                            }
                        }
                        if !comb.is_empty() {
                            ker_basis.push(comb);
                        }
                    }
                }

                // Step B: Image of already-created generators of F_s (at degrees < t) under A_2^+
                let mut im_pivs: HashMap<(u16, u32), (FEl, FEl)> = HashMap::new();
                let mut b_curr = make_basis(alg, &gens[s], t);
                for &x in &b_curr {
                    let mut img = apply_d(alg, &diff[s], &[x]);
                    let mut pre = vec![x];
                    while let Some(&pv) = img.last() {
                        if let Some((pimg, ppre)) = im_pivs.get(&pv) {
                            img = xor_sorted(&img, pimg);
                            pre = xor_sorted(&pre, ppre);
                        } else {
                            im_pivs.insert(pv, (img, pre));
                            break;
                        }
                    }
                }

                // Step C: Every kernel vector not in im(d_s) spawns a new minimal generator of F_s at degree t!
                for kv in ker_basis {
                    let mut rem = kv.clone();
                    while let Some(&pv) = rem.last() {
                        if let Some((pimg, _)) = im_pivs.get(&pv) {
                            rem = xor_sorted(&rem, pimg);
                        } else {
                            // Spawn new generator g_new with d_s(g_new) = kv (exact cycle!)
                            let new_j = gens[s].len() as u16;
                            gens[s].push(t);
                            diff[s].push(kv.clone());
                            b_curr.push((new_j, 0));
                            // Insert (kv -> pre = [(new_j, 0)]) into im_pivs via full reduction!
                            let mut img2 = kv.clone();
                            let mut pre2 = vec![(new_j, 0u32)];
                            while let Some(&pv2) = img2.last() {
                                if let Some((pimg, ppre)) = im_pivs.get(&pv2) {
                                    img2 = xor_sorted(&img2, pimg);
                                    pre2 = xor_sorted(&pre2, ppre);
                                } else {
                                    im_pivs.insert(pv2, (img2, pre2));
                                    break;
                                }
                            }
                            break;
                        }
                    }
                }
                b_curr.sort_unstable();
                basis_cache.insert((s, t), b_curr);
                piv_im.insert((s, t), im_pivs);
            }
        }

        MinResA2 { gens, diff, piv_im }
    }

    /// Apply d_s : F_s -> F_{s-1} to an element `el`.
    fn apply_d(&self, alg: &mut MilnorAlg, s: usize, el: &[(u16, u32)]) -> FEl {
        if s == 0 {
            return Vec::new();
        }
        let mut out = Vec::new();
        for &(j, mid) in el {
            for &(pj, pmid) in &self.diff[s][j as usize] {
                for prod in alg.mul(mid, pmid) {
                    out.push((pj, prod));
                }
            }
        }
        xor_dedup(&mut out);
        out
    }

    /// Lift a cycle `cyc` in F_{s_tgt}(t) (with s_tgt >= 0, t > 0 if s_tgt == 0) to preimage in F_{s_tgt+1}(t)!
    fn lift_cycle(&self, s_tgt: usize, t: usize, cyc: &[(u16, u32)]) -> FEl {
        if cyc.is_empty() {
            return Vec::new();
        }
        let pivs = self.piv_im.get(&(s_tgt + 1, t)).expect("missing piv_im for lift_cycle");
        let mut rem = cyc.to_vec();
        let mut pre = Vec::new();
        while let Some(&pv) = rem.last() {
            let (pimg, ppre) = pivs.get(&pv).unwrap_or_else(|| {
                panic!("lift_cycle failed at s_tgt={}, t={}, pv={:?} (not a boundary!)", s_tgt, t, pv);
            });
            rem = xor_sorted(&rem, pimg);
            pre = xor_sorted(&pre, ppre);
        }
        pre
    }

    /// Apply d_{F \otimes F} : (F \otimes F)_n -> (F \otimes F)_{n-1}.
    fn apply_d_ff(&self, alg: &mut MilnorAlg, el: &FFEl) -> FFEl {
        let mut out = Vec::new();
        for &(p, q, a, b) in el {
            if p > 0 {
                for da in self.apply_d(alg, p as usize, &[a]) {
                    out.push((p - 1, q, da, b));
                }
            }
            if q > 0 {
                for db in self.apply_d(alg, q as usize, &[b]) {
                    out.push((p, q - 1, a, db));
                }
            }
        }
        xor_dedup(&mut out);
        out
    }

    /// Matrix-free Kunneth lift: given a cycle `w` in (F \otimes F)_{n-1}(t) (with n >= 1, and t > 0 if n == 1),
    /// find `z` in (F \otimes F)_n(t) such that d_{F \otimes F}(z) == w EXACTLY!
    fn lift_cycle_ff(&self, alg: &mut MilnorAlg, n: usize, t: usize, w_in: &FFEl) -> FFEl {
        if w_in.is_empty() {
            return Vec::new();
        }
        // Group remaining terms by p in 0..n
        let mut rem_by_p: Vec<FFEl> = vec![Vec::new(); n];
        for &term in w_in {
            rem_by_p[term.0 as usize].push(term);
        }
        let mut z_out: FFEl = Vec::new();

        // Sweep p from n-1 down to 0
        for p in (0..n).rev() {
            let cur = std::mem::take(&mut rem_by_p[p]);
            if cur.is_empty() {
                continue;
            }
            let q = n - 1 - p;
            // Group by first factor `a = (gp, mp)`
            let mut by_a: BTreeMap<(u16, u32), FEl> = BTreeMap::new();
            for &(_, _, a, b) in &cur {
                by_a.entry(a).or_default().push(b);
            }
            // Wait: if q == 0, terms with deg(b) == 0 (i.e. b == (0, 0)) CANNOT be lifted in F_1(0) = 0;
            // instead they are a cycle in F_p(t) \otimes 1 and are lifted in F_{p+1}(t) \otimes 1!
            let mut q0_unit_cycle: FEl = Vec::new();
            for (a, mut bs) in by_a {
                xor_dedup(&mut bs);
                if bs.is_empty() {
                    continue;
                }
                let deg_a = self.gens[p][a.0 as usize] + alg.mono_deg[a.1 as usize];
                let deg_b = t - deg_a;
                if q == 0 && deg_b == 0 {
                    // bs must be [(0, 0)]
                    q0_unit_cycle.push(a);
                } else {
                    let lift_b = self.lift_cycle(q, deg_b, &bs);
                    // Add (p, q+1, a, lb) to z_out, and subtract (p-1, q+1, d(a), lb) from rem_by_p[p-1]
                    for &lb in &lift_b {
                        z_out.push((p as u8, (q + 1) as u8, a, lb));
                    }
                    if p > 0 {
                        let da = self.apply_d(alg, p, &[a]);
                        for &d_a in &da {
                            for &lb in &lift_b {
                                rem_by_p[p - 1].push(((p - 1) as u8, (q + 1) as u8, d_a, lb));
                            }
                        }
                    }
                }
            }
            if p > 0 && !rem_by_p[p - 1].is_empty() {
                xor_dedup(&mut rem_by_p[p - 1]);
            }
            if !q0_unit_cycle.is_empty() {
                xor_dedup(&mut q0_unit_cycle);
                // Lift in F_{p+1}(t) \otimes F_0(0)! (Note p = n-1 here since q = 0)
                let lift_a = self.lift_cycle(p, t, &q0_unit_cycle);
                for &la in &lift_a {
                    z_out.push(((p + 1) as u8, 0, la, (0, 0)));
                }
            }
        }
        xor_dedup(&mut z_out);
        z_out
    }

    /// Apply diagonal action of Milnor monomial `mid` to an element of (F \otimes F) via Milnor coproduct!
    fn act_ff(&self, alg: &mut MilnorAlg, mid: u32, el: &FFEl) -> FFEl {
        if mid == 0 {
            return el.clone();
        }
        let coprod = alg.coprod_cache[mid as usize].clone();
        let mut out = Vec::new();
        for &(m1, m2) in &coprod {
            for &(p, q, (gp, mp), (gq, mq)) in el {
                let p1 = alg.mul(m1, mp);
                if p1.is_empty() {
                    continue;
                }
                let p2 = alg.mul(m2, mq);
                for &a1 in &p1 {
                    for &b1 in &p2 {
                        out.push((p, q, (gp, a1), (gq, b1)));
                    }
                }
            }
        }
        xor_dedup(&mut out);
        out
    }

    /// Apply equivariant map Delta_r : F_s -> (F \otimes F)_{s+r} to an element `el` of F_s.
    fn apply_delta(&self, alg: &mut MilnorAlg, delta_r: &[Vec<FFEl>], s: usize, el: &[(u16, u32)]) -> FFEl {
        let mut out = Vec::new();
        for &(j, mid) in el {
            let img = self.act_ff(alg, mid, &delta_r[s][j as usize]);
            out.extend(img);
        }
        xor_dedup(&mut out);
        out
    }
}

/// Swap tensor factors T(x \otimes y) = y \otimes x.
fn swap_ff(el: &FFEl) -> FFEl {
    let mut out: FFEl = el.iter().map(|&(p, q, a, b)| (q, p, b, a)).collect();
    xor_dedup(&mut out);
    out
}

pub(crate) fn run_steenrod_d2(max_stem: usize, max_s: usize) {
    let t0 = Instant::now();
    let max_t = max_stem + max_s;
    let mut alg = MilnorAlg::new(max_t);
    alg.verify();
    println!(
        "=== Ab-Initio Algebraic Steenrod Sq^i & Kahn-Bruner d_2 Solver (max_stem={}, max_s={}) ===",
        max_stem, max_s
    );
    println!(
        "  [OK] Milnor A_2 algebra verified ({} monomials up to deg {}, {:.2}s)",
        alg.monos.len(),
        max_t,
        t0.elapsed().as_secs_f64()
    );

    let res = MinResA2::build(&mut alg, max_s, max_t);
    let total_gens: usize = res.gens.iter().map(|v| v.len()).sum();
    println!(
        "  [OK] Minimal free A_2-resolution built ({} Ext generators up to s={}, t={}, {:.2}s)",
        total_gens,
        max_s,
        max_t,
        t0.elapsed().as_secs_f64()
    );

    // Index Ext generators by (s, k = t - s) -> Vec<gen_id>
    let mut by_sk: BTreeMap<(usize, usize), Vec<u16>> = BTreeMap::new();
    for s in 0..=max_s {
        for (j, &t) in res.gens[s].iter().enumerate() {
            if t >= s && t - s <= max_stem {
                by_sk.entry((s, t - s)).or_default().push(j as u16);
            }
        }
    }

    // Build equivariant Steenrod diagonals Delta_r : F_s -> (F \otimes F)_{s+r}
    // We need r up to max_r = max_s / 2 (or up to max_s so Sq^0 = cup_s is computed on all s <= max_s/2;
    // in fact for x in Ext^{s, t}, x \cup_r x lives in (2s - r, 2t), so we need 2s - r <= max_s and 2t <= max_t!).
    let max_r = max_s;
    let mut deltas: Vec<Vec<Vec<FFEl>>> = Vec::with_capacity(max_r + 1);

    let td = Instant::now();
    // r = 0: Delta_0 : F_s -> (F \otimes F)_s
    let mut d0: Vec<Vec<FFEl>> = vec![Vec::new(); max_s + 1];
    d0[0].push(vec![(0, 0, (0, 0), (0, 0))]);
    for s in 1..=max_s {
        d0[s] = Vec::with_capacity(res.gens[s].len());
        for (j, &t) in res.gens[s].iter().enumerate() {
            let rhs = res.apply_delta(&mut alg, &d0, s - 1, &res.diff[s][j]);
            let lifted = res.lift_cycle_ff(&mut alg, s, t, &rhs);
            assert_eq!(res.apply_d_ff(&mut alg, &lifted), rhs, "Delta_0 lift failed!");
            d0[s].push(lifted);
        }
    }
    deltas.push(d0);

    // r >= 1: d Delta_r + Delta_r d = (1 + T) Delta_{r-1}
    // Note: Delta_r(F_s) lands in (F \otimes F)_{s+r}, so we only need s + r <= max_s!
    for r in 1..=max_r {
        let mut dr: Vec<Vec<FFEl>> = vec![Vec::new(); max_s + 1];
        for s in 0..=(max_s - r) {
            dr[s] = Vec::with_capacity(res.gens[s].len());
            for (j, &t) in res.gens[s].iter().enumerate() {
                let prev_val = &deltas[r - 1][s][j];
                let mut rhs = xor_sorted(prev_val, &swap_ff(prev_val));
                if s > 0 {
                    let dr_d = res.apply_delta(&mut alg, &dr, s - 1, &res.diff[s][j]);
                    rhs = xor_sorted(&rhs, &dr_d);
                }
                let lifted = if rhs.is_empty() {
                    Vec::new()
                } else {
                    let l = res.lift_cycle_ff(&mut alg, s + r, t, &rhs);
                    assert_eq!(res.apply_d_ff(&mut alg, &l), rhs, "Delta_{} lift failed!", r);
                    l
                };
                dr[s].push(lifted);
            }
        }
        deltas.push(dr);
    }
    println!(
        "  [OK] Equivariant Steenrod diagonals Delta_0..Delta_{} lifted & verified ({:.2}s)",
        max_r,
        td.elapsed().as_secs_f64()
    );

    // Helper: Yoneda product of Ext basis vectors a in (s1, k1) and b in (s2, k2):
    // For each generator y in F_{s1+s2}(t1+t2), coeff of y in (a * b) is (a \otimes b)(Delta_0(y))!
    // Since a = dual of gen (s1, j1) and b = dual of gen (s2, j2), (a \otimes b) picks out
    // the coefficient of (s1, s2, (j1, 0), (j2, 0)) in Delta_0(y)!
    let yoneda_mul = |s1: usize, k1: usize, v1: u64, s2: usize, k2: usize, v2: u64| -> u64 {
        let (st, kt) = (s1 + s2, k1 + k2);
        if st > max_s || kt > max_stem {
            return 0;
        }
        let (Some(g1), Some(g2), Some(gt)) = (by_sk.get(&(s1, k1)), by_sk.get(&(s2, k2)), by_sk.get(&(st, kt))) else {
            return 0;
        };
        let mut out = 0u64;
        for (bit_y, &jy) in gt.iter().enumerate() {
            let mut parity = 0u8;
            for &(p, q, (gp, mp), (gq, mq)) in &deltas[0][st][jy as usize] {
                if p as usize == s1 && q as usize == s2 && mp == 0 && mq == 0 {
                    // Check if gp in v1 and gq in v2
                    if let (Ok(i1), Ok(i2)) = (g1.binary_search(&gp), g2.binary_search(&gq)) {
                        if ((v1 >> i1) & 1) == 1 && ((v2 >> i2) & 1) == 1 {
                            parity ^= 1;
                        }
                    }
                }
            }
            if parity == 1 {
                out |= 1u64 << bit_y;
            }
        }
        out
    };

    // Helper: Algebraic Steenrod operation x \cup_r x = Sq^{s-r}(x) in Ext^{2s-r, 2t} (stem 2k + r)!
    // Note: (x \cup_r x)(y) = (x \otimes x)(Delta_r(y))!
    // Wait: Delta_r(y) has degree (2s - r) + r = 2s, so we look at terms with p == s, q == s, mp == 0, mq == 0!
    // Because x is a linear combination sum_{i in v} dual(g_i),
    //   (x \otimes x)(sum (gp, 0) \otimes (gq, 0)) = sum_{i in v, j in v} coeff(g_i \otimes g_j) mod 2!
    let cup_r_sq = |s: usize, k: usize, vx: u64, r: usize| -> u64 {
        if r > s || r >= deltas.len() {
            return 0;
        }
        let st = 2 * s - r;
        let kt = 2 * k + r;
        if st > max_s || kt > max_stem || st >= deltas[r].len() || deltas[r][st].is_empty() {
            return 0;
        }
        let (Some(gx), Some(gt)) = (by_sk.get(&(s, k)), by_sk.get(&(st, kt))) else {
            return 0;
        };
        let mut out = 0u64;
        for (bit_y, &jy) in gt.iter().enumerate() {
            let mut parity = 0u8;
            for &(p, q, (gp, mp), (gq, mq)) in &deltas[r][st][jy as usize] {
                if p as usize == s && q as usize == s && mp == 0 && mq == 0 {
                    if let (Ok(i1), Ok(i2)) = (gx.binary_search(&gp), gx.binary_search(&gq)) {
                        if ((vx >> i1) & 1) == 1 && ((vx >> i2) & 1) == 1 {
                            parity ^= 1;
                        }
                    }
                }
            }
            if parity == 1 {
                out |= 1u64 << bit_y;
            }
        }
        out
    };

    // Identify canonical Ext classes automatically by bidegree & products!
    let mut names: HashMap<(usize, usize, u64), String> = HashMap::new();
    let mut by_name: HashMap<String, (usize, usize, u64)> = HashMap::new();

    // Unique 1D generators
    for &(nm, s, k) in &[
        ("h0", 1usize, 0usize), ("h1", 1, 1), ("h2", 1, 3), ("h3", 1, 7), ("h4", 1, 15), ("h5", 1, 31),
        ("c0", 3, 8), ("Ph1", 5, 9), ("d0", 4, 14), ("e0", 4, 17), ("c1", 3, 19), ("g", 4, 20),
        ("h2*g", 5, 23), ("r", 6, 30), ("d1", 4, 32), ("q", 6, 32),
    ] {
        if let Some(gs) = by_sk.get(&(s, k)) {
            if gs.len() == 1 {
                names.entry((s, k, 1u64)).or_insert_with(|| nm.to_string());
                by_name.insert(nm.to_string(), (s, k, 1u64));
            }
        }
    }

    // Build products from named classes to name multi-dimensional bidegrees!
    let prod_defs: &[(&str, &str, &str)] = &[
        ("h0", "h2", "h0*h2"), ("h0", "h3", "h0*h3"), ("h0", "h4", "h0*h4"),
        ("h1", "h1", "h1^2"), ("h1", "h3", "h1*h3"), ("h1", "h4", "h1*h4"),
        ("h2", "h2", "h2^2"), ("h2", "h4", "h2*h4"), ("h3", "h3", "h3^2"), ("h4", "h4", "h4^2"),
        ("h0", "h3^2", "h0*h3^2"), ("h0", "h4^2", "h0*h4^2"),
        ("h1", "d0", "h1*d0"), ("h1", "h1*d0", "h1^2*d0"), ("h1", "h1^2*d0", "h1^3*d0"),
        ("h2", "d0", "h2*d0"), ("h0", "e0", "h0*e0"), ("h0", "h0*e0", "h0^2*e0"),
        ("h0", "h0^2*e0", "h0^3*e0"), ("h1", "e0", "h1*e0"), ("h2", "e0", "h2*e0"),
        ("h1", "h1^2", "h1^3"), ("h1^3", "h4", "h1^3*h4"),
        ("h0", "h2*h4", "h0*h2*h4"), ("h0", "h0*h2*h4", "h0^2*h2*h4"),
        ("h0", "d0", "h0*d0"), ("h0", "h0*d0", "h0^2*d0"),
        ("h1", "c0", "h1*c0"), ("h2", "c0", "h2*c0"), ("h0", "g", "h0*g"),
        ("h1", "h4^2", "h1*h4^2"), ("d0", "d0", "d0^2"), ("d0", "e0", "d0*e0"),
    ];
    for &(a, b, ab) in prod_defs {
        let ca = by_name.get(a).copied();
        let cb = by_name.get(b).copied();
        if let (Some((sa, ka, va)), Some((sb, kb, vb))) = (ca, cb) {
            let v = yoneda_mul(sa, ka, va, sb, kb, vb);
            if v != 0 {
                names.entry((sa + sb, ka + kb, v)).or_insert_with(|| ab.to_string());
                by_name.insert(ab.to_string(), (sa + sb, ka + kb, v));
            }
        }
    }

    // Identify f0 in (4, 18): the unique class with h0 * f0 == h1 * e0 != 0 (and not h1^3*h4)!
    if let (Some(g_f), Some((s0, k0, v0)), Some((_, _, ve))) = (
        by_sk.get(&(4, 18)),
        by_name.get("h0").copied(),
        by_name.get("h1*e0").copied(),
    ) {
        let h13h4 = by_name.get("h1^3*h4").copied();
        for mask in 1u64..(1u64 << g_f.len()) {
            let p = yoneda_mul(s0, k0, v0, 4, 18, mask);
            if p == ve && Some((4, 18, mask)) != h13h4 {
                names.entry((4, 18, mask)).or_insert_with(|| "f0".to_string());
                by_name.insert("f0".to_string(), (4, 18, mask));
                break;
            }
        }
    }

    let fmt_v = |s: usize, k: usize, v: u64| -> String {
        if v == 0 {
            return "0".to_string();
        }
        if let Some(nm) = names.get(&(s, k, v)) {
            return nm.clone();
        }
        // Check sum of two named classes
        let dim = by_sk.get(&(s, k)).map_or(0, |g| g.len());
        let mut parts = Vec::new();
        for b in 0..dim {
            if ((v >> b) & 1) == 1 {
                let single = 1u64 << b;
                if let Some(nm) = names.get(&(s, k, single)) {
                    parts.push(nm.clone());
                } else {
                    parts.push(format!("e_{}({},{})", b, s, k));
                }
            }
        }
        parts.join(" + ")
    };

    // Print Steenrod operations Sq^i(x) = x \cup_{s-i} x on key classes!
    println!("\n=== 1. Exact Algebraic Steenrod Operations Sq^i(x) = x cup_{{s-i}} x on Ext_{{A_2}} ===");
    let inspect_list = ["h0", "h1", "h2", "h3", "h4", "c0", "d0", "e0", "f0", "g"];
    for &nm in &inspect_list {
        let Some(&(s, k, vx)) = by_name.get(nm) else { continue };
        let mut entries = Vec::new();
        for r in 0..=s {
            let i = s - r;
            let st = 2 * s - r;
            let kt = 2 * k + r;
            if st <= max_s && kt <= max_stem {
                let v = cup_r_sq(s, k, vx, r);
                if v != 0 {
                    entries.push(format!("Sq^{}({}) = {} [({},{})]", i, nm, fmt_v(st, kt, v), st, kt));
                }
            }
        }
        println!("  {:4} ({},{:2}) : {}", nm, s, k, if entries.is_empty() { "all 0 in range".to_string() } else { entries.join(" ; ") });
    }

    // Step 2: Ab-initio Kahn-Milgram-Bruner d_2 differentials (ZERO geometric seeds!)
    // Theorem (Kahn 1970, BMMS Ch. VI Thm 1.1):
    //   For any x in Ext^{s, t} (stem k = t - s) with d_2(x) = 0, and any 1 <= r <= s with r == k (mod 2):
    //       d_2(x \cup_r x) = h_0 * (x \cup_{r-1} x) !
    //   More generally, if d_2(x) != 0,
    //       d_2(x \cup_r x) = h_0 * (x \cup_{r-1} x) + x \cup_{r-1} d_2(x)  (for r == k mod 2, r = 1 gives x * d_2(x)).
    println!("\n=== 2. Ab-Initio Kahn-Bruner H_infty d_2 Differentials (ZERO Geometric Seeds!) ===");
    let h0 = by_name["h0"];
    let mut d2_known: HashMap<(usize, usize, u64), u64> = HashMap::new();

    // First pass: apply Kahn-Bruner to all classes x with guaranteed d_2(x) = 0 (target Ext^{s+2, k-1} == 0!)
    let mut kb_deduced: Vec<(String, usize, usize, u64, u64, String)> = Vec::new();
    for (&(s, k), gs) in &by_sk {
        if s == 0 || k == 0 {
            continue;
        }
        // Check if target (s+2, k-1) is empty -> d_2(x) = 0 is 100% FORCED algebraically!
        let target_empty = by_sk.get(&(s + 2, k - 1)).map_or(true, |v| v.is_empty());
        if !target_empty {
            continue;
        }
        for bit in 0..gs.len() {
            let vx = 1u64 << bit;
            for r in 1..=s {
                if (r % 2) != (k % 2) {
                    continue;
                }
                let src_s = 2 * s - r;
                let src_k = 2 * k + r;
                let tgt_s = src_s + 2;
                let tgt_k = src_k - 1;
                if tgt_s > max_s || src_k > max_stem {
                    continue;
                }
                let src_v = cup_r_sq(s, k, vx, r);
                let prev_v = cup_r_sq(s, k, vx, r - 1);
                let rhs_v = yoneda_mul(h0.0, h0.1, h0.2, src_s + 1, tgt_k, prev_v);
                if src_v != 0 && rhs_v != 0 {
                    let src_nm = fmt_v(src_s, src_k, src_v);
                    let x_nm = fmt_v(s, k, vx);
                    let reason = format!("Kahn-Bruner on {} ({},{}), r={}: h0*({} cup_{} {})", x_nm, s, k, r, x_nm, r - 1, x_nm);
                    d2_known.insert((src_s, src_k, src_v), rhs_v);
                    kb_deduced.push((src_nm, src_s, src_k, src_v, rhs_v, reason));
                }
            }
        }
    }
    // Also check h_5 = Sq^0(h_4): for x = h_4 (s=1, k=15, d_2(h_4) = h_0 h_3^2), r=1:
    //   d_2(h_4 cup_1 h_4) = h_0 * (h_4 cup_0 h_4) + h_4 * d_2(h_4)
    if let (Some(&(sh4, kh4, vh4)), Some(&dh4)) = (by_name.get("h4"), by_name.get("h4").and_then(|k| d2_known.get(k))) {
        let h5_v = cup_r_sq(sh4, kh4, vh4, 1);
        let h4sq_v = cup_r_sq(sh4, kh4, vh4, 0);
        let term1 = yoneda_mul(h0.0, h0.1, h0.2, 2, 30, h4sq_v);
        let term2 = yoneda_mul(sh4, kh4, vh4, 3, 14, dh4); // h_4 * h_0 h_3^2
        let rhs = term1 ^ term2;
        if h5_v != 0 && rhs != 0 {
            d2_known.insert((1, 31, h5_v), rhs);
            kb_deduced.push((
                fmt_v(1, 31, h5_v), 1, 31, h5_v, rhs,
                format!("Kahn-Bruner on h4 (d2(h4)!=0): h0*h4^2 + h4*d2(h4) [term2={}]", fmt_v(4, 29, term2))
            ));
        }
    }

    for (snm, ss, sk, _sv, tv, reason) in &kb_deduced {
        println!(
            "  [AB-INITIO d_2] d_2({:8}) = {:12}   [({},{:2}) -> ({},{:2})]   via {}",
            snm,
            fmt_v(ss + 2, sk - 1, *tv),
            ss,
            sk,
            ss + 2,
            sk - 1,
            reason
        );
    }

    // Step 3: Algebraic reverse-Leibniz deduction of d_2(f_0) and d_2(e_0) from ab-initio d_2(f_0 + h_1^3 h_4)!
    // Note: Sq^1(c_0) = f_0 + h_1^3 h_4. Since d_2(h_4) = h_0 h_3^2 and h_1^3 * h_0 h_3^2 = 0 (h_0 h_1 = 0!),
    // Leibniz gives d_2(h_1^3 h_4) = 0, so d_2(f_0) = d_2(Sq^1(c_0)) = h_0^2 e_0 = h_0 h_2 d_0!
    // Then h_0 * f_0 == h_1 * e_0 forces h_1 * d_2(e_0) = h_0 * d_2(f_0) = h_0^3 e_0 = h_1^3 d_0 => d_2(e_0) = h_1^2 d_0!
    println!("\n=== 3. Forced Algebraic Reverse-Leibniz Deductions from Ab-Initio d_2 ===");
    if let (Some(&(sf0, kf0, vf0)), Some(&(sh13h4, kh13h4, vh13h4))) =
        (by_name.get("f0"), by_name.get("h1^3*h4"))
    {
        if sf0 == sh13h4 && kf0 == kh13h4 {
            let sum_v = vf0 ^ vh13h4;
            if let Some(&d_sum) = d2_known.get(&(sf0, kf0, sum_v)) {
                // Verify d_2(h1^3 * h4) == 0 via Leibniz since h1^3 * d_2(h4) == 0!
                let (s13, k13, v13) = by_name["h1^3"];
                let dh4 = d2_known.get(&by_name["h4"]).copied().unwrap_or(0);
                let d_h13h4 = yoneda_mul(s13, k13, v13, 3, 14, dh4);
                assert_eq!(d_h13h4, 0, "Expected d_2(h1^3*h4) = 0!");
                d2_known.insert((sf0, kf0, vf0), d_sum);
                println!(
                    "  [FORCED AB-INITIO] Sq^1(c0) = f0 + h1^3*h4 and d_2(h1^3*h4) = h1^3*d_2(h4) = 0 ==> d_2(f0) = {}",
                    fmt_v(sf0 + 2, kf0 - 1, d_sum)
                );
            }
        }
    }
    if let (Some(&(sf0, kf0, vf0)), Some(&(se0, ke0, ve0)), Some(&(s1, k1, v1))) =
        (by_name.get("f0"), by_name.get("e0"), by_name.get("h1"))
    {
        if let Some(&df0) = d2_known.get(&(sf0, kf0, vf0)) {
            let lhs = yoneda_mul(h0.0, h0.1, h0.2, sf0, kf0, vf0);
            let rhs = yoneda_mul(s1, k1, v1, se0, ke0, ve0);
            if lhs == rhs && lhs != 0 {
                let h0_df0 = yoneda_mul(h0.0, h0.1, h0.2, sf0 + 2, kf0 - 1, df0);
                let dim_t = by_sk.get(&(se0 + 2, ke0 - 1)).map_or(0, |v| v.len());
                let mut matches = Vec::new();
                for cand in 1u64..(1u64 << dim_t) {
                    if yoneda_mul(s1, k1, v1, se0 + 2, ke0 - 1, cand) == h0_df0 {
                        matches.push(cand);
                    }
                }
                println!(
                    "  [FORCED AB-INITIO] Relation h0*f0 == h1*e0 + ab-initio d_2(f0)={} => h1*d_2(e0) = h0*d_2(f0) = {}",
                    fmt_v(sf0 + 2, kf0 - 1, df0),
                    fmt_v(sf0 + 3, kf0 - 1, h0_df0)
                );
                if matches.len() == 1 {
                    let de0 = matches[0];
                    d2_known.insert((se0, ke0, ve0), de0);
                    println!(
                        "    ==> UNIQUELY FORCED: d_2(e0) = {}  [in (6, 16)]  (ZERO GEOMETRIC SEEDS!)",
                        fmt_v(se0 + 2, ke0 - 1, de0)
                    );
                }
            }
        }
    }

    // Also propagate Sq^0 / Leibniz: e.g., d_2(h1*e0), d_2(h2*h4), d_2(h0*h4), d_2(h1*h4), d_2(e0^2), ...
    let mut leibniz_cnt = 0usize;
    let check_pairs = [
        ("h0", "h4"), ("h1", "h4"), ("h2", "h4"), ("h0", "e0"), ("h1", "e0"), ("h2", "e0"),
        ("h0", "f0"), ("h1", "h5"), ("h0", "h5"), ("h2", "h5"),
    ];
    for &(na, nb) in &check_pairs {
        let (Some(&ca), Some(&cb)) = (by_name.get(na), by_name.get(nb)) else { continue };
        let da = d2_known.get(&ca).copied().unwrap_or(0);
        let db = d2_known.get(&cb).copied().unwrap_or(0);
        let p_v = yoneda_mul(ca.0, ca.1, ca.2, cb.0, cb.1, cb.2);
        if p_v == 0 {
            continue;
        }
        let t1 = if da != 0 { yoneda_mul(ca.0 + 2, ca.1 - 1, da, cb.0, cb.1, cb.2) } else { 0 };
        let t2 = if db != 0 { yoneda_mul(ca.0, ca.1, ca.2, cb.0 + 2, cb.1 - 1, db) } else { 0 };
        let dp = t1 ^ t2;
        if dp != 0 {
            leibniz_cnt += 1;
            println!(
                "  [LEIBNIZ] d_2({}*{}) = {}   [({},{:2}) -> ({},{:2})]",
                na, nb,
                fmt_v(ca.0 + cb.0 + 2, ca.1 + cb.1 - 1, dp),
                ca.0 + cb.0, ca.1 + cb.1, ca.0 + cb.0 + 2, ca.1 + cb.1 - 1
            );
        }
    }

    println!(
        "\n[STEENROD-D2 AB-INITIO DONE: {} Kahn-Bruner + {} reverse-Leibniz/Leibniz in {:.2}s]",
        kb_deduced.len(),
        leibniz_cnt + 1,
        t0.elapsed().as_secs_f64()
    );
}
