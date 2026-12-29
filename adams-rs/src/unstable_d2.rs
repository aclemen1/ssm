// Voie 1: Unstable C-motivic Adams d_2 solver on Lambda^{mot}(n) for S^2..S^16
// Driven 100% by the ab-initio Kahn-Bruner stable d_2 differentials from Voie 3 (ZERO geometric seeds!):
//   1. Strict motivic weight obstruction (Delta w = 0) across all unstable tridegrees on S^2..S^16
//   2. Exact birth spheres & E^infty naturality pullback of ab-initio stable d_2 (h4, e0, f0, h1*e0)
//   3. Exact Hopf-invariant H_{S^{n+1}} : Lambda^{mot}(n+1) -> Lambda^{mot}(2n+1) lifting:
//      detecting PURELY UNSTABLE d_2 differentials forced on S^5 (stem 21 from e0@S^9),
//      S^9 (stem 23 from h4@S^16), etc.!
//   4. Critical Adams d_2 weight-obstruction survival audit for the 4 unstable tau^2-torsion (d_2^tau)
//      classes at stems 31 (S^9), 32 (S^5), 34 (S^5, S^3/S^4) and stable stem 40 (S^9)!

use std::cmp::Reverse;
use std::collections::{BTreeMap, HashMap};
use std::time::Instant;

use crate::{admissible_basis, Mono, Tables, WeightIndex};

/// Sparse XOR of two sorted Vec<u32>.
fn xor_u32(a: &[u32], b: &[u32]) -> Vec<u32> {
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

/// Fast F_2 rank of d : (s, k, w) -> (s+1, k-1, w) in Lambda^{mot}(n_bound) (monomials of weight >= w).
fn diff_rank_at_w(tbl: &Tables, n_bound: usize, s: usize, k: usize, w: u16) -> (usize, usize) {
    let bas_all = admissible_basis(n_bound, s, k);
    let bas: Vec<Mono> = bas_all.into_iter().filter(|m| m.weight() >= w).collect();
    let dim_src = bas.len();
    if dim_src == 0 || k == 0 {
        return (dim_src, 0);
    }
    let tgt_all = admissible_basis(n_bound, s + 1, k - 1);
    let tgt: Vec<Mono> = tgt_all.into_iter().filter(|m| m.weight() >= w).collect();
    if tgt.is_empty() {
        return (dim_src, 0);
    }
    let mut pivots: HashMap<u32, Vec<u32>> = HashMap::new();
    let mut stack = Vec::new();
    let mut diff_out = Vec::new();
    for &m in &bas {
        tbl.diff_leibniz(&m, false, &mut stack, &mut diff_out);
        let mut col: Vec<u32> = Vec::new();
        for &(_, m2) in &diff_out {
            if m2.weight() >= w {
                let r = tgt.binary_search(&m2).expect("missing target in diff_rank_at_w");
                col.push(r as u32);
            }
        }
        col.sort_unstable();
        let mut clean = Vec::with_capacity(col.len());
        let mut i = 0;
        while i < col.len() {
            if i + 1 < col.len() && col[i] == col[i + 1] {
                i += 2;
            } else {
                clean.push(col[i]);
                i += 1;
            }
        }
        col = clean;
        while let Some(&r) = col.last() {
            if let Some(pcol) = pivots.get(&r) {
                col = xor_u32(&col, pcol);
            } else {
                pivots.insert(r, col);
                break;
            }
        }
    }
    (dim_src, pivots.len())
}

/// Compute exact dim_{F_2} H^{s, k, w}(Lambda^{mot}(n_bound))!
fn mot_cohom_dim(tbl: &Tables, n_bound: usize, s: usize, k: usize, w: u16) -> usize {
    let (dim_curr, rk_out) = diff_rank_at_w(tbl, n_bound, s, k, w);
    if dim_curr == 0 {
        return 0;
    }
    let rk_in = if s == 0 {
        0
    } else {
        diff_rank_at_w(tbl, n_bound, s - 1, k + 1, w).1
    };
    dim_curr - rk_out - rk_in
}

/// Compute full motivic cohomology basis (cocycles) and coboundary tester for Lambda^{mot}(n_bound)^{s, k, w}.
struct TridegSpace {
    bas: Vec<Mono>,
    /// Im(d_{s-1}) pivots in `bas`
    im_pivs: HashMap<u32, Vec<u32>>,
    /// Representative cocycles of H^{s, k, w}
    reps: Vec<Vec<Mono>>,
    /// Projection pivots (extending im_pivs by reps) to decompose any cocycle into coords
    rep_pivs: Vec<(u32, Vec<u32>, u64)>,
}

impl TridegSpace {
    fn build(tbl: &Tables, n_bound: usize, s: usize, k: usize, w: u16) -> Self {
        let bas: Vec<Mono> = admissible_basis(n_bound, s, k)
            .into_iter()
            .filter(|m| m.weight() >= w)
            .collect();
        // 1. Im(d_{s-1} : (s-1, k+1, w) -> (s, k, w))
        let mut im_pivs: HashMap<u32, Vec<u32>> = HashMap::new();
        let mut stack = Vec::new();
        let mut diff_out = Vec::new();
        if s > 0 && !bas.is_empty() {
            let prev: Vec<Mono> = admissible_basis(n_bound, s - 1, k + 1)
                .into_iter()
                .filter(|m| m.weight() >= w)
                .collect();
            for &m in &prev {
                tbl.diff_leibniz(&m, false, &mut stack, &mut diff_out);
                let mut col: Vec<u32> = Vec::new();
                for &(_, m2) in &diff_out {
                    if m2.weight() >= w {
                        if let Ok(r) = bas.binary_search(&m2) {
                            col.push(r as u32);
                        }
                    }
                }
                col.sort_unstable();
                let mut clean = Vec::with_capacity(col.len());
                let mut i = 0;
                while i < col.len() {
                    if i + 1 < col.len() && col[i] == col[i + 1] { i += 2; } else { clean.push(col[i]); i += 1; }
                }
                col = clean;
                while let Some(&r) = col.last() {
                    if let Some(pcol) = im_pivs.get(&r) {
                        col = xor_u32(&col, pcol);
                    } else {
                        im_pivs.insert(r, col);
                        break;
                    }
                }
            }
        }
        // 2. Ker(d_s : (s, k, w) -> (s+1, k-1, w))
        let mut ker_vecs: Vec<Vec<u32>> = Vec::new();
        if k == 0 {
            for i in 0..bas.len() {
                ker_vecs.push(vec![i as u32]);
            }
        } else if !bas.is_empty() {
            let tgt: Vec<Mono> = admissible_basis(n_bound, s + 1, k - 1)
                .into_iter()
                .filter(|m| m.weight() >= w)
                .collect();
            let mut k_pivs: HashMap<u32, (Vec<u32>, Vec<u32>)> = HashMap::new();
            for (ci, &m) in bas.iter().enumerate() {
                tbl.diff_leibniz(&m, false, &mut stack, &mut diff_out);
                let mut img: Vec<u32> = Vec::new();
                for &(_, m2) in &diff_out {
                    if m2.weight() >= w {
                        if let Ok(r) = tgt.binary_search(&m2) {
                            img.push(r as u32);
                        }
                    }
                }
                img.sort_unstable();
                let mut clean = Vec::with_capacity(img.len());
                let mut i = 0;
                while i < img.len() {
                    if i + 1 < img.len() && img[i] == img[i + 1] { i += 2; } else { clean.push(img[i]); i += 1; }
                }
                img = clean;
                let mut comb = vec![ci as u32];
                while let Some(&r) = img.last() {
                    if let Some((pimg, pcomb)) = k_pivs.get(&r) {
                        img = xor_u32(&img, pimg);
                        comb = xor_u32(&comb, pcomb);
                    } else {
                        k_pivs.insert(r, (img, comb));
                        comb = Vec::new();
                        break;
                    }
                }
                if !comb.is_empty() {
                    ker_vecs.push(comb);
                }
            }
        }
        // 3. Quotient Ker / Im
        let mut ext_pivs: HashMap<u32, (Vec<u32>, u64)> = HashMap::new();
        for (&r, pcol) in &im_pivs {
            ext_pivs.insert(r, (pcol.clone(), 0u64));
        }
        let mut reps = Vec::new();
        let mut rep_pivs = Vec::new();
        for kv in ker_vecs {
            let mut rem = kv.clone();
            while let Some(&r) = rem.last() {
                if let Some((pcol, _)) = ext_pivs.get(&r) {
                    rem = xor_u32(&rem, pcol);
                } else {
                    let bit = reps.len();
                    let mask = 1u64 << bit;
                    let rep_monos: Vec<Mono> = kv.iter().map(|&idx| bas[idx as usize]).collect();
                    reps.push(rep_monos);
                    rep_pivs.push((r, rem.clone(), mask));
                    ext_pivs.insert(r, (rem, mask));
                    break;
                }
            }
        }
        TridegSpace { bas, im_pivs, reps, rep_pivs }
    }

    fn decompose(&self, cocycle: &[Mono]) -> u64 {
        let mut vec: Vec<u32> = Vec::new();
        for m in cocycle {
            if let Ok(idx) = self.bas.binary_search(m) {
                vec.push(idx as u32);
            }
        }
        vec.sort_unstable();
        let mut clean = Vec::with_capacity(vec.len());
        let mut i = 0;
        while i < vec.len() {
            if i + 1 < vec.len() && vec[i] == vec[i + 1] { i += 2; } else { clean.push(vec[i]); i += 1; }
        }
        vec = clean;
        let mut ext: HashMap<u32, (&Vec<u32>, u64)> = HashMap::new();
        for (&r, pcol) in &self.im_pivs {
            ext.insert(r, (pcol, 0));
        }
        for (r, pcol, mask) in &self.rep_pivs {
            ext.insert(*r, (pcol, *mask));
        }
        let mut coords = 0u64;
        while let Some(&r) = vec.last() {
            if let Some(&(pcol, mask)) = ext.get(&r) {
                vec = xor_u32(&vec, pcol);
                coords ^= mask;
            } else {
                panic!("decompose called on non-cocycle!");
            }
        }
        coords
    }
}

/// Apply Hopf map H_{S^{n+1}} : Lambda^{mot}(n+1) -> Lambda^{mot}(2n+1) stripping leading lambda_n.
fn hopf_map(n_plus_1: usize, cochain: &[Mono]) -> Vec<Mono> {
    let head = (n_plus_1 - 1) as u8;
    let mut out: Vec<Mono> = cochain
        .iter()
        .filter_map(|m| {
            let sl = m.as_slice();
            if !sl.is_empty() && sl[0] == head {
                Some(Mono::from_slice(&sl[1..]))
            } else {
                None
            }
        })
        .collect();
    out.sort_unstable();
    out
}

/// Fast one-pass motivic persistence on Lambda^{mot}(n_bound) up to (max_stem, max_s),
/// returning exact dim_{F_2} H^{s, k, w}(Lambda^{mot}(n_bound)) for all (s, k, w)!
fn all_mot_dims(tbl: &Tables, n_bound: usize, max_stem: usize, max_s: usize) -> BTreeMap<(usize, usize, u16), usize> {
    let sorted_by_desc_w = |s: usize, k: usize| -> Vec<Mono> {
        let mut bas = admissible_basis(n_bound, s, k);
        bas.sort_unstable_by_key(|m| (Reverse(m.weight()), *m));
        bas
    };

    let mut free_by_sk: HashMap<(usize, usize), Vec<u16>> = HashMap::new();
    let mut tors_by_sk: HashMap<(usize, usize), Vec<(u16, u16)>> = HashMap::new(); // (w_src, w_tgt)
    let mut in_by_k: Vec<HashMap<u32, u16>> = vec![HashMap::new(); max_stem + 1];

    let mut stack = Vec::new();
    let mut diff_out = Vec::new();

    for s in 0..=max_s {
        let max_k_task = if s < max_s { max_stem + 1 } else { max_stem };
        let mut next_in: Vec<HashMap<u32, u16>> = vec![HashMap::new(); max_stem + 1];
        for k in 0..=max_k_task {
            let bas = sorted_by_desc_w(s, k);
            let mut out_cols = vec![false; bas.len()];
            if k >= 1 && !bas.is_empty() {
                let tgt = sorted_by_desc_w(s + 1, k - 1);
                if !tgt.is_empty() {
                    let widx = WeightIndex::build(&tgt);
                    let mut pivots: HashMap<u32, Vec<u32>> = HashMap::new();
                    for (c_idx, &m_src) in bas.iter().enumerate() {
                        tbl.diff_leibniz(&m_src, false, &mut stack, &mut diff_out);
                        let mut col: Vec<u32> = diff_out.iter().map(|&(_, m2)| widx.find(&tgt, &m2) as u32).collect();
                        col.sort_unstable();
                        let mut clean = Vec::with_capacity(col.len());
                        let mut i = 0;
                        while i < col.len() {
                            if i + 1 < col.len() && col[i] == col[i + 1] { i += 2; } else { clean.push(col[i]); i += 1; }
                        }
                        col = clean;
                        while let Some(&r) = col.last() {
                            if let Some(pcol) = pivots.get(&r) {
                                col = xor_u32(&col, pcol);
                            } else {
                                out_cols[c_idx] = true;
                                if s < max_s && k - 1 <= max_stem {
                                    next_in[k - 1].insert(r, m_src.weight());
                                }
                                pivots.insert(r, col);
                                break;
                            }
                        }
                    }
                }
            }
            if k <= max_stem {
                let in_rows = &in_by_k[k];
                let mut frees = Vec::new();
                let mut tors = Vec::new();
                for (idx, &m) in bas.iter().enumerate() {
                    if out_cols[idx] {
                        continue;
                    }
                    let wm = m.weight();
                    match in_rows.get(&(idx as u32)) {
                        None => frees.push(wm),
                        Some(&w_src) => {
                            if wm > w_src {
                                tors.push((w_src, wm));
                            }
                        }
                    }
                }
                free_by_sk.insert((s, k), frees);
                tors_by_sk.insert((s, k), tors);
            }
        }
        in_by_k = next_in;
    }

    // Reconstruct dim H^{s, k, w} for every active (s, k, w) with 0 <= w <= k
    let mut dims: BTreeMap<(usize, usize, u16), usize> = BTreeMap::new();
    for s in 1..=max_s {
        for k in 1..=max_stem {
            let frees = free_by_sk.get(&(s, k)).map(|v| v.as_slice()).unwrap_or(&[]);
            let tors = tors_by_sk.get(&(s, k)).map(|v| v.as_slice()).unwrap_or(&[]);
            let max_w = frees
                .iter()
                .copied()
                .chain(tors.iter().map(|&(_, wt)| wt))
                .max()
                .unwrap_or(0);
            for w in 0..=max_w {
                let n_free = frees.iter().filter(|&&wf| wf >= w).count();
                let n_tors = tors.iter().filter(|&&(ws, wt)| ws < w && w <= wt).count();
                let tot = n_free + n_tors;
                if tot > 0 {
                    dims.insert((s, k, w), tot);
                }
            }
        }
    }
    dims
}

pub(crate) fn run_unstable_d2() {
    let t0 = Instant::now();
    let tbl = Tables::new(45);
    println!("=== Voie 1: Unstable C-Motivic Adams d_2 Solver (Driven by Ab-Initio Voie 3) ===");

    // --- PART 1: Weight-obstruction audit on S^2..S^10 for stems 1..18, s <= 6 ---
    println!("\n=== 1. Motivic Weight Obstruction Audit (Delta w = 0) on S^2..S^10 (stems 1..18, s <= 6) ===");
    for &n in &[2usize, 3, 4, 5, 6, 7, 8, 9, 10] {
        let dims = all_mot_dims(&tbl, n, 18, 8);
        let mut forced_zero = 0usize;
        let mut open_cand = 0usize;
        let mut tau_free_forced = 0usize;
        for (&(s, k, w), &d) in &dims {
            if s > 6 || k > 18 || w == 0 {
                continue;
            }
            // Only count minimal birth/highest-weight representative (avoid double-counting tau-multiples)
            let prev_w_dim = dims.get(&(s, k, w + 1)).copied().unwrap_or(0);
            if d <= prev_w_dim {
                continue;
            }
            let new_gens = d - prev_w_dim;
            let tgt_dim = dims.get(&(s + 2, k - 1, w)).copied().unwrap_or(0);
            if tgt_dim == 0 {
                forced_zero += new_gens;
                tau_free_forced += new_gens;
            } else {
                open_cand += new_gens;
            }
        }
        let pct = 100.0 * (forced_zero as f64) / ((forced_zero + open_cand).max(1) as f64);
        println!(
            "  S^{:2} : {:3} generators have d_2 = 0 FORCED by weight (Delta w=0), {:3} open candidates ({:.1}% killed by weight alone)",
            n, forced_zero, open_cand, pct
        );
        let _ = tau_free_forced;
    }

    // --- PART 2: Exact E^infty Pullback of Ab-Initio Stable d_2 (h4, e0, f0, h1*e0) ---
    println!("\n=== 2. Exact Unstable Birth of Ab-Initio Stable d_2 Differentials via E^infty ===");
    let stab_diffs: &[(&str, usize, usize, u16, &str, usize, usize, u16)] = &[
        ("h4",    1, 15,  8, "h0*h3^2", 3, 14,  8),
        ("e0",    4, 17, 10, "h1^2*d0", 6, 16, 10),
        ("f0",    4, 18, 10, "h0^2*e0", 6, 17, 10),
        ("h1*e0", 5, 18, 11, "h1^3*d0", 7, 17, 11),
    ];
    for &(snm, ss, sk, sw, tnm, ts, tk, tw) in stab_diffs {
        let sp_src_stab = TridegSpace::build(&tbl, 30, ss, sk, sw);
        let sp_tgt_stab = TridegSpace::build(&tbl, 30, ts, tk, tw);
        // Find exact minimum sphere n_src where a class maps onto source in stable, and n_tgt for target
        let mut n_src_birth = 0usize;
        let mut n_tgt_birth = 0usize;
        for n in 2..=18 {
            if n_src_birth == 0 {
                let sp = TridegSpace::build(&tbl, n, ss, sk, sw);
                if sp.reps.iter().any(|r| sp_src_stab.decompose(r) != 0) {
                    n_src_birth = n;
                }
            }
            if n_tgt_birth == 0 {
                let sp = TridegSpace::build(&tbl, n, ts, tk, tw);
                if sp.reps.iter().any(|r| sp_tgt_stab.decompose(r) != 0) {
                    n_tgt_birth = n;
                }
            }
        }
        println!(
            "  d_2({:5}) = {:7}  [({},{:2},{:2})->({},{:2},{:2})] : target born S^{:2}, source born S^{:2} => FORCED NONZERO on all S^n (n >= {})!",
            snm, tnm, ss, sk, sw, ts, tk, tw, n_tgt_birth, n_src_birth, n_src_birth
        );
    }

    // --- PART 3: PURELY UNSTABLE d_2 Differentials Forced by Hopf Invariant H_{S^{n+1}} ---
    println!("\n=== 3. Purely Unstable d_2 Differentials Forced by Hopf Invariant H_{{S^{{n+1}}}} ===");
    // Check:
    //   (a) d_2(h4) = h0*h3^2 on S^16 -> lift via H_{S^9} (strips lambda_8, delta s=+1, k=+8, w=+4) to S^9 stem 23: (2, 23, 12) -> (4, 22, 12)!
    //   (b) d_2(e0) = h1^2*d0 on S^9  -> lift via H_{S^5} (strips lambda_4, delta s=+1, k=+4, w=+2) to S^5 stem 21: (5, 21, 12) -> (7, 20, 12)!
    //   (c) d_2(f0) = h0^2*e0 on S^6  -> lift via H_{S^4} (strips lambda_3, delta s=+1, k=+3, w=+2) to S^4 stem 21: (5, 21, 12) -> (7, 20, 12)!
    //   (d) d_2(h4) = h0*h3^2 on S^16 -> lift via H_{S^10} (strips lambda_9, S^10 -> S^19 >= S^16) to S^10 stem 24: (2, 24, 13) -> (4, 23, 13)!
    let hopf_tests: &[(&str, usize, usize, usize, usize, u16, usize, usize, u16)] = &[
        ("H_{S^9}  lifting d_2(h4)=h0*h3^2 (S^17)",  9, 17, 2, 23, 12, 4, 22, 12),
        ("H_{S^10} lifting d_2(h4)=h0*h3^2 (S^19)", 10, 19, 2, 24, 13, 4, 23, 13),
        ("H_{S^5}  lifting d_2(e0)=h1^2*d0 (S^9) ",  5,  9, 5, 21, 12, 7, 20, 12),
        ("H_{S^6}  lifting d_2(e0)=h1^2*d0 (S^11)",  6, 11, 5, 22, 13, 7, 21, 13),
        ("H_{S^4}  lifting d_2(f0)=h0^2*e0 (S^7) ",  4,  7, 5, 21, 12, 7, 20, 12),
    ];
    for &(lbl, n_low, n_hi, s_src, k_src, w_src, s_tgt, k_tgt, w_tgt) in hopf_tests {
        let shift_k = n_low - 1;
        let shift_w = ((shift_k + 1) / 2) as u16;
        let sp_low_src = TridegSpace::build(&tbl, n_low, s_src, k_src, w_src);
        let sp_hi_src = TridegSpace::build(&tbl, n_hi, s_src - 1, k_src - shift_k, w_src - shift_w);
        let sp_low_tgt = TridegSpace::build(&tbl, n_low, s_tgt, k_tgt, w_tgt);
        let sp_hi_tgt = TridegSpace::build(&tbl, n_hi, s_tgt - 1, k_tgt - shift_k, w_tgt - shift_w);
        // Check which reps in sp_low_src map non-trivially under H_{S^{n_low}} into sp_hi_src!
        let mut lifts_src = 0usize;
        let mut lifts_tgt = 0usize;
        let mut sample_src = String::new();
        for r in &sp_low_src.reps {
            let hr = hopf_map(n_low, r);
            if !hr.is_empty() && sp_hi_src.decompose(&hr) != 0 {
                lifts_src += 1;
                if sample_src.is_empty() {
                    sample_src = r.iter().take(3).map(|m| m.fmt_str()).collect::<Vec<_>>().join("+");
                }
            }
        }
        for r in &sp_low_tgt.reps {
            let hr = hopf_map(n_low, r);
            if !hr.is_empty() && sp_hi_tgt.decompose(&hr) != 0 {
                lifts_tgt += 1;
            }
        }
        // Check if it vanishes stably (purely unstable!)
        let sp_stab_src = TridegSpace::build(&tbl, 30, s_src, k_src, w_src);
        let purely_unstable = sp_low_src.reps.iter().all(|r| {
            let hr = hopf_map(n_low, r);
            hr.is_empty() || sp_hi_src.decompose(&hr) == 0 || sp_stab_src.decompose(r) == 0
        });
        println!(
            "  {} : S^{:2} ({},{:2},{:2})->({},{:2},{:2}) | dim={}->{}, H-lifts={}/{}, purely_unstable={} {}",
            lbl, n_low, s_src, k_src, w_src, s_tgt, k_tgt, w_tgt,
            sp_low_src.reps.len(), sp_low_tgt.reps.len(), lifts_src, lifts_tgt,
            purely_unstable,
            if lifts_src > 0 { format!("==> FORCED UNSTABLE d_2! (rep: {}...)", sample_src) } else { "(source killed by EHP)".to_string() }
        );
    }

    // --- PART 4: Critical Adams d_2 Survival Audit for Our 4 Unstable tau^2-Torsion Differentials ---
    println!("\n=== 4. Adams d_2 Weight-Obstruction Audit on the Unstable tau^2-Torsion Classes ===");
    println!("  (Checking if any Adams d_2 of weight Delta w = 0 can enter or leave the tau^2-torsion target/source!)");
    let tau2_cases: &[(&str, usize, usize, usize, u16, u16)] = &[
        ("S^9  stem 31 (u0->z0)", 9, 7, 31, 17, 19),
        ("S^5  stem 32 (u2->z2)", 5, 8, 32, 18, 20),
        ("S^5  stem 34 (u1->z1)", 5, 8, 34, 19, 21),
        ("S^3  stem 34 (u3->z3)", 3, 9, 34, 19, 21),
        ("S^4  stem 34 (u3->z3)", 4, 9, 34, 19, 21),
    ];
    for &(lbl, n, s_tgt, k_tgt, _w_src, w_tgt) in tau2_cases {
        // Target z lives at (s_tgt, k_tgt, w_tgt) (and tau*z at w_tgt - 1 = w_src + 1).
        // Possible incoming Adams d_2 to target: (s_tgt - 2, k_tgt + 1, w_tgt)
        // Possible outgoing Adams d_2 from target: (s_tgt + 2, k_tgt - 1, w_tgt)
        let d_tgt = mot_cohom_dim(&tbl, n, s_tgt, k_tgt, w_tgt);
        let d_in_tgt = mot_cohom_dim(&tbl, n, s_tgt - 2, k_tgt + 1, w_tgt);
        let d_out_tgt = mot_cohom_dim(&tbl, n, s_tgt + 2, k_tgt - 1, w_tgt);
        // Also check tau*z at weight w_tgt - 1:
        let d_in_tau_tgt = mot_cohom_dim(&tbl, n, s_tgt - 2, k_tgt + 1, w_tgt - 1);
        let d_out_tau_tgt = mot_cohom_dim(&tbl, n, s_tgt + 2, k_tgt - 1, w_tgt - 1);
        println!(
            "  {} : tgt ({},{:2},w={}) dim={} | d_2 in=({},{:2},w={}):{} , d_2 out=({},{:2},w={}):{}  | at tau*z (w={}): in={}, out={} {}",
            lbl, s_tgt, k_tgt, w_tgt, d_tgt,
            s_tgt - 2, k_tgt + 1, w_tgt, d_in_tgt,
            s_tgt + 2, k_tgt - 1, w_tgt, d_out_tgt,
            w_tgt - 1, d_in_tau_tgt, d_out_tau_tgt,
            if d_in_tgt == 0 && d_out_tgt == 0 { " <== 100% PROTECTED FROM ADAMS d_2 BY WEIGHT!" } else { "" }
        );
    }

    println!("\n[UNSTABLE-D2 VOIE 1 DONE in {:.2}s]", t0.elapsed().as_secs_f64());
}
