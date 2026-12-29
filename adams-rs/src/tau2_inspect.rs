// Exact cocycle & EHP cascade inspector for unstable C-motivic tau^2-torsion (d_2^tau)
// Extracts exact cochain witnesses u in Lambda^{mot}(n)^{s-1, k+1} with d(u) = tau^2 * z + O(tau^3),
// verifies exact cochain identities (u_1 = lambda_3 * u_0, u_3 = lambda_2 * u_2, H_{S^9}(u_stab) vs u_2),
// and pinpoints the exact EHP extinction mechanisms on S^5, S^6, S^10!

use std::cmp::Reverse;
use std::collections::HashMap;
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

/// Multiply a single generator lambda_g on the left of a cochain (list of Monos) in Lambda^{mot},
/// keeping ALL terms (ignoring tau exponent since we track exact monomials; weight determines tau power!).
fn left_mul_gen(tbl: &Tables, g: u8, cochain: &[Mono]) -> Vec<Mono> {
    let mut acc: Vec<Mono> = Vec::new();
    let mut stack = Vec::new();
    let mut tmp_out = Vec::new();
    for &m in cochain {
        let sl = m.as_slice();
        let mut word = [0u8; 20];
        word[0] = g;
        word[1..=sl.len()].copy_from_slice(sl);
        tmp_out.clear();
        tbl.reduce_into(&word[..sl.len() + 1], 0, 0, false, &mut stack, &mut tmp_out);
        for &(_, m2) in &tmp_out {
            acc.push(m2);
        }
    }
    acc.sort_unstable();
    let mut out = Vec::with_capacity(acc.len());
    let mut i = 0;
    while i < acc.len() {
        if i + 1 < acc.len() && acc[i] == acc[i + 1] {
            i += 2;
        } else {
            out.push(acc[i]);
            i += 1;
        }
    }
    out
}

/// Apply Hopf invariant H_{n}: keep only monomials starting with lambda_{n-1} and strip that first entry.
fn hopf_strip(n_sphere: usize, cochain: &[Mono]) -> Vec<Mono> {
    let head = (n_sphere - 1) as u8;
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

/// Differential d of a cochain in Lambda^{mot} (exact mod 2).
fn diff_cochain(tbl: &Tables, cochain: &[Mono]) -> Vec<Mono> {
    let mut acc = Vec::new();
    let mut stack = Vec::new();
    let mut out_tmp = Vec::new();
    for &m in cochain {
        tbl.diff_leibniz(&m, false, &mut stack, &mut out_tmp);
        for &(_, m2) in &out_tmp {
            acc.push(m2);
        }
    }
    acc.sort_unstable();
    let mut clean = Vec::with_capacity(acc.len());
    let mut i = 0;
    while i < acc.len() {
        if i + 1 < acc.len() && acc[i] == acc[i + 1] {
            i += 2;
        } else {
            clean.push(acc[i]);
            i += 1;
        }
    }
    clean
}

struct Witness {
    m_src: Mono,
    m_tgt: Mono,
    w_src: u16,
    w_tgt: u16,
    u_monos: Vec<Mono>,
    du_monos: Vec<Mono>,
}

/// Extract higher tau-Bockstein witnesses (r >= 2) on Lambda^{mot}(n_bound) for (s_tgt-1, k_tgt+1) -> (s_tgt, k_tgt).
fn extract_witnesses(
    tbl: &Tables,
    n_bound: usize,
    s_tgt: usize,
    k_tgt: usize,
) -> (Vec<Witness>, HashMap<Mono, (Mono, u16, u16)>) {
    let s_src = s_tgt - 1;
    let k_src = k_tgt + 1;

    let mut bas = admissible_basis(n_bound, s_src, k_src);
    bas.sort_unstable_by_key(|m| (Reverse(m.weight()), *m));
    let mut tgt = admissible_basis(n_bound, s_tgt, k_tgt);
    tgt.sort_unstable_by_key(|m| (Reverse(m.weight()), *m));
    let widx = WeightIndex::build(&tgt);

    let mut pivots: HashMap<u32, (u32, Vec<u32>, Vec<u32>)> = HashMap::new();
    let mut stack = Vec::new();
    let mut diff_out = Vec::new();
    let mut witnesses = Vec::new();
    let mut tgt_pivot_map: HashMap<Mono, (Mono, u16, u16)> = HashMap::new();

    for (c_idx, &m_src) in bas.iter().enumerate() {
        tbl.diff_leibniz(&m_src, false, &mut stack, &mut diff_out);
        let mut col: Vec<u32> = diff_out.iter().map(|&(_, m2)| widx.find(&tgt, &m2) as u32).collect();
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
        let mut src_comb: Vec<u32> = vec![c_idx as u32];

        while let Some(&r) = col.last() {
            if let Some((_, pcol, psrc)) = pivots.get(&r) {
                col = xor_u32(&col, pcol);
                src_comb = xor_u32(&src_comb, psrc);
            } else {
                let w_src = m_src.weight();
                let m_tgt = tgt[r as usize];
                let w_tgt = m_tgt.weight();
                tgt_pivot_map.insert(m_tgt, (m_src, w_src, w_tgt));
                if w_tgt >= w_src + 2 {
                    let mut u_monos: Vec<Mono> = src_comb.iter().map(|&ci| bas[ci as usize]).collect();
                    u_monos.sort_unstable();
                    let mut du_monos: Vec<Mono> = col.iter().map(|&ri| tgt[ri as usize]).collect();
                    du_monos.sort_unstable();
                    witnesses.push(Witness { m_src, m_tgt, w_src, w_tgt, u_monos, du_monos });
                }
                pivots.insert(r, (c_idx as u32, col, src_comb));
                break;
            }
        }
    }
    (witnesses, tgt_pivot_map)
}

pub(crate) fn run_tau2_inspect() {
    let t0 = Instant::now();
    let tbl = Tables::new(45);
    println!("=== Exact Theorem Verification: Unstable Motivic tau^2-Torsion Cascade ===");

    // Extract all 5 witnesses
    let (w_s9_31, _) = extract_witnesses(&tbl, 9, 7, 31);
    let (w_s5_34, _) = extract_witnesses(&tbl, 5, 8, 34);
    let (w_s5_32, _) = extract_witnesses(&tbl, 5, 8, 32);
    let (w_s3_34, _) = extract_witnesses(&tbl, 3, 9, 34);
    let (w_s9_40, _) = extract_witnesses(&tbl, 9, 9, 40);

    let u0 = &w_s9_31[0];
    let u1 = &w_s5_34[0];
    let u2 = &w_s5_32[0];
    let u3 = &w_s3_34[0];
    let ustab = &w_s9_40[0];

    // 1. Check Family A: u1 == lambda_3 * u0 and z1 == lambda_3 * z0 !
    let l3_u0 = left_mul_gen(&tbl, 3, &u0.u_monos);
    let l3_z0 = left_mul_gen(&tbl, 3, &u0.du_monos);
    println!("\n[FAMILY A: S^9 stem 31 <-> S^5 stem 34]");
    println!("  u0 (S^9, 31): {} terms, w={}->{}, pivot {} -> {}",
        u0.u_monos.len(), u0.w_src, u0.w_tgt, u0.m_src.fmt_str(), u0.m_tgt.fmt_str());
    println!("  u1 (S^5, 34): {} terms, w={}->{}, pivot {} -> {}",
        u1.u_monos.len(), u1.w_src, u1.w_tgt, u1.m_src.fmt_str(), u1.m_tgt.fmt_str());
    println!("  EXACT IDENTITY lambda_3 * u0 == u1 ? {}  (len {} vs {})",
        l3_u0 == u1.u_monos, l3_u0.len(), u1.u_monos.len());
    println!("  EXACT IDENTITY lambda_3 * z0 == z1 ? {}  (len {} vs {})",
        l3_z0 == u1.du_monos, l3_z0.len(), u1.du_monos.len());
    println!("  Check d(lambda_3 * u0) == lambda_3 * z0 ? {}",
        diff_cochain(&tbl, &l3_u0) == l3_z0);
    // Max sphere of u0 and z0, and check lambda_3 * Lambda(9) -> Lambda(5)
    let max_sph_u0 = u0.u_monos.iter().map(|m| m.first_sphere()).max().unwrap();
    let max_sph_l3u0 = l3_u0.iter().map(|m| m.first_sphere()).max().unwrap();
    println!("  Spheres: u0 lives on S^{} -> lambda_3 * u0 lands strictly in Lambda^{{mot}}({})!", max_sph_u0, max_sph_l3u0);

    // 2. Check Family B1: u3 == lambda_2 * u2 and z3 == lambda_2 * z2 (and d(lambda_2) * u2 == 0!)
    let l2_u2 = left_mul_gen(&tbl, 2, &u2.u_monos);
    let l2_z2 = left_mul_gen(&tbl, 2, &u2.du_monos);
    let l0_u2 = left_mul_gen(&tbl, 0, &u2.u_monos);
    let l1l0_u2 = left_mul_gen(&tbl, 1, &l0_u2);
    let h_u3 = hopf_strip(3, &u3.u_monos);
    let h_z3 = hopf_strip(3, &u3.du_monos);
    println!("\n[FAMILY B1: S^5 stem 32 <-> S^3/S^4 stem 34]");
    println!("  u2 (S^5, 32): {} terms, w={}->{}, pivot {} -> {}",
        u2.u_monos.len(), u2.w_src, u2.w_tgt, u2.m_src.fmt_str(), u2.m_tgt.fmt_str());
    println!("  u3 (S^3, 34): {} terms, w={}->{}, pivot {} -> {}",
        u3.u_monos.len(), u3.w_src, u3.w_tgt, u3.m_src.fmt_str(), u3.m_tgt.fmt_str());
    println!("  EXACT IDENTITY lambda_2 * u2 == u3 ? {}  (len {} vs {})",
        l2_u2 == u3.u_monos, l2_u2.len(), u3.u_monos.len());
    println!("  EXACT IDENTITY lambda_2 * z2 == z3 ? {}  (len {} vs {})",
        l2_z2 == u3.du_monos, l2_z2.len(), u3.du_monos.len());
    println!("  EXACT HOPF MAP H_{{S^3}}(u3) == u2  ? {}", h_u3 == u2.u_monos);
    println!("  EXACT HOPF MAP H_{{S^3}}(z3) == z2  ? {}", h_z3 == u2.du_monos);
    println!("  OBSTRUCTION d(lambda_2) * u2 = lambda_1 * lambda_0 * u2 has {} terms (0 => exact cocycle lift!)",
        l1l0_u2.len());
    println!("  Check d(lambda_2 * u2) == lambda_2 * z2 ? {}",
        diff_cochain(&tbl, &l2_u2) == l2_z2);

    // 3. Check Family B2: Hopf invariant H_{S^9}(u_stab) vs u2 !
    let h9_ustab = hopf_strip(9, &ustab.u_monos);
    let d_h9_ustab = diff_cochain(&tbl, &h9_ustab);
    println!("\n[FAMILY B2: S^9 stem 40 (stable birth) --H_{{S^9}}--> S^5 stem 32]");
    println!("  u_stab (S^9, 40): {} terms, w={}->{}, pivot {} -> {}",
        ustab.u_monos.len(), ustab.w_src, ustab.w_tgt, ustab.m_src.fmt_str(), ustab.m_tgt.fmt_str());
    println!("  H_{{S^9}}(u_stab) [terms starting with lambda_8] has {} terms (vs u2: {} terms)",
        h9_ustab.len(), u2.u_monos.len());
    let min_w_h9 = h9_ustab.iter().map(|m| m.weight()).min().unwrap_or(0);
    let lead_h9: Vec<Mono> = h9_ustab.iter().copied().filter(|m| m.weight() == min_w_h9).collect();
    println!("  H_{{S^9}}(u_stab) min weight = {} ({} lead terms):", min_w_h9, lead_h9.len());
    for m in &lead_h9 {
        println!("    lead H_{{S^9}}(u_stab): {}@S^{} (w={})", m.fmt_str(), m.first_sphere(), m.weight());
    }
    println!("  EXACT EQUALITY H_{{S^9}}(u_stab) == u2 ? {}", h9_ustab == u2.u_monos);
    println!("  Symmetric diff |H_{{S^9}}(u_stab) XOR u2| = {} terms",
        {
            let mut x = h9_ustab.clone();
            x.extend_from_slice(&u2.u_monos);
            x.sort_unstable();
            let mut cnt = 0usize;
            let mut i = 0;
            while i < x.len() {
                if i + 1 < x.len() && x[i] == x[i + 1] { i += 2; } else { cnt += 1; i += 1; }
            }
            cnt
        });
    let min_w_dh9 = d_h9_ustab.iter().map(|m| m.weight()).min().unwrap_or(0);
    println!("  d(H_{{S^9}}(u_stab)) has {} terms, min weight = {} (u2 had d(u2) min weight = {})",
        d_h9_ustab.len(), min_w_dh9, u2.w_tgt);

    // 4. Extinction analysis: what kills each target pivot on S^{n+1} (S^10 for u0, S^6 for u1 & u2, S^5 for u3)?
    println!("\n[EXTINCTION MECHANISM ON S^{{n+1}} (WHY EACH UNSTABLE d_2^tau DIES!)]");
    for &(lbl, n_kill, s_t, k_t, tgt_mono) in &[
        ("u0 (S^9->S^10, stem 31)", 10usize, 7usize, 31usize, u0.m_tgt),
        ("u1 (S^5->S^6,  stem 34)", 6, 8, 34, u1.m_tgt),
        ("u2 (S^5->S^6,  stem 32)", 6, 8, 32, u2.m_tgt),
        ("u3 (S^4->S^5,  stem 34)", 5, 9, 34, u3.m_tgt),
    ] {
        let (_, pmap) = extract_witnesses(&tbl, n_kill, s_t, k_t);
        if let Some(&(killer, wk, wt)) = pmap.get(&tgt_mono) {
            println!("  {}: target {} (w={}) is NOW killed by {}@S^{} (w={}, r=d_{}^tau!)",
                lbl, tgt_mono.fmt_str(), wt, killer.fmt_str(), killer.first_sphere(), wk, wt - wk);
        } else {
            println!("  {}: target {} is NO LONGER a pivot on S^{}!", lbl, tgt_mono.fmt_str(), n_kill);
        }
    }

    // 5. Inspect relation between u0 (42 terms, S^9, 31) and u2 (43 terms, S^5, 32)
    println!("\n[RELATION BETWEEN THE TWO ROOTS u0 (S^9, 31) AND u2 (S^5, 32)]");
    println!("  Does u0 contain terms with lambda_8 (S^9)? {}",
        u0.u_monos.iter().filter(|m| m.first_sphere() == 9).count());
    let h9_u0 = hopf_strip(9, &u0.u_monos);
    for m in h9_u0.iter().take(10) {
        println!("    H_{{S^9}}(u0) term: {}@S^{} (w={})", m.fmt_str(), m.first_sphere(), m.weight());
    }
    let h5_u2 = hopf_strip(5, &u2.u_monos);
    println!("  H_{{S^5}}(u2) [terms starting with lambda_4] has {} terms:", h5_u2.len());
    for m in h5_u2.iter().take(10) {
        println!("    H_{{S^5}}(u2) term: {}@S^{} (w={})", m.fmt_str(), m.first_sphere(), m.weight());
    }

    println!("\n[TAU2-CASCADE VERIFICATION DONE in {:.2}s]", t0.elapsed().as_secs_f64());
}
