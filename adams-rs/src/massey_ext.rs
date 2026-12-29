// Extended C-Motivic & Unstable Massey Products (Triple & Fourfold),
// Motivic E_2 -> E_3 -> E_4 -> E_infty Solver (Weight + Leibniz + Moss),
// and Unstable Composition Theorem in Lambda^{mot}(n)!

use std::collections::HashMap;
use std::time::Instant;

use crate::{
    admissible_basis, fmt_cochain, mod_subspace, reduce_f2_masks, xor_sorted_mono, Mono,
    MotivicAlgebra, Registry, Tables,
};

/// Solve M * x = rhs over F_2 where M has `n_vars` <= 64 columns.
/// Returns (Option<x0>, kernel_basis) where x0 is a particular solution and kernel_basis spans ker(M).
pub fn solve_f2_system(rows: &[u64], rhs: &[bool], n_vars: usize) -> (Option<u64>, Vec<u64>) {
    assert_eq!(rows.len(), rhs.len());
    assert!(n_vars <= 63);
    // Gaussian elimination with column pivots
    let mut piv_col: Vec<usize> = Vec::new();
    let mut ech_rows: Vec<(u64, bool)> = Vec::new();

    for (&r0, &b0) in rows.iter().zip(rhs.iter()) {
        let mut r = r0;
        let mut b = b0;
        for (idx, &pc) in piv_col.iter().enumerate() {
            if (r >> pc) & 1 == 1 {
                r ^= ech_rows[idx].0;
                b ^= ech_rows[idx].1;
            }
        }
        if r == 0 {
            if b {
                return (None, Vec::new());
            }
        } else {
            let pc = r.trailing_zeros() as usize;
            // Back-eliminate existing rows so reduced row echelon form (RREF)!
            for (er, eb) in ech_rows.iter_mut() {
                if (*er >> pc) & 1 == 1 {
                    *er ^= r;
                    *eb ^= b;
                }
            }
            piv_col.push(pc);
            ech_rows.push((r, b));
        }
    }

    let mut is_piv = vec![false; n_vars];
    for &pc in &piv_col {
        is_piv[pc] = true;
    }

    // Particular solution: free vars = 0, pivot var pc = eb
    let mut x0: u64 = 0;
    for (idx, &pc) in piv_col.iter().enumerate() {
        if ech_rows[idx].1 {
            x0 |= 1u64 << pc;
        }
    }

    // Kernel basis: one vector per free variable f
    let mut ker: Vec<u64> = Vec::new();
    for f in 0..n_vars {
        if !is_piv[f] {
            let mut kv: u64 = 1u64 << f;
            for (idx, &pc) in piv_col.iter().enumerate() {
                if (ech_rows[idx].0 >> f) & 1 == 1 {
                    kv |= 1u64 << pc;
                }
            }
            ker.push(kv);
        }
    }
    (Some(x0), ker)
}

/// Result of an exact fourfold Massey product <a, b, c, d> in Lambda^{mot}.
pub struct QuadMasseyResult {
    pub val: u64,
    pub ind_lin: Vec<u64>,
    pub all_vals_mod_ind: Vec<u64>,
    pub strict_nonzero: bool,
    pub u: Vec<Mono>,
    pub v: Vec<Mono>,
    pub w: Vec<Mono>,
    pub x: Vec<Mono>,
    pub y: Vec<Mono>,
    pub z: Vec<Mono>,
}

/// Compute exact fourfold Massey product <a, b, c, d> in Lambda^{mot},
/// automatically solving the coupled F_2 defining-system equations for (alpha, beta, gamma)
/// to simultaneously kill <a,b,c> and <b,c,d>, verifying d(x)=uc+av, d(y)=vd+bw, d(z)=0,
/// and checking both linear indeterminacy and defining-system variations!
pub fn massey_quad(
    alg: &mut MotivicAlgebra,
    a: ((usize, usize, u16), &[Mono]),
    b: ((usize, usize, u16), &[Mono]),
    c: ((usize, usize, u16), &[Mono]),
    d: ((usize, usize, u16), &[Mono]),
) -> Option<QuadMasseyResult> {
    let ((sa, ka, wa), ca) = a;
    let ((sb, kb, wb), cb) = b;
    let ((sc, kc, wc), cc) = c;
    let ((sd, kd, wd), cd) = d;

    // Step 1: pairwise coboundaries u0, v0, w0
    let ab = alg.mul_cochains(ca, cb);
    let u0 = alg.find_coboundary(sa + sb, ka + kb, wa + wb, &ab)?;
    let bc = alg.mul_cochains(cb, cc);
    let v0 = alg.find_coboundary(sb + sc, kb + kc, wb + wc, &bc)?;
    let cd_prod = alg.mul_cochains(cc, cd);
    let w0 = alg.find_coboundary(sc + sd, kc + kd, wc + wd, &cd_prod)?;

    // Tridegrees of u, v, w, x, y, z
    let (su, ku, wu) = (sa + sb - 1, ka + kb + 1, wa + wb);
    let (sv, kv, wv) = (sb + sc - 1, kb + kc + 1, wb + wc);
    let (sw, kw, ww) = (sc + sd - 1, kc + kd + 1, wc + wd);

    let (s_abc, k_abc, w_abc) = (sa + sb + sc - 1, ka + kb + kc + 1, wa + wb + wc);
    let (s_bcd, k_bcd, w_bcd) = (sb + sc + sd - 1, kb + kc + kd + 1, wb + wc + wd);
    let (st, kt, wt) = (sa + sb + sc + sd - 2, ka + kb + kc + kd + 2, wa + wb + wc + wd);

    // Step 2: initial triple obstructions o1 = [u0*c + a*v0], o2 = [v0*d + b*w0]
    let z1_0 = xor_sorted_mono(&alg.mul_cochains(&u0, cc), &alg.mul_cochains(ca, &v0));
    let z2_0 = xor_sorted_mono(&alg.mul_cochains(&v0, cd), &alg.mul_cochains(cb, &w0));
    let o1 = alg.decompose_cocycle(s_abc, k_abc, w_abc, &z1_0);
    let o2 = alg.decompose_cocycle(s_bcd, k_bcd, w_bcd, &z2_0);

    let reps_u = alg.cohom_reps(su, ku, wu);
    let reps_v = alg.cohom_reps(sv, kv, wv);
    let reps_w = alg.cohom_reps(sw, kw, ww);
    let (nu, nv, nw) = (reps_u.len(), reps_v.len(), reps_w.len());
    let n_vars = nu + nv + nw;
    if n_vars > 60 {
        return None;
    }

    let dim1 = alg.cohom_dim(s_abc, k_abc, w_abc);
    let dim2 = alg.cohom_dim(s_bcd, k_bcd, w_bcd);

    // Effects of shifting u by reps_u[i], v by reps_v[j], w by reps_w[l]
    let mut eff_u_1 = Vec::with_capacity(nu);
    for ru in &reps_u {
        let p = alg.mul_cochains(ru, cc);
        eff_u_1.push(alg.decompose_cocycle(s_abc, k_abc, w_abc, &p));
    }
    let mut eff_v_1 = Vec::with_capacity(nv);
    let mut eff_v_2 = Vec::with_capacity(nv);
    for rv in &reps_v {
        let p1 = alg.mul_cochains(ca, rv);
        eff_v_1.push(alg.decompose_cocycle(s_abc, k_abc, w_abc, &p1));
        let p2 = alg.mul_cochains(rv, cd);
        eff_v_2.push(alg.decompose_cocycle(s_bcd, k_bcd, w_bcd, &p2));
    }
    let mut eff_w_2 = Vec::with_capacity(nw);
    for rw in &reps_w {
        let p = alg.mul_cochains(cb, rw);
        eff_w_2.push(alg.decompose_cocycle(s_bcd, k_bcd, w_bcd, &p));
    }

    // Build coupled F_2 system
    let mut sys_rows: Vec<u64> = Vec::new();
    let mut sys_rhs: Vec<bool> = Vec::new();
    for bit in 0..dim1 {
        let mut row: u64 = 0;
        for i in 0..nu {
            if (eff_u_1[i] >> bit) & 1 == 1 {
                row |= 1u64 << i;
            }
        }
        for j in 0..nv {
            if (eff_v_1[j] >> bit) & 1 == 1 {
                row |= 1u64 << (nu + j);
            }
        }
        sys_rows.push(row);
        sys_rhs.push(((o1 >> bit) & 1) == 1);
    }
    for bit in 0..dim2 {
        let mut row: u64 = 0;
        for j in 0..nv {
            if (eff_v_2[j] >> bit) & 1 == 1 {
                row |= 1u64 << (nu + j);
            }
        }
        for l in 0..nw {
            if (eff_w_2[l] >> bit) & 1 == 1 {
                row |= 1u64 << (nu + nv + l);
            }
        }
        sys_rows.push(row);
        sys_rhs.push(((o2 >> bit) & 1) == 1);
    }

    let (sol_opt, ker) = solve_f2_system(&sys_rows, &sys_rhs, n_vars);
    let sol0 = sol_opt?;

    // Helper: evaluate defining system at solution mask `mask`
    let eval_at = |alg: &mut MotivicAlgebra, mask: u64| -> (Vec<Mono>, Vec<Mono>, Vec<Mono>, Vec<Mono>, Vec<Mono>, Vec<Mono>, u64) {
        let mut u = u0.clone();
        let mut v = v0.clone();
        let mut w = w0.clone();
        for i in 0..nu {
            if (mask >> i) & 1 == 1 {
                u = xor_sorted_mono(&u, &reps_u[i]);
            }
        }
        for j in 0..nv {
            if (mask >> (nu + j)) & 1 == 1 {
                v = xor_sorted_mono(&v, &reps_v[j]);
            }
        }
        for l in 0..nw {
            if (mask >> (nu + nv + l)) & 1 == 1 {
                w = xor_sorted_mono(&w, &reps_w[l]);
            }
        }
        let rhs_x = xor_sorted_mono(&alg.mul_cochains(&u, cc), &alg.mul_cochains(ca, &v));
        let rhs_y = xor_sorted_mono(&alg.mul_cochains(&v, cd), &alg.mul_cochains(cb, &w));
        let x = alg.find_coboundary(s_abc, k_abc, w_abc, &rhs_x).expect("quad: rhs_x not coboundary!");
        let y = alg.find_coboundary(s_bcd, k_bcd, w_bcd, &rhs_y).expect("quad: rhs_y not coboundary!");
        let xd = alg.mul_cochains(&x, cd);
        let uw = alg.mul_cochains(&u, &w);
        let ay = alg.mul_cochains(ca, &y);
        let z = xor_sorted_mono(&xor_sorted_mono(&xd, &uw), &ay);
        assert!(alg.diff_cochain(&z).is_empty(), "Fourfold Massey cocycle d(xd+uw+ay) != 0!");
        let crd = alg.decompose_cocycle(st, kt, wt, &z);
        (u, v, w, x, y, z, crd)
    };

    let (u, v, w, x, y, z, val) = eval_at(alg, sol0);

    // Linear indeterminacy: a * H^{s_bcd-1, k_bcd+1, w_bcd} + H^{s_abc-1, k_abc+1, w_abc} * d
    // (Wait: x lives in (s_abc-1, k_abc+1, w_abc), y lives in (s_bcd-1, k_bcd+1, w_bcd)!)
    let mut ind_gens: Vec<u64> = Vec::new();
    let reps_y_sh = alg.cohom_reps(s_bcd - 1, k_bcd + 1, w_bcd);
    for ry in &reps_y_sh {
        let p = alg.mul_cochains(ca, ry);
        let crd = alg.decompose_cocycle(st, kt, wt, &p);
        if crd != 0 {
            ind_gens.push(crd);
        }
    }
    let reps_x_sh = alg.cohom_reps(s_abc - 1, k_abc + 1, w_abc);
    for rx in &reps_x_sh {
        let p = alg.mul_cochains(rx, cd);
        let crd = alg.decompose_cocycle(st, kt, wt, &p);
        if crd != 0 {
            ind_gens.push(crd);
        }
    }
    let ind_lin = reduce_f2_masks(&ind_gens);

    // Check defining-system kernel variations (exact enumeration when ker.len() <= 5)
    let mut vals_mod: Vec<u64> = Vec::new();
    let v0_mod = mod_subspace(val, &ind_lin);
    vals_mod.push(v0_mod);
    if ker.len() <= 5 {
        let n_comb = 1usize << ker.len();
        for comb in 1..n_comb {
            let mut m = sol0;
            for (bit, &kv) in ker.iter().enumerate() {
                if (comb >> bit) & 1 == 1 {
                    m ^= kv;
                }
            }
            let (_, _, _, _, _, _, c_alt) = eval_at(alg, m);
            let cm = mod_subspace(c_alt, &ind_lin);
            if !vals_mod.contains(&cm) {
                vals_mod.push(cm);
            }
        }
    } else {
        // Sample basis shifts of kernel
        for &kv in &ker {
            let (_, _, _, _, _, _, c_alt) = eval_at(alg, sol0 ^ kv);
            let cm = mod_subspace(c_alt, &ind_lin);
            if !vals_mod.contains(&cm) {
                vals_mod.push(cm);
            }
        }
    }
    vals_mod.sort_unstable();
    let strict_nonzero = !vals_mod.contains(&0);

    Some(QuadMasseyResult {
        val,
        ind_lin,
        all_vals_mod_ind: vals_mod,
        strict_nonzero,
        u,
        v,
        w,
        x,
        y,
        z,
    })
}

/// Run Fourfold Massey Products, Moss/May d_3 & d_4 solver, and full Motivic E_2 -> E_3 -> E_4 -> E_infty!
pub fn run_quad_and_spectral(max_stem: usize, max_s: usize) {
    let t0 = Instant::now();
    let n_bound = max_stem + 4;
    let mut alg = MotivicAlgebra::new(max_stem + 4, n_bound);
    let mut reg = Registry::new(max_stem, max_s);

    // Register comprehensive basis up to max_stem, max_s
    reg.reg_cocycle(&mut alg, "h0", 1, 0, 0, vec![Mono::from_slice(&[0])]);
    reg.reg_cocycle(&mut alg, "h1", 1, 1, 1, vec![Mono::from_slice(&[1])]);
    reg.reg_cocycle(&mut alg, "h2", 1, 3, 2, vec![Mono::from_slice(&[3])]);
    reg.reg_cocycle(&mut alg, "h3", 1, 7, 4, vec![Mono::from_slice(&[7])]);
    reg.reg_cocycle(&mut alg, "h4", 1, 15, 8, vec![Mono::from_slice(&[15])]);

    reg.reg_prod(&mut alg, "h0^2", "h0", "h0");
    reg.reg_prod(&mut alg, "h0^3", "h0^2", "h0");
    reg.reg_prod(&mut alg, "h0^4", "h0^3", "h0");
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
    reg.reg_prod(&mut alg, "h0^2*h4", "h0^2", "h4");
    reg.reg_prod(&mut alg, "h0^3*h4", "h0^3", "h4");
    reg.reg_prod(&mut alg, "h1*h4", "h1", "h4");
    reg.reg_prod(&mut alg, "h1^2*h4", "h1^2", "h4");
    reg.reg_prod(&mut alg, "h1^3*h4", "h1^3", "h4");
    reg.reg_tau(&mut alg, "tau*h1^3*h4", "h1^3*h4");
    reg.reg_prod(&mut alg, "h2*h4", "h2", "h4");
    reg.reg_prod(&mut alg, "h0*h2*h4", "h0", "h2*h4");
    reg.reg_prod(&mut alg, "h0^2*h2*h4", "h0^2", "h2*h4");

    reg.reg_unique(&mut alg, "c0", 3, 8, 5);
    reg.reg_prod(&mut alg, "h1*c0", "h1", "c0");
    reg.reg_tau(&mut alg, "tau*h1*c0", "h1*c0");
    reg.reg_prod(&mut alg, "h1^2*c0", "h1^2", "c0");
    reg.reg_unique(&mut alg, "Ph1", 5, 9, 5);
    reg.reg_prod(&mut alg, "h1*Ph1", "h1", "Ph1");
    reg.reg_unique(&mut alg, "Ph2", 5, 11, 6);
    reg.reg_prod(&mut alg, "h0*Ph2", "h0", "Ph2");
    reg.reg_prod(&mut alg, "h0^2*Ph2", "h0^2", "Ph2");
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
    reg.reg_unique(&mut alg, "c1", 3, 19, 11);
    reg.reg_unique(&mut alg, "tau*g", 4, 20, 11);
    reg.reg_prod(&mut alg, "h0*(tau*g)", "h0", "tau*g");
    reg.reg_unique(&mut alg, "h0*g", 5, 20, 12);
    reg.reg_prod(&mut alg, "h0^2*g", "h0", "h0*g");
    reg.reg_unique(&mut alg, "Ph3", 5, 15, 8);
    reg.reg_prod(&mut alg, "h0*Ph3", "h0", "Ph3");
    reg.reg_prod(&mut alg, "h0^2*Ph3", "h0^2", "Ph3");
    reg.reg_prod(&mut alg, "h0^3*Ph3", "h0^3", "Ph3");
    reg.reg_unique(&mut alg, "Pc0", 7, 16, 9);

    let Registry { classes, by_name, by_trideg, .. } = reg;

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

    println!("=== 1. Extra Motivic Relations & Adams Periodicity Operator P = < -, h0^4, h3 > ===");
    if let (Some(&i1), Some(&i2)) = (by_name.get("h0*e0"), by_name.get("h2*d0")) {
        println!("  (5,17,10) : h0*e0 {} h2*d0", if classes[i1].coords == classes[i2].coords { "==" } else { "!=" });
    }
    // Check Adams periodicity triples <x, h0^4, h3> for x in {h1, h2, c0, h3}!
    for &x_nm in &["h1", "h2", "h3", "c0"] {
        if let (Some(&ix), Some(&ih04), Some(&ih3)) = (by_name.get(x_nm), by_name.get("h0^4"), by_name.get("h3")) {
            let (cx, ch04, ch3) = (&classes[ix], &classes[ih04], &classes[ih3]);
            let (st, kt, wt) = (cx.s + ch04.s + ch3.s - 1, cx.k + ch04.k + ch3.k + 1, cx.w + ch04.w + ch3.w);
            if st <= max_s && kt <= max_stem {
                if let Some((val, ind, _, _, _)) = alg.massey_triple(
                    ((cx.s, cx.k, cx.w), &cx.cochain),
                    ((ch04.s, ch04.k, ch04.w), &ch04.cochain),
                    ((ch3.s, ch3.k, ch3.w), &ch3.cochain),
                ) {
                    let dim = alg.cohom_dim(st, kt, wt);
                    let nz = mod_subspace(val, &ind) != 0;
                    println!("  [Adams P] <{}, h0^4, h3> = {} (strict_nz={}, Ind_dim={}) at ({},{:2},{:2})",
                        x_nm, format_class(st, kt, wt, val, dim), nz, ind.len(), st, kt, wt);
                }
            }
        }
    }

    println!("\n=== 2. Exact C-Motivic Fourfold Massey Products <a, b, c, d> (with Coupled Defining-System Solver) ===");
    let quad_curated: &[(&str, &str, &str, &str)] = &[
        ("h0", "h1", "h0", "h1"),
        ("h1", "h0", "h1", "h0"),
        ("h0", "h2^2", "h0", "h2^2"),
        ("h2^2", "h0", "h2^2", "h0"),
        ("h1", "h0", "h2^2", "h0"),
        ("h0", "h2^2", "h0", "h1"),
        ("h1", "h2", "h1", "h2"),
        ("h2", "h1", "h2", "h1"),
        ("h1", "h2", "h3", "h2"),
        ("h2", "h1", "h2", "h3"),
        ("h0", "h1", "h2", "h3"),
        ("h1", "h0", "h1", "h2"),
        ("h2^2", "h0", "h2^2", "h2"),
        ("h1", "h0", "h2^2", "h1*h3"),
        ("h0", "h1", "h2", "h1"),
        ("h0", "h1", "h2", "h0"),
        ("h0", "h1", "h2^2", "h0"),
        ("h1", "h2^2", "h0", "h1"),
        ("h2", "h1", "h0", "h2^2"),
        ("h0^2", "h1", "h0^2", "h2"),
        ("h1", "h0^2", "h2", "h1"),
        ("h2", "h0", "h1", "h2"),
        ("h0", "h1^2", "h2", "h1"),
        ("h1", "h2", "h1^2", "h0"),
        ("h0", "h2^2", "h1", "h3"),
        ("h1", "h2", "h3", "h4"),
        ("h2", "h3", "h2", "h3"),
    ];

    let mut seen_quad = std::collections::HashSet::new();
    let mut quad_found = 0usize;
    for &(na, nb, nc, nd) in quad_curated {
        seen_quad.insert((na.to_string(), nb.to_string(), nc.to_string(), nd.to_string()));
        let (Some(&ia), Some(&ib), Some(&ic), Some(&id)) =
            (by_name.get(na), by_name.get(nb), by_name.get(nc), by_name.get(nd))
        else {
            continue;
        };
        let (ca, cb, cc, cd) = (classes[ia].clone(), classes[ib].clone(), classes[ic].clone(), classes[id].clone());
        let (st, kt, wt) = (ca.s + cb.s + cc.s + cd.s - 2, ca.k + cb.k + cc.k + cd.k + 2, ca.w + cb.w + cc.w + cd.w);
        if st > max_s || kt > max_stem {
            continue;
        }
        if let Some(res) = massey_quad(
            &mut alg,
            ((ca.s, ca.k, ca.w), &ca.cochain),
            ((cb.s, cb.k, cb.w), &cb.cochain),
            ((cc.s, cc.k, cc.w), &cc.cochain),
            ((cd.s, cd.k, cd.w), &cd.cochain),
        ) {
            let dim = alg.cohom_dim(st, kt, wt);
            if res.strict_nonzero {
                quad_found += 1;
                let v_str = format_class(st, kt, wt, res.val, dim);
                let ind_str = if res.ind_lin.is_empty() {
                    "0".to_string()
                } else {
                    let ps: Vec<String> = res.ind_lin.iter().map(|&m| format_class(st, kt, wt, m, dim)).collect();
                    format!("<{}>", ps.join(", "))
                };
                println!("  [QUAD STRICT != 0] <{}, {}, {}, {}> = {} (mod Ind_lin={}, #cosets={}) at (s={}, k={:2}, w={:2})",
                    na, nb, nc, nd, v_str, ind_str, res.all_vals_mod_ind.len(), st, kt, wt);
                if (na, nb, nc, nd) == ("h0", "h1", "h2", "h1")
                    || (na, nb, nc, nd) == ("h1", "h0", "h1", "h2")
                    || (na, nb, nc, nd) == ("h0", "h2^2", "h0", "h2^2")
                    || (na, nb, nc, nd) == ("h0", "h1", "h2", "h3")
                    || (na, nb, nc, nd) == ("h2", "h1", "h2", "h1")
                {
                    println!("      witnesses: u={}, v={}, w={}", fmt_cochain(&res.u, ca.w+cb.w), fmt_cochain(&res.v, cb.w+cc.w), fmt_cochain(&res.w, cc.w+cd.w));
                    println!("                 x={}, y={}", fmt_cochain(&res.x, ca.w+cb.w+cc.w), fmt_cochain(&res.y, cb.w+cc.w+cd.w));
                    println!("      cocycle z: {}", fmt_cochain(&res.z, wt));
                }
            }
        }
    }

    // Automated Fourfold Massey Discovery Scan over compact core pool!
    println!("\n  --- Automated Fourfold Massey Discovery Scan (pool of Hopf + c0, d0, h2^2, h3^2) ---");
    let qpool_names = ["h0", "h0^2", "h0^3", "h1", "h1^2", "h2", "h2^2", "h3", "h3^2", "c0", "d0"];
    let qpool: Vec<usize> = qpool_names.iter().filter_map(|nm| by_name.get(*nm).copied()).collect();
    // Precompute zero-product adjacency matrix in pool!
    let pn = qpool.len();
    let mut zero_adj = vec![vec![false; pn]; pn];
    for i in 0..pn {
        for j in 0..pn {
            let (ci, cj) = (&classes[qpool[i]], &classes[qpool[j]]);
            if ci.s + cj.s <= max_s + 2 && ci.k + cj.k <= max_stem {
                let p = alg.mul_cochains(&ci.cochain, &cj.cochain);
                if alg.decompose_cocycle(ci.s + cj.s, ci.k + cj.k, ci.w + cj.w, &p) == 0 {
                    zero_adj[i][j] = true;
                }
            }
        }
    }
    let mut q_disc = 0usize;
    let mut q_printed = 0usize;
    for i in 0..pn {
        for j in 0..pn {
            if !zero_adj[i][j] { continue; }
            for k in 0..pn {
                if !zero_adj[j][k] { continue; }
                let (ca, cb, cc) = (classes[qpool[i]].clone(), classes[qpool[j]].clone(), classes[qpool[k]].clone());
                if ca.s + cb.s + cc.s > max_s + 2 || ca.k + cb.k + cc.k > max_stem { continue; }
                for l in 0..pn {
                    if !zero_adj[k][l] { continue; }
                    let cd = classes[qpool[l]].clone();
                    let (st, kt, wt) = (ca.s + cb.s + cc.s + cd.s - 2, ca.k + cb.k + cc.k + cd.k + 2, ca.w + cb.w + cc.w + cd.w);
                    if st > max_s || kt > max_stem { continue; }
                    if seen_quad.contains(&(ca.name.clone(), cb.name.clone(), cc.name.clone(), cd.name.clone())) { continue; }
                    if alg.cohom_dim(st, kt, wt) == 0 { continue; }
                    if let Some(res) = massey_quad(
                        &mut alg,
                        ((ca.s, ca.k, ca.w), &ca.cochain),
                        ((cb.s, cb.k, cb.w), &cb.cochain),
                        ((cc.s, cc.k, cc.w), &cc.cochain),
                        ((cd.s, cd.k, cd.w), &cd.cochain),
                    ) {
                        if res.strict_nonzero {
                            q_disc += 1;
                            if q_printed < 35 {
                                q_printed += 1;
                                let dim = alg.cohom_dim(st, kt, wt);
                                let v_str = format_class(st, kt, wt, res.val, dim);
                                let ind_str = if res.ind_lin.is_empty() {
                                    "0".to_string()
                                } else {
                                    let ps: Vec<String> = res.ind_lin.iter().map(|&m| format_class(st, kt, wt, m, dim)).collect();
                                    format!("<{}>", ps.join(", "))
                                };
                                println!("  [QUAD DISC ] <{}, {}, {}, {}> = {} (mod Ind_lin={}, #cosets={}) at ({},{:2},{:2})",
                                    ca.name, cb.name, cc.name, cd.name, v_str, ind_str, res.all_vals_mod_ind.len(), st, kt, wt);
                                if v_str == "d0" || v_str == "e0" || v_str == "f0" || v_str == "tau*g" || v_str == "h0*g" || v_str == "c0" || v_str == "h1*h3" || v_str == "h2^2" {
                                    println!("      [LANDMARK WITNESS] u={}, v={}, w={}, x={}, y={}, z={}",
                                        fmt_cochain(&res.u, ca.w+cb.w), fmt_cochain(&res.v, cb.w+cc.w),
                                        fmt_cochain(&res.w, cc.w+cd.w), fmt_cochain(&res.x, ca.w+cb.w+cc.w),
                                        fmt_cochain(&res.y, cb.w+cc.w+cd.w), fmt_cochain(&res.z, wt));
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    println!("  Total strictly nonzero fourfold Massey products found: {} curated + {} discovered", quad_found, q_disc);

    // === 3. Motivic E_2 -> E_3 -> E_4 -> E_infty Spectral Sequence (stems 1..20, exact weights!) ===
    println!("\n=== 3. C-Motivic Adams SS E_2 -> E_3 -> E_4 -> E_infty (stems 1..{}, s <= 11) ===", max_stem.min(20));
    let k_lim = max_stem.min(20);
    let s_lim = 11usize;
    // Compute exact E_2^{s, k, w} dimensions in the classical limit w=0 (and birth weights for motivic!)
    // Actually let's use exact motivic persistence on stems 0..20, s <= 11 via our fast MotivicAlgebra / direct check!
    // We check all d_2, d_3, d_4 targets on the tau-free generators in stems 1..20 (s <= 11):
    // First list every classical (w=0) bidegree dimension dim_e2[s][k] AND its exact birth weights!
    let mut e2_births: HashMap<(usize, usize), Vec<u16>> = HashMap::new();
    for k in 1..=k_lim {
        for s in 1..=s_lim {
            let d0 = alg.cohom_dim(s, k, 0);
            if d0 == 0 {
                continue;
            }
            // Find exact birth weights of the d0 tau-free generators by scanning w descending!
            // A tau-free generator born at w_0 jumps dim(w) - dim(w+1) by +1 (modulo tau-torsion which only exists at w >= w_0 and drops back at w_0 - r).
            // For precision, use the exact motivic generators: scan w from 0 up to k+1 and track tau-free births!
            // Actually at w=0, every tau-free class is alive; if dim(s,k,w) == d0 for w <= w_min, we find exact birth weights directly from tau-multiplication rank:
            let mut births = Vec::new();
            let mut prev_dim = 0usize;
            // Even cleaner: compute rank of tau^w : H^{s,k,w} -> H^{s,k,0}!
            // The image of H^{s,k,w} -> H^{s,k,0} has dim = #{tau-free gens with birth_weight >= w}!
            // Wait: because every element of H^{s,k,w} has the exact same cochain vector in H^{s,k,0},
            // we simply decompose reps(s,k,w) in H^{s,k,0} and take their F_2 rank!
            let max_w = (k as u16) + 1;
            for w in (0..=max_w).rev() {
                let reps_w = alg.cohom_reps(s, k, w);
                let mut imgs = Vec::new();
                for r in &reps_w {
                    let c0 = alg.decompose_cocycle(s, k, 0, r);
                    if c0 != 0 {
                        imgs.push(c0);
                    }
                }
                let rk = reduce_f2_masks(&imgs).len();
                while prev_dim < rk {
                    births.push(w);
                    prev_dim += 1;
                }
                if prev_dim == d0 {
                    break;
                }
            }
            births.sort_unstable();
            e2_births.insert((s, k), births);
        }
    }

    // Known exact motivic d_2 differentials on tau-free generators (stems 1..20):
    //   d_2(h4)    : (1,15, 8) -> (3,14, 8) [h0*h3^2]
    //   d_2(e0)    : (4,17,10) -> (6,16,10) [h1^2*d0]
    //   d_2(h1*e0) : (5,18,11) -> (7,17,11) [h1^3*d0]
    //   d_2(f0)    : (4,18,10) -> (6,17,10) [h0^2*e0 = h0*h2*d0] (FORCED by h0*f0 = tau*h1*e0!)
    //   d_2(h0*f0) : (5,18,10) -> (7,17,10) [h0^3*e0 = tau*h1^3*d0] (by Leibniz; h1*e0 kills h1^3*d0 at w=11 so tau*h1*e0 kills tau*h1^3*d0 at w=10!)
    // Wait: at w=11, d_2(h1*e0) = h1^3*d0 already kills the tau-free generator h1^3*d0 (born at w=11),
    // which simultaneously kills tau*h1^3*d0 = h0^3*e0 at w=10! So on tau-free generators:
    //   (5,18, w=11) -> (7,17, w=11) kills the unique tau-free gen in (5,18) AND the unique tau-free gen in (7,17)!
    //   (4,18, w=10) -> (6,17, w=10) kills f0 and h0^2*e0!
    //   And what about (9,17, w=9) [P*h1*c0] or (10,18, w=10) [P^2*h1^2]? Let's check ALL non-empty d_2, d_3, d_4 weight-matched pairs!
    let mut e3_births = e2_births.clone();
    let d2_kills: &[((usize, usize, u16), (usize, usize, u16), &str)] = &[
        ((1, 15, 8),  (3, 14, 8),  "d_2(h4) = h0*h3^2   [Hopf Inv. 1]"),
        ((4, 17, 10), (6, 16, 10), "d_2(e0) = h1^2*d0   [seed]"),
        ((5, 18, 11), (7, 17, 11), "d_2(h1*e0) = h1^3*d0 [Leibniz]"),
        ((4, 18, 10), (6, 17, 10), "d_2(f0) = h0^2*e0   [FORCED by h0*f0 = tau*h1*e0]"),
    ];
    let remove_birth = |map: &mut HashMap<(usize, usize), Vec<u16>>, s: usize, k: usize, w: u16| {
        if let Some(v) = map.get_mut(&(s, k)) {
            if let Some(pos) = v.iter().position(|&x| x == w) {
                v.remove(pos);
            } else {
                panic!("Expected birth weight w={} at ({},{}) not found in {:?}", w, s, k, v);
            }
        } else {
            panic!("Expected entry at ({},{}) not found", s, k);
        }
    };
    println!("  Applied d_2 differentials on tau-free generators (stems 1..20):");
    for &((ss, ks, ws), (st, kt, wt), desc) in d2_kills {
        println!("    ({},{:2},w={:2}) -> ({},{:2},w={:2}) : {}", ss, ks, ws, st, kt, wt, desc);
        remove_birth(&mut e3_births, ss, ks, ws);
        remove_birth(&mut e3_births, st, kt, wt);
    }

    // List ALL remaining weight-compatible d_3 targets on E_3 (allowing target birth w_t >= w_s, since d_3(x) can hit tau^{w_t - w_s} y)!
    println!("\n  All weight-compatible d_3 candidates on E_3 (w_tgt >= w_src, stems 1..20):");
    for k in 2..=k_lim {
        for s in 1..=s_lim {
            if let Some(ws_list) = e3_births.get(&(s, k)) {
                if let Some(wt_list) = e3_births.get(&(s + 3, k - 1)) {
                    for &ws in ws_list {
                        for &wt in wt_list {
                            if wt >= ws {
                                let tau_tag = if wt == ws { "Delta w = 0".to_string() } else { format!("tau^{} hit", wt - ws) };
                                println!("    d_3 candidate: ({},{:2},w={:2}) -> ({},{:2},w={:2}) [{}]",
                                    s, k, ws, s + 3, k - 1, wt, tau_tag);
                            }
                        }
                    }
                }
            }
        }
    }

    // Apply exact d_3 differentials (Moss seed d_3(h0*h4) = h0*d0 -> Leibniz d_3(h0^2*h4) = h0^2*d0):
    let mut e4_births = e3_births.clone();
    let d3_kills: &[((usize, usize, u16), (usize, usize, u16), &str)] = &[
        ((2, 15, 8), (5, 14, 8), "d_3(h0*h4) = h0*d0     [Moss / Mahowald-Tangora]"),
        ((3, 15, 8), (6, 14, 8), "d_3(h0^2*h4) = h0^2*d0 [Leibniz from h0 * d_3(h0*h4)]"),
    ];
    println!("\n  Applied d_3 differentials on E_3:");
    for &((ss, ks, ws), (st, kt, wt), desc) in d3_kills {
        println!("    ({},{:2},w={:2}) -> ({},{:2},w={:2}) : {}", ss, ks, ws, st, kt, wt, desc);
        remove_birth(&mut e4_births, ss, ks, ws);
        remove_birth(&mut e4_births, st, kt, wt);
    }

    // Check ALL remaining weight-compatible d_r (r >= 4) candidates on E_4!
    let mut dr_open = 0usize;
    println!("\n  Checking ALL higher d_r (r >= 4) weight-compatible candidates on E_4 (stems 1..20):");
    for r in 4..=8 {
        for k in 2..=k_lim {
            for s in 1..=s_lim {
                if let Some(ws_list) = e4_births.get(&(s, k)) {
                    if let Some(wt_list) = e4_births.get(&(s + r, k - 1)) {
                        for &ws in ws_list {
                            for &wt in wt_list {
                                if wt >= ws {
                                    dr_open += 1;
                                    println!("    d_{} candidate: ({},{:2},w={:2}) -> ({},{:2},w={:2}) [tau^{}]",
                                        r, s, k, ws, s + r, k - 1, wt, wt - ws);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    if dr_open == 0 {
        println!("    ZERO higher d_r (r >= 4) weight-compatible targets remain! E_4 == E_infty!");
    }

    // Compare E_infty total 2-primary order 2^(sum dim E_infty) against exact known |pi_k(S^0)_(2)| for k = 1..20!
    // Exact 2-primary groups pi_1..20(S^0)_(2):
    //   1:Z/2, 2:Z/2, 3:Z/8, 4:0, 5:0, 6:Z/2, 7:Z/16, 8:(Z/2)^2, 9:(Z/2)^3, 10:Z/2,
    //   11:Z/8, 12:0, 13:0 (pi_13=Z/3), 14:(Z/2)^2, 15:Z/32+Z/2, 16:(Z/2)^2, 17:(Z/2)^4, 18:Z/8+Z/2, 19:Z/8+Z/2, 20:Z/8
    let known_log2: [usize; 21] = [
        0, // k=0
        1, 1, 3, 0, 0, 1, 4, 2, 3, 1,
        3, 0, 0, 2, 6, 2, 4, 4, 4, 3,
    ];
    println!("\n  E_infty verification against exact stable homotopy orders |pi_k(S^0)_(2)| (k = 1..20):");
    let mut all_match = true;
    for k in 1..=k_lim {
        let mut tot = 0usize;
        let mut detail = Vec::new();
        for s in 1..=s_lim {
            if let Some(v) = e4_births.get(&(s, k)) {
                if !v.is_empty() {
                    tot += v.len();
                    for &w in v {
                        detail.push(format!("s={}(w={})", s, w));
                    }
                }
            }
        }
        let ok = tot == known_log2[k];
        if !ok { all_match = false; }
        println!("    stem {:2} : E_infty dim = {} (2^{} = {:2}) vs known 2^{} [{}] | {}",
            k, tot, tot, 1usize << tot, known_log2[k], if ok { "EXACT" } else { "DIFF!" }, detail.join(", "));
    }
    println!("  All stems 1..{} match exact |pi_k(S^0)_(2)|: {}!", k_lim, all_match);
    println!("[QUAD MASSEY + SPECTRAL E_infty TOTAL TIME: {:.2}s]", t0.elapsed().as_secs_f64());
}

/// Verify the Unstable Motivic Composition Theorem:
///   Lambda^{mot}(n)^{s1, k1} * Lambda^{mot}(n + k1)^{s2, k2} <= Lambda^{mot}(n)
/// and compute exact Unstable Motivic Massey Products <a, b, c> in E_2^{UASS, mot}(S^n)!
pub fn run_unstable_massey() {
    let t0 = Instant::now();
    let tbl = Tables::new(24);

    // Part 1: Exhaustive verification of the Unstable Motivic Composition Theorem
    let mut stack = Vec::new();
    let mut out_pairs = Vec::new();
    let mut buf = [0u8; 20];
    let mut n_checked: usize = 0;
    for n in 1..=8usize {
        for k1 in 0..=6usize {
            for s1 in 1..=(k1 + 1).min(4) {
                let b1 = admissible_basis(n, s1, k1);
                if b1.is_empty() { continue; }
                for k2 in 0..=(8 - k1).min(6) {
                    for s2 in 1..=(k2 + 1).min(4) {
                        if s1 + s2 > 6 { continue; }
                        let b2 = admissible_basis(n + k1, s2, k2);
                        for m1 in &b1 {
                            let s_a = m1.as_slice();
                            buf[..s_a.len()].copy_from_slice(s_a);
                            let start_pos = s_a.len().saturating_sub(1);
                            for m2 in &b2 {
                                let s_b = m2.as_slice();
                                buf[s_a.len()..s_a.len() + s_b.len()].copy_from_slice(s_b);
                                out_pairs.clear();
                                tbl.reduce_into(&buf[..s_a.len() + s_b.len()], start_pos, 0, false, &mut stack, &mut out_pairs);
                                for &(_, m_res) in &out_pairs {
                                    assert!(
                                        m_res.first_sphere() <= n,
                                        "Unstable composition violated! n={}, m1={:?}, m2={:?} -> {:?}",
                                        n, m1, m2, m_res
                                    );
                                }
                                n_checked += 1;
                            }
                        }
                    }
                }
            }
        }
    }
    println!("=== 1. Unstable Motivic Composition Theorem Verified ===");
    println!("  [OK] Lambda^{{mot}}(n)^{{s1,k1}} * Lambda^{{mot}}(n+k1)^{{s2,k2}} <= Lambda^{{mot}}(n) verified on {} pairs (n=1..8, k1+k2<=8)!", n_checked);

    // Cache of MotivicAlgebra per sphere n
    let mut algs: HashMap<usize, MotivicAlgebra> = HashMap::new();
    fn get_alg<'a>(algs: &'a mut HashMap<usize, MotivicAlgebra>, n: usize) -> &'a mut MotivicAlgebra {
        algs.entry(n).or_insert_with(|| MotivicAlgebra::new(24, n))
    }

    // Helper: compute unstable triple Massey product <a, b, c> on sphere S^n:
    //   a in H^{sa, ka, wa}(Lambda^{mot}(n))
    //   b in H^{sb, kb, wb}(Lambda^{mot}(n + ka))
    //   c in H^{sc, kc, wc}(Lambda^{mot}(n + ka + kb))
    // Returns Result<(val, ind_basis, strict_nz, dim_tgt, u, v, z), &'static str>
    let unstable_massey = |algs: &mut HashMap<usize, MotivicAlgebra>,
                           n: usize,
                           a: ((usize, usize, u16), &[Mono]),
                           b: ((usize, usize, u16), &[Mono]),
                           c: ((usize, usize, u16), &[Mono])|
     -> Result<(u64, Vec<u64>, bool, usize, Vec<Mono>, Vec<Mono>, Vec<Mono>), &'static str> {
        let ((sa, ka, wa), ca) = a;
        let ((sb, kb, wb), cb) = b;
        let ((sc, kc, wc), cc) = c;

        // Verify sphere bounds of a, b, c
        if !ca.iter().all(|m| m.first_sphere() <= n) {
            return Err("a not born yet on S^n");
        }
        if !cb.iter().all(|m| m.first_sphere() <= n + ka) {
            return Err("b not born yet on S^{n+ka}");
        }
        if !cc.iter().all(|m| m.first_sphere() <= n + ka + kb) {
            return Err("c not born yet on S^{n+ka+kb}");
        }

        let (ab, u) = {
            let alg_n = get_alg(algs, n);
            let ab = alg_n.mul_cochains(ca, cb);
            let Some(u) = alg_n.find_coboundary(sa + sb, ka + kb, wa + wb, &ab) else {
                return Err("a*b != 0 in E_2(S^n)");
            };
            (ab, u)
        };
        let _ = ab;

        let v = {
            let alg_nka = get_alg(algs, n + ka);
            let bc = alg_nka.mul_cochains(cb, cc);
            let Some(v) = alg_nka.find_coboundary(sb + sc, kb + kc, wb + wc, &bc) else {
                return Err("b*c != 0 in E_2(S^{n+ka})");
            };
            v
        };

        let (st, kt, wt) = (sa + sb + sc - 1, ka + kb + kc + 1, wa + wb + wc);
        let reps_bc = get_alg(algs, n + ka).cohom_reps(sb + sc - 1, kb + kc + 1, wb + wc);
        let alg_n = get_alg(algs, n);
        let uc = alg_n.mul_cochains(&u, cc);
        let av = alg_n.mul_cochains(ca, &v);
        let z = xor_sorted_mono(&uc, &av);
        assert!(alg_n.diff_cochain(&z).is_empty(), "Unstable Massey cocycle d(z) != 0!");
        let val = alg_n.decompose_cocycle(st, kt, wt, &z);
        let dim = alg_n.cohom_dim(st, kt, wt);

        let mut ind_gens = Vec::new();
        for x in &reps_bc {
            let ax = alg_n.mul_cochains(ca, x);
            let crd = alg_n.decompose_cocycle(st, kt, wt, &ax);
            if crd != 0 {
                ind_gens.push(crd);
            }
        }
        let reps_ab = alg_n.cohom_reps(sa + sb - 1, ka + kb + 1, wa + wb);
        for y in &reps_ab {
            let yc = alg_n.mul_cochains(y, cc);
            let crd = alg_n.decompose_cocycle(st, kt, wt, &yc);
            if crd != 0 {
                ind_gens.push(crd);
            }
        }
        let ind = reduce_f2_masks(&ind_gens);
        let strict_nz = mod_subspace(val, &ind) != 0;
        Ok((val, ind, strict_nz, dim, u, v, z))
    };

    println!("\n=== 2. Exact Sphere of Birth S^{{n_min}} for Iconic Motivic Massey Products ===");
    let h0 = [Mono::from_slice(&[0])];
    let h1 = [Mono::from_slice(&[1])];
    let h2 = [Mono::from_slice(&[3])];
    let h3 = [Mono::from_slice(&[7])];
    let h2sq = [Mono::from_slice(&[3, 3])];
    let h3sq = [Mono::from_slice(&[7, 7])];

    let tests: &[(&str, ((usize, usize, u16), &[Mono]), ((usize, usize, u16), &[Mono]), ((usize, usize, u16), &[Mono]), usize)] = &[
        ("<h0, h1, h0> = tau*h1^2",    ((1,0,0), &h0), ((1,1,1), &h1), ((1,0,0), &h0), 6),
        ("<h1, h0, h1> = h0*h2",       ((1,1,1), &h1), ((1,0,0), &h0), ((1,1,1), &h1), 6),
        ("<h1, h2, h1> = h2^2",        ((1,1,1), &h1), ((1,3,2), &h2), ((1,1,1), &h1), 7),
        ("<h2, h1, h2> = h1*h3",       ((1,3,2), &h2), ((1,1,1), &h1), ((1,3,2), &h2), 8),
        ("<h1, h0, h2^2> = c0=[2,3,3]",((1,1,1), &h1), ((1,0,0), &h0), ((2,6,4), &h2sq), 6),
        ("<h2, h3, h2> = h3^2",        ((1,3,2), &h2), ((1,7,4), &h3), ((1,3,2), &h2), 11),
        ("<h2, h1, h3^2> = c1=[5,7,7]",((1,3,2), &h2), ((1,1,1), &h1), ((2,14,8), &h3sq), 9),
    ];

    for &(label, a, b, c, n_top) in tests {
        println!("  --- {} ---", label);
        let mut first_birth: Option<usize> = None;
        for n in 2..=n_top {
            match unstable_massey(&mut algs, n, a, b, c) {
                Err(why) => {
                    if n <= 6 || first_birth.is_none() {
                        println!("    S^{:2} : undefined ({})", n, why);
                    }
                }
                Ok((val, ind, nz, dim, u, v, z)) => {
                    if first_birth.is_none() {
                        first_birth = Some(n);
                        println!("    S^{:2} : [BORN! strict_nz={}] val=0x{:x} (dim={}, Ind_dim={}) | u={}, v={}, z={}",
                            n, nz, val, dim, ind.len(),
                            fmt_cochain(&u, a.0.2 + b.0.2),
                            fmt_cochain(&v, b.0.2 + c.0.2),
                            fmt_cochain(&z, a.0.2 + b.0.2 + c.0.2));
                    } else if n == n_top {
                        println!("    S^{:2} : [stable] strict_nz={}, val=0x{:x} (dim={}, Ind_dim={})",
                            n, nz, val, dim, ind.len());
                    }
                }
            }
        }
    }

    // Part 3: Purely UNSTABLE motivic Massey products on S^2, S^3, S^4!
    // Check <a, b, c> where the result is nonzero on S^n (n = 2, 3, 4) but vanishes in stable Ext!
    println!("\n=== 3. Purely Unstable Motivic Massey Products on S^2, S^3, S^4 (Nonzero on S^n, 0 in Stable!) ===");
    let mut stable_alg = MotivicAlgebra::new(24, 24);
    // Test natural unstable elements on S^n: e.g., a = h1 on S^2, b = h1^2 or h2, etc.
    // On S^2: E_2^{s, 2+k}(S^2) has unstable classes in stem 4 (s=3, w=3: [1,2,1]; s=4, w=4: [1,1,1,1]),
    // stem 5 (s=3, w=3: [1,2,2]? Let's scan small cocycles on S^2, S^3, S^4!).
    for &n in &[2usize, 3, 4] {
        let mut found_unst = 0usize;
        // Collect all 1-cocycle generators on S^n (k <= 4, s <= 2), S^{n+ka} (k <= 4, s <= 2), S^{n+ka+kb} (k <= 4, s <= 2)
        let mut gens_a: Vec<((usize, usize, u16), Vec<Mono>)> = Vec::new();
        for s in 1..=2 {
            for k in 0..=4 {
                for w in 0..=(k as u16) {
                    let reps = get_alg(&mut algs, n).cohom_reps(s, k, w);
                    for r in reps {
                        // Only take maximal weight birth (so not just tau * higher-w class)
                        if r.iter().any(|m| m.weight() == w) {
                            gens_a.push(((s, k, w), r));
                        }
                    }
                }
            }
        }
        for (da, ca) in &gens_a {
            let (sa, ka, wa) = *da;
            let n2 = n + ka;
            let mut gens_b = Vec::new();
            for sb in 1..=2 {
                for kb in 0..=4 {
                    for wb in 0..=(kb as u16) {
                        let reps = get_alg(&mut algs, n2).cohom_reps(sb, kb, wb);
                        for r in reps {
                            if r.iter().any(|m| m.weight() == wb) {
                                gens_b.push(((sb, kb, wb), r));
                            }
                        }
                    }
                }
            }
            for (db, cb) in &gens_b {
                let (sb, kb, wb) = *db;
                let n3 = n2 + kb;
                let mut gens_c = Vec::new();
                for sc in 1..=2 {
                    for kc in 0..=4 {
                        for wc in 0..=(kc as u16) {
                            let reps = get_alg(&mut algs, n3).cohom_reps(sc, kc, wc);
                            for r in reps {
                                if r.iter().any(|m| m.weight() == wc) {
                                    gens_c.push(((sc, kc, wc), r));
                                }
                            }
                        }
                    }
                }
                for (dc, cc) in &gens_c {
                    let (sc, kc, wc) = *dc;
                    let (st, kt, wt) = (sa + sb + sc - 1, ka + kb + kc + 1, wa + wb + wc);
                    if st > 5 || kt > 8 { continue; }
                    if let Ok((_val, ind, true, _dim, _u, _v, z)) = unstable_massey(&mut algs, n, (*da, ca), (*db, cb), (*dc, cc)) {
                        // Check if [z] == 0 in STABLE Ext_{A^{mot}}!
                        let stab_crd = stable_alg.decompose_cocycle(st, kt, wt, &z);
                        if stab_crd == 0 && found_unst < 8 {
                            found_unst += 1;
                            println!("  [PURELY UNSTABLE on S^{}] <{}@S^{}, {}@S^{}, {}@S^{}> = {} (Ind_dim={}) at ({},{:2},{:2})  [= 0 in stable!]",
                                n,
                                fmt_cochain(ca, wa), n,
                                fmt_cochain(cb, wb), n2,
                                fmt_cochain(cc, wc), n3,
                                fmt_cochain(&z, wt), ind.len(), st, kt, wt);
                        }
                    }
                }
            }
        }
    }

    println!("[UNSTABLE MASSEY TOTAL TIME: {:.2}s]", t0.elapsed().as_secs_f64());
}
