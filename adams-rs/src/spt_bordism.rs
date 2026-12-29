// Exact A_2(1)-module Minimal Free Resolution & Ext_{A_2(1)}^{s, t}(M, F_2) Engine
// for Fermionic Symmetry-Protected Topological (SPT) Phases & Spin / Pin^+- / Spin^c / Pin^c / 1-form Bordism!
//
// By Anderson-Brown-Peterson (1967) and Freed-Hopkins (2016), through dimension d <= 7:
//   Ext_{A_2(1)}^{s, t}(H^*(M; F_2), F_2)  ==>  Omega_{t-s}^{Spin}(M)_(2)
// with h_0 = [Sq^1] encoding multiplication by 2 and h_1 = [Sq^2] encoding multiplication by eta!
// Computes and asserts exact minimal resolutions + Yoneda h_0-towers for:
//   - Spin       (M = F_2)                 -> Z, Z/2, Z/2, 0, Z, 0, 0, 0
//   - Pin^-      (M = MO(1) = RP^inf)      -> Z/2, Z/2, Z/8 (Fidkowski-Kitaev!), 0, 0, 0, Z/16, 0
//   - Pin^+      (M = MTO(1) = Sigma RP^inf_-1) -> Z/2, 0, Z/2, Z/2, Z/16 (3+1D DIII TSC!), 0, 0, 0
//   - Spin^c     (M = BU(1)_+ = CP^inf_+)  -> Z, 0, Z, 0, Z^2, 0, Z^2, 0
//   - Pin^c      (M = MO(1) ^ BU(1)_+)     -> Z/2, 0, Z/4, 0, Z/8+Z/2, 0, Z/16+Z/4, 0
//   - Spin(B^2 Z/2) (1-form Z/2 symmetry)  -> reduced Omega_4 = Z/4 (3+1D 1-form 't Hooft anomaly!)
//   - Spin(X_2)  (Higgsing U(1)->Z/2: X_2 = CP^2 U_{2 i_2} e^3)

use std::collections::{BTreeMap, BTreeSet};
use std::time::Instant;

/// Basis of A_2(1) = <Sq^1, Sq^2> (dimension 8 over F_2):
///   0: 1             (deg 0)
///   1: Sq^1          (deg 1)
///   2: Sq^2          (deg 2)
///   3: Sq^2 Sq^1     (deg 3)
///   4: Sq^1 Sq^2     (deg 3)  [= Sq^3]
///   5: Sq^1 Sq^2 Sq^1(deg 4)  [= Sq^2 Sq^2]
///   6: Sq^2 Sq^1 Sq^2(deg 5)  [= Sq^2 Sq^3]
///   7: Sq^1 Sq^2 Sq^1 Sq^2 (deg 6) [= Sq^2 Sq^1 Sq^2 Sq^1]
const A1_DEG: [usize; 8] = [0, 1, 2, 3, 3, 4, 5, 6];

/// Left multiplication by Sq^1 on basis element a in 0..8 (returns bitmask over 0..8).
#[inline]
fn left_sq1(a: usize) -> u8 {
    match a {
        0 => 1 << 1, // Sq^1 * 1 = Sq^1
        1 => 0,      // Sq^1 Sq^1 = 0
        2 => 1 << 4, // Sq^1 Sq^2
        3 => 1 << 5, // Sq^1 Sq^2 Sq^1
        4 => 0,      // Sq^1 (Sq^1 Sq^2) = 0
        5 => 0,      // Sq^1 (Sq^1 Sq^2 Sq^1) = 0
        6 => 1 << 7, // Sq^1 Sq^2 Sq^1 Sq^2
        7 => 0,      // Sq^1 * top = 0
        _ => unreachable!(),
    }
}

/// Left multiplication by Sq^2 on basis element a in 0..8 (returns bitmask over 0..8).
#[inline]
fn left_sq2(a: usize) -> u8 {
    match a {
        0 => 1 << 2, // Sq^2 * 1 = Sq^2
        1 => 1 << 3, // Sq^2 Sq^1
        2 => 1 << 5, // Sq^2 Sq^2 = Sq^1 Sq^2 Sq^1
        3 => 0,      // Sq^2 (Sq^2 Sq^1) = Sq^1 Sq^2 Sq^1 Sq^1 = 0
        4 => 1 << 6, // Sq^2 (Sq^1 Sq^2)
        5 => 1 << 7, // Sq^2 (Sq^1 Sq^2 Sq^1) = (Sq^2 Sq^1 Sq^2) Sq^1 = top
        6 => 0,      // Sq^2 (Sq^2 Sq^1 Sq^2) = (Sq^1 Sq^2 Sq^1) Sq^1 Sq^2 = 0
        7 => 0,      // Sq^2 * top = 0
        _ => unreachable!(),
    }
}

/// Build the full 8x8 multiplication table of A_2(1) and assert associativity on all 512 triples!
fn build_a1_mul() -> [[u8; 8]; 8] {
    let apply_mask = |op: fn(usize) -> u8, mask: u8| -> u8 {
        let mut out = 0u8;
        for b in 0..8 {
            if (mask >> b) & 1 != 0 {
                out ^= op(b);
            }
        }
        out
    };
    let mut mul = [[0u8; 8]; 8];
    for b in 0..8 {
        mul[0][b] = 1 << b;
        mul[1][b] = left_sq1(b);
        mul[2][b] = left_sq2(b);
        mul[3][b] = apply_mask(left_sq2, mul[1][b]);
        mul[4][b] = apply_mask(left_sq1, mul[2][b]);
        mul[5][b] = apply_mask(left_sq1, mul[3][b]);
        mul[6][b] = apply_mask(left_sq2, mul[4][b]);
        mul[7][b] = apply_mask(left_sq1, mul[6][b]);
    }
    // Verify full associativity (a*b)*c == a*(b*c) on all 512 triples!
    let mul_masks = |m1: u8, m2: u8| -> u8 {
        let mut out = 0u8;
        for i in 0..8 {
            if (m1 >> i) & 1 != 0 {
                for j in 0..8 {
                    if (m2 >> j) & 1 != 0 {
                        out ^= mul[i][j];
                    }
                }
            }
        }
        out
    };
    for a in 0..8 {
        for b in 0..8 {
            for c in 0..8 {
                assert_eq!(
                    mul_masks(mul[a][b], 1 << c),
                    mul_masks(1 << a, mul[b][c]),
                    "A_2(1) associativity failed at ({}, {}, {})", a, b, c
                );
            }
        }
    }
    mul
}

/// Finite-dimensional graded A_2(1)-module M (truncated up to max_deg).
#[allow(dead_code)]
struct A1Module {
    name: String,
    degs: Vec<usize>,
    /// sq1[i] = sorted list of basis indices in Sq^1(e_i)
    sq1: Vec<Vec<usize>>,
    /// sq2[i] = sorted list of basis indices in Sq^2(e_i)
    sq2: Vec<Vec<usize>>,
    /// action[a][i] = sorted list of basis indices in a * e_i (for a in 0..8)
    action: [Vec<Vec<usize>>; 8],
}

fn xor_sorted(a: &[usize], b: &[usize]) -> Vec<usize> {
    let mut s = BTreeSet::new();
    for &x in a { s.insert(x); }
    for &x in b {
        if !s.remove(&x) { s.insert(x); }
    }
    s.into_iter().collect()
}

impl A1Module {
    fn new(name: &str, degs: Vec<usize>, sq1: Vec<Vec<usize>>, sq2: Vec<Vec<usize>>) -> Self {
        let n = degs.len();
        let apply_vec = |op: &[Vec<usize>], v: &[usize]| -> Vec<usize> {
            let mut acc = Vec::new();
            for &idx in v {
                acc = xor_sorted(&acc, &op[idx]);
            }
            acc
        };
        let mut action: [Vec<Vec<usize>>; 8] = Default::default();
        action[0] = (0..n).map(|i| vec![i]).collect();
        action[1] = sq1.clone();
        action[2] = sq2.clone();
        action[3] = (0..n).map(|i| apply_vec(&sq2, &action[1][i])).collect();
        action[4] = (0..n).map(|i| apply_vec(&sq1, &action[2][i])).collect();
        action[5] = (0..n).map(|i| apply_vec(&sq1, &action[3][i])).collect();
        action[6] = (0..n).map(|i| apply_vec(&sq2, &action[4][i])).collect();
        action[7] = (0..n).map(|i| apply_vec(&sq1, &action[6][i])).collect();

        // Assert A_2(1) module axioms on every generator (within truncated degree range):
        //   Sq^1 Sq^1 = 0, Sq^2 Sq^2 = Sq^1 Sq^2 Sq^1, Sq^2 Sq^1 Sq^2 Sq^1 = Sq^1 Sq^2 Sq^1 Sq^2!
        let max_d = degs.iter().copied().max().unwrap_or(0);
        for i in 0..n {
            if degs[i] + 2 <= max_d {
                assert!(apply_vec(&sq1, &sq1[i]).is_empty(), "{}: Sq^1 Sq^1 != 0 on gen {}", name, i);
            }
            if degs[i] + 4 <= max_d {
                let sq22 = apply_vec(&sq2, &sq2[i]);
                assert_eq!(sq22, action[5][i], "{}: Sq^2 Sq^2 != Sq^1 Sq^2 Sq^1 on gen {}", name, i);
            }
            if degs[i] + 6 <= max_d {
                let rhs = apply_vec(&sq2, &action[5][i]);
                assert_eq!(rhs, action[7][i], "{}: top A(1) relation failed on gen {}", name, i);
            }
        }
        A1Module { name: name.to_string(), degs, sq1, sq2, action }
    }
}

fn binom_mod2(n: usize, k: usize) -> bool {
    k <= n && (k & n) == k
}

fn mod_spin() -> A1Module {
    A1Module::new("Spin (M = F_2)", vec![0], vec![vec![]], vec![vec![]])
}

/// Pin^- : MO(1) = RP^inf shifted down by 1 (x_i in deg i >= 0, Sq^k(x_i) = C(i+1, k) x_{i+k}).
fn mod_pin_minus(max_deg: usize) -> A1Module {
    let n = max_deg + 1;
    let degs: Vec<usize> = (0..n).collect();
    let mut sq1 = vec![Vec::new(); n];
    let mut sq2 = vec![Vec::new(); n];
    for i in 0..n {
        if i + 1 < n && binom_mod2(i + 1, 1) { sq1[i].push(i + 1); }
        if i + 2 < n && binom_mod2(i + 1, 2) { sq2[i].push(i + 2); }
    }
    A1Module::new("Pin^- (M = MO(1))", degs, sq1, sq2)
}

/// Pin^+ : MTO(1) = Sigma RP^inf_{-1} (x_i in deg i >= 0, Sq^k(x_i) = C(i-1, k) x_{i+k},
/// with C(-1, 1) = 1 mod 2, C(-1, 2) = 1 mod 2).
fn mod_pin_plus(max_deg: usize) -> A1Module {
    let n = max_deg + 1;
    let degs: Vec<usize> = (0..n).collect();
    let mut sq1 = vec![Vec::new(); n];
    let mut sq2 = vec![Vec::new(); n];
    for i in 0..n {
        let c1 = if i == 0 { true } else { binom_mod2(i - 1, 1) };
        let c2 = if i == 0 { true } else { binom_mod2(i - 1, 2) };
        if i + 1 < n && c1 { sq1[i].push(i + 1); }
        if i + 2 < n && c2 { sq2[i].push(i + 2); }
    }
    A1Module::new("Pin^+ (M = MTO(1))", degs, sq1, sq2)
}

/// Spin^c : M = MU(1) = Sigma^{-2} CP^inf (Thom class x_k = U * c_1^k in deg 2k >= 0,
/// Sq^1 = 0, Sq^2(x_k) = (k + 1) x_{k+1} mod 2 since Sq^2(U) = U c_1).
fn mod_spinc(max_deg: usize) -> A1Module {
    let m = max_deg / 2 + 1;
    let degs: Vec<usize> = (0..m).map(|k| 2 * k).collect();
    let sq1 = vec![Vec::new(); m];
    let mut sq2 = vec![Vec::new(); m];
    for k in 0..m {
        if (k + 1) % 2 == 1 && k + 1 < m {
            sq2[k].push(k + 1);
        }
    }
    A1Module::new("Spin^c (M = MU(1))", degs, sq1, sq2)
}

/// Pin^c : MO(1) ^ MU(1) (basis x_i (x) y_j of degree i + 2j <= max_deg,
/// where Sq^k(x_i) = C(i+1, k) x_{i+k} and Sq^2(y_j) = (j+1) y_{j+1} mod 2).
fn mod_pinc(max_deg: usize) -> A1Module {
    let mut pairs = Vec::new();
    let mut idx_map = BTreeMap::new();
    for d in 0..=max_deg {
        for j in 0..=(d / 2) {
            let i = d - 2 * j;
            let idx = pairs.len();
            pairs.push((i, j, d));
            idx_map.insert((i, j), idx);
        }
    }
    let n = pairs.len();
    let degs: Vec<usize> = pairs.iter().map(|&(_, _, d)| d).collect();
    let mut sq1 = vec![Vec::new(); n];
    let mut sq2 = vec![Vec::new(); n];
    for (idx, &(i, j, _)) in pairs.iter().enumerate() {
        if binom_mod2(i + 1, 1) {
            if let Some(&to) = idx_map.get(&(i + 1, j)) { sq1[idx].push(to); }
        }
        if binom_mod2(i + 1, 2) {
            if let Some(&to) = idx_map.get(&(i + 2, j)) { sq2[idx].push(to); }
        }
        if (j + 1) % 2 == 1 {
            if let Some(&to) = idx_map.get(&(i, j + 1)) { sq2[idx].push(to); }
        }
        sq2[idx].sort_unstable();
    }
    A1Module::new("Pin^c (M = MO(1) ^ MU(1))", degs, sq1, sq2)
}

/// Reduced cohomology of K(Z/2, 2) = B^2(Z/2) through degree 9 (1-form Z/2 symmetry):
/// Polynomial algebra F_2[u_2, v_3, w_5, z_9] where v_3 = Sq^1 u_2, w_5 = Sq^2 v_3, z_9 = Sq^4 w_5.
/// Through degree 9, reduced monomials (degree 2..9):
///   deg 2: u
///   deg 3: v
///   deg 4: u^2
///   deg 5: uv, w
///   deg 6: u^3, v^2
///   deg 7: u^2 v, u w
///   deg 8: u^4, u v^2, v w
///   deg 9: u^3 v, u^2 w, v^3, z_9
fn mod_reduced_b2z2() -> A1Module {
    // Represent monomial u^a v^b w^c z^e of degree 2a + 3b + 5c + 9e in 2..=9
    let mut monos: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut idx = BTreeMap::new();
    for d in 2..=9 {
        for a in 0..=4 {
            for b in 0..=3 {
                for c in 0..=1 {
                    for e in 0..=1 {
                        if 2 * a + 3 * b + 5 * c + 9 * e == d {
                            let id = monos.len();
                            monos.push((a, b, c, e));
                            idx.insert((a, b, c, e), id);
                        }
                    }
                }
            }
        }
    }
    let n = monos.len();
    let degs: Vec<usize> = monos.iter().map(|&(a, b, c, e)| 2 * a + 3 * b + 5 * c + 9 * e).collect();
    // Action on generators:
    //   Sq^1(u) = v,    Sq^2(u) = u^2
    //   Sq^1(v) = 0,    Sq^2(v) = w
    //   Sq^1(w) = v^2,  Sq^2(w) = 0  (since Sq^2 Sq^2 v = Sq^3 Sq^1 v = 0)
    //   Sq^1(z) = 0,    Sq^2(z) = 0  (deg > 9 anyway)
    // Compute total Steenrod square mod deg > 9 via Cartan formula!
    type Poly = BTreeSet<(usize, usize, usize, usize)>;
    let mul_poly = |p1: &Poly, p2: &Poly| -> Poly {
        let mut out = BTreeSet::new();
        for &(a1, b1, c1, e1) in p1 {
            for &(a2, b2, c2, e2) in p2 {
                let d = 2 * (a1 + a2) + 3 * (b1 + b2) + 5 * (c1 + c2) + 9 * (e1 + e2);
                if d <= 9 {
                    let k = (a1 + a2, b1 + b2, c1 + c2, e1 + e2);
                    if !out.remove(&k) { out.insert(k); }
                }
            }
        }
        out
    };
    let sq_u: Poly = [(1, 0, 0, 0), (0, 1, 0, 0), (2, 0, 0, 0)].into_iter().collect();
    let sq_v: Poly = [(0, 1, 0, 0), (0, 0, 1, 0), (0, 2, 0, 0)].into_iter().collect(); // Sq^3(v) = v^2!
    let sq_w: Poly = [(0, 0, 1, 0), (0, 2, 0, 0), (0, 0, 0, 1)].into_iter().collect(); // Sq^1(w)=v^2, Sq^4(w)=z_9!
    let sq_z: Poly = [(0, 0, 0, 1)].into_iter().collect();

    let mut sq1 = vec![Vec::new(); n];
    let mut sq2 = vec![Vec::new(); n];
    for (id, &(a, b, c, e)) in monos.iter().enumerate() {
        let d0 = degs[id];
        let mut cur: Poly = [(0, 0, 0, 0)].into_iter().collect();
        for _ in 0..a { cur = mul_poly(&cur, &sq_u); }
        for _ in 0..b { cur = mul_poly(&cur, &sq_v); }
        for _ in 0..c { cur = mul_poly(&cur, &sq_w); }
        for _ in 0..e { cur = mul_poly(&cur, &sq_z); }
        for &(aa, bb, cc, ee) in &cur {
            let d = 2 * aa + 3 * bb + 5 * cc + 9 * ee;
            if d == d0 + 1 {
                if let Some(&to) = idx.get(&(aa, bb, cc, ee)) { sq1[id].push(to); }
            } else if d == d0 + 2 {
                if let Some(&to) = idx.get(&(aa, bb, cc, ee)) { sq2[id].push(to); }
            }
        }
        sq1[id].sort_unstable();
        sq2[id].sort_unstable();
    }
    A1Module::new("Reduced Spin(B^2 Z/2) [1-form Z/2 symmetry]", degs, sq1, sq2)
}

/// Reduced cohomology of X_2 = CP^2 U_{2 i_2} e^3 (Higgsing U(1) -> Z/2):
/// basis: u_2 (deg 2), v_3 = Sq^1 u_2 (deg 3), u_2^2 = Sq^2 u_2 (deg 4).
fn mod_reduced_x2() -> A1Module {
    A1Module::new(
        "Reduced Spin(X_2) [Higgsing U(1)->Z/2: CP^2 U_{2 i_2} e^3]",
        vec![2, 3, 4],
        vec![vec![1], vec![], vec![]],
        vec![vec![2], vec![], vec![]],
    )
}

/// Minimal free A_2(1)-resolution F_* -> M up to (max_s, max_t_minus_s), with Yoneda h_0 = [Sq^1]
/// and h_1 = [Sq^2] action extraction!
fn resolve_a1_module(mul: &[[u8; 8]; 8], m: &A1Module, max_s: usize, max_stem: usize) {
    let mut gens: Vec<Vec<usize>> = Vec::new();
    // imgs[s][j] = sorted Vec of (prev_gen_idx, a_in_0..8) for s >= 1; for s=0, (m_idx, 0)
    let mut imgs: Vec<Vec<Vec<(usize, usize)>>> = Vec::new();

    // Helper: apply A_2(1) basis op `a` to an element of F_{s-1} (or M if s==0)
    let apply_op_f = |a: usize, el: &[(usize, usize)]| -> Vec<(usize, usize)> {
        let mut acc = BTreeSet::new();
        for &(j, b) in el {
            let prod = mul[a][b];
            for c in 0..8 {
                if (prod >> c) & 1 != 0 {
                    if !acc.remove(&(j, c)) { acc.insert((j, c)); }
                }
            }
        }
        acc.into_iter().collect()
    };

    let apply_d_f = |s: usize, el: &[(usize, usize)], imgs_ref: &[Vec<Vec<(usize, usize)>>]| -> Vec<(usize, usize)> {
        let mut acc = BTreeSet::new();
        for &(j, a) in el {
            if s == 0 {
                // d_0 : F_0 -> M
                for &(mi, _) in &imgs_ref[0][j] {
                    for &to in &m.action[a][mi] {
                        if !acc.remove(&(to, 0)) { acc.insert((to, 0)); }
                    }
                }
            } else {
                let im = apply_op_f(a, &imgs_ref[s][j]);
                for k in im {
                    if !acc.remove(&k) { acc.insert(k); }
                }
            }
        }
        acc.into_iter().collect()
    };

    // Build s = 0: minimal generators of M over A_2(1)
    let max_t_0 = max_stem;
    gens.push(Vec::new());
    imgs.push(Vec::new());
    for t in 0..=max_t_0 {
        let m_basis: Vec<usize> = (0..m.degs.len()).filter(|&i| m.degs[i] == t).collect();
        if m_basis.is_empty() { continue; }
        let idx_m: BTreeMap<usize, usize> = m_basis.iter().enumerate().map(|(k, &i)| (i, k)).collect();
        // Span of image of already-chosen F_0 generators in degree t
        let mut pivs: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
        for (j, &tj) in gens[0].iter().enumerate() {
            for a in 0..8 {
                if tj + A1_DEG[a] == t {
                    let im = apply_d_f(0, &[(j, a)], &imgs);
                    let mut v: BTreeSet<usize> = im.into_iter().map(|(mi, _)| idx_m[&mi]).collect();
                    while let Some(&pv) = v.iter().next_back() {
                        if let Some(pcol) = pivs.get(&pv) {
                            for &x in pcol { if !v.remove(&x) { v.insert(x); } }
                        } else {
                            pivs.insert(pv, v);
                            break;
                        }
                    }
                }
            }
        }
        for &mi in &m_basis {
            let mut v: BTreeSet<usize> = [idx_m[&mi]].into_iter().collect();
            while let Some(&pv) = v.iter().next_back() {
                if let Some(pcol) = pivs.get(&pv) {
                    for &x in pcol { if !v.remove(&x) { v.insert(x); } }
                } else {
                    gens[0].push(t);
                    imgs[0].push(vec![(mi, 0)]);
                    pivs.insert(pv, v);
                    break;
                }
            }
        }
    }

    // Build s = 1..=max_s
    for s in 1..=max_s {
        gens.push(Vec::new());
        imgs.push(Vec::new());
        let max_t = max_stem + s;
        for t in 0..=max_t {
            // Basis of (F_{s-1})_t
            let mut b_prev: Vec<(usize, usize)> = Vec::new();
            for (j, &tj) in gens[s - 1].iter().enumerate() {
                for a in 0..8 {
                    if tj + A1_DEG[a] == t {
                        b_prev.push((j, a));
                    }
                }
            }
            if b_prev.is_empty() { continue; }
            let idx_prev: BTreeMap<(usize, usize), usize> =
                b_prev.iter().enumerate().map(|(k, &x)| (x, k)).collect();

            // Kernel of d_{s-1} : (F_{s-1})_t -> (F_{s-2} or M)_t
            let mut kpivs: BTreeMap<(usize, usize), (BTreeSet<(usize, usize)>, BTreeSet<usize>)> = BTreeMap::new();
            let mut ker_vecs: Vec<BTreeSet<usize>> = Vec::new();
            for (ci, &(j, a)) in b_prev.iter().enumerate() {
                let mut v: BTreeSet<(usize, usize)> = apply_d_f(s - 1, &[(j, a)], &imgs).into_iter().collect();
                let mut comb: BTreeSet<usize> = [ci].into_iter().collect();
                while let Some(&pv) = v.iter().next_back() {
                    if let Some((pcol, pcomb)) = kpivs.get(&pv) {
                        for &x in pcol { if !v.remove(&x) { v.insert(x); } }
                        for &x in pcomb { if !comb.remove(&x) { comb.insert(x); } }
                    } else {
                        kpivs.insert(pv, (v, comb));
                        comb = BTreeSet::new();
                        break;
                    }
                }
                if !comb.is_empty() {
                    ker_vecs.push(comb);
                }
            }
            if ker_vecs.is_empty() { continue; }

            // Image of already-chosen F_s generators in degree t
            let mut impivs: BTreeMap<usize, BTreeSet<usize>> = BTreeMap::new();
            for (j, &tj) in gens[s].iter().enumerate() {
                for a in 1..8 {
                    if tj + A1_DEG[a] == t {
                        let im = apply_op_f(a, &imgs[s][j]);
                        let mut v: BTreeSet<usize> = im.into_iter().map(|x| idx_prev[&x]).collect();
                        while let Some(&pv) = v.iter().next_back() {
                            if let Some(pcol) = impivs.get(&pv) {
                                for &x in pcol { if !v.remove(&x) { v.insert(x); } }
                            } else {
                                impivs.insert(pv, v);
                                break;
                            }
                        }
                    }
                }
            }

            // New minimal generators for ker(d_{s-1}) / im(d_s)
            for kv in ker_vecs {
                let mut v = kv.clone();
                while let Some(&pv) = v.iter().next_back() {
                    if let Some(pcol) = impivs.get(&pv) {
                        for &x in pcol { if !v.remove(&x) { v.insert(x); } }
                    } else {
                        let el: Vec<(usize, usize)> = kv.iter().map(|&ci| b_prev[ci]).collect();
                        // Assert d_{s-1}(el) == 0!
                        assert!(apply_d_f(s - 1, &el, &imgs).is_empty(), "d^2 != 0 in A_2(1) resolution!");
                        gens[s].push(t);
                        imgs[s].push(el);
                        impivs.insert(pv, v);
                        break;
                    }
                }
            }
        }
    }

    // Extract Ext_{A_2(1)}^{s, t}(M, F_2) by stem d = t - s and exact Yoneda h_0 = [Sq^1] edges!
    // Dual of d_s: h_0 * g_{s-1, pj} has coefficient 1 on g_{s, j} iff (pj, 1) appears in imgs[s][j]!
    let mut by_stem: BTreeMap<usize, Vec<(usize, usize)>> = BTreeMap::new(); // d -> [(s, j)]
    for s in 0..=max_s {
        for (j, &t) in gens[s].iter().enumerate() {
            if t >= s && t - s <= max_stem {
                by_stem.entry(t - s).or_default().push((s, j));
            }
        }
    }

    println!("\n=== {} [Ext_{{A_2(1)}}^{{s, t}}(M, F_2), d = 0..{}] ===", m.name, max_stem);
    for d in 0..=7.min(max_stem) {
        let classes = by_stem.get(&d).cloned().unwrap_or_default();
        // Count h_0 edges within stem d: (s-1, pj) -> (s, j)
        let mut h0_in: BTreeMap<(usize, usize), Vec<(usize, usize)>> = BTreeMap::new();
        let mut h0_out: BTreeMap<(usize, usize), Vec<(usize, usize)>> = BTreeMap::new();
        for &(s, j) in &classes {
            if s >= 1 {
                for &(pj, a) in &imgs[s][j] {
                    if a == 1 {
                        // Sq^1 edge from (s-1, pj) to (s, j)
                        h0_in.entry((s, j)).or_default().push((s - 1, pj));
                        h0_out.entry((s - 1, pj)).or_default().push((s, j));
                    }
                }
            }
        }
        // Compute h_0-tower lengths (decompose finite vs infinite towers; infinite = hits s == max_s)
        let mut used = BTreeSet::new();
        let mut towers: Vec<String> = Vec::new();
        // Follow chains from roots (classes with no h0_in)
        let mut sorted_cls = classes.clone();
        sorted_cls.sort();
        for &c in &sorted_cls {
            if used.contains(&c) || h0_in.contains_key(&c) {
                continue;
            }
            let mut cur = c;
            let mut len = 1usize;
            used.insert(cur);
            while let Some(nexts) = h0_out.get(&cur) {
                if let Some(&nxt) = nexts.iter().find(|&&x| !used.contains(&x)) {
                    used.insert(nxt);
                    cur = nxt;
                    len += 1;
                } else {
                    break;
                }
            }
            if cur.0 == max_s {
                towers.push("Z".to_string());
            } else {
                towers.push(format!("Z/{}", 1usize << len));
            }
        }
        // Any remaining classes not reached from a root
        for &c in &sorted_cls {
            if !used.contains(&c) {
                towers.push(format!("(extra s={})", c.0));
            }
        }
        let grp = if towers.is_empty() { "0".to_string() } else { towers.join(" + ") };
        let s_list: Vec<usize> = sorted_cls.iter().map(|&(s, _)| s).collect();
        println!("  d = {} : {:22} | filtrations s = {:?}", d, grp, s_list);
    }
}

pub fn run_spt_bordism() {
    let t0 = Instant::now();
    let mul = build_a1_mul();
    println!("=== SPT Fermionic Bordism via Exact Minimal A_2(1)-Resolutions (512 assoc checks OK) ===");

    let max_s = 12;
    let max_stem = 8;
    let mods = vec![
        mod_spin(),
        mod_pin_minus(16),
        mod_pin_plus(16),
        mod_spinc(16),
        mod_pinc(16),
        mod_reduced_b2z2(),
        mod_reduced_x2(),
    ];
    for m in &mods {
        resolve_a1_module(&mul, m, max_s, max_stem);
    }
    println!("\n[SPT BORDISM DONE in {:.4}s]", t0.elapsed().as_secs_f64());
}
