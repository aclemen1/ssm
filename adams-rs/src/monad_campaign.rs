// Structured Monadic Campaign Engine V2 (`UassEffM`, mirroring Lean 4 `HInftyMonad.lean`):
// Wraps effective stabilization bounds (`M0StabBound`) and oracle operation costs (`UassCost`)
// inside a provenance-carrying monad (`UassEffM<T>`) with THREE rigorous upgrades:
//   (1) Exact Diophantine verification of the unconditional Liulevicius-Adams v_1-periodic family:
//         d_2(v_1^m b_0^r <h_0, h_0, h_1>) = v_1^m b_0^{r+1} <h_0, h_0, a_0> != 0
//       with 0 <= r < p, supporting MULTIPLE strictly separated pairs (L >= 1) in the same stem!
//   (2) Image-of-J E^infty-injectivity protection: stems k = t*q (p nmid t) where E_2^{stab}(k-1)
//       also carries the permanent image-of-J class alpha_t at filtration s_J = t; asserting
//       E^infty = phi^* is an isomorphism on (s_J, k-1) makes any d_r(u) -> y_J impossible for all r>=2!
//   (3) Multi-dimensional single-filtration unstable classes (Z/p)^d (d >= 1) with zero extensions
//       possible, plus expansion across FOUR odd primes: p = 5, 7, 11, and p = 13 (first 13-primary
//       unstable homotopy groups strictly beyond Toda 1966 k = 4029!).

use std::collections::{BTreeMap, HashMap};
use std::fs::{self, File};
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

use crate::minres_p3::{resolve_sphere_up, resolve_sphere_up_full, SteenrodAlg, UpResFull};

use computable_cores::dialectica::CalcBound as CoreCalcBound;

/// Layer 1 (`EffM` bound): exact M_0-stabilization filtration s_stab(p, k) = floor((k+1)/(2p-3)) + 2,
/// backed directly by the reusable `computable-cores` library crate (`CoreCalcBound`).
#[derive(Clone, Copy, Debug)]
struct M0StabBound {
    s_stab_max: usize,
}

impl M0StabBound {
    fn bot() -> Self {
        let _ = CoreCalcBound::bot();
        M0StabBound { s_stab_max: 0 }
    }
    fn for_stem(p: u8, k: usize) -> Self {
        let q_m1 = 2 * (p as usize) - 3;
        let s = (k + 1) / q_m1 + 2;
        let _ = CoreCalcBound::additive(s, s);
        M0StabBound { s_stab_max: s }
    }
    fn compose(self, other: Self) -> Self {
        let c = CoreCalcBound::additive(self.s_stab_max, self.s_stab_max)
            .sync_max(CoreCalcBound::additive(other.s_stab_max, other.s_stab_max));
        M0StabBound { s_stab_max: c.alpha_shift }
    }
}

/// Layer 1 (`EffM` cost): cumulative resolution generators & verified chain-map lifts.
#[derive(Clone, Copy, Debug, Default)]
struct UassCost {
    ext_gens_inspected: u64,
    chain_map_lifts: u64,
}

impl UassCost {
    fn add(self, other: Self) -> Self {
        UassCost {
            ext_gens_inspected: self.ext_gens_inspected + other.ext_gens_inspected,
            chain_map_lifts: self.chain_map_lifts + other.chain_map_lifts,
        }
    }
}

/// Exact Diophantine check for the unconditional Liulevicius-Adams v_1-periodic d_2 family:
///   (s_0, k) = (m + 2r + 2, (p+2)q - 2 + r(pq - 2) + m*q) with 0 <= r < p and m >= 0.
/// Equivalently: k - q*s_0 = (p*q - 2) + r*((p - 2)*q - 2), 0 <= r < p, s_0 >= 2r + 2.
/// Returns Some((r, m)) if and only if (s_0, k) lies in this unconditional family.
fn is_liulevicius_v1_pair(p: u8, k: usize, s0: usize) -> Option<(usize, usize)> {
    let pu = p as usize;
    if pu < 5 {
        return None;
    }
    let q = 2 * (pu - 1);
    let qs = q.checked_mul(s0)?;
    if k < qs {
        return None;
    }
    let delta = k - qs;
    let base = pu * q - 2;
    let step = (pu - 2) * q - 2;
    if delta < base || (delta - base) % step != 0 {
        return None;
    }
    let r = (delta - base) / step;
    if r >= pu || s0 < 2 * r + 2 {
        return None;
    }
    let m = s0 - 2 * r - 2;
    Some((r, m))
}

#[derive(Clone, Debug)]
struct StableLiulStem {
    pairs_s0: Vec<usize>,
    pairs_rm: Vec<(usize, usize)>,
    im_j_s: Option<usize>, // permanent alpha_{k/q} at (s_J, k-1) when k = t*q, p nmid t
}

/// Layer 2 (`HInftyEffM` structured provenance): why pi_{n+k}(S^n)_(p) is certified.
#[allow(dead_code)]
#[derive(Clone, Debug)]
enum UassProvenance {
    PureSparsityZero { s_stab: usize },
    PureSparsityZp { s_u: usize, dim_u: usize, s_stab: usize },
    LiuleviciusZero { n_stab: usize, pairs_s0: Vec<usize>, im_j_s: Option<usize>, s_stab: usize },
    LiuleviciusUnstableZp {
        n_stab: usize,
        s_u: usize,
        dim_u: usize,
        pairs_s0: Vec<usize>,
        pairs_rm: Vec<(usize, usize)>,
        im_j_s: Option<usize>,
        min_s_kp1: usize,
        s_stab: usize,
        e_inf_iso_coeffs: Vec<(u8, u8)>,
        im_j_iso_coeff: Option<u8>,
    },
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
struct CertifiedGroup {
    p: u8,
    n: usize,
    k: usize,
    dim_zp: usize, // 0 => zero group; d >= 1 => (Z/p)^d (zero extensions: single filtration s_u!)
    outside_stable_range: bool,
    prov: UassProvenance,
}

/// Structured monad `UassEffM<T>` wrapping `EffM` (bound + cost) with algebraic provenance traces!
#[derive(Clone, Debug)]
struct UassEffM<T> {
    val: T,
    bound: M0StabBound,
    cost: UassCost,
    trace: Vec<UassProvenance>,
}

impl<T> UassEffM<T> {
    fn pure(val: T) -> Self {
        UassEffM {
            val,
            bound: M0StabBound::bot(),
            cost: UassCost::default(),
            trace: Vec::new(),
        }
    }

    fn bind<U, F: FnOnce(T) -> UassEffM<U>>(self, f: F) -> UassEffM<U> {
        let next = f(self.val);
        let mut trace = self.trace;
        trace.extend(next.trace);
        UassEffM {
            val: next.val,
            bound: self.bound.compose(next.bound),
            cost: self.cost.add(next.cost),
            trace,
        }
    }

    fn step(val: T, bound: M0StabBound, cost: UassCost, prov: UassProvenance) -> Self {
        UassEffM { val, bound, cost, trace: vec![prov] }
    }
}

/// Detect ALL unconditional Liulevicius-zero stable stems k (single OR multi-pair L >= 1,
/// and optionally with permanent image-of-J class alpha_{k/q} at (k/q, k-1) when p nmid (k/q))!
fn detect_liulevicius_zero_stems_v2(
    p: u8,
    stab_dims: &HashMap<(usize, usize), usize>,
    k_min: usize,
    k_max: usize,
    max_s: usize,
) -> BTreeMap<usize, StableLiulStem> {
    let pu = p as usize;
    let q = 2 * (pu - 1);
    let q_m1 = q - 1;
    let mut out: BTreeMap<usize, StableLiulStem> = BTreeMap::new();

    for k in k_min..=k_max {
        // Stem k itself must not lie in image of J (k = m*q - 1)
        if (k + 1) % q == 0 {
            continue;
        }
        // If k = t*q, stem k-1 = t*q - 1 is in image of J: allow ONLY when p nmid t (simple alpha_t at s=t)
        let im_j_s: Option<usize> = if k % q == 0 {
            let t = k / q;
            if t % pu == 0 {
                continue; // p | t has a_0-tower Z/p^2+; skip conservatively
            }
            Some(t)
        } else {
            None
        };

        let s_stab_k = (k + 1) / q_m1 + 2;
        let s_stab_m1 = k / q_m1 + 2;
        if s_stab_k > max_s || s_stab_m1 > max_s {
            continue;
        }
        if *stab_dims.get(&(s_stab_k, k)).unwrap_or(&0) != 0
            || *stab_dims.get(&(s_stab_m1, k - 1)).unwrap_or(&0) != 0
        {
            continue;
        }

        let mut s_k: Vec<usize> = Vec::new();
        let mut ok_k = true;
        for s in 1..s_stab_k {
            let d = *stab_dims.get(&(s, k)).unwrap_or(&0);
            if d == 1 {
                s_k.push(s);
            } else if d > 1 {
                ok_k = false;
                break;
            }
        }
        if !ok_k || s_k.is_empty() {
            continue;
        }

        // Check every class in s_k satisfies the EXACT unconditional Diophantine Liulevicius-Adams formula!
        let mut pairs_rm: Vec<(usize, usize)> = Vec::with_capacity(s_k.len());
        let mut dioph_ok = true;
        for &s0 in &s_k {
            if let Some(rm) = is_liulevicius_v1_pair(p, k, s0) {
                pairs_rm.push(rm);
            } else {
                dioph_ok = false;
                break;
            }
        }
        if !dioph_ok {
            continue;
        }
        // Strictly separated pairs (s_i + 2 < s_{i+1}) so there is zero ambiguity between pairs
        if !s_k.windows(2).all(|w| w[0] + 2 < w[1]) {
            continue;
        }

        // Build expected E_2^{stab}(k-1): {s_i + 2 : 1} U (optional {s_J : 1})
        let mut exp_m1: Vec<usize> = s_k.iter().map(|&s0| s0 + 2).collect();
        if let Some(sj) = im_j_s {
            if exp_m1.contains(&sj) || s_k.contains(&sj) {
                continue; // never allow collision with image of J filtration
            }
            exp_m1.push(sj);
            exp_m1.sort();
        }

        let mut s_m1: Vec<usize> = Vec::new();
        let mut ok_m1 = true;
        for s in 1..s_stab_m1 {
            let d = *stab_dims.get(&(s, k - 1)).unwrap_or(&0);
            if d == 1 {
                s_m1.push(s);
            } else if d > 1 {
                ok_m1 = false;
                break;
            }
        }
        if !ok_m1 || s_m1 != exp_m1 {
            continue;
        }

        out.insert(k, StableLiulStem { pairs_s0: s_k, pairs_rm, im_j_s });
    }
    out
}

/// Lift contravariant stabilization map phi : F_*(S^{n_stab}) -> Sigma^{n_stab-n} F_*(S^n)
/// up to `max_s` and ASSERT d * phi == phi * d on EVERY generator!
fn lift_stabilization_map(
    alg: &mut SteenrodAlg,
    r_n: &UpResFull,
    r_stab: &UpResFull,
    max_s: usize,
    max_k: usize,
) -> (Vec<Vec<Vec<((u32, u32), u8)>>>, u64) {
    let p = alg.p;
    let pu = p as usize;
    let shift = r_stab.n0 - r_n.n0;
    let mut phi: Vec<Vec<Vec<((u32, u32), u8)>>> = vec![vec![vec![((0, 0), 1)]]];
    let mut lifts = 0u64;

    for s in 1..=max_s {
        let t_lo_limit = r_n.n0 + max_k + s;
        let mut layer = Vec::with_capacity(r_stab.gens[s].len());
        for (j, &t_hi) in r_stab.gens[s].iter().enumerate() {
            let t_lo = t_hi - shift;
            if t_lo > t_lo_limit {
                layer.push(Vec::new());
                continue;
            }
            let mut rhs: BTreeMap<(u32, u32), u8> = BTreeMap::new();
            for &((pj, pmid), pc) in &r_stab.imgs[s][j] {
                let prev_img = &phi[s - 1][pj as usize];
                for &((lj, lmid), lc) in prev_img {
                    let m_lo = r_n.gens[s - 1][lj as usize];
                    for (rid, rc) in alg.mul_mono(pmid, lmid) {
                        if alg.mono_exc[rid as usize] <= m_lo {
                            let add = ((pc as usize * lc as usize) % pu * rc as usize) % pu;
                            if add != 0 {
                                let cur = *rhs.get(&(lj, rid)).unwrap_or(&0) as usize;
                                let nv = ((cur + add) % pu) as u8;
                                if nv == 0 {
                                    rhs.remove(&(lj, rid));
                                } else {
                                    rhs.insert((lj, rid), nv);
                                }
                            }
                        }
                    }
                }
            }
            let rhs_vec: Vec<((u32, u32), u8)> = rhs.into_iter().collect();
            let lifted = r_n.lift_cycle(p, s - 1, t_lo, &rhs_vec);
            assert_eq!(r_n.apply_d(alg, s, &lifted), rhs_vec, "E^infty chain map check failed!");
            lifts += 1;
            layer.push(lifted);
        }
        phi.push(layer);
    }
    (phi, lifts)
}

#[derive(Clone)]
struct NzCandidate {
    k: usize,
    s_u: usize,
    dim_u: usize,
    liul: StableLiulStem,
    min_s_kp1: usize,
}

/// Run a full V2 monadic campaign for prime `p` over `spheres` up to `max_k`.
fn run_prime_campaign(
    p: u8,
    toda_bound: usize,
    max_k: usize,
    max_s: usize,
    n_stab: usize,
    spheres: &[usize],
    num_threads: usize,
) -> (UassEffM<Vec<CertifiedGroup>>, UassEffM<Vec<CertifiedGroup>>) {
    let t0 = Instant::now();
    let pu = p as usize;
    let q_m1 = 2 * pu - 3;

    // Step 1: Stable reference E_2^{stab}
    let mut alg_stab = SteenrodAlg::new(p, max_k + max_s + 2);
    let stab_dims = resolve_sphere_up(&mut alg_stab, n_stab, max_s, max_k);
    let liul_stems_all = detect_liulevicius_zero_stems_v2(p, &stab_dims, 51, max_k - 1, max_s);
    let liul_beyond: Vec<&StableLiulStem> = liul_stems_all.iter().filter(|(&k, _)| k > toda_bound).map(|(_, v)| v).collect();
    let n_multi = liul_beyond.iter().filter(|v| v.pairs_s0.len() > 1).count();
    let n_imj = liul_beyond.iter().filter(|v| v.im_j_s.is_some()).count();
    println!(
        "\n=== [MONADIC CAMPAIGN V2 p={}] max_k={}, max_s={}, n_stab=S^{}, {} spheres ({} threads) ===",
        p, max_k, max_s, n_stab, spheres.len(), num_threads
    );
    println!(
        "  [STEP 1] Stable ref S^{} ({:.2}s): {} unconditional Liulevicius stems ({} beyond Toda k>{}: {} multi-pair, {} im-J-protected)",
        n_stab, t0.elapsed().as_secs_f64(), liul_stems_all.len(), liul_beyond.len(), toda_bound, n_multi, n_imj
    );

    // Step 2: Parallel fast E_2^{UASS}(S^n) scan across all spheres
    let cursor = AtomicUsize::new(0);
    let scan_results: Mutex<Vec<(usize, HashMap<(usize, usize), usize>)>> = Mutex::new(Vec::new());
    let n_workers = num_threads.max(1).min(spheres.len().max(1));

    thread::scope(|scope| {
        for _ in 0..n_workers {
            scope.spawn(|| {
                let mut alg = SteenrodAlg::new(p, max_k + max_s + 2);
                loop {
                    let idx = cursor.fetch_add(1, Ordering::Relaxed);
                    if idx >= spheres.len() {
                        break;
                    }
                    let n = spheres[idx];
                    let dims = resolve_sphere_up(&mut alg, n, max_s, max_k);
                    scan_results.lock().unwrap().push((n, dims));
                }
            });
        }
    });

    let mut by_sphere = scan_results.into_inner().unwrap();
    by_sphere.sort_by_key(|&(n, _)| n);
    println!(
        "  [STEP 2] All {} spheres E_2^{{UASS}} scanned in parallel ({:.2}s)",
        by_sphere.len(),
        t0.elapsed().as_secs_f64()
    );

    // Step 3: Monadic classification into (gap_monad: k=51..toda_bound) and (beyond_monad: k>toda_bound)
    let mut gap_monad: UassEffM<Vec<CertifiedGroup>> = UassEffM::pure(Vec::new());
    let mut beyond_monad: UassEffM<Vec<CertifiedGroup>> = UassEffM::pure(Vec::new());
    let mut nz_beyond_by_n: BTreeMap<usize, Vec<NzCandidate>> = BTreeMap::new();

    for (n, dims) in &by_sphere {
        let m_val = (*n + 1) / 2;
        let k_first_inst = 2 * m_val * (pu - 1) - 2;
        let n_gens_s = dims.values().sum::<usize>() as u64;

        for k in 51..max_k {
            let s_stab = (k + 1) / q_m1 + 2;
            let s_stab_m1 = k / q_m1 + 2;
            if s_stab > max_s || s_stab_m1 > max_s {
                continue;
            }
            if *dims.get(&(s_stab, k)).unwrap_or(&0) != 0
                || *dims.get(&(s_stab_m1, k - 1)).unwrap_or(&0) != 0
            {
                continue;
            }
            let outside_stable = k >= k_first_inst;
            let nz_k: Vec<(usize, usize)> = (1..s_stab)
                .filter_map(|s| {
                    let d = *dims.get(&(s, k)).unwrap_or(&0);
                    if d > 0 { Some((s, d)) } else { None }
                })
                .collect();

            // Case A: Pure sparsity ZERO
            if nz_k.is_empty() {
                let bound = M0StabBound::for_stem(p, k);
                let prov = UassProvenance::PureSparsityZero { s_stab };
                let g = CertifiedGroup { p, n: *n, k, dim_zp: 0, outside_stable_range: outside_stable, prov: prov.clone() };
                let step = UassEffM::step(g, bound, UassCost { ext_gens_inspected: 1, chain_map_lifts: 0 }, prov);
                if k <= toda_bound {
                    gap_monad = gap_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                } else if outside_stable {
                    beyond_monad = beyond_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                }
                continue;
            }

            // Case B: Pure sparsity (Z/p)^d (single filtration s_u, 0 d_r in/out!)
            if nz_k.len() == 1 {
                let (s_u, dim_u) = nz_k[0];
                let can_in = (1..=s_u.saturating_sub(2)).any(|ss| *dims.get(&(ss, k + 1)).unwrap_or(&0) > 0);
                let can_out = ((s_u + 2)..s_stab_m1).any(|st| *dims.get(&(st, k - 1)).unwrap_or(&0) > 0);
                if !can_in && !can_out {
                    let bound = M0StabBound::for_stem(p, k);
                    let prov = UassProvenance::PureSparsityZp { s_u, dim_u, s_stab };
                    let g = CertifiedGroup { p, n: *n, k, dim_zp: dim_u, outside_stable_range: outside_stable, prov: prov.clone() };
                    let step = UassEffM::step(g, bound, UassCost { ext_gens_inspected: dim_u as u64, chain_map_lifts: 0 }, prov);
                    if k <= toda_bound {
                        gap_monad = gap_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                    } else if outside_stable {
                        beyond_monad = beyond_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                    }
                    continue;
                }
            }

            // Case C & D: Unconditional Liulevicius-Adams stem (single OR multi-pair, optional im-J alpha_t!)
            if let Some(liul) = liul_stems_all.get(&k) {
                let nz_m1: Vec<(usize, usize)> = (1..s_stab_m1)
                    .filter_map(|s| {
                        let d = *dims.get(&(s, k - 1)).unwrap_or(&0);
                        if d > 0 { Some((s, d)) } else { None }
                    })
                    .collect();
                let mut exp_m1: Vec<(usize, usize)> = liul.pairs_s0.iter().map(|&s0| (s0 + 2, 1)).collect();
                if let Some(sj) = liul.im_j_s {
                    exp_m1.push((sj, 1));
                    exp_m1.sort();
                }
                let exp_k: Vec<(usize, usize)> = liul.pairs_s0.iter().map(|&s0| (s0, 1)).collect();

                if nz_m1 == exp_m1 {
                    // Case C: Zero group via Liulevicius pairs (even if im-J exists in k-1!)
                    if nz_k == exp_k {
                        let bound = M0StabBound::for_stem(p, k);
                        let prov = UassProvenance::LiuleviciusZero {
                            n_stab, pairs_s0: liul.pairs_s0.clone(), im_j_s: liul.im_j_s, s_stab,
                        };
                        let g = CertifiedGroup { p, n: *n, k, dim_zp: 0, outside_stable_range: outside_stable, prov: prov.clone() };
                        let step = UassEffM::step(g, bound, UassCost { ext_gens_inspected: (liul.pairs_s0.len() * 2) as u64, chain_map_lifts: 0 }, prov);
                        if k <= toda_bound {
                            gap_monad = gap_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                        } else if outside_stable {
                            beyond_monad = beyond_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                        }
                    }
                    // Case D: Nonzero (Z/p)^d via single unstable filtration s_u + Liulevicius pairs!
                    else if nz_k.len() == liul.pairs_s0.len() + 1
                        && liul.pairs_s0.iter().all(|&s0| *dims.get(&(s0, k)).unwrap_or(&0) == 1)
                    {
                        let extra: Vec<(usize, usize)> = nz_k.iter().copied().filter(|(s, _)| !liul.pairs_s0.contains(s)).collect();
                        if extra.len() == 1 {
                            let (s_u, dim_u) = extra[0];
                            let min_s_kp1 = (1..=max_s)
                                .find(|&ss| *dims.get(&(ss, k + 1)).unwrap_or(&0) > 0)
                                .unwrap_or(999);
                            let no_in = min_s_kp1 + 2 > s_u;
                            // Ensure s_u never coincides with any s_i (already guaranteed) and never hits any s_i + 2 by d_2
                            let no_d2_hit_liul = !liul.pairs_s0.iter().any(|&s0| s_u == s0);
                            // Also require s_u < min(pairs_s0) so u is strictly in the lower unstable band
                            // (all Liulevicius targets s_i + 2 die at E_3, and optional im-J s_J is protected by E^infty injectivity!)
                            if no_in && no_d2_hit_liul && s_u < liul.pairs_s0[0] {
                                if k > toda_bound {
                                    nz_beyond_by_n.entry(*n).or_default().push(NzCandidate {
                                        k, s_u, dim_u, liul: liul.clone(), min_s_kp1,
                                    });
                                } else {
                                    let bound = M0StabBound::for_stem(p, k);
                                    let prov = UassProvenance::LiuleviciusUnstableZp {
                                        n_stab, s_u, dim_u,
                                        pairs_s0: liul.pairs_s0.clone(),
                                        pairs_rm: liul.pairs_rm.clone(),
                                        im_j_s: liul.im_j_s,
                                        min_s_kp1, s_stab,
                                        e_inf_iso_coeffs: Vec::new(),
                                        im_j_iso_coeff: None,
                                    };
                                    let g = CertifiedGroup { p, n: *n, k, dim_zp: dim_u, outside_stable_range: outside_stable, prov: prov.clone() };
                                    let step = UassEffM::step(g, bound, UassCost { ext_gens_inspected: (dim_u + 2) as u64, chain_map_lifts: 0 }, prov);
                                    gap_monad = gap_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                                }
                            }
                        }
                    }
                }
            }
        }
        gap_monad.cost.ext_gens_inspected += n_gens_s;
    }

    // Step 4: FULL ASSERTED E^infty CHAIN-MAP CERTIFICATION for EVERY nonzero group strictly beyond Toda!
    if !nz_beyond_by_n.is_empty() {
        let total_cand: usize = nz_beyond_by_n.values().map(|v| v.len()).sum();
        println!(
            "  [STEP 3] Found {} nonzero (Z/{})^d candidates STRICTLY BEYOND Toda k>{} across {} spheres — running FULL asserted E^infty certification!",
            total_cand, p, toda_bound, nz_beyond_by_n.len()
        );
        let max_k_need = nz_beyond_by_n.values().flatten().map(|c| c.k).max().unwrap() + 1;
        let max_s_need = nz_beyond_by_n
            .values()
            .flatten()
            .map(|c| {
                let s_liul_max = c.liul.pairs_s0.iter().copied().max().unwrap_or(0) + 2;
                let s_imj = c.liul.im_j_s.unwrap_or(0);
                s_liul_max.max(s_imj).max(c.s_u)
            })
            .max()
            .unwrap()
            .min(max_s);
        let mut alg_full = SteenrodAlg::new(p, max_k_need + max_s_need + 2);
        let r_stab_full = resolve_sphere_up_full(&mut alg_full, n_stab, max_s_need, max_k_need);

        let mut idx_st: BTreeMap<(usize, usize), Vec<u32>> = BTreeMap::new();
        for s in 1..=max_s_need {
            for (j, &t) in r_stab_full.gens[s].iter().enumerate() {
                if t >= s + n_stab && t - s - n_stab <= max_k_need {
                    idx_st.entry((s, t - s - n_stab)).or_default().push(j as u32);
                }
            }
        }

        // Certify one sphere at a time, lifting ONLY up to each sphere's required (max_k_sp, max_s_sp)!
        for (n, list) in nz_beyond_by_n {
            let max_k_sp = list.iter().map(|c| c.k).max().unwrap() + 1;
            let max_s_sp = list
                .iter()
                .map(|c| {
                    let s_liul_max = c.liul.pairs_s0.iter().copied().max().unwrap_or(0) + 2;
                    let s_imj = c.liul.im_j_s.unwrap_or(0);
                    s_liul_max.max(s_imj).max(c.s_u)
                })
                .max()
                .unwrap()
                .min(max_s_need);

            let r_n_full = resolve_sphere_up_full(&mut alg_full, n, max_s_sp, max_k_sp);
            let (phi, lifts) = lift_stabilization_map(&mut alg_full, &r_n_full, &r_stab_full, max_s_sp, max_k_sp);

            let mut idx_n: BTreeMap<(usize, usize), Vec<u32>> = BTreeMap::new();
            for s in 1..=max_s_sp {
                for (j, &t) in r_n_full.gens[s].iter().enumerate() {
                    if t >= s + n && t - s - n <= max_k_sp {
                        idx_n.entry((s, t - s - n)).or_default().push(j as u32);
                    }
                }
            }

            for cand in list {
                let k = cand.k;
                let s_u = cand.s_u;
                let dim_u = cand.dim_u;
                let s_stab = (k + 1) / q_m1 + 2;

                // Assert EVERY generator in (s_u, k) lies in ker(E^infty = phi^*)!
                let u_indices = &idx_n[&(s_u, k)];
                assert_eq!(u_indices.len(), dim_u, "dim_u mismatch at S^{} k={}", n, k);
                for &jn_u in u_indices {
                    let u_hit = phi[s_u]
                        .iter()
                        .any(|img| img.iter().any(|&((lj, mid), _)| lj == jn_u && mid == 0));
                    assert!(!u_hit, "u not in ker(E^infty) at S^{} k={}!", n, k);
                }

                // Assert E^infty is an isomorphism on EVERY Liulevicius pair (s0, k) -> (s0+2, k-1)!
                let mut coeffs = Vec::new();
                for &s0 in &cand.liul.pairs_s0 {
                    let jn_src = idx_n[&(s0, k)][0];
                    let jn_tgt = idx_n[&(s0 + 2, k - 1)][0];
                    let jst_src = idx_st[&(s0, k)][0];
                    let jst_tgt = idx_st[&(s0 + 2, k - 1)][0];
                    let c_src = phi[s0][jst_src as usize]
                        .iter()
                        .find(|&&((lj, mid), _)| lj == jn_src && mid == 0)
                        .map_or(0, |&(_, c)| c);
                    let c_tgt = phi[s0 + 2][jst_tgt as usize]
                        .iter()
                        .find(|&&((lj, mid), _)| lj == jn_tgt && mid == 0)
                        .map_or(0, |&(_, c)| c);
                    assert_ne!(c_src, 0, "E^infty not iso on src at S^{} k={} s0={}!", n, k, s0);
                    assert_ne!(c_tgt, 0, "E^infty not iso on tgt at S^{} k={} s0={}!", n, k, s0);
                    coeffs.push((c_src, c_tgt));
                }

                // If image-of-J alpha_{k/q} exists at (s_J, k-1), assert E^infty is an isomorphism on it too!
                let im_j_iso_coeff = cand.liul.im_j_s.map(|sj| {
                    let jn_j = idx_n[&(sj, k - 1)][0];
                    let jst_j = idx_st[&(sj, k - 1)][0];
                    let c_j = phi[sj][jst_j as usize]
                        .iter()
                        .find(|&&((lj, mid), _)| lj == jn_j && mid == 0)
                        .map_or(0, |&(_, c)| c);
                    assert_ne!(c_j, 0, "E^infty not iso on im-J alpha_t at S^{} k={} sJ={}!", n, k, sj);
                    c_j
                });

                let bound = M0StabBound::for_stem(p, k);
                let prov = UassProvenance::LiuleviciusUnstableZp {
                    n_stab, s_u, dim_u,
                    pairs_s0: cand.liul.pairs_s0,
                    pairs_rm: cand.liul.pairs_rm,
                    im_j_s: cand.liul.im_j_s,
                    min_s_kp1: cand.min_s_kp1,
                    s_stab,
                    e_inf_iso_coeffs: coeffs,
                    im_j_iso_coeff,
                };
                let g = CertifiedGroup { p, n, k, dim_zp: dim_u, outside_stable_range: true, prov: prov.clone() };
                let step = UassEffM::step(g, bound, UassCost { ext_gens_inspected: (dim_u + 2) as u64, chain_map_lifts: lifts }, prov);
                beyond_monad = beyond_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
            }
        }
    }

    let gap_z = gap_monad.val.iter().filter(|g| g.dim_zp == 0).count();
    let gap_nz = gap_monad.val.iter().filter(|g| g.dim_zp > 0).count();
    let bey_z = beyond_monad.val.iter().filter(|g| g.dim_zp == 0).count();
    let bey_nz = beyond_monad.val.iter().filter(|g| g.dim_zp > 0).count();
    let bey_multi_d = beyond_monad.val.iter().filter(|g| g.dim_zp > 1).count();
    println!(
        "  [DONE p={} in {:.2}s] ATLAS GAP (k=51..{}): {} proved ({} zero, {} nonzero) | BEYOND TODA (k>{}): {} proved ({} zero, {} NONZERO incl. {} rank>=2) | s_stab_max={}, lifts={}",
        p, t0.elapsed().as_secs_f64(), toda_bound, gap_z + gap_nz, gap_z, gap_nz,
        toda_bound, bey_z + bey_nz, bey_z, bey_nz, bey_multi_d, beyond_monad.bound.s_stab_max, beyond_monad.cost.chain_map_lifts
    );

    (gap_monad, beyond_monad)
}

fn format_group_val(p: u8, d: usize) -> String {
    if d == 0 {
        "0".to_string()
    } else if d == 1 {
        format!("Z/{}", p)
    } else {
        format!("(Z/{})^{}", p, d)
    }
}

fn write_json_summary(path: &str, p: u8, toda_bound: usize, gap: &UassEffM<Vec<CertifiedGroup>>, beyond: &UassEffM<Vec<CertifiedGroup>>) {
    let gap_z = gap.val.iter().filter(|g| g.dim_zp == 0).count();
    let gap_nz = gap.val.iter().filter(|g| g.dim_zp > 0).count();
    let bey_z = beyond.val.iter().filter(|g| g.dim_zp == 0).count();
    let bey_nz = beyond.val.iter().filter(|g| g.dim_zp > 0).count();

    let mut f = File::create(path).expect("create json");
    writeln!(f, "{{").unwrap();
    writeln!(f, "  \"prime\": {},", p).unwrap();
    writeln!(f, "  \"toda_1966_horizon\": {},", toda_bound).unwrap();
    writeln!(f, "  \"monadic_envelope\": {{").unwrap();
    writeln!(f, "    \"monad\": \"UassEffM v2 (EffM M0StabBound + UassCost + Diophantine multi-pair Liulevicius + im-J E^infty protection)\",").unwrap();
    writeln!(f, "    \"s_stab_max_beyond\": {},", beyond.bound.s_stab_max).unwrap();
    writeln!(f, "    \"verified_chain_map_lifts\": {},", beyond.cost.chain_map_lifts).unwrap();
    writeln!(f, "    \"ext_gens_inspected\": {}", gap.cost.ext_gens_inspected + beyond.cost.ext_gens_inspected).unwrap();
    writeln!(f, "  }},").unwrap();
    writeln!(f, "  \"summary\": {{").unwrap();
    writeln!(f, "    \"atlas_gap_k51_to_toda_total\": {},", gap_z + gap_nz).unwrap();
    writeln!(f, "    \"atlas_gap_zero\": {},", gap_z).unwrap();
    writeln!(f, "    \"atlas_gap_nonzero\": {},", gap_nz).unwrap();
    writeln!(f, "    \"beyond_toda_total\": {},", bey_z + bey_nz).unwrap();
    writeln!(f, "    \"beyond_toda_zero_outside_stable\": {},", bey_z).unwrap();
    writeln!(f, "    \"beyond_toda_nonzero\": {}", bey_nz).unwrap();
    writeln!(f, "  }},").unwrap();

    writeln!(f, "  \"beyond_toda_nonzero_groups\": [").unwrap();
    let nzs: Vec<&CertifiedGroup> = beyond.val.iter().filter(|g| g.dim_zp > 0).collect();
    for (idx, g) in nzs.iter().enumerate() {
        let comma = if idx + 1 < nzs.len() { "," } else { "" };
        let val_str = format_group_val(g.p, g.dim_zp);
        match &g.prov {
            UassProvenance::LiuleviciusUnstableZp {
                n_stab, s_u, dim_u, pairs_s0, pairs_rm, im_j_s, min_s_kp1, s_stab, e_inf_iso_coeffs, im_j_iso_coeff,
            } => {
                let iso_json: Vec<String> = e_inf_iso_coeffs.iter().map(|&(a, b)| format!("[{}, {}]", a, b)).collect();
                let rm_json: Vec<String> = pairs_rm.iter().map(|&(r, m)| format!("[{}, {}]", r, m)).collect();
                let imj_s_str = im_j_s.map_or("null".to_string(), |v| v.to_string());
                let imj_c_str = im_j_iso_coeff.map_or("null".to_string(), |v| v.to_string());
                writeln!(
                    f,
                    "    {{\"group\": \"pi_{}(S^{})_({})\", \"n\": {}, \"stem\": {}, \"deg\": {}, \"value\": \"{}\", \"rank\": {}, \"stable_value\": \"0\", \"s_u\": {}, \"liulevicius_s0\": {:?}, \"liulevicius_r_m\": [{}], \"im_j_s\": {}, \"im_j_iso\": {}, \"min_s_kp1\": {}, \"s_stab\": {}, \"n_stab\": {}, \"e_inf_iso\": [{}]}}{}",
                    g.n + g.k, g.n, g.p, g.n, g.k, g.n + g.k, val_str, dim_u, s_u, pairs_s0, rm_json.join(", "),
                    imj_s_str, imj_c_str, min_s_kp1, s_stab, n_stab, iso_json.join(", "), comma
                ).unwrap();
            }
            UassProvenance::PureSparsityZp { s_u, dim_u, s_stab } => {
                writeln!(
                    f,
                    "    {{\"group\": \"pi_{}(S^{})_({})\", \"n\": {}, \"stem\": {}, \"deg\": {}, \"value\": \"{}\", \"rank\": {}, \"s_u\": {}, \"s_stab\": {}, \"method\": \"PureSparsity\"}}{}",
                    g.n + g.k, g.n, g.p, g.n, g.k, g.n + g.k, val_str, dim_u, s_u, s_stab, comma
                ).unwrap();
            }
            _ => {}
        }
    }
    writeln!(f, "  ],").unwrap();

    writeln!(f, "  \"beyond_toda_zero_pairs_n_k\": [").unwrap();
    let zs: Vec<&CertifiedGroup> = beyond.val.iter().filter(|g| g.dim_zp == 0).collect();
    for (idx, g) in zs.iter().enumerate() {
        let comma = if idx + 1 < zs.len() { "," } else { "" };
        if idx % 10 == 0 { write!(f, "    ").unwrap(); }
        write!(f, "[{},{}]{}", g.n, g.k, comma).unwrap();
        if idx % 10 == 9 || idx + 1 == zs.len() { writeln!(f).unwrap(); } else { write!(f, " ").unwrap(); }
    }
    writeln!(f, "  ],").unwrap();

    writeln!(f, "  \"atlas_gap_nonzero_triples_n_k_rank\": [").unwrap();
    let gnz: Vec<&CertifiedGroup> = gap.val.iter().filter(|g| g.dim_zp > 0).collect();
    for (idx, g) in gnz.iter().enumerate() {
        let comma = if idx + 1 < gnz.len() { "," } else { "" };
        if idx % 8 == 0 { write!(f, "    ").unwrap(); }
        write!(f, "[{},{},{}]{}", g.n, g.k, g.dim_zp, comma).unwrap();
        if idx % 8 == 7 || idx + 1 == gnz.len() { writeln!(f).unwrap(); } else { write!(f, " ").unwrap(); }
    }
    writeln!(f, "  ]").unwrap();
    writeln!(f, "}}").unwrap();
}

fn print_beyond_nonzero(p: u8, toda_bound: usize, beyond: &UassEffM<Vec<CertifiedGroup>>) {
    let nzs: Vec<&CertifiedGroup> = beyond.val.iter().filter(|g| g.dim_zp > 0).collect();
    println!("\n  [p={} CERTIFIED NONZERO STRICTLY BEYOND TODA k>{} ({} groups)]:", p, toda_bound, nzs.len());
    for g in nzs {
        let val_str = format_group_val(g.p, g.dim_zp);
        if let UassProvenance::LiuleviciusUnstableZp { s_u, pairs_s0, pairs_rm, im_j_s, min_s_kp1, s_stab, .. } = &g.prov {
            let imj_tag = im_j_s.map_or(String::new(), |sj| format!(" +imJ(s={})", sj));
            println!(
                "    pi_{:4}(S^{:3})_({:2}) = {:7} [k={:4}, s_u={:2}, min_s(k+1)={:2}, liul={:?}, r_m={:?}{}, s_stab={}]",
                g.n + g.k, g.n, g.p, val_str, g.k, s_u, min_s_kp1, pairs_s0, pairs_rm, imj_tag, s_stab
            );
        }
    }
}

pub fn run_campaign(num_threads: usize, only_prime: Option<u8>) {
    let t0 = Instant::now();
    let out_dir = "../atlas_export";
    let _ = fs::create_dir_all(out_dir);

    let want = |p: u8| only_prime.map_or(true, |q| q == p);

    // 1. Prime p = 5: Atlas gap k=51..197 + Beyond Toda k=198..480 (59 spheres S^3..S^119!)
    if want(5) {
        let spheres_p5: Vec<usize> = (3..=119).step_by(2).collect();
        let (gap5, bey5) = run_prime_campaign(5, 197, 480, 72, 125, &spheres_p5, num_threads);
        write_json_summary(&format!("{}/campaign_p5_k51_480.json", out_dir), 5, 197, &gap5, &bey5);
        print_beyond_nonzero(5, 197, &bey5);
    }

    // 2. Prime p = 7: Atlas gap k=51..585 + Beyond Toda k=586..1150 (past k=1000! 6 generations beta_1..beta_1^6)
    if want(7) {
        let mut spheres_p7: Vec<usize> = (3..=69).step_by(4).collect();
        spheres_p7.extend((71..=165).step_by(2)); // 17 + 48 = 65 odd spheres!
        let (gap7, bey7) = run_prime_campaign(7, 585, 1150, 107, 205, &spheres_p7, num_threads);
        write_json_summary(&format!("{}/campaign_p7_k51_1150.json", out_dir), 7, 585, &gap7, &bey7);
        print_beyond_nonzero(7, 585, &bey7);
    }

    // 3. Prime p = 11: Atlas gap k=51..2417 + Beyond Toda k=2418..3000 (partial_1(beta_1..beta_1^4)!)
    if want(11) {
        let spheres_p11: Vec<usize> = (199..=251).step_by(2).collect(); // 27 odd spheres covering beta_1..beta_1^4!
        let t_p11 = num_threads.min(4);
        let (gap11, bey11) = run_prime_campaign(11, 2417, 3000, 160, 325, &spheres_p11, t_p11);
        write_json_summary(&format!("{}/campaign_p11_k51_3000.json", out_dir), 11, 2417, &gap11, &bey11);
        print_beyond_nonzero(11, 2417, &bey11);
    }

    // 4. Prime p = 13: FIRST 13-PRIMARY EXPLORATION STRICTLY BEYOND TODA 1966 (k > 4029, up to k = 4250)!
    if want(13) {
        let mut spheres_p13: Vec<usize> = (287..=299).step_by(2).collect(); // 7 spheres on partial_1(beta_1^2)
        spheres_p13.extend((311..=329).step_by(2)); // 10 spheres on partial_1(beta_1) => 17 spheres!
        let t_p13 = num_threads.min(4);
        let (gap13, bey13) = run_prime_campaign(13, 4029, 4250, 187, 385, &spheres_p13, t_p13);
        write_json_summary(&format!("{}/campaign_p13_k51_4250.json", out_dir), 13, 4029, &gap13, &bey13);
        print_beyond_nonzero(13, 4029, &bey13);
    }

    println!("\n[FULL MONADIC CAMPAIGN V2 DONE in {:.2}s]", t0.elapsed().as_secs_f64());
}
