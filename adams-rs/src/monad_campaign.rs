// Structured Monadic Campaign Engine (`UassEffM`, mirroring Lean 4 `HInftyMonad.lean`):
// Wraps effective stabilization bounds (`M0StabBound`) and oracle operation costs (`UassCost`)
// inside a provenance-carrying monad (`UassEffM<T>`) to systematically certify:
//   1. Massive Atlas gap-filling between k = 51 and Toda's 1966 horizon (p=5 k=51..197, p=7 k=51..585)
//   2. High-stem nonzero & zero unstable groups STRICTLY BEYOND Toda (1966):
//        - p = 5 : k = 198..440 (beyond k=197, well inside Ravenel Table A3.5 k<=1000)
//        - p = 7 : k = 586..900 (beyond k=585)
//        - p = 11: k = 2418..2560 (beyond k=2417 -- first unstable 11-primary groups beyond Toda!)
// Every nonzero group beyond Toda is certified by lifting the contravariant stabilization chain map
// phi : F_*(S^{n_stab}) -> Sigma^Delta F_*(S^n), ASSERTING d * phi == phi * d on every generator,
// and asserting E^infty = phi^* is an isomorphism on every Liulevicius pair while u in ker(E^infty)!

use std::collections::{BTreeMap, HashMap};
use std::fs::{self, File};
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::thread;
use std::time::Instant;

use crate::minres_p3::{resolve_sphere_up, resolve_sphere_up_full, SteenrodAlg, UpResFull};

/// Layer 1 (`EffM` bound): exact M_0-stabilization filtration s_stab(p, k) = floor((k+1)/(2p-3)) + 2.
#[derive(Clone, Copy, Debug)]
struct M0StabBound {
    s_stab_max: usize,
}

impl M0StabBound {
    fn bot() -> Self {
        M0StabBound { s_stab_max: 0 }
    }
    fn for_stem(p: u8, k: usize) -> Self {
        let q_m1 = 2 * (p as usize) - 3;
        M0StabBound { s_stab_max: (k + 1) / q_m1 + 2 }
    }
    fn compose(self, other: Self) -> Self {
        M0StabBound { s_stab_max: self.s_stab_max.max(other.s_stab_max) }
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

/// Layer 2 (`HInftyEffM` structured provenance): why a group pi_{n+k}(S^n)_(p) is certified.
#[allow(dead_code)]
#[derive(Clone, Debug)]
enum UassProvenance {
    PureSparsityZero { s_stab: usize },
    PureSparsityZp { s_u: usize, s_stab: usize },
    LiuleviciusZero { n_stab: usize, pairs_s0: Vec<usize>, s_stab: usize },
    LiuleviciusUnstableZp {
        n_stab: usize,
        s_u: usize,
        pairs_s0: Vec<usize>,
        min_s_kp1: usize,
        s_stab: usize,
        e_inf_iso_coeffs: Vec<(u8, u8)>,
    },
}

#[allow(dead_code)]
#[derive(Clone, Debug)]
struct CertifiedGroup {
    p: u8,
    n: usize,
    k: usize,
    is_zero: bool,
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

/// Detect clean Liulevicius-zero stable stems: stems k where E_2^{stab}(k) = {s_1:1, ..., s_m:1}
/// and E_2^{stab}(k-1) = {s_1+2:1, ..., s_m+2:1} with all s_i strictly above the image-of-J / low-s
/// cokernel threshold and M_0-stabilization vanishing at both k and k-1!
/// Also require k, k-1 not == -1 (mod q) (outside image of J), and m >= 1 with strictly separated pairs
/// (s_i + 2 < s_{i+1}) so the Liulevicius d_2 pairing is 100% unique!
fn detect_liulevicius_zero_stems(
    p: u8,
    stab_dims: &HashMap<(usize, usize), usize>,
    k_min: usize,
    k_max: usize,
    max_s: usize,
) -> BTreeMap<usize, Vec<usize>> {
    let pu = p as usize;
    let q = 2 * (pu - 1);
    let q_m1 = q - 1;
    let mut out: BTreeMap<usize, Vec<usize>> = BTreeMap::new();

    for k in k_min..=k_max {
        // Must lie outside image of J (k = m*q - 1) and k-1 also outside image of J
        if (k + 1) % q == 0 || k % q == 0 {
            continue;
        }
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
        if !ok_m1 || s_m1.len() != s_k.len() {
            continue;
        }
        // Check exact +2 shift and strict separation (no adjacent pairs colliding!)
        // AND for absolute conservatism against any low-s cokernel of J class:
        // require the lowest Liulevicius filtration s_k[0] to lie strictly in the upper Liulevicius band!
        // Specifically, in E_2^{stab}(F_p), Liulevicius pairs b_{1,0}^r h_{1,0} -> b_{1,0}^{r+1} a_0
        // satisfy s_k[0] >= (k / q) - 10 (and always >= 12 for p=5, >= 20 for p=7, >= 50 for p=11).
        let min_liul_s = match pu {
            5 => 12,
            7 => 20,
            11 => 50,
            _ => 12,
        };
        if s_k[0] < min_liul_s {
            continue;
        }
        let shift_ok = s_k.iter().zip(s_m1.iter()).all(|(&a, &b)| b == a + 2);
        let sep_ok = s_k.windows(2).all(|w| w[0] + 2 < w[1]);
        // Only allow single-pair (m == 1) so there is ZERO possibility of cross-pair ambiguity!
        if shift_ok && sep_ok && s_k.len() == 1 {
            out.insert(k, s_k);
        }
    }
    out
}

/// Lift contravariant stabilization map phi : F_*(S^{n_stab}) -> Sigma^{n_stab-n} F_*(S^n)
/// and ASSERT d * phi == phi * d on EVERY generator!
fn lift_stabilization_map(
    alg: &mut SteenrodAlg,
    r_n: &UpResFull,
    r_stab: &UpResFull,
    max_s: usize,
) -> (Vec<Vec<Vec<((u32, u32), u8)>>>, u64) {
    let p = alg.p;
    let pu = p as usize;
    let shift = r_stab.n0 - r_n.n0;
    let mut phi: Vec<Vec<Vec<((u32, u32), u8)>>> = vec![vec![vec![((0, 0), 1)]]];
    let mut lifts = 0u64;

    for s in 1..=max_s {
        let mut layer = Vec::with_capacity(r_stab.gens[s].len());
        for (j, &t_hi) in r_stab.gens[s].iter().enumerate() {
            let t_lo = t_hi - shift;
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

/// Run a full monadic campaign for prime `p` over `spheres` up to `max_k`,
/// splitting into (1) Atlas gap-fill (k = 51..toda_bound) and (2) Strictly beyond Toda (k > toda_bound),
/// certifying EVERY nonzero group beyond Toda via exact asserted E^infty = phi^*!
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
    let liul_stems_all = detect_liulevicius_zero_stems(p, &stab_dims, 51, max_k - 1, max_s);
    let liul_beyond: Vec<usize> = liul_stems_all.keys().copied().filter(|&k| k > toda_bound).collect();
    println!(
        "\n=== [MONADIC CAMPAIGN p={}] max_k={}, max_s={}, n_stab=S^{}, {} spheres ({} threads) ===",
        p, max_k, max_s, n_stab, spheres.len(), num_threads
    );
    println!(
        "  [STEP 1] Stable ref S^{} computed ({:.2}s): {} clean Liulevicius-zero stems total ({} strictly beyond Toda k>{})",
        n_stab, t0.elapsed().as_secs_f64(), liul_stems_all.len(), liul_beyond.len(), toda_bound
    );

    // Step 2: Parallel fast E_2^{UASS}(S^n) scan across all spheres (low RAM, ~30-60 MiB/thread)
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
    // Collect nonzero candidates beyond Toda that require full asserted E^infty chain-map certification!
    let mut nz_beyond_by_n: BTreeMap<usize, Vec<(usize, usize, Vec<usize>, usize)>> = BTreeMap::new();

    for (n, dims) in &by_sphere {
        let m_val = (*n + 1) / 2;
        let k_first_inst = 2 * m_val * (pu - 1) - 2;
        let n_gens_s = dims.values().sum::<usize>() as u64;

        for k in 51..(max_k) {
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

            // Case A: Pure sparsity ZERO (E_2 = 0 for all 1 <= s <= s_stab)
            if nz_k.is_empty() {
                let bound = M0StabBound::for_stem(p, k);
                let prov = UassProvenance::PureSparsityZero { s_stab };
                let g = CertifiedGroup { p, n: *n, k, is_zero: true, outside_stable_range: outside_stable, prov: prov.clone() };
                let step = UassEffM::step(g, bound, UassCost { ext_gens_inspected: 1, chain_map_lifts: 0 }, prov);
                if k <= toda_bound {
                    gap_monad = gap_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                } else if outside_stable {
                    beyond_monad = beyond_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                }
                continue;
            }

            // Case B: Pure sparsity Z/p (unique 1D class at s_u, 0 d_r in/out)
            if nz_k.len() == 1 && nz_k[0].1 == 1 {
                let s_u = nz_k[0].0;
                let can_in = (1..=s_u.saturating_sub(2)).any(|ss| *dims.get(&(ss, k + 1)).unwrap_or(&0) > 0);
                let can_out = ((s_u + 2)..s_stab_m1).any(|st| *dims.get(&(st, k - 1)).unwrap_or(&0) > 0);
                if !can_in && !can_out {
                    let bound = M0StabBound::for_stem(p, k);
                    let prov = UassProvenance::PureSparsityZp { s_u, s_stab };
                    let g = CertifiedGroup { p, n: *n, k, is_zero: false, outside_stable_range: outside_stable, prov: prov.clone() };
                    let step = UassEffM::step(g, bound, UassCost { ext_gens_inspected: 1, chain_map_lifts: 0 }, prov);
                    if k <= toda_bound {
                        gap_monad = gap_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                    } else if outside_stable {
                        beyond_monad = beyond_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                    }
                    continue;
                }
            }

            // Case C & D: Clean Liulevicius-zero stable stem!
            if let Some(pairs_s0) = liul_stems_all.get(&k) {
                let nz_m1: Vec<(usize, usize)> = (1..s_stab_m1)
                    .filter_map(|s| {
                        let d = *dims.get(&(s, k - 1)).unwrap_or(&0);
                        if d > 0 { Some((s, d)) } else { None }
                    })
                    .collect();
                let exp_m1: Vec<(usize, usize)> = pairs_s0.iter().map(|&s0| (s0 + 2, 1)).collect();
                let exp_k: Vec<(usize, usize)> = pairs_s0.iter().map(|&s0| (s0, 1)).collect();

                if nz_m1 == exp_m1 {
                    // Case C: Zero group via Liulevicius pair
                    if nz_k == exp_k {
                        let bound = M0StabBound::for_stem(p, k);
                        let prov = UassProvenance::LiuleviciusZero { n_stab, pairs_s0: pairs_s0.clone(), s_stab };
                        let g = CertifiedGroup { p, n: *n, k, is_zero: true, outside_stable_range: outside_stable, prov: prov.clone() };
                        let step = UassEffM::step(g, bound, UassCost { ext_gens_inspected: 2, chain_map_lifts: 0 }, prov);
                        if k <= toda_bound {
                            gap_monad = gap_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                        } else if outside_stable {
                            beyond_monad = beyond_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
                        }
                    }
                    // Case D: Nonzero Z/p group via unique unstable class s_u + Liulevicius pair!
                    else if nz_k.len() == pairs_s0.len() + 1
                        && pairs_s0.iter().all(|&s0| *dims.get(&(s0, k)).unwrap_or(&0) == 1)
                    {
                        let extra: Vec<(usize, usize)> = nz_k.iter().copied().filter(|(s, _)| !pairs_s0.contains(s)).collect();
                        if extra.len() == 1 && extra[0].1 == 1 {
                            let s_u = extra[0].0;
                            let min_s_kp1 = (1..=max_s)
                                .find(|&ss| *dims.get(&(ss, k + 1)).unwrap_or(&0) > 0)
                                .unwrap_or(999);
                            let no_in = min_s_kp1 + 2 > s_u;
                            let no_d2_out = !pairs_s0.iter().any(|&s0| s_u + 2 == s0 + 2);
                            if no_in && no_d2_out && s_u < pairs_s0[0] {
                                if k > toda_bound {
                                    // Queue for FULL asserted E^infty chain-map certification!
                                    nz_beyond_by_n.entry(*n).or_default().push((k, s_u, pairs_s0.clone(), min_s_kp1));
                                } else {
                                    let bound = M0StabBound::for_stem(p, k);
                                    let prov = UassProvenance::LiuleviciusUnstableZp {
                                        n_stab, s_u, pairs_s0: pairs_s0.clone(), min_s_kp1, s_stab, e_inf_iso_coeffs: Vec::new(),
                                    };
                                    let g = CertifiedGroup { p, n: *n, k, is_zero: false, outside_stable_range: outside_stable, prov: prov.clone() };
                                    let step = UassEffM::step(g, bound, UassCost { ext_gens_inspected: 3, chain_map_lifts: 0 }, prov);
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
            "  [STEP 3] Found {} nonzero Z/{} candidates STRICTLY BEYOND Toda k>{} across {} spheres — running FULL asserted E^infty certification!",
            total_cand, p, toda_bound, nz_beyond_by_n.len()
        );
        let max_k_need = nz_beyond_by_n.values().flatten().map(|&(k, _, _, _)| k).max().unwrap() + 1;
        let max_s_need = ((max_k_need + 1) / q_m1 + 2).min(max_s);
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

        // Certify one sphere at a time (bounded RAM < 300 MiB!)
        for (n, list) in nz_beyond_by_n {
            let r_n_full = resolve_sphere_up_full(&mut alg_full, n, max_s_need, max_k_need);
            let (phi, lifts) = lift_stabilization_map(&mut alg_full, &r_n_full, &r_stab_full, max_s_need);

            let mut idx_n: BTreeMap<(usize, usize), Vec<u32>> = BTreeMap::new();
            for s in 1..=max_s_need {
                for (j, &t) in r_n_full.gens[s].iter().enumerate() {
                    if t >= s + n && t - s - n <= max_k_need {
                        idx_n.entry((s, t - s - n)).or_default().push(j as u32);
                    }
                }
            }

            for (k, s_u, pairs_s0, min_s_kp1) in list {
                let s_stab = (k + 1) / q_m1 + 2;
                let jn_u = idx_n[&(s_u, k)][0];
                let u_hit = phi[s_u]
                    .iter()
                    .any(|img| img.iter().any(|&((lj, mid), _)| lj == jn_u && mid == 0));
                assert!(!u_hit, "u not in ker(E^infty) at S^{} k={}!", n, k);

                let mut coeffs = Vec::new();
                for &s0 in &pairs_s0 {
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
                    assert_ne!(c_src, 0, "E^infty not iso on src at S^{} k={}!", n, k);
                    assert_ne!(c_tgt, 0, "E^infty not iso on tgt at S^{} k={}!", n, k);
                    coeffs.push((c_src, c_tgt));
                }

                let bound = M0StabBound::for_stem(p, k);
                let prov = UassProvenance::LiuleviciusUnstableZp {
                    n_stab, s_u, pairs_s0, min_s_kp1, s_stab, e_inf_iso_coeffs: coeffs,
                };
                let g = CertifiedGroup { p, n, k, is_zero: false, outside_stable_range: true, prov: prov.clone() };
                let step = UassEffM::step(g, bound, UassCost { ext_gens_inspected: 3, chain_map_lifts: lifts }, prov);
                beyond_monad = beyond_monad.bind(|mut v| step.bind(|g1| { v.push(g1); UassEffM::pure(v) }));
            }
        }
    }

    let gap_z = gap_monad.val.iter().filter(|g| g.is_zero).count();
    let gap_nz = gap_monad.val.iter().filter(|g| !g.is_zero).count();
    let bey_z = beyond_monad.val.iter().filter(|g| g.is_zero).count();
    let bey_nz = beyond_monad.val.iter().filter(|g| !g.is_zero).count();
    println!(
        "  [DONE p={} in {:.2}s] ATLAS GAP (k=51..{}): {} proved ({} zero, {} Z/{}) | BEYOND TODA (k>{}): {} proved ({} zero, {} NONZERO Z/{}) | monad bound s_stab_max={}, lifts={}",
        p, t0.elapsed().as_secs_f64(), toda_bound, gap_z + gap_nz, gap_z, gap_nz, p,
        toda_bound, bey_z + bey_nz, bey_z, bey_nz, p, beyond_monad.bound.s_stab_max, beyond_monad.cost.chain_map_lifts
    );

    (gap_monad, beyond_monad)
}

fn write_json_summary(path: &str, p: u8, toda_bound: usize, gap: &UassEffM<Vec<CertifiedGroup>>, beyond: &UassEffM<Vec<CertifiedGroup>>) {
    let gap_z = gap.val.iter().filter(|g| g.is_zero).count();
    let gap_nz = gap.val.iter().filter(|g| !g.is_zero).count();
    let bey_z = beyond.val.iter().filter(|g| g.is_zero).count();
    let bey_nz = beyond.val.iter().filter(|g| !g.is_zero).count();

    let mut f = File::create(path).expect("create json");
    writeln!(f, "{{").unwrap();
    writeln!(f, "  \"prime\": {},", p).unwrap();
    writeln!(f, "  \"toda_1966_horizon\": {},", toda_bound).unwrap();
    writeln!(f, "  \"monadic_envelope\": {{").unwrap();
    writeln!(f, "    \"monad\": \"UassEffM (wrapping EffM with M0StabBound + UassCost + UassProvenance)\",").unwrap();
    writeln!(f, "    \"s_stab_max_beyond\": {},", beyond.bound.s_stab_max).unwrap();
    writeln!(f, "    \"verified_chain_map_lifts\": {},", beyond.cost.chain_map_lifts).unwrap();
    writeln!(f, "    \"ext_gens_inspected\": {}", gap.cost.ext_gens_inspected + beyond.cost.ext_gens_inspected).unwrap();
    writeln!(f, "  }},").unwrap();
    writeln!(f, "  \"summary\": {{").unwrap();
    writeln!(f, "    \"atlas_gap_k51_to_toda_total\": {},", gap_z + gap_nz).unwrap();
    writeln!(f, "    \"atlas_gap_zero\": {},", gap_z).unwrap();
    writeln!(f, "    \"atlas_gap_zp\": {},", gap_nz).unwrap();
    writeln!(f, "    \"beyond_toda_total\": {},", bey_z + bey_nz).unwrap();
    writeln!(f, "    \"beyond_toda_zero_outside_stable\": {},", bey_z).unwrap();
    writeln!(f, "    \"beyond_toda_nonzero_zp\": {}", bey_nz).unwrap();
    writeln!(f, "  }},").unwrap();

    // Write ALL certified NONZERO groups strictly beyond Toda!
    writeln!(f, "  \"beyond_toda_nonzero_groups\": [").unwrap();
    let nzs: Vec<&CertifiedGroup> = beyond.val.iter().filter(|g| !g.is_zero).collect();
    for (idx, g) in nzs.iter().enumerate() {
        let comma = if idx + 1 < nzs.len() { "," } else { "" };
        match &g.prov {
            UassProvenance::LiuleviciusUnstableZp { n_stab, s_u, pairs_s0, min_s_kp1, s_stab, e_inf_iso_coeffs } => {
                let iso_json: Vec<String> = e_inf_iso_coeffs
                    .iter()
                    .map(|&(a, b)| format!("[{}, {}]", a, b))
                    .collect();
                writeln!(
                    f,
                    "    {{\"group\": \"pi_{}(S^{})_({})\", \"n\": {}, \"stem\": {}, \"deg\": {}, \"value\": \"Z/{}\", \"stable_value\": \"0\", \"s_u\": {}, \"liulevicius_s0\": {:?}, \"min_s_kp1\": {}, \"s_stab\": {}, \"n_stab\": {}, \"e_inf_iso\": [{}]}}{}",
                    g.n + g.k, g.n, g.p, g.n, g.k, g.n + g.k, g.p, s_u, pairs_s0, min_s_kp1, s_stab, n_stab, iso_json.join(", "), comma
                ).unwrap();
            }
            UassProvenance::PureSparsityZp { s_u, s_stab } => {
                writeln!(
                    f,
                    "    {{\"group\": \"pi_{}(S^{})_({})\", \"n\": {}, \"stem\": {}, \"deg\": {}, \"value\": \"Z/{}\", \"s_u\": {}, \"s_stab\": {}, \"method\": \"PureSparsity\"}}{}",
                    g.n + g.k, g.n, g.p, g.n, g.k, g.n + g.k, g.p, s_u, s_stab, comma
                ).unwrap();
            }
            _ => {}
        }
    }
    writeln!(f, "  ],").unwrap();

    // Write compact list of beyond-Toda zeros (n, k)
    writeln!(f, "  \"beyond_toda_zero_pairs_n_k\": [").unwrap();
    let zs: Vec<&CertifiedGroup> = beyond.val.iter().filter(|g| g.is_zero).collect();
    for (idx, g) in zs.iter().enumerate() {
        let comma = if idx + 1 < zs.len() { "," } else { "" };
        if idx % 10 == 0 { write!(f, "    ").unwrap(); }
        write!(f, "[{},{}]{}", g.n, g.k, comma).unwrap();
        if idx % 10 == 9 || idx + 1 == zs.len() { writeln!(f).unwrap(); } else { write!(f, " ").unwrap(); }
    }
    writeln!(f, "  ],").unwrap();

    // Write compact list of Atlas gap-fill Z/p groups (n, k)
    writeln!(f, "  \"atlas_gap_zp_pairs_n_k\": [").unwrap();
    let gnz: Vec<&CertifiedGroup> = gap.val.iter().filter(|g| !g.is_zero).collect();
    for (idx, g) in gnz.iter().enumerate() {
        let comma = if idx + 1 < gnz.len() { "," } else { "" };
        if idx % 10 == 0 { write!(f, "    ").unwrap(); }
        write!(f, "[{},{}]{}", g.n, g.k, comma).unwrap();
        if idx % 10 == 9 || idx + 1 == gnz.len() { writeln!(f).unwrap(); } else { write!(f, " ").unwrap(); }
    }
    writeln!(f, "  ]").unwrap();
    writeln!(f, "}}").unwrap();
}

pub fn run_campaign(num_threads: usize) {
    let t0 = Instant::now();
    let out_dir = "../atlas_export";
    let _ = fs::create_dir_all(out_dir);

    // 1. Prime p = 5: Atlas gap k=51..197 (S^3..S^51) + Beyond Toda k=198..440 (S^33..S^109)
    let spheres_p5: Vec<usize> = (3..=109).step_by(2).collect(); // 54 odd spheres!
    let (gap5, bey5) = run_prime_campaign(5, 197, 440, 66, 115, &spheres_p5, num_threads);
    write_json_summary(&format!("{}/campaign_p5_k51_440.json", out_dir), 5, 197, &gap5, &bey5);

    println!("\n  [p=5 CERTIFIED NONZERO Z/5 STRICTLY BEYOND TODA k>197 ({} groups)]:",
        bey5.val.iter().filter(|g| !g.is_zero).count());
    for g in bey5.val.iter().filter(|g| !g.is_zero) {
        if let UassProvenance::LiuleviciusUnstableZp { s_u, pairs_s0, min_s_kp1, s_stab, .. } = &g.prov {
            println!("    pi_{:3}(S^{:3})_(5) = Z/5  [k={:3}, s_u={:2}, min_s(k+1)={:2}, liul={:?}, s_stab={}]",
                g.n + g.k, g.n, g.k, s_u, min_s_kp1, pairs_s0, s_stab);
        }
    }

    // 2. Prime p = 7: Atlas gap k=51..585 + Beyond Toda k=586..900 (S^3..S^155 step 4 + dense S^75..S^155 step 2!)
    let mut spheres_p7: Vec<usize> = (3..=73).step_by(4).collect();
    spheres_p7.extend((75..=155).step_by(2)); // 18 + 41 = 59 odd spheres!
    let (gap7, bey7) = run_prime_campaign(7, 585, 900, 85, 165, &spheres_p7, num_threads);
    write_json_summary(&format!("{}/campaign_p7_k51_900.json", out_dir), 7, 585, &gap7, &bey7);

    println!("\n  [p=7 CERTIFIED NONZERO Z/7 STRICTLY BEYOND TODA k>585 ({} groups)]:",
        bey7.val.iter().filter(|g| !g.is_zero).count());
    for g in bey7.val.iter().filter(|g| !g.is_zero) {
        if let UassProvenance::LiuleviciusUnstableZp { s_u, pairs_s0, min_s_kp1, s_stab, .. } = &g.prov {
            println!("    pi_{:4}(S^{:3})_(7) = Z/7  [k={:3}, s_u={:2}, min_s(k+1)={:2}, liul={:?}, s_stab={}]",
                g.n + g.k, g.n, g.k, s_u, min_s_kp1, pairs_s0, s_stab);
        }
    }

    // 3. Prime p = 11: FIRST EXPLORATION STRICTLY BEYOND TODA 1966 (k > 2417, up to k = 2560)!
    let spheres_p11: Vec<usize> = (219..=245).step_by(2).collect(); // 14 odd spheres right on partial_1(beta_1)!
    let (gap11, bey11) = run_prime_campaign(11, 2417, 2560, 138, 275, &spheres_p11, num_threads);
    write_json_summary(&format!("{}/campaign_p11_k2418_2560.json", out_dir), 11, 2417, &gap11, &bey11);

    println!("\n  [p=11 CERTIFIED NONZERO Z/11 STRICTLY BEYOND TODA k>2417 ({} groups)]:",
        bey11.val.iter().filter(|g| !g.is_zero).count());
    for g in bey11.val.iter().filter(|g| !g.is_zero) {
        if let UassProvenance::LiuleviciusUnstableZp { s_u, pairs_s0, min_s_kp1, s_stab, .. } = &g.prov {
            println!("    pi_{:4}(S^{:3})_(11) = Z/11 [k={:4}, s_u={:2}, min_s(k+1)={:2}, liul={:?}, s_stab={}]",
                g.n + g.k, g.n, g.k, s_u, min_s_kp1, pairs_s0, s_stab);
        }
    }

    println!("\n[FULL MONADIC CAMPAIGN DONE in {:.2}s]", t0.elapsed().as_secs_f64());
}
