//! # `computable-cores` — Reusable Rust Core Library
//!
//! Domain-agnostic foundation for *Computable Cores: A Dialectica Theory of
//! Effective Mathematics* (Alain Clément, Université de Lausanne).
//!
//! Zero external crate dependencies. Designed so that any mathematical domain
//! (algebraic topology, geometric group theory, commutative algebra, proof mining,
//! persistent homology / TDA) plugs in cleanly as a **client**.

/// Layer I: Core foundation — stabilization monoid `(C, |>, bot)` and Dialectica linear negation.
pub mod dialectica {
    /// Affine/multiplicative Dialectica stabilization bound `sigma = (alpha, beta)`.
    /// Represents `alpha(i) = max(i, alpha_shift)` and `beta(j) = beta_scale * j + beta_shift`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub struct CalcBound {
        pub alpha_shift: usize,
        pub beta_shift: usize,
        pub beta_scale: usize,
    }

    impl CalcBound {
        /// Identity stabilization witness `bot = (id, id)`.
        pub const fn bot() -> Self {
            Self { alpha_shift: 0, beta_shift: 0, beta_scale: 1 }
        }

        /// Additive witness `alpha(i) = max(i, a)`, `beta(j) = j + b`.
        pub const fn additive(alpha_shift: usize, beta_shift: usize) -> Self {
            Self { alpha_shift, beta_shift, beta_scale: 1 }
        }

        /// Evaluate forward prover bound `alpha(i)`.
        #[inline]
        pub fn eval_alpha(self, i: usize) -> usize {
            i.max(self.alpha_shift)
        }

        /// Evaluate backward adversary bound `beta(j)`.
        #[inline]
        pub fn eval_beta(self, j: usize) -> usize {
            self.beta_scale.saturating_mul(j).saturating_add(self.beta_shift)
        }

        /// Non-commutative sequential composition `self |> other` (`beta = beta_1 o beta_2`).
        pub fn ext_comp(self, other: Self) -> Self {
            Self {
                alpha_shift: self.alpha_shift.max(other.alpha_shift),
                beta_shift: self.beta_shift.saturating_add(
                    self.beta_scale.saturating_mul(other.beta_shift),
                ),
                beta_scale: self.beta_scale.saturating_mul(other.beta_scale),
            }
        }

        /// Parallel synchronization `self v other` (lower bound: pointwise `max`).
        pub fn sync_max(self, other: Self) -> Self {
            Self {
                alpha_shift: self.alpha_shift.max(other.alpha_shift),
                beta_shift: self.beta_shift.max(other.beta_shift),
                beta_scale: self.beta_scale.max(other.beta_scale),
            }
        }

        /// Pointwise dominance `self <= other`.
        pub fn is_le(self, other: Self) -> bool {
            self.alpha_shift <= other.alpha_shift
                && self.beta_shift <= other.beta_shift
                && self.beta_scale <= other.beta_scale
        }
    }

    /// State-independent Dialectica lens `(fwd, bwd)` on a symmetric game.
    /// Linear negation `perp()` swaps forward and backward channels, strictly
    /// reversing composition order: `perp(g . f) == perp(f) . perp(g)`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct AffineLens {
        pub fwd_shift: usize,
        pub fwd_scale: usize,
        pub bwd_shift: usize,
        pub bwd_scale: usize,
    }

    impl AffineLens {
        pub const fn new(fwd_scale: usize, fwd_shift: usize, bwd_scale: usize, bwd_shift: usize) -> Self {
            Self { fwd_scale, fwd_shift, bwd_scale, bwd_shift }
        }

        /// Dialectica composition: forward composes left-to-right, backward right-to-left.
        pub const fn comp(self, other: Self) -> Self {
            Self {
                fwd_scale: self.fwd_scale * other.fwd_scale,
                fwd_shift: self.fwd_shift + self.fwd_scale * other.fwd_shift,
                bwd_scale: other.bwd_scale * self.bwd_scale,
                bwd_shift: other.bwd_shift + other.bwd_scale * self.bwd_shift,
            }
        }

        /// Dialectica linear negation `(-)^perp`: swaps forward and backward channels.
        pub const fn perp(self) -> Self {
            Self {
                fwd_scale: self.bwd_scale,
                fwd_shift: self.bwd_shift,
                bwd_scale: self.fwd_scale,
                bwd_shift: self.fwd_shift,
            }
        }
    }
}

/// Layer I & II: Dialectica relative monad, runtime cost tracking, and bilateral `[lo, hi]` brackets.
pub mod envelope {
    use crate::dialectica::CalcBound;

    /// Concrete execution cost tracked by the plug-and-play `CostHandler` (never baked into the core!).
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct CoreCost {
        pub steps: u64,
        pub core_calls: u64,
        pub peak_work: u64,
    }

    impl CoreCost {
        pub const fn zero() -> Self {
            Self { steps: 0, core_calls: 0, peak_work: 0 }
        }

        pub const fn add(self, other: Self) -> Self {
            let peak = if self.peak_work >= other.peak_work {
                self.peak_work
            } else {
                other.peak_work
            };
            Self {
                steps: self.steps + other.steps,
                core_calls: self.core_calls + other.core_calls,
                peak_work: peak,
            }
        }
    }

    /// Certified bilateral complexity interval `[lo, hi]` tracked by the `BracketHandler`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct ComplexityBracket {
        pub lo_steps: u64,
        pub hi_steps: u64,
        pub lo_bound: CalcBound,
        pub hi_bound: CalcBound,
    }

    impl ComplexityBracket {
        pub const fn one() -> Self {
            Self {
                lo_steps: 0,
                hi_steps: 0,
                lo_bound: CalcBound::bot(),
                hi_bound: CalcBound::bot(),
            }
        }

        /// Monoid composition: adds step bounds, combines lower bounds via `sync_max`
        /// and upper bounds via non-commutative `ext_comp`.
        pub fn compose(self, other: Self) -> Self {
            Self {
                lo_steps: self.lo_steps.saturating_add(other.lo_steps),
                hi_steps: self.hi_steps.saturating_add(other.hi_steps),
                lo_bound: self.lo_bound.sync_max(other.lo_bound),
                hi_bound: other.hi_bound.ext_comp(self.hi_bound),
            }
        }

        /// Verify that an actual `(cost, bound)` execution lies inside `[lo, hi]`.
        pub fn contains(self, cost: CoreCost, bound: CalcBound) -> bool {
            self.lo_steps <= cost.steps
                && cost.steps <= self.hi_steps
                && self.lo_bound.is_le(bound)
                && bound.is_le(self.hi_bound)
        }
    }

    /// Canonical Dialectica relative monad `T(c) = J(c) x C x CoreCost`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Stabilized<T> {
        pub value: T,
        pub bound: CalcBound,
        pub cost: CoreCost,
    }

    impl<T> Stabilized<T> {
        pub fn pure(value: T) -> Self {
            Self { value, bound: CalcBound::bot(), cost: CoreCost::zero() }
        }

        pub fn with_witness(value: T, bound: CalcBound, cost: CoreCost) -> Self {
            Self { value, bound, cost }
        }

        /// Kleisli extension: composes stabilization bounds non-commutatively (`s2 |> s1`).
        pub fn and_then<U, F>(self, f: F) -> Stabilized<U>
        where
            F: FnOnce(T) -> Stabilized<U>,
        {
            let next = f(self.value);
            Stabilized {
                value: next.value,
                bound: next.bound.ext_comp(self.bound),
                cost: self.cost.add(next.cost),
            }
        }

        pub fn map<U, F>(self, f: F) -> Stabilized<U>
        where
            F: FnOnce(T) -> U,
        {
            Stabilized { value: f(self.value), bound: self.bound, cost: self.cost }
        }
    }
}

/// Layer II: Quantitative McKinsey Ind_C / Pro_C interleaved decision engine.
pub mod mckinsey {
    /// Result of interleaving an `Ind_C` semi-prover (e.g. Dehn van Kampen solver)
    /// with a `Pro_C` finite-quotient refuter (e.g. Bou-Rabee residual finiteness).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum Decision {
        ProvedTrue { steps: usize },
        RefutedFalse { quotient_index: usize },
        Undecided { budget: usize },
    }

    /// Interleave `ind_prover(k)` and `pro_refuter(k)` up to `budget`.
    /// By Theorem `mckinsey_quantitative_decision`, halts in `<= dehn(n)` steps on true inputs
    /// and `<= rf(n)` steps on false inputs.
    pub fn mckinsey_decide<FI, FP>(budget: usize, mut ind_prover: FI, mut pro_refuter: FP) -> Decision
    where
        FI: FnMut(usize) -> bool,
        FP: FnMut(usize) -> bool,
    {
        for k in 0..=budget {
            if ind_prover(k) {
                return Decision::ProvedTrue { steps: k };
            }
            if pro_refuter(k) {
                return Decision::RefutedFalse { quotient_index: k };
            }
        }
        Decision::Undecided { budget }
    }
}

/// Satellite Bridge (TDA): Persistent Homology Barcodes as exact Dialectica witnesses.
pub mod persistence {
    use crate::dialectica::CalcBound;

    /// A persistence barcode interval `[birth, death)` (`death = None` for essential bars).
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct BarcodeInterval {
        pub birth: usize,
        pub death: Option<usize>,
    }

    /// Exact minimal Dialectica stabilization witness `(alpha_min, max_ephemeral_lifetime)`
    /// of a finite-type persistence module given by its barcode:
    ///   * `alpha_shift` = max birth time among all essential (`death = None`) bars;
    ///   * `beta_shift`  = max lifetime `d - b` among all finite ephemeral bars.
    pub fn exact_dialectica_witness(barcode: &[BarcodeInterval]) -> CalcBound {
        let max_ess_birth = barcode
            .iter()
            .filter(|iv| iv.death.is_none())
            .map(|iv| iv.birth)
            .max()
            .unwrap_or(0);
        let max_ephem_life = barcode
            .iter()
            .filter_map(|iv| iv.death.map(|d| d.saturating_sub(iv.birth)))
            .max()
            .unwrap_or(0);
        CalcBound::additive(max_ess_birth, max_ephem_life)
    }

    /// Sharp TDA exact-sequence lifetime bound (`persistence_ses_lifetime_bound`):
    /// for `0 -> A -> B -> C -> 0`, `L_fin(B) <= L_fin(A) + L_fin(C)` (and strictly sharp!).
    pub fn ses_extension_witness(w_a: CalcBound, w_c: CalcBound) -> CalcBound {
        w_a.ext_comp(w_c)
    }
}

/// Layer II (Certified Literate Mathematics): On-the-Fly Proof Authoring Handler (`h_prose`).
pub mod prose {
    /// A single structured mathematical proof step emitted during execution.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct ProofStep {
        pub title: String,
        pub claim: String,
        pub justification: String,
        pub witness_tag: String,
    }

    /// A proof document accumulated in the free monoid `(Vec<ProofStep>, append, empty)`.
    #[derive(Clone, Debug, Default, PartialEq, Eq)]
    pub struct ProofDoc {
        pub steps: Vec<ProofStep>,
    }

    impl ProofDoc {
        pub fn empty() -> Self {
            Self { steps: Vec::new() }
        }

        pub fn singleton(step: ProofStep) -> Self {
            Self { steps: vec![step] }
        }

        pub fn append(mut self, mut other: Self) -> Self {
            self.steps.append(&mut other.steps);
            self
        }

        /// Witness tag sequence (matched 1-to-1 with `h_cert` by Theorem `certified_prose_sync`).
        pub fn witness_tags(&self) -> Vec<&str> {
            self.steps.iter().map(|s| s.witness_tag.as_str()).collect()
        }

        /// Render the accumulated steps as a publication-ready LaTeX proposition + proof.
        pub fn render_latex(&self, title: &str, statement: &str, conclusion: &str) -> String {
            let mut out = String::new();
            out.push_str("% Auto-generated on the fly by computable_cores::prose (h_prose)\n");
            out.push_str(&format!("\\begin{{proposition}}[{}]\n{}\n\\end{{proposition}}\n", title, statement));
            out.push_str("\\begin{proof}\n\\begin{enumerate}\n");
            for st in &self.steps {
                let tag = st.witness_tag.replace('_', "\\_");
                out.push_str(&format!(
                    "  \\item \\textbf{{{}}} (\\texttt{{{}}}): {} \\emph{{{}}}\n",
                    st.title, tag, st.claim, st.justification
                ));
            }
            out.push_str("\\end{enumerate}\n");
            out.push_str(conclusion);
            out.push_str("\n\\end{proof}\n");
            out
        }
    }

    /// On-the-fly proof-writing monad `ProseM<T> = T x ProofDoc`.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct Prosed<T> {
        pub value: T,
        pub doc: ProofDoc,
    }

    impl<T> Prosed<T> {
        pub fn pure(value: T) -> Self {
            Self { value, doc: ProofDoc::empty() }
        }

        pub fn step(
            value: T,
            title: impl Into<String>,
            claim: impl Into<String>,
            justification: impl Into<String>,
            witness_tag: impl Into<String>,
        ) -> Self {
            Self {
                value,
                doc: ProofDoc::singleton(ProofStep {
                    title: title.into(),
                    claim: claim.into(),
                    justification: justification.into(),
                    witness_tag: witness_tag.into(),
                }),
            }
        }

        pub fn and_then<U, F>(self, f: F) -> Prosed<U>
        where
            F: FnOnce(T) -> Prosed<U>,
        {
            let next = f(self.value);
            Prosed { value: next.value, doc: self.doc.append(next.doc) }
        }
    }
}

/// Layer IIb: Asymptotic CPU Time & Peak-Memory (Space) Complexity Handler (`Omega` / `O`).
pub mod asymptotic {
    use core::fmt;

    /// Canonical symbolic asymptotic growth classes (`GrowthClass` in `AsymptoticHandler.lean`).
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum GrowthClass {
        Const,
        /// `(n+1)^d * (log2(n+2))^k`
        PolyLog { deg: u32, log_exp: u32 },
        /// `(base)^n` with `base >= 2`
        Exp { base: u32 },
        /// `2^(2^n)`
        DoubleExp,
    }

    impl GrowthClass {
        pub const fn poly(deg: u32) -> Self {
            Self::PolyLog { deg, log_exp: 0 }
        }

        pub const fn log() -> Self {
            Self::PolyLog { deg: 0, log_exp: 1 }
        }

        pub const fn exp2() -> Self {
            Self::Exp { base: 2 }
        }

        const fn rank(self) -> (u8, u32, u32) {
            match self {
                Self::Const => (0, 0, 0),
                Self::PolyLog { deg, log_exp } => (1, deg, log_exp),
                Self::Exp { base } => (2, base, 0),
                Self::DoubleExp => (3, 0, 0),
            }
        }

        pub const fn max(self, other: Self) -> Self {
            let (a1, b1, c1) = self.rank();
            let (a2, b2, c2) = other.rank();
            let self_le = if a1 != a2 {
                a1 < a2
            } else if b1 != b2 {
                b1 < b2
            } else {
                c1 <= c2
            };
            if self_le { other } else { self }
        }

        pub const fn mul(self, other: Self) -> Self {
            match (self, other) {
                (Self::Const, g) | (g, Self::Const) => g,
                (
                    Self::PolyLog { deg: d1, log_exp: k1 },
                    Self::PolyLog { deg: d2, log_exp: k2 },
                ) => Self::PolyLog { deg: d1 + d2, log_exp: k1 + k2 },
                (Self::Exp { base: b1 }, Self::Exp { base: b2 }) => {
                    Self::Exp { base: b1.saturating_mul(b2) }
                }
                (Self::Exp { base }, Self::PolyLog { .. })
                | (Self::PolyLog { .. }, Self::Exp { base }) => {
                    Self::Exp { base: base.saturating_add(1) }
                }
                (Self::DoubleExp, _) | (_, Self::DoubleExp) => Self::DoubleExp,
            }
        }

        pub const fn comp(self, other: Self) -> Self {
            match (self, other) {
                (Self::Const, _) | (_, Self::Const) => Self::Const,
                (Self::PolyLog { deg: d1, .. }, Self::PolyLog { deg: d2, .. }) => {
                    Self::PolyLog { deg: d1 * d2 + 1, log_exp: 0 }
                }
                (Self::Exp { base }, Self::PolyLog { deg: 0, .. }) => Self::poly(base),
                (Self::Exp { base }, Self::PolyLog { deg: 1, log_exp: 0 }) => Self::Exp { base },
                (Self::Exp { .. }, Self::PolyLog { .. }) => Self::DoubleExp,
                (Self::PolyLog { deg, .. }, Self::Exp { base }) => {
                    let b = if deg == 0 { 2 } else { base.saturating_pow(deg) };
                    Self::Exp { base: b }
                }
                (Self::Exp { .. }, Self::Exp { .. })
                | (Self::DoubleExp, _)
                | (_, Self::DoubleExp) => Self::DoubleExp,
            }
        }
    }

    impl fmt::Display for GrowthClass {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match *self {
                Self::Const => write!(f, "1"),
                Self::PolyLog { deg: 0, log_exp: 0 } => write!(f, "1"),
                Self::PolyLog { deg: 0, log_exp: 1 } => write!(f, "log n"),
                Self::PolyLog { deg: 0, log_exp: k } => write!(f, "log^{k} n"),
                Self::PolyLog { deg: 1, log_exp: 0 } => write!(f, "n"),
                Self::PolyLog { deg: d, log_exp: 0 } => write!(f, "n^{d}"),
                Self::PolyLog { deg: 1, log_exp: 1 } => write!(f, "n log n"),
                Self::PolyLog { deg: d, log_exp: 1 } => write!(f, "n^{d} log n"),
                Self::PolyLog { deg: d, log_exp: k } => write!(f, "n^{d} log^{k} n"),
                Self::Exp { base } => write!(f, "{base}^n"),
                Self::DoubleExp => write!(f, "2^(2^n)"),
            }
        }
    }

    /// Concrete CPU time & peak memory usage (`ResourceCost` in Lean 4):
    /// sequential composition ADDS `cpu_ops` and takes MAX of `peak_mem`.
    #[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
    pub struct ResourceCost {
        pub cpu_ops: u64,
        pub peak_mem: u64,
    }

    impl ResourceCost {
        pub const fn zero() -> Self {
            Self { cpu_ops: 0, peak_mem: 0 }
        }

        pub const fn seq(self, other: Self) -> Self {
            let mem = if self.peak_mem >= other.peak_mem { self.peak_mem } else { other.peak_mem };
            Self { cpu_ops: self.cpu_ops.saturating_add(other.cpu_ops), peak_mem: mem }
        }

        pub const fn par(self, other: Self) -> Self {
            Self {
                cpu_ops: self.cpu_ops.saturating_add(other.cpu_ops),
                peak_mem: self.peak_mem.saturating_add(other.peak_mem),
            }
        }

        pub const fn repeat(self, times: u64) -> Self {
            if times == 0 {
                Self::zero()
            } else {
                Self { cpu_ops: self.cpu_ops.saturating_mul(times), peak_mem: self.peak_mem }
            }
        }
    }

    /// Bilateral asymptotic CPU & Peak-Memory profile `[Omega(lo), O(hi)]`.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct AsympProfile {
        pub cpu_lo: GrowthClass,
        pub cpu_hi: GrowthClass,
        pub mem_lo: GrowthClass,
        pub mem_hi: GrowthClass,
    }

    impl AsympProfile {
        pub const fn one() -> Self {
            Self {
                cpu_lo: GrowthClass::Const,
                cpu_hi: GrowthClass::Const,
                mem_lo: GrowthClass::Const,
                mem_hi: GrowthClass::Const,
            }
        }

        pub const fn new(
            cpu_lo: GrowthClass,
            cpu_hi: GrowthClass,
            mem_lo: GrowthClass,
            mem_hi: GrowthClass,
        ) -> Self {
            Self { cpu_lo, cpu_hi, mem_lo, mem_hi }
        }

        pub const fn seq(self, other: Self) -> Self {
            Self {
                cpu_lo: self.cpu_lo.max(other.cpu_lo),
                cpu_hi: self.cpu_hi.max(other.cpu_hi),
                mem_lo: self.mem_lo.max(other.mem_lo),
                mem_hi: self.mem_hi.max(other.mem_hi),
            }
        }

        /// Repeating a step `R` times multiplies CPU asymptotics by `R` while keeping peak memory unchanged.
        pub const fn repeat(self, count: GrowthClass) -> Self {
            Self {
                cpu_lo: count.mul(self.cpu_lo),
                cpu_hi: count.mul(self.cpu_hi),
                mem_lo: self.mem_lo,
                mem_hi: self.mem_hi,
            }
        }
    }

    impl fmt::Display for AsympProfile {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "CPU: [Omega({}), O({})] | Mem: [Omega({}), O({})]",
                self.cpu_lo, self.cpu_hi, self.mem_lo, self.mem_hi
            )
        }
    }
}

/// Layer IIc: Cut-Introduction & Certified Shortcuts (`CutShortcut.lean`).
pub mod shortcuts {
    use crate::asymptotic::ResourceCost;

    /// Three-tier epistemic provenance of a cut / shortcut theorem.
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    pub enum TrustLevel {
        /// Level 0: pure ab-initio Core computation (zero external cuts).
        AbInitio,
        /// Level 1: shortcut equivalence proved in Lean 4 kernel.
        ProvedLean,
        /// Level 2: established literature theorem (e.g. Cartan 1954/55).
        CitedLit,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct CutTag {
        pub name: String,
        pub level: TrustLevel,
    }

    /// Combined `(CPU/PeakMem cost, invoked cut provenance)` trace (`CutTrace`).
    #[derive(Clone, Debug, Default, PartialEq, Eq)]
    pub struct CutTrace {
        pub cost: ResourceCost,
        pub cuts: Vec<CutTag>,
    }

    impl CutTrace {
        pub fn one() -> Self {
            Self { cost: ResourceCost::zero(), cuts: Vec::new() }
        }

        pub fn seq(mut self, mut other: Self) -> Self {
            self.cost = self.cost.seq(other.cost);
            self.cuts.append(&mut other.cuts);
            self
        }
    }

    /// Result of a cut-introduced computation (`CutM<T>`).
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct CutRun<T> {
        pub value: T,
        pub trace: CutTrace,
    }

    impl<T> CutRun<T> {
        pub fn ab_initio(value: T, cost: ResourceCost) -> Self {
            Self { value, trace: CutTrace { cost, cuts: Vec::new() } }
        }

        pub fn via_cut(value: T, cost: ResourceCost, name: impl Into<String>, level: TrustLevel) -> Self {
            Self {
                value,
                trace: CutTrace {
                    cost,
                    cuts: vec![CutTag { name: name.into(), level }],
                },
            }
        }

        pub fn and_then<U, F>(self, f: F) -> CutRun<U>
        where
            F: FnOnce(T) -> CutRun<U>,
        {
            let next = f(self.value);
            CutRun { value: next.value, trace: self.trace.seq(next.trace) }
        }
    }

    /// Differential audit comparing an ab-initio run against a cut-introduced run.
    /// Returns `true` iff values match AND neither CPU nor peak memory degraded.
    pub fn differential_audit<T: PartialEq>(ab_val: &T, ab_cost: ResourceCost, cut: &CutRun<T>) -> bool {
        ab_val == &cut.value
            && cut.trace.cost.cpu_ops <= ab_cost.cpu_ops
            && cut.trace.cost.peak_mem <= ab_cost.peak_mem
    }
}

/// Layer IId: Human-Scale Intelligibility & Complexity Anatomy Handler (`h_insight`).
pub mod insight {
    use crate::asymptotic::ResourceCost;
    use crate::shortcuts::TrustLevel;

    #[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
    pub enum ZoomLevel {
        Blackboard = 1,
        Lemmas = 2,
        FullCert = 3,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub enum ComplexityKind {
        InherentObstacle,
        TheoremCut,
        CertifiedLeaf,
    }

    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct InsightEvent {
        pub zoom: ZoomLevel,
        pub kind: ComplexityKind,
        pub label: String,
        pub ab_cpu: u64,
        pub cut_cpu: u64,
        pub trust: TrustLevel,
    }

    #[derive(Clone, Debug, Default, PartialEq, Eq)]
    pub struct ComplexityAnatomy {
        pub ab_cost: ResourceCost,
        pub cut_cost: ResourceCost,
        pub cut_count: usize,
        pub leaf_count: usize,
        pub events: Vec<InsightEvent>,
    }

    impl ComplexityAnatomy {
        pub fn seq(mut self, mut other: Self) -> Self {
            self.ab_cost = self.ab_cost.seq(other.ab_cost);
            self.cut_cost = self.cut_cost.seq(other.cut_cost);
            self.cut_count += other.cut_count;
            self.leaf_count += other.leaf_count;
            self.events.append(&mut other.events);
            self
        }

        pub fn filter_zoom(&self, max_zoom: ZoomLevel) -> Vec<&InsightEvent> {
            self.events.iter().filter(|e| e.zoom <= max_zoom).collect()
        }

        pub fn compression_ratio(&self) -> f64 {
            if self.cut_cost.cpu_ops == 0 {
                1.0
            } else {
                (self.ab_cost.cpu_ops as f64) / (self.cut_cost.cpu_ops as f64)
            }
        }
    }

    /// Hierarchical drill-down proof node emitted by a computation handler (`h_proof_insight`).
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct ProofNode {
        pub id: String,
        pub zoom: ZoomLevel,
        pub kind: ComplexityKind,
        pub title: String,
        pub summary: String,
        pub detail: String,
        pub ab_cpu: u64,
        pub cut_cpu: u64,
        pub peak_mem: u64,
        pub trust: TrustLevel,
        pub lean_file: Option<String>,
        pub lean_symbol: Option<String>,
        pub children: Vec<ProofNode>,
    }

    /// Complete certified proof trace emitted by an execution handler.
    #[derive(Clone, Debug, PartialEq, Eq)]
    pub struct ProofTrace {
        pub id: String,
        pub title: String,
        pub domain: String,
        pub engine: String,
        pub statement: String,
        pub result: String,
        pub elapsed_ms: u64,
        pub ab_cpu: u64,
        pub cut_cpu: u64,
        pub peak_mem: u64,
        pub lean_cert: Option<String>,
        pub nodes: Vec<ProofNode>,
    }

    fn json_escape(s: &str) -> String {
        let mut out = String::with_capacity(s.len() + 2);
        out.push('"');
        for ch in s.chars() {
            match ch {
                '"' => out.push_str("\\\""),
                '\\' => out.push_str("\\\\"),
                '\n' => out.push_str("\\n"),
                '\r' => out.push_str("\\r"),
                '\t' => out.push_str("\\t"),
                c => out.push(c),
            }
        }
        out.push('"');
        out
    }

    fn json_opt(opt: &Option<String>) -> String {
        match opt {
            Some(s) => json_escape(s),
            None => "null".to_string(),
        }
    }

    fn trust_str(t: TrustLevel) -> &'static str {
        match t {
            TrustLevel::AbInitio => "abInitio",
            TrustLevel::ProvedLean => "provedLean",
            TrustLevel::CitedLit => "citedLit",
        }
    }

    fn kind_str(k: ComplexityKind) -> &'static str {
        match k {
            ComplexityKind::InherentObstacle => "inherentObstacle",
            ComplexityKind::TheoremCut => "theoremCut",
            ComplexityKind::CertifiedLeaf => "certifiedLeaf",
        }
    }

    impl ProofNode {
        pub fn filter_zoom(&self, max_zoom: ZoomLevel) -> Option<ProofNode> {
            if self.zoom > max_zoom {
                return None;
            }
            let children = self
                .children
                .iter()
                .filter_map(|c| c.filter_zoom(max_zoom))
                .collect();
            Some(ProofNode {
                id: self.id.clone(),
                zoom: self.zoom,
                kind: self.kind,
                title: self.title.clone(),
                summary: self.summary.clone(),
                detail: self.detail.clone(),
                ab_cpu: self.ab_cpu,
                cut_cpu: self.cut_cpu,
                peak_mem: self.peak_mem,
                trust: self.trust,
                lean_file: self.lean_file.clone(),
                lean_symbol: self.lean_symbol.clone(),
                children,
            })
        }

        pub fn to_json(&self) -> String {
            let children_json: Vec<String> = self.children.iter().map(|c| c.to_json()).collect();
            format!(
                "{{\"id\":{},\"zoom\":{},\"kind\":{},\"title\":{},\"summary\":{},\"detail\":{},\"ab_cpu\":{},\"cut_cpu\":{},\"peak_mem\":{},\"trust\":{},\"lean_file\":{},\"lean_symbol\":{},\"children\":[{}]}}",
                json_escape(&self.id),
                self.zoom as u8,
                json_escape(kind_str(self.kind)),
                json_escape(&self.title),
                json_escape(&self.summary),
                json_escape(&self.detail),
                self.ab_cpu,
                self.cut_cpu,
                self.peak_mem,
                json_escape(trust_str(self.trust)),
                json_opt(&self.lean_file),
                json_opt(&self.lean_symbol),
                children_json.join(",")
            )
        }

        fn render_md(&self, depth: usize, max_zoom: ZoomLevel, out: &mut String) {
            if self.zoom > max_zoom {
                return;
            }
            let ind = "  ".repeat(depth);
            let z_tag = match self.zoom {
                ZoomLevel::Blackboard => "[Zoom 1: Tableau]",
                ZoomLevel::Lemmas => "[Zoom 2: Lemmes]",
                ZoomLevel::FullCert => "[Zoom 3: Feuille]",
            };
            let lean_ref = match (&self.lean_file, &self.lean_symbol) {
                (Some(f), Some(s)) => format!(" -> Lean: `{f}::{s}`"),
                (Some(f), None) => format!(" -> Lean: `{f}`"),
                _ => String::new(),
            };
            out.push_str(&format!("{ind}- {z_tag} **{}** : {}{lean_ref}\n", self.title, self.summary));
            if !self.detail.is_empty() && max_zoom >= ZoomLevel::Lemmas {
                out.push_str(&format!("{ind}  > {}\n", self.detail));
            }
            for ch in &self.children {
                ch.render_md(depth + 1, max_zoom, out);
            }
        }
    }

    impl ProofTrace {
        pub fn render_markdown(&self, max_zoom: ZoomLevel) -> String {
            let mut out = String::new();
            out.push_str(&format!("## {} ({})\n\n", self.title, self.engine));
            out.push_str(&format!("- **Enonce** : {}\n", self.statement));
            out.push_str(&format!("- **Resultat** : {}\n", self.result));
            out.push_str(&format!(
                "- **Ressources** : CPU ab-initio = {}, CPU coupe = {}, pic memoire = {}, temps = {} ms\n",
                self.ab_cpu, self.cut_cpu, self.peak_mem, self.elapsed_ms
            ));
            if let Some(ref f) = self.lean_cert {
                out.push_str(&format!("- **Certificat Lean 4** : `{f}`\n"));
            }
            out.push('\n');
            for n in &self.nodes {
                n.render_md(0, max_zoom, &mut out);
            }
            out
        }

        pub fn to_json(&self) -> String {
            let nodes_json: Vec<String> = self.nodes.iter().map(|n| n.to_json()).collect();
            format!(
                "{{\"id\":{},\"title\":{},\"domain\":{},\"engine\":{},\"statement\":{},\"result\":{},\"elapsed_ms\":{},\"ab_cpu\":{},\"cut_cpu\":{},\"peak_mem\":{},\"lean_cert\":{},\"nodes\":[{}]}}",
                json_escape(&self.id),
                json_escape(&self.title),
                json_escape(&self.domain),
                json_escape(&self.engine),
                json_escape(&self.statement),
                json_escape(&self.result),
                self.elapsed_ms,
                self.ab_cpu,
                self.cut_cpu,
                self.peak_mem,
                json_opt(&self.lean_cert),
                nodes_json.join(",")
            )
        }
    }

    pub fn traces_to_json(traces: &[ProofTrace]) -> String {
        let items: Vec<String> = traces.iter().map(|t| t.to_json()).collect();
        format!("[\n{}\n]", items.join(",\n"))
    }
}

#[cfg(test)]
mod tests {
    use super::asymptotic::{AsympProfile, GrowthClass, ResourceCost};
    use super::dialectica::{AffineLens, CalcBound};
    use super::envelope::{ComplexityBracket, CoreCost, Stabilized};
    use super::mckinsey::{mckinsey_decide, Decision};
    use super::persistence::{exact_dialectica_witness, ses_extension_witness, BarcodeInterval};
    use super::prose::Prosed;
    use super::shortcuts::{differential_audit, CutRun, TrustLevel};

    #[test]
    fn test_cut_introduction_provenance_and_differential_audit() {
        // Cartan 1954/55 shortcut compresses W-bar (1024 CPU/Mem) to 18 CPU/Mem with exact value
        let ab_cost = ResourceCost { cpu_ops: 1024, peak_mem: 1024 };
        let cartan = CutRun::via_cut(
            3usize, // H_7(K(Z/3, 2)) = Z/3
            ResourceCost { cpu_ops: 18, peak_mem: 18 },
            "Cartan1954_ElementaryModels",
            TrustLevel::CitedLit,
        );
        assert!(differential_audit(&3usize, ab_cost, &cartan));
        assert_eq!(cartan.trace.cuts.len(), 1);
        assert_eq!(cartan.trace.cuts[0].level, TrustLevel::CitedLit);

        // Buggy shortcut omitting odd-prime transpotence (returns 0 instead of 3) is caught!
        let buggy = CutRun::via_cut(
            0usize,
            ResourceCost { cpu_ops: 12, peak_mem: 12 },
            "BuggyOddGEMM",
            TrustLevel::CitedLit,
        );
        assert!(!differential_audit(&3usize, ab_cost, &buggy));
    }

    #[test]
    fn test_asymptotic_cpu_and_peak_memory_separation() {
        // Sequential steps add CPU time while preserving constant peak memory (`W_294` / iterative solvers)
        let step = ResourceCost { cpu_ops: 1, peak_mem: 1 };
        let run100 = step.repeat(100);
        assert_eq!(run100, ResourceCost { cpu_ops: 100, peak_mem: 1 });

        // Loop asymptotic law: repeating O(1)-CPU, O(1)-Mem step n times => Theta(n) CPU, Theta(1) Mem
        let p_step = AsympProfile::one();
        let p_loop = p_step.repeat(GrowthClass::poly(1));
        assert_eq!(p_loop.cpu_lo, GrowthClass::poly(1));
        assert_eq!(p_loop.cpu_hi, GrowthClass::poly(1));
        assert_eq!(p_loop.mem_lo, GrowthClass::Const);
        assert_eq!(p_loop.mem_hi, GrowthClass::Const);
        assert_eq!(
            format!("{p_loop}"),
            "CPU: [Omega(n), O(n)] | Mem: [Omega(1), O(1)]"
        );

        // Non-commutative exponential composition: 2^n o 2^n = 2^(2^n)
        assert_eq!(GrowthClass::exp2().comp(GrowthClass::exp2()), GrowthClass::DoubleExp);
    }

    #[test]
    fn test_non_commutative_monoid_and_perp_duality() {
        let l1 = AffineLens::new(2, 1, 3, 2);
        let l2 = AffineLens::new(5, 3, 7, 4);
        assert_eq!(l1.comp(l2).perp(), l2.perp().comp(l1.perp()));

        let s1 = CalcBound { alpha_shift: 1, beta_shift: 2, beta_scale: 3 };
        let s2 = CalcBound { alpha_shift: 4, beta_shift: 5, beta_scale: 2 };
        // Non-commutative: s1 |> s2 != s2 |> s1
        assert_ne!(s1.ext_comp(s2), s2.ext_comp(s1));
        assert!(s1.sync_max(s2).is_le(s1.ext_comp(s2)));
    }

    #[test]
    fn test_relative_monad_and_bracket_soundness() {
        let m1 = Stabilized::with_witness(
            10usize,
            CalcBound::additive(1, 2),
            CoreCost { steps: 5, core_calls: 1, peak_work: 10 },
        );
        let b1 = ComplexityBracket {
            lo_steps: 2,
            hi_steps: 8,
            lo_bound: CalcBound::additive(1, 1),
            hi_bound: CalcBound::additive(2, 3),
        };
        let b2 = ComplexityBracket {
            lo_steps: 3,
            hi_steps: 10,
            lo_bound: CalcBound::additive(0, 1),
            hi_bound: CalcBound::additive(3, 4),
        };
        let res = m1.and_then(|x| {
            Stabilized::with_witness(
                x * 2,
                CalcBound::additive(2, 3),
                CoreCost { steps: 7, core_calls: 1, peak_work: 20 },
            )
        });
        assert_eq!(res.value, 20);
        assert_eq!(res.bound, CalcBound::additive(2, 5));
        let b_tot = b1.compose(b2);
        assert!(b_tot.contains(res.cost, res.bound));
    }

    #[test]
    fn test_mckinsey_asymmetry_and_tda_persistence_additivity() {
        // Exponential Dehn (1024) vs linear residual finiteness (5) on a nontrivial word!
        let dec = mckinsey_decide(1024, |k| k == 9999, |k| k == 5);
        assert_eq!(dec, Decision::RefutedFalse { quotient_index: 5 });

        // TDA: two modules with max ephemeral bar lifetime 1 glue to max lifetime 2!
        let bar_a = [BarcodeInterval { birth: 0, death: Some(1) }];
        let bar_c = [BarcodeInterval { birth: 0, death: Some(1) }];
        let wa = exact_dialectica_witness(&bar_a);
        let wc = exact_dialectica_witness(&bar_c);
        let wb = ses_extension_witness(wa, wc);
        assert_eq!(wb.beta_shift, 2);
    }

    #[test]
    fn test_certified_literate_prose_sync() {
        let p = Prosed::step(
            8usize,
            "Cartan bar suspension",
            "Suspending $E(7)\\otimes P(8)$ produces the lowest even factor $P(8)\\otimes E(9)$.",
            "Cartan Exposé 11.",
            "cartan_d0_8",
        )
        .and_then(|d0| {
            let deg_z9 = 3 * d0;
            Prosed::step(
                deg_z9,
                "First higher torsion",
                format!("Hence $\\mathbb{{Z}}/9$ first appears at exact degree ${deg_z9} = 3 \\cdot {d0}$."),
                "By Theorem conj_transverse_proved.",
                "first_z9_24",
            )
        });
        assert_eq!(p.value, 24);
        assert_eq!(p.doc.witness_tags(), vec!["cartan_d0_8", "first_z9_24"]);
        let tex = p.doc.render_latex("Test", "Statement.", "Done.");
        assert!(tex.contains("\\begin{proof}"));
        assert!(tex.contains("cartan\\_d0\\_8"));
    }

    #[test]
    fn test_insight_zoom_monotonicity_and_leaf_separation() {
        use crate::asymptotic::ResourceCost;
        use crate::insight::{ComplexityAnatomy, ComplexityKind, InsightEvent, ZoomLevel};
        use crate::shortcuts::TrustLevel;

        let cut = ComplexityAnatomy {
            ab_cost: ResourceCost { cpu_ops: 1024, peak_mem: 512 },
            cut_cost: ResourceCost { cpu_ops: 18, peak_mem: 18 },
            cut_count: 1,
            leaf_count: 0,
            events: vec![InsightEvent {
                zoom: ZoomLevel::Blackboard,
                kind: ComplexityKind::TheoremCut,
                label: "Cartan1954".into(),
                ab_cpu: 1024,
                cut_cpu: 18,
                trust: TrustLevel::CitedLit,
            }],
        };
        let leaf = ComplexityAnatomy {
            ab_cost: ResourceCost { cpu_ops: 5000, peak_mem: 128 },
            cut_cost: ResourceCost { cpu_ops: 5000, peak_mem: 128 },
            cut_count: 0,
            leaf_count: 1,
            events: vec![InsightEvent {
                zoom: ZoomLevel::FullCert,
                kind: ComplexityKind::CertifiedLeaf,
                label: "snf_decide_leaf".into(),
                ab_cpu: 5000,
                cut_cpu: 5000,
                trust: TrustLevel::AbInitio,
            }],
        };
        let tot = cut.seq(leaf);
        assert_eq!(tot.filter_zoom(ZoomLevel::Blackboard).len(), tot.cut_count);
        assert_eq!(tot.filter_zoom(ZoomLevel::FullCert).len(), 2);
        assert!(tot.cut_cost.cpu_ops <= tot.ab_cost.cpu_ops);
        assert!(tot.compression_ratio() > 1.1);
    }

    #[test]
    fn test_proof_trace_drilldown_and_json() {
        use crate::insight::{traces_to_json, ComplexityKind, ProofNode, ProofTrace, ZoomLevel};
        use crate::shortcuts::TrustLevel;

        let leaf = ProofNode {
            id: "leaf1".into(),
            zoom: ZoomLevel::FullCert,
            kind: ComplexityKind::CertifiedLeaf,
            title: "SNF matrix reduction".into(),
            summary: "Exact 12x12 integer SNF yields invariant factor 3.".into(),
            detail: "pivots=[1,1,3]".into(),
            ab_cpu: 500,
            cut_cpu: 500,
            peak_mem: 64,
            trust: TrustLevel::AbInitio,
            lean_file: Some("EffectiveHomology/Certificates/CertM3_4_7.lean".into()),
            lean_symbol: Some("cert_M3_4_pi7".into()),
            children: vec![],
        };
        let top = ProofNode {
            id: "step1".into(),
            zoom: ZoomLevel::Blackboard,
            kind: ComplexityKind::TheoremCut,
            title: "Cartan p-local fiber kill".into(),
            summary: "Kill H_4 = Z/3 using elementary Cartan model K(Z/3, 3).".into(),
            detail: "Compresses 1024 simplicial ops to 18.".into(),
            ab_cpu: 1024,
            cut_cpu: 18,
            peak_mem: 18,
            trust: TrustLevel::CitedLit,
            lean_file: Some("EffectiveHomology/CutShortcut.lean".into()),
            lean_symbol: Some("cut_introduction_sound".into()),
            children: vec![leaf],
        };
        let trace = ProofTrace {
            id: "demo".into(),
            title: "pi_7(M(Z/3,4))_(3)".into(),
            domain: "Homotopy".into(),
            engine: "adams-rs".into(),
            statement: "Compute pi_7(M(Z/3,4))_(3)".into(),
            result: "Z/3 + Z/3".into(),
            elapsed_ms: 42,
            ab_cpu: 1524,
            cut_cpu: 518,
            peak_mem: 64,
            lean_cert: Some("EffectiveHomology/Certificates/CertM3_4_7.lean".into()),
            nodes: vec![top],
        };
        let md_z1 = trace.render_markdown(ZoomLevel::Blackboard);
        assert!(md_z1.contains("Cartan p-local fiber kill"));
        assert!(!md_z1.contains("SNF matrix reduction"));
        let md_z3 = trace.render_markdown(ZoomLevel::FullCert);
        assert!(md_z3.contains("SNF matrix reduction"));
        let js = traces_to_json(&[trace]);
        assert!(js.contains("\"cert_M3_4_pi7\""));
    }
}
