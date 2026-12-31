//! # `computable-cores` — Reusable Rust Core Library
//!
//! Domain-agnostic foundation for *Computable Cores: A Dialectica Theory of
//! Effective Mathematics* (Alain Clément, Université de Lausanne).
//!
//! Zero external crate dependencies. Designed so that any mathematical domain
//! (algebraic topology, geometric group theory, commutative algebra, proof mining,
//! persistent homology / TDA) plugs in cleanly as a **client**.

/// Layer I: Non-commutative stabilization monoid `(C, |>, bot)` and Dialectica linear negation.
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

/// Layer II & III: Dialectica relative monad, runtime cost tracking, and bilateral `[lo, hi]` brackets.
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

/// Layer III: Quantitative McKinsey Ind_C / Pro_C interleaved decision engine.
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

/// Layer III (Certified Literate Mathematics): On-the-Fly Proof Authoring Handler (`h_prose`).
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

#[cfg(test)]
mod tests {
    use super::dialectica::{AffineLens, CalcBound};
    use super::envelope::{ComplexityBracket, CoreCost, Stabilized};
    use super::mckinsey::{mckinsey_decide, Decision};
    use super::persistence::{exact_dialectica_witness, ses_extension_witness, BarcodeInterval};
    use super::prose::Prosed;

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
}
