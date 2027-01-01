/-
  EffectiveHomology.CoreTT
  ========================
  Internal Syntax of `Core`: Non-Commutative Resource-Graded Lambda Calculus `CoreTT(B)`
  (generalizing McBride/Atkey Quantitative Type Theory to non-commutative Dialectica bases).

  ZERO Mathlib dependencies, ZERO `sorry`, ZERO `native_decide`.

  Mathematical distinction from standard QTT (McBride 2016, Atkey 2018):
    Standard QTT is graded by a COMMUTATIVE semiring `(R, +, 0, *, 1)` tracking variable usage
    multiplicity. By contrast, `CoreTT(B)` is a FULL doubly-graded lambda calculus
      `Δ | Γ ⊢ e :^r τ`
    graded by an ORDERED NON-COMMUTATIVE graded realizability base
      `B = (R, ·, 1, ∨, ≤)` (e.g. `Eff_C = (C, ▷, ⊥, ∨)`, `Eff_poly`, or `Set`),
    tracking BOTH:
      1. Fine-grained per-variable usage grades `Δ : GradeVec B.R Γ` (linear `used 1`,
         erased/unused `zero`, amplified `used σ`, with explicit affine weakening `subCtx`);
      2. Non-commutative sequential effect/stabilization grades `r : B.R` (`letIn` composes
         as `r₂ · r₁`, `pair` synchronizes as `r₁ ∨ r₂`, `lam q r_f` captures both argument
         usage `q` and latent body grade `r_f`, `app` combines contexts as `Δ_f ⊞ (q ⊙ Δ_a)`
         and effects as `r_f · (r₁ ∨ r₂)`, and `sub` is a 2-cell `CoreTwoCell` in `Core`).

  Formalized results (zero Mathlib, zero `sorry`):
    1. Complete `GradedBase` (`one_le`, `sync_le`, `mul_sync_le`) and lax `GradedBaseHom`
       (`QuantGradedBase` for `Eff_C`, `ClassicalGradedBase` for `Set`,
       `PosAffineGradedBase` for `Eff_poly`, `forgetGradedBase`, `posAffineToQuant`);
    2. Graded usage algebra `Usage`, context vectors `GradeVec`, non-commutative scaling `⊙`,
       parallel context join `⊞`, and matrix-vector substitution `applySubstVec`;
    3. Doubly-graded typing judgment `HasCtxGrade B Δ e r` (plus context-erased view `HasGrade`);
    4. **Renaming & Weakening (`coreTT_ren_grade`, `coreTT_weaken_grade`)**;
    5. **Simultaneous Value Substitution (`coreTT_subst_values`, `coreTT_subst0_value`)**;
    6. **Call-by-Value β-Subject Reduction (`coreTT_beta_subject_reduction`,
       `coreTT_let_beta_reduction`, `coreTT_fst_beta_reduction`, `coreTT_snd_beta_reduction`)**;
    7. **Semantic Soundness into `canonicalCore` (`coreTT_ctx_soundness`, `coreTT_soundness`)**;
    8. **Lax-Monoidal Topos Base-Change Transport (`coreTT_ctx_base_change`, `coreTT_base_change`)**;
    9. **Non-Commutative Order Sensitivity & Linear/Affine/Higher-Order Certificates**
       (`coreTT_noncomm_order_matters`, `cert_coreTT_typecheck_ses_and_noncomm`,
        `cert_coreTT_lambda_linear_affine_beta`).
-/
import EffectiveHomology.DialCore

namespace EffectiveHomology.CoreTT

open EffectiveHomology
open EffectiveHomology.Calculation
open EffectiveHomology.DialCore

/-! ### 1. Graded Realizability Base (`GradedBase`: non-commutative `mul` + parallel `sync`) -/

/--
  A realizability logic `L` enriched with:
    * inflationary unit `one ≤ r`;
    * a monotone parallel supremum `sync` (`∨`) satisfying `a ≤ a ∨ b`, `b ≤ a ∨ b`,
      `a ≤ c → b ≤ c → a ∨ b ≤ c`, and `a ∨ b ≤ a · b`;
    * left distributivity `r · (a ∨ b) ≤ (r · a) ∨ (r · b)` (exact in all Dialectica models
      because backward bounds are monotone).
-/
structure GradedBase extends RealizabilityLogic where
  one_le      : ∀ a, le one a
  sync        : R → R → R
  le_sync_l   : ∀ a b, le a (sync a b)
  le_sync_r   : ∀ a b, le b (sync a b)
  sync_le     : ∀ {a b c}, le a c → le b c → le (sync a b) c
  sync_mono   : ∀ {a₁ a₂ b₁ b₂}, le a₁ a₂ → le b₁ b₂ → le (sync a₁ b₁) (sync a₂ b₂)
  sync_le_mul : ∀ a b, le (sync a b) (mul a b)
  mul_sync_le : ∀ r a b, le (mul r (sync a b)) (sync (mul r a) (mul r b))

namespace GradedBase

theorem sync_comm_le (B : GradedBase) (a b : B.R) :
    B.le (B.sync a b) (B.sync b a) :=
  B.sync_le (B.le_sync_r b a) (B.le_sync_l b a)

theorem sync_assoc_le (B : GradedBase) (a b c : B.R) :
    B.le (B.sync (B.sync a b) c) (B.sync a (B.sync b c)) :=
  B.sync_le
    (B.sync_le (B.le_sync_l a _) (B.le_trans (B.le_sync_l b c) (B.le_sync_r a _)))
    (B.le_trans (B.le_sync_r b c) (B.le_sync_r a _))

theorem sync_assoc_le' (B : GradedBase) (a b c : B.R) :
    B.le (B.sync a (B.sync b c)) (B.sync (B.sync a b) c) :=
  B.sync_le
    (B.le_trans (B.le_sync_l a b) (B.le_sync_l _ c))
    (B.sync_le (B.le_trans (B.le_sync_r a b) (B.le_sync_l _ c)) (B.le_sync_r _ c))

theorem sync_idem_le (B : GradedBase) (a : B.R) :
    B.le (B.sync a a) a :=
  B.sync_le (B.le_refl a) (B.le_refl a)

theorem sync_one_l_le (B : GradedBase) (a : B.R) :
    B.le (B.sync B.one a) a :=
  B.sync_le (B.one_le a) (B.le_refl a)

theorem sync_one_r_le (B : GradedBase) (a : B.R) :
    B.le (B.sync a B.one) a :=
  B.sync_le (B.le_refl a) (B.one_le a)

theorem sync_mul_le (B : GradedBase) (a b r : B.R) :
    B.le (B.sync (B.mul a r) (B.mul b r)) (B.mul (B.sync a b) r) :=
  B.sync_le
    (B.mul_mono (B.le_sync_l a b) (B.le_refl r))
    (B.mul_mono (B.le_sync_r a b) (B.le_refl r))

theorem sync_interchange_le (B : GradedBase) (a b c d : B.R) :
    B.le (B.sync (B.sync a b) (B.sync c d)) (B.sync (B.sync a c) (B.sync b d)) :=
  B.sync_le
    (B.sync_le
      (B.le_trans (B.le_sync_l a c) (B.le_sync_l _ _))
      (B.le_trans (B.le_sync_l b d) (B.le_sync_r _ _)))
    (B.sync_le
      (B.le_trans (B.le_sync_r a c) (B.le_sync_l _ _))
      (B.le_trans (B.le_sync_r b d) (B.le_sync_r _ _)))

end GradedBase

/-- Lax-monoidal morphism of graded bases (topos base change `B₁ → B₂`):
    strict on `(1, ·)`, monotone on `≤`, and lax on parallel join (`φ(a) ∨ φ(b) ≤ φ(a ∨ b)`). -/
structure GradedBaseHom (B₁ B₂ : GradedBase)
    extends LogicHom B₁.toRealizabilityLogic B₂.toRealizabilityLogic where
  map_sync_le : ∀ a b, B₂.le (B₂.sync (map a) (map b)) (map (B₁.sync a b))

/-- Quantitative `Eff_C` graded base: `(Calculation, ▷, ⊥, ∨)`. -/
def QuantGradedBase : GradedBase where
  toRealizabilityLogic := QuantLogic
  one_le      := fun a => ⟨fun i => a.α_infl i, fun j => a.β_infl j⟩
  sync        := fun a b => a ⊔ᶜ b
  le_sync_l   := fun a b => ⟨fun i => Nat.le_max_left (a.α i) (b.α i),
                             fun j => Nat.le_max_left (a.β j) (b.β j)⟩
  le_sync_r   := fun a b => ⟨fun i => Nat.le_max_right (a.α i) (b.α i),
                             fun j => Nat.le_max_right (a.β j) (b.β j)⟩
  sync_le     := fun ha hb => ⟨fun i => Nat.max_le.mpr ⟨ha.1 i, hb.1 i⟩,
                               fun j => Nat.max_le.mpr ⟨ha.2 j, hb.2 j⟩⟩
  sync_mono   := fun h₁ h₂ => ⟨fun i => max_le_max (h₁.1 i) (h₂.1 i),
                               fun j => max_le_max (h₁.2 j) (h₂.2 j)⟩
  sync_le_mul := fun a b => Calculation.sync_le_extComp a b
  mul_sync_le := fun r a b => by
    constructor
    · intro i
      change max (r.α i) (max (a.α i) (b.α i)) ≤ max (max (r.α i) (a.α i)) (max (r.α i) (b.α i))
      omega
    · intro j
      change r.β (max (a.β j) (b.β j)) ≤ max (r.β (a.β j)) (r.β (b.β j))
      cases Nat.le_total (a.β j) (b.β j) with
      | inl h =>
        rw [Nat.max_eq_right h]
        exact Nat.le_max_right _ _
      | inr h =>
        rw [Nat.max_eq_left h]
        exact Nat.le_max_left _ _

/-- Classical `Set` graded base (`Unit`): forgets all grades. -/
def ClassicalGradedBase : GradedBase where
  toRealizabilityLogic := ClassicalLogic
  one_le      := fun _ => trivial
  sync        := fun _ _ => ()
  le_sync_l   := fun _ _ => trivial
  le_sync_r   := fun _ _ => trivial
  sync_le     := fun _ _ => trivial
  sync_mono   := fun _ _ => trivial
  sync_le_mul := fun _ _ => trivial
  mul_sync_le := fun _ _ _ => trivial

/-- Positive affine/polynomial graded base (`Eff_poly`): `(k, b)` represents `j ↦ (k + 1) * j + b`. -/
def PosAffineGradedBase : GradedBase where
  R         := Nat × Nat
  one       := (0, 0)
  mul       := fun p q => ((p.1 + 1) * (q.1 + 1) - 1, (p.1 + 1) * q.2 + p.2)
  le        := fun p q => p.1 ≤ q.1 ∧ p.2 ≤ q.2
  le_refl   := fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  le_trans  := fun h₁ h₂ => ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2 h₂.2⟩
  one_mul   := fun ⟨k, b⟩ => by
    simp only [Nat.zero_add, Nat.one_mul, Nat.add_zero]
    exact Prod.ext (by omega) rfl
  mul_one   := fun ⟨k, b⟩ => by
    simp only [Nat.zero_add, Nat.mul_one, Nat.mul_zero, Nat.zero_add]
    exact Prod.ext (by omega) rfl
  mul_assoc := fun ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ ⟨k₃, b₃⟩ => by
    simp only [Prod.mk.injEq]
    have hpos12 : 1 ≤ (k₁ + 1) * (k₂ + 1) := Nat.mul_pos (Nat.succ_pos k₁) (Nat.succ_pos k₂)
    have hpos23 : 1 ≤ (k₂ + 1) * (k₃ + 1) := Nat.mul_pos (Nat.succ_pos k₂) (Nat.succ_pos k₃)
    have hsub12 : (k₁ + 1) * (k₂ + 1) - 1 + 1 = (k₁ + 1) * (k₂ + 1) := by omega
    have hsub23 : (k₂ + 1) * (k₃ + 1) - 1 + 1 = (k₂ + 1) * (k₃ + 1) := by omega
    rw [hsub12, hsub23]
    constructor
    · rw [Nat.mul_assoc]
    · rw [Nat.mul_assoc, Nat.mul_add, Nat.add_assoc]
  mul_mono  := fun {a₁ a₂ b₁ b₂} h₁ h₂ => by
    constructor
    · have hm : (a₁.1 + 1) * (b₁.1 + 1) ≤ (a₂.1 + 1) * (b₂.1 + 1) :=
        Nat.mul_le_mul (Nat.add_le_add_right h₁.1 1) (Nat.add_le_add_right h₂.1 1)
      omega
    · exact Nat.add_le_add
        (Nat.mul_le_mul (Nat.add_le_add_right h₁.1 1) h₂.2)
        h₁.2
  one_le    := fun ⟨k, b⟩ => ⟨Nat.zero_le k, Nat.zero_le b⟩
  sync      := fun p q => (max p.1 q.1, max p.2 q.2)
  le_sync_l := fun p q => ⟨Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  le_sync_r := fun p q => ⟨Nat.le_max_right _ _, Nat.le_max_right _ _⟩
  sync_le   := fun ha hb => ⟨Nat.max_le.mpr ⟨ha.1, hb.1⟩, Nat.max_le.mpr ⟨ha.2, hb.2⟩⟩
  sync_mono := fun h₁ h₂ => ⟨max_le_max h₁.1 h₂.1, max_le_max h₁.2 h₂.2⟩
  sync_le_mul := fun ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ => by
    dsimp only
    constructor
    · have h1 : k₁ + 1 ≤ (k₁ + 1) * (k₂ + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k₂)
      have h2 : k₂ + 1 ≤ (k₁ + 1) * (k₂ + 1) := Nat.le_mul_of_pos_left _ (Nat.succ_pos k₁)
      omega
    · have hb2 : b₂ ≤ (k₁ + 1) * b₂ := Nat.le_mul_of_pos_left b₂ (Nat.succ_pos k₁)
      omega
  mul_sync_le := fun ⟨k, b⟩ ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ => by
    dsimp only
    constructor
    · cases Nat.le_total k₁ k₂ with
      | inl h =>
        rw [Nat.max_eq_right h]
        exact Nat.le_max_right _ _
      | inr h =>
        rw [Nat.max_eq_left h]
        exact Nat.le_max_left _ _
    · cases Nat.le_total b₁ b₂ with
      | inl h =>
        rw [Nat.max_eq_right h]
        exact Nat.le_max_right _ _
      | inr h =>
        rw [Nat.max_eq_left h]
        exact Nat.le_max_left _ _

/-- Forgetful graded base change `B → ClassicalGradedBase` (erasing grades into `Set`). -/
def forgetGradedBase (B : GradedBase) : GradedBaseHom B ClassicalGradedBase where
  map         := fun _ => ()
  map_one     := rfl
  map_mul     := fun _ _ => rfl
  map_mono    := fun _ => trivial
  map_sync_le := fun _ _ => trivial

/-- Genuine lax-monoidal base change `Eff_poly → Eff_C` preserving `1`, `·`, `≤`, and `∨` laxly. -/
def posAffineToQuant : GradedBaseHom PosAffineGradedBase QuantGradedBase where
  map := fun p =>
    { α := fun i => i
      β := fun j => (p.1 + 1) * j + p.2
      α_mono := fun h => h
      β_mono := fun h => Nat.add_le_add_right (Nat.mul_le_mul_left (p.1 + 1) h) p.2
      α_infl := fun _ => Nat.le_refl _
      β_infl := fun j => by
        have hj : j ≤ (p.1 + 1) * j := Nat.le_mul_of_pos_left j (Nat.succ_pos p.1)
        omega }
  map_one := by
    apply Calculation.ext
    · intro i; rfl
    · intro j; change 1 * j + 0 = j; omega
  map_mul := fun ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ => by
    apply Calculation.ext
    · intro i; change i = max i i; exact (Nat.max_self i).symm
    · intro j
      have hpos : 1 ≤ (k₁ + 1) * (k₂ + 1) := Nat.mul_pos (Nat.succ_pos k₁) (Nat.succ_pos k₂)
      have hsub : (k₁ + 1) * (k₂ + 1) - 1 + 1 = (k₁ + 1) * (k₂ + 1) := by omega
      change ((k₁ + 1) * (k₂ + 1) - 1 + 1) * j + ((k₁ + 1) * b₂ + b₁) =
             (k₁ + 1) * ((k₂ + 1) * j + b₂) + b₁
      rw [hsub, Nat.mul_assoc, Nat.mul_add, Nat.add_assoc]
  map_mono := fun h =>
    ⟨fun _ => Nat.le_refl _,
     fun j => Nat.add_le_add (Nat.mul_le_mul_right j (Nat.add_le_add_right h.1 1)) h.2⟩
  map_sync_le := fun ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ => by
    refine ⟨fun i => by change max i i ≤ i; rw [Nat.max_self]; exact Nat.le_refl i, fun j => ?_⟩
    change max ((k₁ + 1) * j + b₁) ((k₂ + 1) * j + b₂) ≤ (max k₁ k₂ + 1) * j + max b₁ b₂
    have h1 : (k₁ + 1) * j + b₁ ≤ (max k₁ k₂ + 1) * j + max b₁ b₂ :=
      Nat.add_le_add
        (Nat.mul_le_mul_right j (Nat.add_le_add_right (Nat.le_max_left k₁ k₂) 1))
        (Nat.le_max_left b₁ b₂)
    have h2 : (k₂ + 1) * j + b₂ ≤ (max k₁ k₂ + 1) * j + max b₁ b₂ :=
      Nat.add_le_add
        (Nat.mul_le_mul_right j (Nat.add_le_add_right (Nat.le_max_right k₁ k₂) 1))
        (Nat.le_max_right b₁ b₂)
    exact Nat.max_le.mpr ⟨h1, h2⟩

/-! ### 2. Resource Usage Algebra (`Usage`) & Graded Contexts (`GradeVec`) -/

/--
  Per-variable resource usage annotation in a graded context (generalizing QTT's `0 / ρ`):
    * `zero`   : variable is erased / unused (`0` in QTT);
    * `used r` : variable is actively consumed under Dialectica resource grade `r : R`.
-/
inductive Usage (R : Type) where
  | zero : Usage R
  | used : R → Usage R
  deriving DecidableEq, Repr

/-- Parallel join of two usages (`zero` is exact identity). -/
def syncUsage (B : GradedBase) : Usage B.R → Usage B.R → Usage B.R
  | .zero,   u       => u
  | u,       .zero   => u
  | .used a, .used b => .used (B.sync a b)

/-- Non-commutative left scaling of a usage by a grade `r : B.R`. -/
def scaleUsage (B : GradedBase) (r : B.R) : Usage B.R → Usage B.R
  | .zero   => .zero
  | .used q => .used (B.mul r q)

/-- Non-commutative composition of two usages (`u ⊙ v`, with `zero` absorbing). -/
def mulUsage (B : GradedBase) : Usage B.R → Usage B.R → Usage B.R
  | .zero,   _       => .zero
  | _,       .zero   => .zero
  | .used a, .used b => .used (B.mul a b)

/-- Affine-ordered subsumption on usages (`zero ≤ used r`, and `used r₁ ≤ used r₂ ↔ r₁ ≤ r₂`). -/
def leUsage (B : GradedBase) : Usage B.R → Usage B.R → Prop
  | .zero,   _       => True
  | .used _, .zero   => False
  | .used a, .used b => B.le a b

theorem leUsage_refl (B : GradedBase) (u : Usage B.R) : leUsage B u u := by
  cases u with
  | zero => trivial
  | used a => exact B.le_refl a

theorem leUsage_trans (B : GradedBase) {u v w : Usage B.R}
    (h₁ : leUsage B u v) (h₂ : leUsage B v w) : leUsage B u w := by
  cases u <;> cases v <;> cases w <;> simp only [leUsage] at h₁ h₂ ⊢
  exact B.le_trans h₁ h₂

theorem syncUsage_mono (B : GradedBase) {u₁ u₂ v₁ v₂ : Usage B.R}
    (hu : leUsage B u₁ u₂) (hv : leUsage B v₁ v₂) :
    leUsage B (syncUsage B u₁ v₁) (syncUsage B u₂ v₂) := by
  cases u₁ with
  | zero =>
    cases u₂ with
    | zero => exact hv
    | used a₂ =>
      cases v₁ with
      | zero => trivial
      | used b₁ =>
        cases v₂ with
        | zero => exact False.elim hv
        | used b₂ => exact B.le_trans hv (B.le_sync_r a₂ b₂)
  | used a₁ =>
    cases u₂ with
    | zero => exact False.elim hu
    | used a₂ =>
      cases v₁ with
      | zero =>
        cases v₂ with
        | zero => exact hu
        | used b₂ => exact B.le_trans hu (B.le_sync_l a₂ b₂)
      | used b₁ =>
        cases v₂ with
        | zero => exact False.elim hv
        | used b₂ => exact B.sync_mono hu hv

theorem leUsage_sync_l (B : GradedBase) (u v : Usage B.R) :
    leUsage B u (syncUsage B u v) := by
  cases u <;> cases v <;> simp only [syncUsage, leUsage]
  · exact B.le_refl _
  · exact B.le_sync_l _ _

theorem leUsage_sync_r (B : GradedBase) (u v : Usage B.R) :
    leUsage B v (syncUsage B u v) := by
  cases u <;> cases v <;> simp only [syncUsage, leUsage]
  · exact B.le_refl _
  · exact B.le_sync_r _ _

theorem syncUsage_le (B : GradedBase) {u v w : Usage B.R}
    (hu : leUsage B u w) (hv : leUsage B v w) :
    leUsage B (syncUsage B u v) w := by
  cases u with
  | zero => exact hv
  | used a =>
    cases v with
    | zero => exact hu
    | used b =>
      cases w with
      | zero => exact False.elim hu
      | used c => exact B.sync_le hu hv

theorem scaleUsage_mono (B : GradedBase) {r₁ r₂ : B.R} {u₁ u₂ : Usage B.R}
    (hr : B.le r₁ r₂) (hu : leUsage B u₁ u₂) :
    leUsage B (scaleUsage B r₁ u₁) (scaleUsage B r₂ u₂) := by
  cases u₁ <;> cases u₂ <;> simp only [scaleUsage, leUsage] at hu ⊢
  exact B.mul_mono hr hu

theorem mulUsage_mono (B : GradedBase) {u₁ u₂ v₁ v₂ : Usage B.R}
    (hu : leUsage B u₁ u₂) (hv : leUsage B v₁ v₂) :
    leUsage B (mulUsage B u₁ v₁) (mulUsage B u₂ v₂) := by
  cases u₁ <;> cases u₂ <;> cases v₁ <;> cases v₂ <;>
    simp only [mulUsage, leUsage] at hu hv ⊢
  exact B.mul_mono hu hv

theorem scaleUsage_sync_le (B : GradedBase) (r : B.R) (u v : Usage B.R) :
    leUsage B (scaleUsage B r (syncUsage B u v))
              (syncUsage B (scaleUsage B r u) (scaleUsage B r v)) := by
  cases u <;> cases v <;> simp only [syncUsage, scaleUsage, leUsage]
  · exact B.le_refl _
  · exact B.le_refl _
  · exact B.mul_sync_le r _ _

theorem sync_mulUsage_le (B : GradedBase) (u₁ u₂ v : Usage B.R) :
    leUsage B (syncUsage B (mulUsage B u₁ v) (mulUsage B u₂ v))
              (mulUsage B (syncUsage B u₁ u₂) v) := by
  cases u₁ <;> cases u₂ <;> cases v <;> simp only [syncUsage, mulUsage, leUsage]
  · exact B.le_refl _
  · exact B.le_refl _
  · exact B.sync_mul_le _ _ _

theorem scaleUsage_mulUsage_eq (B : GradedBase) (r : B.R) (u v : Usage B.R) :
    scaleUsage B r (mulUsage B u v) = mulUsage B (scaleUsage B r u) v := by
  cases u <;> cases v <;> simp only [scaleUsage, mulUsage]
  rw [B.mul_assoc]

theorem mulUsage_one_l (B : GradedBase) (v : Usage B.R) :
    mulUsage B (.used B.one) v = v := by
  cases v with
  | zero => rfl
  | used a => simp only [mulUsage, B.one_mul]

theorem mulUsage_one_r (B : GradedBase) (u : Usage B.R) :
    mulUsage B u (.used B.one) = u := by
  cases u with
  | zero => rfl
  | used a => simp only [mulUsage, B.mul_one]

theorem mulUsage_sync_le (B : GradedBase) (q u v : Usage B.R) :
    leUsage B (mulUsage B q (syncUsage B u v))
              (syncUsage B (mulUsage B q u) (mulUsage B q v)) := by
  cases q with
  | zero => simp only [mulUsage, syncUsage, leUsage]
  | used r =>
    cases u <;> cases v <;> simp only [syncUsage, mulUsage, leUsage]
    · exact B.le_refl _
    · exact B.le_refl _
    · exact B.mul_sync_le r _ _

theorem mulUsage_assoc (B : GradedBase) (u v w : Usage B.R) :
    mulUsage B (mulUsage B u v) w = mulUsage B u (mulUsage B v w) := by
  cases u <;> cases v <;> cases w <;> simp only [mulUsage]
  rw [B.mul_assoc]

/-! ### 3. Syntax of Full Non-Commutative Graded Lambda Calculus `CoreTT(B)` -/

/-- Types of `CoreTT(B)`: unit, base core objects, products, and doubly-annotated arrows
    `τ₁ -{(q, r_f)}-> τ₂` recording BOTH argument usage `q : Usage R` and latent effect `r_f : R`. -/
inductive CoreTy (R : Type) where
  | unit : CoreTy R
  | base : Nat → CoreTy R
  | prod : CoreTy R → CoreTy R → CoreTy R
  | arr  : Usage R → R → CoreTy R → CoreTy R → CoreTy R

/-- De Bruijn typing contexts `Γ`. -/
abbrev CoreCtx (R : Type) := List (CoreTy R)

/-- Intrinsically-typed de Bruijn variable lookup `x : τ ∈ Γ`. -/
inductive CoreVar {R : Type} : CoreCtx R → CoreTy R → Type where
  | zero : {Γ : CoreCtx R} → {τ : CoreTy R} → CoreVar (τ :: Γ) τ
  | succ : {Γ : CoreCtx R} → {σ τ : CoreTy R} → CoreVar Γ τ → CoreVar (σ :: Γ) τ

/-- Length-indexed context grade vector `Δ : GradeVec R Γ` (one `Usage R` per variable in `Γ`). -/
inductive GradeVec (R : Type) : CoreCtx R → Type where
  | nil  : GradeVec R []
  | cons : {Γ : CoreCtx R} → {τ : CoreTy R} → Usage R → GradeVec R Γ → GradeVec R (τ :: Γ)

def zeroVec {R : Type} : (Γ : CoreCtx R) → GradeVec R Γ
  | []     => .nil
  | _ :: Γ => .cons .zero (zeroVec Γ)

def singleVec (B : GradedBase) : {Γ : CoreCtx B.R} → {τ : CoreTy B.R} → CoreVar Γ τ → GradeVec B.R Γ
  | _, _, .zero   => .cons (.used B.one) (zeroVec _)
  | _, _, .succ x => .cons .zero (singleVec B x)

def syncVec (B : GradedBase) : {Γ : CoreCtx B.R} → GradeVec B.R Γ → GradeVec B.R Γ → GradeVec B.R Γ
  | _, .nil,         .nil         => .nil
  | _, .cons u₁ Δ₁,  .cons u₂ Δ₂  => .cons (syncUsage B u₁ u₂) (syncVec B Δ₁ Δ₂)

def scaleVec (B : GradedBase) (r : B.R) : {Γ : CoreCtx B.R} → GradeVec B.R Γ → GradeVec B.R Γ
  | _, .nil        => .nil
  | _, .cons u Δ   => .cons (scaleUsage B r u) (scaleVec B r Δ)

def scaleUsageVec (B : GradedBase) (q : Usage B.R) : {Γ : CoreCtx B.R} → GradeVec B.R Γ → GradeVec B.R Γ
  | _, .nil        => .nil
  | _, .cons u Δ   => .cons (mulUsage B q u) (scaleUsageVec B q Δ)

def leVec (B : GradedBase) : {Γ : CoreCtx B.R} → GradeVec B.R Γ → GradeVec B.R Γ → Prop
  | _, .nil,        .nil        => True
  | _, .cons u₁ Δ₁, .cons u₂ Δ₂ => leUsage B u₁ u₂ ∧ leVec B Δ₁ Δ₂

theorem leVec_refl (B : GradedBase) {Γ : CoreCtx B.R} (Δ : GradeVec B.R Γ) :
    leVec B Δ Δ := by
  induction Δ with
  | nil => trivial
  | cons u _ ih => exact ⟨leUsage_refl B u, ih⟩

theorem leVec_trans (B : GradedBase) {Γ : CoreCtx B.R} {Δ₁ Δ₂ Δ₃ : GradeVec B.R Γ}
    (h₁ : leVec B Δ₁ Δ₂) (h₂ : leVec B Δ₂ Δ₃) : leVec B Δ₁ Δ₃ := by
  induction Δ₁ with
  | nil =>
    cases Δ₂; cases Δ₃; trivial
  | cons u₁ Δ₁' ih =>
    cases Δ₂ with
    | cons u₂ Δ₂' =>
      cases Δ₃ with
      | cons u₃ Δ₃' =>
        exact ⟨leUsage_trans B h₁.1 h₂.1, ih h₁.2 h₂.2⟩

theorem zeroVec_le (B : GradedBase) {Γ : CoreCtx B.R} (Δ : GradeVec B.R Γ) :
    leVec B (zeroVec Γ) Δ := by
  induction Δ with
  | nil => trivial
  | cons _ _ ih => exact ⟨trivial, ih⟩

theorem syncVec_mono (B : GradedBase) {Γ : CoreCtx B.R} {Δ₁ Δ₂ Θ₁ Θ₂ : GradeVec B.R Γ}
    (h₁ : leVec B Δ₁ Δ₂) (h₂ : leVec B Θ₁ Θ₂) :
    leVec B (syncVec B Δ₁ Θ₁) (syncVec B Δ₂ Θ₂) := by
  induction Δ₁ with
  | nil =>
    cases Δ₂; cases Θ₁; cases Θ₂; trivial
  | cons _ _ ih =>
    cases Δ₂; cases Θ₁; cases Θ₂
    exact ⟨syncUsage_mono B h₁.1 h₂.1, ih h₁.2 h₂.2⟩

theorem syncVec_zero_l (B : GradedBase) {Γ : CoreCtx B.R} (Δ : GradeVec B.R Γ) :
    syncVec B (zeroVec Γ) Δ = Δ := by
  induction Δ with
  | nil => rfl
  | cons u _ ih =>
    simp only [zeroVec, syncVec, syncUsage, ih]

theorem syncVec_zero_r (B : GradedBase) {Γ : CoreCtx B.R} (Δ : GradeVec B.R Γ) :
    syncVec B Δ (zeroVec Γ) = Δ := by
  induction Δ with
  | nil => rfl
  | cons u _ ih =>
    cases u <;> simp only [zeroVec, syncVec, syncUsage, ih]

theorem leVec_sync_l (B : GradedBase) {Γ : CoreCtx B.R} (Δ₁ Δ₂ : GradeVec B.R Γ) :
    leVec B Δ₁ (syncVec B Δ₁ Δ₂) := by
  induction Δ₁ with
  | nil => cases Δ₂; trivial
  | cons u₁ _ ih =>
    cases Δ₂ with
    | cons u₂ _ => exact ⟨leUsage_sync_l B u₁ u₂, ih _⟩

theorem leVec_sync_r (B : GradedBase) {Γ : CoreCtx B.R} (Δ₁ Δ₂ : GradeVec B.R Γ) :
    leVec B Δ₂ (syncVec B Δ₁ Δ₂) := by
  induction Δ₁ with
  | nil => cases Δ₂; trivial
  | cons u₁ _ ih =>
    cases Δ₂ with
    | cons u₂ _ => exact ⟨leUsage_sync_r B u₁ u₂, ih _⟩

theorem syncVec_le (B : GradedBase) {Γ : CoreCtx B.R} {Δ₁ Δ₂ Θ : GradeVec B.R Γ}
    (h₁ : leVec B Δ₁ Θ) (h₂ : leVec B Δ₂ Θ) :
    leVec B (syncVec B Δ₁ Δ₂) Θ := by
  induction Δ₁ with
  | nil => cases Δ₂; cases Θ; trivial
  | cons _ _ ih =>
    cases Δ₂; cases Θ
    exact ⟨syncUsage_le B h₁.1 h₂.1, ih h₁.2 h₂.2⟩

theorem scaleVec_mono (B : GradedBase) {Γ : CoreCtx B.R} {r₁ r₂ : B.R} {Δ₁ Δ₂ : GradeVec B.R Γ}
    (hr : B.le r₁ r₂) (hΔ : leVec B Δ₁ Δ₂) :
    leVec B (scaleVec B r₁ Δ₁) (scaleVec B r₂ Δ₂) := by
  induction Δ₁ with
  | nil => cases Δ₂; trivial
  | cons _ _ ih =>
    cases Δ₂
    exact ⟨scaleUsage_mono B hr hΔ.1, ih hΔ.2⟩

theorem scaleUsageVec_mono (B : GradedBase) {Γ : CoreCtx B.R} {u₁ u₂ : Usage B.R} {Δ₁ Δ₂ : GradeVec B.R Γ}
    (hu : leUsage B u₁ u₂) (hΔ : leVec B Δ₁ Δ₂) :
    leVec B (scaleUsageVec B u₁ Δ₁) (scaleUsageVec B u₂ Δ₂) := by
  induction Δ₁ with
  | nil => cases Δ₂; trivial
  | cons _ _ ih =>
    cases Δ₂
    exact ⟨mulUsage_mono B hu hΔ.1, ih hΔ.2⟩

theorem scaleVec_sync_le (B : GradedBase) (r : B.R) {Γ : CoreCtx B.R} (Δ₁ Δ₂ : GradeVec B.R Γ) :
    leVec B (scaleVec B r (syncVec B Δ₁ Δ₂))
            (syncVec B (scaleVec B r Δ₁) (scaleVec B r Δ₂)) := by
  induction Δ₁ with
  | nil => cases Δ₂; trivial
  | cons u₁ _ ih =>
    cases Δ₂ with
    | cons u₂ _ => exact ⟨scaleUsage_sync_le B r u₁ u₂, ih _⟩

theorem scaleUsageVec_sync_le (B : GradedBase) (q : Usage B.R) {Γ : CoreCtx B.R} (Δ₁ Δ₂ : GradeVec B.R Γ) :
    leVec B (scaleUsageVec B q (syncVec B Δ₁ Δ₂))
            (syncVec B (scaleUsageVec B q Δ₁) (scaleUsageVec B q Δ₂)) := by
  induction Δ₁ with
  | nil => cases Δ₂; trivial
  | cons u₁ _ ih =>
    cases Δ₂ with
    | cons u₂ _ => exact ⟨mulUsage_sync_le B q u₁ u₂, ih _⟩

theorem sync_scaleUsageVec_le (B : GradedBase) (q₁ q₂ : Usage B.R) {Γ : CoreCtx B.R} (Δ : GradeVec B.R Γ) :
    leVec B (syncVec B (scaleUsageVec B q₁ Δ) (scaleUsageVec B q₂ Δ))
            (scaleUsageVec B (syncUsage B q₁ q₂) Δ) := by
  induction Δ with
  | nil => trivial
  | cons u _ ih => exact ⟨sync_mulUsage_le B q₁ q₂ u, ih⟩

theorem scaleVec_scaleUsageVec_eq (B : GradedBase) (r : B.R) (q : Usage B.R)
    {Γ : CoreCtx B.R} (Δ : GradeVec B.R Γ) :
    scaleVec B r (scaleUsageVec B q Δ) = scaleUsageVec B (scaleUsage B r q) Δ := by
  induction Δ with
  | nil => rfl
  | cons u _ ih =>
    simp only [scaleVec, scaleUsageVec, scaleUsage_mulUsage_eq, ih]

theorem scaleUsageVec_scaleUsageVec_eq (B : GradedBase) (q₁ q₂ : Usage B.R)
    {Γ : CoreCtx B.R} (Δ : GradeVec B.R Γ) :
    scaleUsageVec B q₁ (scaleUsageVec B q₂ Δ) = scaleUsageVec B (mulUsage B q₁ q₂) Δ := by
  induction Δ with
  | nil => rfl
  | cons u _ ih =>
    simp only [scaleUsageVec, mulUsage_assoc, ih]

theorem scaleVec_zero_vec (B : GradedBase) (r : B.R) (Γ : CoreCtx B.R) :
    scaleVec B r (zeroVec Γ) = zeroVec Γ := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => simp only [zeroVec, scaleVec, scaleUsage, ih]

theorem scaleUsageVec_zero_vec (B : GradedBase) (q : Usage B.R) (Γ : CoreCtx B.R) :
    scaleUsageVec B q (zeroVec Γ) = zeroVec Γ := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih =>
    cases q <;> simp only [zeroVec, scaleUsageVec, mulUsage, ih]

theorem scaleUsageVec_zero (B : GradedBase) {Γ : CoreCtx B.R} (Δ : GradeVec B.R Γ) :
    scaleUsageVec B .zero Δ = zeroVec Γ := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => simp only [scaleUsageVec, mulUsage, zeroVec, ih]

theorem scaleUsageVec_one (B : GradedBase) {Γ : CoreCtx B.R} (Δ : GradeVec B.R Γ) :
    scaleUsageVec B (.used B.one) Δ = Δ := by
  induction Δ with
  | nil => rfl
  | cons u _ ih => simp only [scaleUsageVec, mulUsage_one_l, ih]

theorem syncVec_interchange_le (B : GradedBase) {Γ : CoreCtx B.R} (A C D E : GradeVec B.R Γ) :
    leVec B (syncVec B (syncVec B A C) (syncVec B D E))
            (syncVec B (syncVec B A D) (syncVec B C E)) :=
  syncVec_le B
    (syncVec_le B
      (leVec_trans B (leVec_sync_l B A D) (leVec_sync_l B _ _))
      (leVec_trans B (leVec_sync_l B C E) (leVec_sync_r B _ _)))
    (syncVec_le B
      (leVec_trans B (leVec_sync_r B A D) (leVec_sync_l B _ _))
      (leVec_trans B (leVec_sync_r B C E) (leVec_sync_r B _ _)))

/--
  Intrinsically-typed terms of `CoreTT(B)`:
    * `var`, `tt`          : pure core values (effect grade `1`);
    * `prim r e`           : primitive core/envelope step carrying resource grade `r : R`;
    * `pair e₁ e₂`         : parallel pairing (effect `r₁ ∨ r₂`, context `Δ₁ ⊞ Δ₂`);
    * `fst e`, `snd e`     : projections (preserve context `Δ` and effect `r`);
    * `letIn q e₁ e₂`      : NON-COMMUTATIVE sequential bind (effect `r₂ · r₁`, context `Δ₂ ⊞ (q ⊙ Δ₁)`);
    * `lam q r_f body`     : doubly-graded lambda abstraction (pure closure, effect `1`);
    * `app f a`            : doubly-graded application (context `Δ_f ⊞ (q ⊙ Δ_a)`, effect `r_f · (r₁ ∨ r₂)`).
-/
inductive CoreExpr (R : Type) : CoreCtx R → CoreTy R → Type where
  | var   : {Γ : CoreCtx R} → {τ : CoreTy R} → CoreVar Γ τ → CoreExpr R Γ τ
  | tt    : {Γ : CoreCtx R} → CoreExpr R Γ CoreTy.unit
  | prim  : {Γ : CoreCtx R} → {τ : CoreTy R} → (r : R) → CoreExpr R Γ τ → CoreExpr R Γ τ
  | pair  : {Γ : CoreCtx R} → {τ₁ τ₂ : CoreTy R} →
              CoreExpr R Γ τ₁ → CoreExpr R Γ τ₂ → CoreExpr R Γ (CoreTy.prod τ₁ τ₂)
  | fst   : {Γ : CoreCtx R} → {τ₁ τ₂ : CoreTy R} →
              CoreExpr R Γ (CoreTy.prod τ₁ τ₂) → CoreExpr R Γ τ₁
  | snd   : {Γ : CoreCtx R} → {τ₁ τ₂ : CoreTy R} →
              CoreExpr R Γ (CoreTy.prod τ₁ τ₂) → CoreExpr R Γ τ₂
  | letIn : {Γ : CoreCtx R} → {τ₁ τ₂ : CoreTy R} →
              CoreExpr R Γ τ₁ → CoreExpr R (τ₁ :: Γ) τ₂ → CoreExpr R Γ τ₂
  | lam   : {Γ : CoreCtx R} → {τ₁ τ₂ : CoreTy R} → (q : Usage R) → (r_f : R) →
              CoreExpr R (τ₁ :: Γ) τ₂ → CoreExpr R Γ (CoreTy.arr q r_f τ₁ τ₂)
  | app   : {Γ : CoreCtx R} → {τ₁ τ₂ : CoreTy R} → {q : Usage R} → {r_f : R} →
              CoreExpr R Γ (CoreTy.arr q r_f τ₁ τ₂) → CoreExpr R Γ τ₁ → CoreExpr R Γ τ₂

/--
  **Doubly-Graded Typing Judgment `Δ | Γ ⊢ e :^r τ` (`HasCtxGrade B Δ e r`)**:
  simultaneously enforces QTT-style per-variable usage tracking `Δ` (distinguishing erased,
  linear, affine, and resource-amplified bindings) AND non-commutative Dialectica effect bounds `r`.
-/
inductive HasCtxGrade (B : GradedBase) :
    {Γ : CoreCtx B.R} → {τ : CoreTy B.R} → GradeVec B.R Γ → CoreExpr B.R Γ τ → B.R → Prop where
  | var   : ∀ {Γ τ} (x : CoreVar Γ τ),
              HasCtxGrade B (singleVec B x) (CoreExpr.var x) B.one
  | tt    : ∀ {Γ},
              HasCtxGrade B (zeroVec Γ) (CoreExpr.tt (Γ := Γ)) B.one
  | prim  : ∀ {Γ τ} {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ τ} {r₁ : B.R} (r₂ : B.R),
              HasCtxGrade B Δ e r₁ →
              HasCtxGrade B (scaleVec B r₂ Δ) (CoreExpr.prim r₂ e) (B.mul r₂ r₁)
  | pair  : ∀ {Γ τ₁ τ₂} {Δ₁ Δ₂ : GradeVec B.R Γ}
              {e₁ : CoreExpr B.R Γ τ₁} {e₂ : CoreExpr B.R Γ τ₂} {r₁ r₂ : B.R},
              HasCtxGrade B Δ₁ e₁ r₁ →
              HasCtxGrade B Δ₂ e₂ r₂ →
              HasCtxGrade B (syncVec B Δ₁ Δ₂) (CoreExpr.pair e₁ e₂) (B.sync r₁ r₂)
  | fst   : ∀ {Γ τ₁ τ₂} {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ (CoreTy.prod τ₁ τ₂)} {r : B.R},
              HasCtxGrade B Δ e r →
              HasCtxGrade B Δ (CoreExpr.fst e) r
  | snd   : ∀ {Γ τ₁ τ₂} {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ (CoreTy.prod τ₁ τ₂)} {r : B.R},
              HasCtxGrade B Δ e r →
              HasCtxGrade B Δ (CoreExpr.snd e) r
  | letIn : ∀ {Γ τ₁ τ₂} {Δ₁ Δ₂ : GradeVec B.R Γ} {q : Usage B.R}
              {e₁ : CoreExpr B.R Γ τ₁} {e₂ : CoreExpr B.R (τ₁ :: Γ) τ₂} {r₁ r₂ : B.R},
              HasCtxGrade B Δ₁ e₁ r₁ →
              HasCtxGrade B (GradeVec.cons q Δ₂) e₂ r₂ →
              HasCtxGrade B (syncVec B Δ₂ (scaleUsageVec B q Δ₁))
                            (CoreExpr.letIn e₁ e₂) (B.mul r₂ r₁)
  | lam   : ∀ {Γ τ₁ τ₂} {Δ : GradeVec B.R Γ} (q : Usage B.R) (r_f : B.R)
              {body : CoreExpr B.R (τ₁ :: Γ) τ₂},
              HasCtxGrade B (GradeVec.cons q Δ) body r_f →
              HasCtxGrade B Δ (CoreExpr.lam q r_f body) B.one
  | app   : ∀ {Γ τ₁ τ₂} {Δ_f Δ_a : GradeVec B.R Γ} {q : Usage B.R} {r_f r₁ r₂ : B.R}
              {f : CoreExpr B.R Γ (CoreTy.arr q r_f τ₁ τ₂)}
              {a : CoreExpr B.R Γ τ₁},
              HasCtxGrade B Δ_f f r₁ →
              HasCtxGrade B Δ_a a r₂ →
              HasCtxGrade B (syncVec B Δ_f (scaleUsageVec B q Δ_a))
                            (CoreExpr.app f a) (B.mul r_f (B.sync r₁ r₂))
  | sub   : ∀ {Γ τ} {Δ₁ Δ₂ : GradeVec B.R Γ} {e : CoreExpr B.R Γ τ} {r₁ r₂ : B.R},
              HasCtxGrade B Δ₁ e r₁ →
              leVec B Δ₁ Δ₂ →
              B.le r₁ r₂ →
              HasCtxGrade B Δ₂ e r₂

/-- Context-erased graded typing judgment `Γ ⊢ e :^r τ` (derived directly from `HasCtxGrade`). -/
def HasGrade (B : GradedBase) {Γ : CoreCtx B.R} {τ : CoreTy B.R}
    (e : CoreExpr B.R Γ τ) (r : B.R) : Prop :=
  ∃ Δ : GradeVec B.R Γ, HasCtxGrade B Δ e r

/-! ### 4. Matrix-Vector Context Substitution (`applySubstVec`), Renaming & Weakening -/

/-- Matrix-vector product `Δ · Θ` over the ordered non-commutative graded base `B`:
    given per-variable usages `Δ : GradeVec B.R Γ₁` and target context vectors
    `Θ : ∀ x ∈ Γ₁, GradeVec B.R Γ₂`, computes `⊞_x (Δ_x ⊙ Θ_x) : GradeVec B.R Γ₂`. -/
def applySubstVec (B : GradedBase) :
    {Γ₁ Γ₂ : CoreCtx B.R} →
    GradeVec B.R Γ₁ →
    (∀ {τ}, CoreVar Γ₁ τ → GradeVec B.R Γ₂) →
    GradeVec B.R Γ₂
  | [],     _, .nil,        _ => zeroVec _
  | _ :: _, _, .cons u Δ',  Θ =>
      syncVec B (scaleUsageVec B u (Θ CoreVar.zero))
                (applySubstVec B Δ' (fun x => Θ (CoreVar.succ x)))

theorem applySubstVec_zero (B : GradedBase) {Γ₁ Γ₂ : CoreCtx B.R}
    (Θ : ∀ {τ}, CoreVar Γ₁ τ → GradeVec B.R Γ₂) :
    applySubstVec B (zeroVec Γ₁) Θ = zeroVec Γ₂ := by
  induction Γ₁ with
  | nil => rfl
  | cons _ _ ih =>
    simp only [zeroVec, applySubstVec, scaleUsageVec_zero, syncVec_zero_l]
    exact ih (fun x => Θ (CoreVar.succ x))

theorem applySubstVec_single (B : GradedBase) {Γ₁ Γ₂ : CoreCtx B.R} {τ : CoreTy B.R}
    (x : CoreVar Γ₁ τ) (Θ : ∀ {σ}, CoreVar Γ₁ σ → GradeVec B.R Γ₂) :
    applySubstVec B (singleVec B x) Θ = Θ x := by
  induction x with
  | zero =>
    simp only [singleVec, applySubstVec, scaleUsageVec_one, applySubstVec_zero, syncVec_zero_r]
  | succ y ih =>
    simp only [singleVec, applySubstVec, scaleUsageVec_zero, syncVec_zero_l]
    exact ih (fun z => Θ (CoreVar.succ z))

theorem applySubstVec_mono (B : GradedBase) {Γ₁ Γ₂ : CoreCtx B.R}
    {Δ₁ Δ₂ : GradeVec B.R Γ₁} (h : leVec B Δ₁ Δ₂)
    (Θ : ∀ {τ}, CoreVar Γ₁ τ → GradeVec B.R Γ₂) :
    leVec B (applySubstVec B Δ₁ Θ) (applySubstVec B Δ₂ Θ) := by
  induction Δ₁ with
  | nil => cases Δ₂; exact leVec_refl B _
  | cons _ _ ih =>
    cases Δ₂
    exact syncVec_mono B (scaleUsageVec_mono B h.1 (leVec_refl B _)) (ih h.2 _)

theorem applySubstVec_sync_le (B : GradedBase) {Γ₁ Γ₂ : CoreCtx B.R}
    (Δ₁ Δ₂ : GradeVec B.R Γ₁) (Θ : ∀ {τ}, CoreVar Γ₁ τ → GradeVec B.R Γ₂) :
    leVec B (syncVec B (applySubstVec B Δ₁ Θ) (applySubstVec B Δ₂ Θ))
            (applySubstVec B (syncVec B Δ₁ Δ₂) Θ) := by
  induction Δ₁ with
  | nil =>
    cases Δ₂
    simp only [applySubstVec, syncVec, syncVec_zero_l]
    exact leVec_refl B _
  | cons u₁ Δ₁' ih =>
    cases Δ₂ with
    | cons u₂ Δ₂' =>
      simp only [applySubstVec, syncVec]
      refine leVec_trans B (syncVec_interchange_le B _ _ _ _) ?_
      exact syncVec_mono B (sync_scaleUsageVec_le B u₁ u₂ (Θ CoreVar.zero)) (ih Δ₂' _)

theorem applySubstVec_scale_le (B : GradedBase) (r : B.R) {Γ₁ Γ₂ : CoreCtx B.R}
    (Δ : GradeVec B.R Γ₁) (Θ : ∀ {τ}, CoreVar Γ₁ τ → GradeVec B.R Γ₂) :
    leVec B (scaleVec B r (applySubstVec B Δ Θ))
            (applySubstVec B (scaleVec B r Δ) Θ) := by
  induction Δ with
  | nil =>
    simp only [applySubstVec, scaleVec, scaleVec_zero_vec]
    exact leVec_refl B _
  | cons u Δ' ih =>
    simp only [applySubstVec, scaleVec]
    refine leVec_trans B (scaleVec_sync_le B r _ _) ?_
    rw [scaleVec_scaleUsageVec_eq]
    exact syncVec_mono B (leVec_refl B _) (ih _)

theorem applySubstVec_scaleUsage_le (B : GradedBase) (q : Usage B.R) {Γ₁ Γ₂ : CoreCtx B.R}
    (Δ : GradeVec B.R Γ₁) (Θ : ∀ {τ}, CoreVar Γ₁ τ → GradeVec B.R Γ₂) :
    leVec B (scaleUsageVec B q (applySubstVec B Δ Θ))
            (applySubstVec B (scaleUsageVec B q Δ) Θ) := by
  induction Δ with
  | nil =>
    simp only [applySubstVec, scaleUsageVec, scaleUsageVec_zero_vec]
    exact leVec_refl B _
  | cons u Δ' ih =>
    simp only [applySubstVec, scaleUsageVec]
    refine leVec_trans B (scaleUsageVec_sync_le B q _ _) ?_
    rw [scaleUsageVec_scaleUsageVec_eq]
    exact syncVec_mono B (leVec_refl B _) (ih _)

theorem applySubstVec_cons_zero (B : GradedBase) {σ : CoreTy B.R} {Γ₁ Γ₂ : CoreCtx B.R}
    (Δ : GradeVec B.R Γ₁) (Θ : ∀ {τ}, CoreVar Γ₁ τ → GradeVec B.R Γ₂) :
    applySubstVec B Δ (fun x => GradeVec.cons (τ := σ) Usage.zero (Θ x)) =
      GradeVec.cons (τ := σ) Usage.zero (applySubstVec B Δ Θ) := by
  induction Δ with
  | nil => rfl
  | cons u Δ' ih =>
    simp only [applySubstVec, scaleUsageVec, ih, syncVec]
    cases u <;> rfl

theorem applySubstVec_id (B : GradedBase) {Γ : CoreCtx B.R} (Δ : GradeVec B.R Γ) :
    applySubstVec B Δ (fun x => singleVec B x) = Δ := by
  induction Δ with
  | nil => rfl
  | cons u Δ' ih =>
    simp only [applySubstVec, singleVec, scaleUsageVec, mulUsage_one_r]
    rw [applySubstVec_cons_zero, ih]
    simp only [syncVec, scaleUsageVec_zero_vec, syncVec_zero_l]
    cases u <;> rfl

/-- Variable renaming `Γ₁ → Γ₂`. -/
abbrev Ren {R : Type} (Γ₁ Γ₂ : CoreCtx R) := ∀ {τ : CoreTy R}, CoreVar Γ₁ τ → CoreVar Γ₂ τ

def liftRen {R : Type} {σ : CoreTy R} {Γ₁ Γ₂ : CoreCtx R} (ρ : Ren Γ₁ Γ₂) :
    Ren (σ :: Γ₁) (σ :: Γ₂)
  | _, .zero   => .zero
  | _, .succ x => .succ (ρ x)

def renExpr {R : Type} {Γ₁ Γ₂ : CoreCtx R} (ρ : Ren Γ₁ Γ₂) :
    {τ : CoreTy R} → CoreExpr R Γ₁ τ → CoreExpr R Γ₂ τ
  | _, .var x         => .var (ρ x)
  | _, .tt            => .tt
  | _, .prim r e      => .prim r (renExpr ρ e)
  | _, .pair e₁ e₂    => .pair (renExpr ρ e₁) (renExpr ρ e₂)
  | _, .fst e         => .fst (renExpr ρ e)
  | _, .snd e         => .snd (renExpr ρ e)
  | _, .letIn e₁ e₂   => .letIn (renExpr ρ e₁) (renExpr (liftRen ρ) e₂)
  | _, .lam q r_f b   => .lam q r_f (renExpr (liftRen ρ) b)
  | _, .app f a       => .app (renExpr ρ f) (renExpr ρ a)

/-- Weaken an expression by inserting a fresh unused binder at index `0`. -/
def weakenExpr {R : Type} {σ : CoreTy R} {Γ : CoreCtx R} {τ : CoreTy R}
    (e : CoreExpr R Γ τ) : CoreExpr R (σ :: Γ) τ :=
  renExpr CoreVar.succ e

/-- Context transport under a renaming `ρ : Ren Γ₁ Γ₂`. -/
def pushVec (B : GradedBase) {Γ₁ Γ₂ : CoreCtx B.R} (ρ : Ren Γ₁ Γ₂) (Δ : GradeVec B.R Γ₁) :
    GradeVec B.R Γ₂ :=
  applySubstVec B Δ (fun x => singleVec B (ρ x))

theorem pushVec_lift (B : GradedBase) {σ : CoreTy B.R} {Γ₁ Γ₂ : CoreCtx B.R}
    (ρ : Ren Γ₁ Γ₂) (q : Usage B.R) (Δ : GradeVec B.R Γ₁) :
    pushVec B (liftRen (σ := σ) ρ) (GradeVec.cons (τ := σ) q Δ) =
      GradeVec.cons (τ := σ) q (pushVec B ρ Δ) := by
  simp only [pushVec, applySubstVec, liftRen, singleVec, scaleUsageVec, mulUsage_one_r]
  rw [applySubstVec_cons_zero]
  simp only [syncVec, scaleUsageVec_zero_vec, syncVec_zero_l]
  cases q <;> rfl

/-- **Renaming Lemma (`coreTT_ren_grade`)**: any variable renaming transports graded derivations! -/
theorem coreTT_ren_grade (B : GradedBase) {Γ₁ Γ₂ : CoreCtx B.R} (ρ : Ren Γ₁ Γ₂)
    {τ : CoreTy B.R} {Δ : GradeVec B.R Γ₁} {e : CoreExpr B.R Γ₁ τ} {r : B.R}
    (h : HasCtxGrade B Δ e r) :
    HasCtxGrade B (pushVec B ρ Δ) (renExpr ρ e) r := by
  induction h generalizing Γ₂ with
  | var x =>
    simp only [pushVec, applySubstVec_single, renExpr]
    exact HasCtxGrade.var (ρ x)
  | tt =>
    simp only [pushVec, applySubstVec_zero, renExpr]
    exact HasCtxGrade.tt
  | prim r₂ _ ih =>
    exact HasCtxGrade.sub (HasCtxGrade.prim r₂ (ih ρ))
      (applySubstVec_scale_le B r₂ _ _) (B.le_refl _)
  | pair _ _ ih₁ ih₂ =>
    exact HasCtxGrade.sub (HasCtxGrade.pair (ih₁ ρ) (ih₂ ρ))
      (applySubstVec_sync_le B _ _ _) (B.le_refl _)
  | fst _ ih => exact HasCtxGrade.fst (ih ρ)
  | snd _ ih => exact HasCtxGrade.snd (ih ρ)
  | @letIn _ _ _ Δ₁ Δ₂ q _ _ _ _ _ _ ih₁ ih₂ =>
    have h₂ := ih₂ (liftRen ρ)
    rw [pushVec_lift] at h₂
    have hlet := HasCtxGrade.letIn (ih₁ ρ) h₂
    refine HasCtxGrade.sub hlet ?_ (B.le_refl _)
    exact leVec_trans B
      (syncVec_mono B (leVec_refl B _) (applySubstVec_scaleUsage_le B q Δ₁ _))
      (applySubstVec_sync_le B Δ₂ (scaleUsageVec B q Δ₁) _)
  | @lam _ _ _ Δ q r_f _ _ ih =>
    have hbody := ih (liftRen ρ)
    rw [pushVec_lift] at hbody
    exact HasCtxGrade.lam q r_f hbody
  | @app _ _ _ Δ_f Δ_a q r_f r₁ r₂ _ _ _ _ ihf iha =>
    have happ := HasCtxGrade.app (ihf ρ) (iha ρ)
    refine HasCtxGrade.sub happ ?_ (B.le_refl _)
    exact leVec_trans B
      (syncVec_mono B (leVec_refl B _) (applySubstVec_scaleUsage_le B q Δ_a _))
      (applySubstVec_sync_le B Δ_f (scaleUsageVec B q Δ_a) _)
  | sub _ hΔ hr ih =>
    exact HasCtxGrade.sub (ih ρ) (applySubstVec_mono B hΔ _) hr

/-- **Weakening Lemma (`coreTT_weaken_grade`)**: inserting an unused (`Usage.zero`) variable
    preserves both the existing context grades and the exact effect grade `r`. -/
theorem coreTT_weaken_grade (B : GradedBase) {σ : CoreTy B.R} {Γ : CoreCtx B.R}
    {τ : CoreTy B.R} {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ τ} {r : B.R}
    (h : HasCtxGrade B Δ e r) :
    HasCtxGrade B (GradeVec.cons (τ := σ) Usage.zero Δ) (weakenExpr (σ := σ) e) r := by
  have hren := coreTT_ren_grade B (CoreVar.succ (σ := σ)) h
  have hpush : pushVec B (CoreVar.succ (σ := σ)) Δ = GradeVec.cons (τ := σ) Usage.zero Δ := by
    simp only [pushVec, singleVec]
    rw [applySubstVec_cons_zero, applySubstVec_id]
  rw [hpush] at hren
  exact hren

/-! ### 5. Simultaneous Value Substitution & Call-by-Value β-Subject Reduction -/

/-- Simultaneous substitution `Γ₁ → Γ₂`. -/
abbrev Subst (R : Type) (Γ₁ Γ₂ : CoreCtx R) := ∀ {τ : CoreTy R}, CoreVar Γ₁ τ → CoreExpr R Γ₂ τ

def liftSubst {R : Type} {σ : CoreTy R} {Γ₁ Γ₂ : CoreCtx R} (s : Subst R Γ₁ Γ₂) :
    Subst R (σ :: Γ₁) (σ :: Γ₂)
  | _, .zero   => .var .zero
  | _, .succ x => weakenExpr (s x)

def substExpr {R : Type} {Γ₁ Γ₂ : CoreCtx R} (s : Subst R Γ₁ Γ₂) :
    {τ : CoreTy R} → CoreExpr R Γ₁ τ → CoreExpr R Γ₂ τ
  | _, .var x         => s x
  | _, .tt            => .tt
  | _, .prim r e      => .prim r (substExpr s e)
  | _, .pair e₁ e₂    => .pair (substExpr s e₁) (substExpr s e₂)
  | _, .fst e         => .fst (substExpr s e)
  | _, .snd e         => .snd (substExpr s e)
  | _, .letIn e₁ e₂   => .letIn (substExpr s e₁) (substExpr (liftSubst s) e₂)
  | _, .lam q r_f b   => .lam q r_f (substExpr (liftSubst s) b)
  | _, .app f a       => .app (substExpr s f) (substExpr s a)

/-- Single-variable substitution map `x₀ ↦ v`, `x_{k+1} ↦ x_k`. -/
def subst0Map {R : Type} {Γ : CoreCtx R} {τ₁ : CoreTy R} (v : CoreExpr R Γ τ₁) :
    Subst R (τ₁ :: Γ) Γ
  | _, .zero   => v
  | _, .succ y => .var y

/-- Single-variable substitution `body[v / x₀]` (substituting at de Bruijn index `0`). -/
def subst0 {R : Type} {Γ : CoreCtx R} {τ₁ τ₂ : CoreTy R}
    (body : CoreExpr R (τ₁ :: Γ) τ₂) (v : CoreExpr R Γ τ₁) : CoreExpr R Γ τ₂ :=
  substExpr (subst0Map v) body

/-- Lift a context-vector map `Θ` under a binder `σ`. -/
def liftTheta (B : GradedBase) {σ : CoreTy B.R} {Γ₁ Γ₂ : CoreCtx B.R}
    (Θ : ∀ {τ}, CoreVar Γ₁ τ → GradeVec B.R Γ₂) :
    ∀ {τ}, CoreVar (σ :: Γ₁) τ → GradeVec B.R (σ :: Γ₂)
  | _, .zero   => singleVec B .zero
  | _, .succ x => GradeVec.cons Usage.zero (Θ x)

theorem applySubstVec_liftTheta (B : GradedBase) {σ : CoreTy B.R} {Γ₁ Γ₂ : CoreCtx B.R}
    (q : Usage B.R) (Δ : GradeVec B.R Γ₁) (Θ : ∀ {τ}, CoreVar Γ₁ τ → GradeVec B.R Γ₂) :
    applySubstVec B (GradeVec.cons (τ := σ) q Δ) (liftTheta B (σ := σ) Θ) =
      GradeVec.cons (τ := σ) q (applySubstVec B Δ Θ) := by
  simp only [applySubstVec, liftTheta, singleVec, scaleUsageVec, mulUsage_one_r]
  rw [applySubstVec_cons_zero]
  simp only [syncVec, scaleUsageVec_zero_vec, syncVec_zero_l]
  cases q <;> rfl

/--
  **SIMULTANEOUS VALUE SUBSTITUTION THEOREM (`coreTT_subst_values`)**:
  If every substituted term `s x` is a pure value (`HasCtxGrade B (Θ x) (s x) B.one`)
  with arbitrary graded context `Θ x`, then substituting `s` into any well-typed derivation
  `Δ | Γ₁ ⊢ e :^r τ` preserves the exact non-commutative effect grade `r` and transforms
  the context by non-commutative matrix-vector product `applySubstVec B Δ Θ`!
-/
theorem coreTT_subst_values (B : GradedBase) {Γ₁ Γ₂ : CoreCtx B.R}
    (s : Subst B.R Γ₁ Γ₂) (Θ : ∀ {τ}, CoreVar Γ₁ τ → GradeVec B.R Γ₂)
    (hs : ∀ {τ} (x : CoreVar Γ₁ τ), HasCtxGrade B (Θ x) (s x) B.one)
    {τ : CoreTy B.R} {Δ : GradeVec B.R Γ₁} {e : CoreExpr B.R Γ₁ τ} {r : B.R}
    (h : HasCtxGrade B Δ e r) :
    HasCtxGrade B (applySubstVec B Δ Θ) (substExpr s e) r := by
  induction h generalizing Γ₂ with
  | var x =>
    simp only [applySubstVec_single, substExpr]
    exact hs x
  | tt =>
    simp only [applySubstVec_zero, substExpr]
    exact HasCtxGrade.tt
  | prim r₂ _ ih =>
    exact HasCtxGrade.sub (HasCtxGrade.prim r₂ (ih s Θ hs))
      (applySubstVec_scale_le B r₂ _ _) (B.le_refl _)
  | pair _ _ ih₁ ih₂ =>
    exact HasCtxGrade.sub (HasCtxGrade.pair (ih₁ s Θ hs) (ih₂ s Θ hs))
      (applySubstVec_sync_le B _ _ _) (B.le_refl _)
  | fst _ ih => exact HasCtxGrade.fst (ih s Θ hs)
  | snd _ ih => exact HasCtxGrade.snd (ih s Θ hs)
  | @letIn _ τ₁ _ Δ₁ Δ₂ q _ _ _ _ _ _ ih₁ ih₂ =>
    have hs' : ∀ {σ} (x : CoreVar (τ₁ :: _) σ),
        HasCtxGrade B (liftTheta B Θ x) (liftSubst s x) B.one := by
      intro σ x
      cases x with
      | zero => exact HasCtxGrade.var CoreVar.zero
      | succ y => exact coreTT_weaken_grade B (hs y)
    have h₂ := ih₂ (liftSubst s) (liftTheta B Θ) hs'
    rw [applySubstVec_liftTheta] at h₂
    have hlet := HasCtxGrade.letIn (ih₁ s Θ hs) h₂
    refine HasCtxGrade.sub hlet ?_ (B.le_refl _)
    exact leVec_trans B
      (syncVec_mono B (leVec_refl B _) (applySubstVec_scaleUsage_le B q Δ₁ Θ))
      (applySubstVec_sync_le B Δ₂ (scaleUsageVec B q Δ₁) Θ)
  | @lam _ τ₁ _ Δ q r_f _ _ ih =>
    have hs' : ∀ {σ} (x : CoreVar (τ₁ :: _) σ),
        HasCtxGrade B (liftTheta B Θ x) (liftSubst s x) B.one := by
      intro σ x
      cases x with
      | zero => exact HasCtxGrade.var CoreVar.zero
      | succ y => exact coreTT_weaken_grade B (hs y)
    have hbody := ih (liftSubst s) (liftTheta B Θ) hs'
    rw [applySubstVec_liftTheta] at hbody
    exact HasCtxGrade.lam q r_f hbody
  | @app _ _ _ Δ_f Δ_a q r_f r₁ r₂ _ _ _ _ ihf iha =>
    have happ := HasCtxGrade.app (ihf s Θ hs) (iha s Θ hs)
    refine HasCtxGrade.sub happ ?_ (B.le_refl _)
    exact leVec_trans B
      (syncVec_mono B (leVec_refl B _) (applySubstVec_scaleUsage_le B q Δ_a Θ))
      (applySubstVec_sync_le B Δ_f (scaleUsageVec B q Δ_a) Θ)
  | sub _ hΔ hr ih =>
    exact HasCtxGrade.sub (ih s Θ hs) (applySubstVec_mono B hΔ Θ) hr

/-- **Single-Variable Value Substitution (`coreTT_subst0_value`)**:
    substituting a pure value `Δ_v | Γ ⊢ v :^1 τ₁` into `(q :: Δ) | (τ₁ :: Γ) ⊢ body :^{r_b} τ₂`
    yields `Δ ⊞ (q ⊙ Δ_v) | Γ ⊢ body[v/x] :^{r_b} τ₂`! -/
theorem coreTT_subst0_value (B : GradedBase) {Γ : CoreCtx B.R} {τ₁ τ₂ : CoreTy B.R}
    {Δ Δ_v : GradeVec B.R Γ} {q : Usage B.R} {r_b : B.R}
    {body : CoreExpr B.R (τ₁ :: Γ) τ₂} {v : CoreExpr B.R Γ τ₁}
    (hbody : HasCtxGrade B (GradeVec.cons q Δ) body r_b)
    (hv : HasCtxGrade B Δ_v v B.one) :
    HasCtxGrade B (syncVec B Δ (scaleUsageVec B q Δ_v)) (subst0 body v) r_b := by
  let Θ : ∀ {σ}, CoreVar (τ₁ :: Γ) σ → GradeVec B.R Γ := fun {σ} x =>
    match x with
    | .zero   => Δ_v
    | .succ y => singleVec B y
  have hs : ∀ {σ} (x : CoreVar (τ₁ :: Γ) σ), HasCtxGrade B (Θ x) (subst0Map v x) B.one := by
    intro σ x
    cases x with
    | zero => exact hv
    | succ y => exact HasCtxGrade.var y
  have hsub := coreTT_subst_values B (subst0Map v) Θ hs hbody
  have hvec : applySubstVec B (GradeVec.cons q Δ) Θ = syncVec B (scaleUsageVec B q Δ_v) Δ := by
    simp only [applySubstVec, Θ, applySubstVec_id]
  rw [hvec] at hsub
  refine HasCtxGrade.sub hsub ?_ (B.le_refl _)
  exact syncVec_le B (leVec_sync_r B Δ _) (leVec_sync_l B Δ _)

/--
  **CALL-BY-VALUE β-SUBJECT REDUCTION (`coreTT_beta_subject_reduction`)**:
  Reducing `(λ^{q, r_f} x. body) v  ⟶_β  body[v/x]` for any pure value `Δ_v | Γ ⊢ v :^1 τ₁`
  strictly preserves both the doubly-graded context `Δ ⊞ (q ⊙ Δ_v)` and the effect grade `r_f`!
-/
theorem coreTT_beta_subject_reduction (B : GradedBase) {Γ : CoreCtx B.R} {τ₁ τ₂ : CoreTy B.R}
    {Δ Δ_v : GradeVec B.R Γ} {q : Usage B.R} {r_f : B.R}
    {body : CoreExpr B.R (τ₁ :: Γ) τ₂} {v : CoreExpr B.R Γ τ₁}
    (hbody : HasCtxGrade B (GradeVec.cons q Δ) body r_f)
    (hv : HasCtxGrade B Δ_v v B.one) :
    HasCtxGrade B (syncVec B Δ (scaleUsageVec B q Δ_v))
                  (CoreExpr.app (CoreExpr.lam q r_f body) v) r_f ∧
    HasCtxGrade B (syncVec B Δ (scaleUsageVec B q Δ_v))
                  (subst0 body v) r_f := by
  constructor
  · have happ := HasCtxGrade.app (HasCtxGrade.lam q r_f hbody) hv
    refine HasCtxGrade.sub happ (leVec_refl B _) ?_
    have h1 : B.le (B.sync B.one B.one) B.one := B.sync_idem_le B.one
    have h2 : B.le (B.mul r_f (B.sync B.one B.one)) (B.mul r_f B.one) :=
      B.mul_mono (B.le_refl r_f) h1
    rw [B.mul_one] at h2
    exact h2
  · exact coreTT_subst0_value B hbody hv

/-- **Let-Value β-Subject Reduction (`coreTT_let_beta_reduction`)**:
    reducing `let x = v in body  ⟶_β  body[v/x]` preserves context and exact effect grade `r_b`. -/
theorem coreTT_let_beta_reduction (B : GradedBase) {Γ : CoreCtx B.R} {τ₁ τ₂ : CoreTy B.R}
    {Δ Δ_v : GradeVec B.R Γ} {q : Usage B.R} {r_b : B.R}
    {body : CoreExpr B.R (τ₁ :: Γ) τ₂} {v : CoreExpr B.R Γ τ₁}
    (hbody : HasCtxGrade B (GradeVec.cons q Δ) body r_b)
    (hv : HasCtxGrade B Δ_v v B.one) :
    HasCtxGrade B (syncVec B Δ (scaleUsageVec B q Δ_v))
                  (CoreExpr.letIn v body) r_b ∧
    HasCtxGrade B (syncVec B Δ (scaleUsageVec B q Δ_v))
                  (subst0 body v) r_b := by
  constructor
  · have hlet := HasCtxGrade.letIn hv hbody
    rw [B.mul_one] at hlet
    exact hlet
  · exact coreTT_subst0_value B hbody hv

/-- **Product Projection β-Subject Reduction (`coreTT_fst_beta_reduction`)**:
    reducing `fst (v₁, v₂) ⟶_β v₁` preserves or tightens both context and effect grade. -/
theorem coreTT_fst_beta_reduction (B : GradedBase) {Γ : CoreCtx B.R} {τ₁ τ₂ : CoreTy B.R}
    {Δ₁ Δ₂ : GradeVec B.R Γ} {r₁ r₂ : B.R}
    {e₁ : CoreExpr B.R Γ τ₁} {e₂ : CoreExpr B.R Γ τ₂}
    (h₁ : HasCtxGrade B Δ₁ e₁ r₁) (h₂ : HasCtxGrade B Δ₂ e₂ r₂) :
    HasCtxGrade B (syncVec B Δ₁ Δ₂) (CoreExpr.fst (CoreExpr.pair e₁ e₂)) (B.sync r₁ r₂) ∧
    HasCtxGrade B (syncVec B Δ₁ Δ₂) e₁ (B.sync r₁ r₂) :=
  ⟨HasCtxGrade.fst (HasCtxGrade.pair h₁ h₂),
   HasCtxGrade.sub h₁ (leVec_sync_l B Δ₁ Δ₂) (B.le_sync_l r₁ r₂)⟩

/-! ### 6. Denotational Semantics into `canonicalCore` & Soundness -/

/-- Exact canonical witness semantics `evalWitness` of a `CoreExpr` inside `canonicalCore B.toRealizabilityLogic`. -/
def evalWitness (B : GradedBase) : {Γ : CoreCtx B.R} → {τ : CoreTy B.R} → CoreExpr B.R Γ τ → B.R
  | _, _, CoreExpr.var _       => B.one
  | _, _, CoreExpr.tt          => B.one
  | _, _, CoreExpr.prim r e    => B.mul r (evalWitness B e)
  | _, _, CoreExpr.pair e₁ e₂  => B.sync (evalWitness B e₁) (evalWitness B e₂)
  | _, _, CoreExpr.fst e       => evalWitness B e
  | _, _, CoreExpr.snd e       => evalWitness B e
  | _, _, CoreExpr.letIn e₁ e₂ => B.mul (evalWitness B e₂) (evalWitness B e₁)
  | _, _, CoreExpr.lam _ _ _   => B.one
  | _, _, CoreExpr.app (r_f := r_f) f a => B.mul r_f (B.sync (evalWitness B f) (evalWitness B a))

/--
  **FUNDAMENTAL SOUNDNESS THEOREM OF `CoreTT(B)` (`coreTT_ctx_soundness`)**:
  For EVERY doubly-graded typing derivation `Δ | Γ ⊢ e :^r τ` in `CoreTT(B)`, the actual
  runtime resource witness `evalWitness B e` in `canonicalCore B.toRealizabilityLogic`
  is strictly bounded by the static type grade `r`: `B.le (evalWitness B e) r`.
-/
theorem coreTT_ctx_soundness (B : GradedBase) {Γ : CoreCtx B.R} {τ : CoreTy B.R}
    {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ τ} {r : B.R}
    (h : HasCtxGrade B Δ e r) :
    B.le (evalWitness B e) r := by
  induction h with
  | var _ => exact B.le_refl B.one
  | tt => exact B.le_refl B.one
  | prim r₂ _ ih =>
    exact B.mul_mono (B.le_refl r₂) ih
  | pair _ _ ih₁ ih₂ =>
    exact B.sync_mono ih₁ ih₂
  | fst _ ih => exact ih
  | snd _ ih => exact ih
  | letIn _ _ ih₁ ih₂ =>
    exact B.mul_mono ih₂ ih₁
  | lam _ _ _ _ => exact B.le_refl B.one
  | app _ _ ihf iha =>
    exact B.mul_mono (B.le_refl _) (B.sync_mono ihf iha)
  | sub _ _ hle ih =>
    exact B.le_trans ih hle

/-- Context-erased soundness corollary (`coreTT_soundness`). -/
theorem coreTT_soundness (B : GradedBase) {Γ : CoreCtx B.R} {τ : CoreTy B.R}
    {e : CoreExpr B.R Γ τ} {r : B.R} (h : HasGrade B e r) :
    B.le (evalWitness B e) r := by
  rcases h with ⟨_, hd⟩
  exact coreTT_ctx_soundness B hd

/-! ### 7. Lax-Monoidal Topos Base-Change Transport (`coreTT_ctx_base_change`) -/

def mapUsage {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂) : Usage B₁.R → Usage B₂.R
  | .zero   => .zero
  | .used r => .used (φ.map r)

def mapTy {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂) : CoreTy B₁.R → CoreTy B₂.R
  | CoreTy.unit          => CoreTy.unit
  | CoreTy.base n        => CoreTy.base n
  | CoreTy.prod τ₁ τ₂    => CoreTy.prod (mapTy φ τ₁) (mapTy φ τ₂)
  | CoreTy.arr q r τ₁ τ₂ => CoreTy.arr (mapUsage φ q) (φ.map r) (mapTy φ τ₁) (mapTy φ τ₂)

def mapCtx {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂) (Γ : CoreCtx B₁.R) : CoreCtx B₂.R :=
  Γ.map (mapTy φ)

def mapVar {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂) :
    {Γ : CoreCtx B₁.R} → {τ : CoreTy B₁.R} → CoreVar Γ τ → CoreVar (mapCtx φ Γ) (mapTy φ τ)
  | _, _, CoreVar.zero   => CoreVar.zero
  | _, _, CoreVar.succ x => CoreVar.succ (mapVar φ x)

def mapVec {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂) :
    {Γ : CoreCtx B₁.R} → GradeVec B₁.R Γ → GradeVec B₂.R (mapCtx φ Γ)
  | _, .nil      => .nil
  | _, .cons u Δ => .cons (mapUsage φ u) (mapVec φ Δ)

def mapExpr {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂) :
    {Γ : CoreCtx B₁.R} → {τ : CoreTy B₁.R} → CoreExpr B₁.R Γ τ → CoreExpr B₂.R (mapCtx φ Γ) (mapTy φ τ)
  | _, _, CoreExpr.var x          => CoreExpr.var (mapVar φ x)
  | _, _, CoreExpr.tt             => CoreExpr.tt
  | _, _, CoreExpr.prim r e       => CoreExpr.prim (φ.map r) (mapExpr φ e)
  | _, _, CoreExpr.pair e₁ e₂     => CoreExpr.pair (mapExpr φ e₁) (mapExpr φ e₂)
  | _, _, CoreExpr.fst e          => CoreExpr.fst (mapExpr φ e)
  | _, _, CoreExpr.snd e          => CoreExpr.snd (mapExpr φ e)
  | _, _, CoreExpr.letIn e₁ e₂    => CoreExpr.letIn (mapExpr φ e₁) (mapExpr φ e₂)
  | _, _, CoreExpr.lam q r_f body => CoreExpr.lam (mapUsage φ q) (φ.map r_f) (mapExpr φ body)
  | _, _, CoreExpr.app f a        => CoreExpr.app (mapExpr φ f) (mapExpr φ a)

private theorem mapVec_zero {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂) (Γ : CoreCtx B₁.R) :
    mapVec φ (zeroVec Γ) = zeroVec (mapCtx φ Γ) := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => simp only [zeroVec, mapVec, mapUsage, mapCtx, List.map, ih]

private theorem mapVec_single {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂)
    {Γ : CoreCtx B₁.R} {τ : CoreTy B₁.R} (x : CoreVar Γ τ) :
    mapVec φ (singleVec B₁ x) = singleVec B₂ (mapVar φ x) := by
  induction x with
  | zero =>
    simp only [singleVec, mapVec, mapUsage, φ.map_one, mapVec_zero, mapVar]
    rfl
  | succ y ih =>
    simp only [singleVec, mapVec, mapUsage, mapVar, ih]
    rfl

private theorem mapUsage_mono {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂)
    {u₁ u₂ : Usage B₁.R} (h : leUsage B₁ u₁ u₂) :
    leUsage B₂ (mapUsage φ u₁) (mapUsage φ u₂) := by
  cases u₁ <;> cases u₂ <;> simp only [mapUsage, leUsage] at h ⊢
  exact φ.map_mono h

private theorem mapVec_mono {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂)
    {Γ : CoreCtx B₁.R} {Δ₁ Δ₂ : GradeVec B₁.R Γ} (h : leVec B₁ Δ₁ Δ₂) :
    leVec B₂ (mapVec φ Δ₁) (mapVec φ Δ₂) := by
  induction Δ₁ with
  | nil => cases Δ₂; trivial
  | cons _ _ ih =>
    cases Δ₂
    exact ⟨mapUsage_mono φ h.1, ih h.2⟩

private theorem mapVec_scale {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂)
    (r : B₁.R) {Γ : CoreCtx B₁.R} (Δ : GradeVec B₁.R Γ) :
    scaleVec B₂ (φ.map r) (mapVec φ Δ) = mapVec φ (scaleVec B₁ r Δ) := by
  induction Δ with
  | nil => rfl
  | cons u _ ih =>
    cases u <;> simp only [scaleVec, mapVec, scaleUsage, mapUsage, φ.map_mul] <;> exact congrArg _ ih

private theorem mapVec_scaleUsage {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂)
    (q : Usage B₁.R) {Γ : CoreCtx B₁.R} (Δ : GradeVec B₁.R Γ) :
    scaleUsageVec B₂ (mapUsage φ q) (mapVec φ Δ) = mapVec φ (scaleUsageVec B₁ q Δ) := by
  induction Δ with
  | nil => rfl
  | cons u _ ih =>
    cases q <;> cases u <;> simp only [scaleUsageVec, mapVec, mulUsage, mapUsage, φ.map_mul]
      <;> exact congrArg _ ih

private theorem mapVec_sync_le {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂)
    {Γ : CoreCtx B₁.R} (Δ₁ Δ₂ : GradeVec B₁.R Γ) :
    leVec B₂ (syncVec B₂ (mapVec φ Δ₁) (mapVec φ Δ₂)) (mapVec φ (syncVec B₁ Δ₁ Δ₂)) := by
  induction Δ₁ with
  | nil => cases Δ₂; trivial
  | cons u₁ _ ih =>
    cases Δ₂ with
    | cons u₂ _ =>
      refine ⟨?_, ih _⟩
      cases u₁ <;> cases u₂ <;> simp only [syncUsage, mapUsage, leUsage]
      · exact B₂.le_refl _
      · exact B₂.le_refl _
      · exact φ.map_sync_le _ _

/--
  **TOPOS BASE-CHANGE TRANSPORT THEOREM (`coreTT_ctx_base_change`)**:
  Any lax-monoidal morphism of graded bases `φ : B₁ → B₂` (such as `posAffineToQuant : Eff_poly → Eff_C`
  or `forgetGradedBase : B → Set`) transports EVERY doubly-graded `CoreTT(B₁)` derivation
  `Δ | Γ ⊢ e :^r τ` to a valid `CoreTT(B₂)` derivation `φ(Δ) | φ(Γ) ⊢ φ(e) :^{φ(r)} φ(τ)`.
-/
theorem coreTT_ctx_base_change {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂)
    {Γ : CoreCtx B₁.R} {τ : CoreTy B₁.R} {Δ : GradeVec B₁.R Γ}
    {e : CoreExpr B₁.R Γ τ} {r : B₁.R}
    (h : HasCtxGrade B₁ Δ e r) :
    HasCtxGrade B₂ (mapVec φ Δ) (mapExpr φ e) (φ.map r) := by
  induction h with
  | var x =>
    rw [φ.map_one, mapVec_single]
    exact HasCtxGrade.var (mapVar φ x)
  | tt =>
    rw [φ.map_one, mapVec_zero]
    exact HasCtxGrade.tt
  | prim r₂ _ ih =>
    rw [φ.map_mul, ← mapVec_scale]
    exact HasCtxGrade.prim (φ.map r₂) ih
  | pair _ _ ih₁ ih₂ =>
    exact HasCtxGrade.sub (HasCtxGrade.pair ih₁ ih₂) (mapVec_sync_le φ _ _) (φ.map_sync_le _ _)
  | fst _ ih => exact HasCtxGrade.fst ih
  | snd _ ih => exact HasCtxGrade.snd ih
  | @letIn _ _ _ Δ₁ Δ₂ q _ _ _ _ _ _ ih₁ ih₂ =>
    rw [φ.map_mul]
    have hlet := HasCtxGrade.letIn ih₁ ih₂
    rw [mapVec_scaleUsage] at hlet
    exact HasCtxGrade.sub hlet (mapVec_sync_le φ Δ₂ (scaleUsageVec B₁ q Δ₁)) (B₂.le_refl _)
  | lam q r_f _ ih =>
    rw [φ.map_one]
    exact HasCtxGrade.lam (mapUsage φ q) (φ.map r_f) ih
  | @app _ _ _ Δ_f Δ_a q _ _ _ _ _ _ _ ihf iha =>
    rw [φ.map_mul]
    have happ := HasCtxGrade.app ihf iha
    rw [mapVec_scaleUsage] at happ
    exact HasCtxGrade.sub happ
      (mapVec_sync_le φ Δ_f (scaleUsageVec B₁ q Δ_a))
      (B₂.mul_mono (B₂.le_refl _) (φ.map_sync_le _ _))
  | sub _ hΔ hle ih =>
    exact HasCtxGrade.sub ih (mapVec_mono φ hΔ) (φ.map_mono hle)

/-- Context-erased base-change transport corollary (`coreTT_base_change`). -/
theorem coreTT_base_change {B₁ B₂ : GradedBase} (φ : GradedBaseHom B₁ B₂)
    {Γ : CoreCtx B₁.R} {τ : CoreTy B₁.R} {e : CoreExpr B₁.R Γ τ} {r : B₁.R}
    (h : HasGrade B₁ e r) :
    HasGrade B₂ (mapExpr φ e) (φ.map r) := by
  rcases h with ⟨Δ, hd⟩
  exact ⟨mapVec φ Δ, coreTT_ctx_base_change φ hd⟩

/-! ### 8. Order Sensitivity, Linear vs Affine Contexts & Higher-Order β-Certificates -/

/--
  **ORDER SENSITIVITY THEOREM (`coreTT_noncomm_order_matters`)**:
  Unlike standard commutative QTT, `CoreTT(Eff_C)` statically distinguishes sequential
  composition order: for `σ₁ = (id, j ↦ 2j)` and `σ₂ = (id, j ↦ j+1)`,
    * `let x = prim σ₂ () in prim σ₁ x` has exact witness `σ₁ ▷ σ₂` (`β(0) = 2`),
    * `let x = prim σ₁ () in prim σ₂ x` has exact witness `σ₂ ▷ σ₁` (`β(0) = 1`).
-/
theorem coreTT_noncomm_order_matters :
    ∃ (σ₁ σ₂ : QuantGradedBase.R),
      let e12 : CoreExpr QuantGradedBase.R [] CoreTy.unit :=
        CoreExpr.letIn (CoreExpr.prim σ₂ CoreExpr.tt) (CoreExpr.prim σ₁ (CoreExpr.var CoreVar.zero))
      let e21 : CoreExpr QuantGradedBase.R [] CoreTy.unit :=
        CoreExpr.letIn (CoreExpr.prim σ₁ CoreExpr.tt) (CoreExpr.prim σ₂ (CoreExpr.var CoreVar.zero))
      evalWitness QuantGradedBase e12 ≠ evalWitness QuantGradedBase e21 := by
  let σ₁ : Calculation :=
    { α := fun i => i, β := fun j => 2 * j
      α_mono := fun h => h, β_mono := fun h => by omega
      α_infl := fun _ => Nat.le_refl _, β_infl := fun _ => by omega }
  let σ₂ : Calculation :=
    { α := fun i => i, β := fun j => j + 1
      α_mono := fun h => h, β_mono := fun h => by omega
      α_infl := fun _ => Nat.le_refl _, β_infl := fun _ => by omega }
  refine ⟨σ₁, σ₂, ?_⟩
  dsimp only
  intro heq
  have h0 : (evalWitness QuantGradedBase
              (CoreExpr.letIn (CoreExpr.prim σ₂ CoreExpr.tt)
                (CoreExpr.prim σ₁ (CoreExpr.var CoreVar.zero)))).β 0 =
            (evalWitness QuantGradedBase
              (CoreExpr.letIn (CoreExpr.prim σ₁ CoreExpr.tt)
                (CoreExpr.prim σ₂ (CoreExpr.var CoreVar.zero)))).β 0 :=
    congrArg (fun c : Calculation => c.β 0) heq
  change 2 * (0 + 1) = 2 * 0 + 1 at h0
  omega

/-- Pure-kernel executable grade inference on `PosAffineGradedBase` (definitional reduction):
    * `let x = (0,1) in (1,0) x` (i.e. `2*(j+1) = 2j + 2`) infers `(1, 2)`;
    * `let x = (1,0) in (0,1) x` (i.e. `(2j) + 1 = 2j + 1`) infers `(1, 1)`;
    * `pair ((1,0) ()) ((0,1) ())` (parallel sync) infers `(1, 1)` strictly below `(1, 2)`. -/
theorem cert_coreTT_typecheck_ses_and_noncomm :
    let eSeq12 : CoreExpr PosAffineGradedBase.R [] CoreTy.unit :=
      CoreExpr.letIn (CoreExpr.prim (0, 1) CoreExpr.tt) (CoreExpr.prim (1, 0) (CoreExpr.var CoreVar.zero))
    let eSeq21 : CoreExpr PosAffineGradedBase.R [] CoreTy.unit :=
      CoreExpr.letIn (CoreExpr.prim (1, 0) CoreExpr.tt) (CoreExpr.prim (0, 1) (CoreExpr.var CoreVar.zero))
    let ePar : CoreExpr PosAffineGradedBase.R [] (CoreTy.prod CoreTy.unit CoreTy.unit) :=
      CoreExpr.pair (CoreExpr.prim (1, 0) CoreExpr.tt) (CoreExpr.prim (0, 1) CoreExpr.tt)
    (evalWitness PosAffineGradedBase eSeq12 = (1, 2)) ∧
    (evalWitness PosAffineGradedBase eSeq21 = (1, 1)) ∧
    (evalWitness PosAffineGradedBase ePar   = (1, 1)) :=
  ⟨rfl, rfl, rfl⟩

/--
  **Certified Higher-Order Lambda, Linear vs Erased Context, and β-Reduction Exhibit**:
  1. `lamErased = λ^{zero, (0,1)} x. prim (0,1) ()` erases its argument (`Usage.zero`) and
     typechecks in empty context with effect `(0, 0)` (pure closure);
  2. `lamLinear = λ^{used (1,0), (1,0)} x. prim (1,0) x` consumes its argument under grade
     `(1, 0)` (`j ↦ 2j`);
  3. Applying `lamLinear` to `tt` and β-reducing via `coreTT_beta_subject_reduction`
     yields a certified derivation of `(1, 0)` both before and after β-reduction, and
     automatically transports to `Eff_C` via `coreTT_ctx_base_change posAffineToQuant`!
-/
theorem cert_coreTT_lambda_linear_affine_beta :
    let B := PosAffineGradedBase
    let lamErased : CoreExpr B.R [] (CoreTy.arr Usage.zero (0, 1) CoreTy.unit CoreTy.unit) :=
      CoreExpr.lam Usage.zero (0, 1) (CoreExpr.prim (0, 1) CoreExpr.tt)
    let lamAmp : CoreExpr B.R [] (CoreTy.arr (Usage.used (1, 0)) (1, 0) CoreTy.unit CoreTy.unit) :=
      CoreExpr.lam (Usage.used (1, 0)) (1, 0) (CoreExpr.prim (1, 0) (CoreExpr.var CoreVar.zero))
    let redex : CoreExpr B.R [] CoreTy.unit := CoreExpr.app lamAmp CoreExpr.tt
    let reduced : CoreExpr B.R [] CoreTy.unit :=
      subst0 (CoreExpr.prim (1, 0) (CoreExpr.var CoreVar.zero)) CoreExpr.tt
    HasCtxGrade B .nil lamErased (0, 0) ∧
    HasCtxGrade B .nil redex (1, 0) ∧
    HasCtxGrade B .nil reduced (1, 0) ∧
    HasCtxGrade QuantGradedBase .nil (mapExpr posAffineToQuant reduced)
                (posAffineToQuant.map (1, 0)) := by
  dsimp only
  have hErasedBody : HasCtxGrade PosAffineGradedBase
      (GradeVec.cons (τ := CoreTy.unit) Usage.zero GradeVec.nil)
      (CoreExpr.prim (0, 1) CoreExpr.tt) (0, 1) := by
    exact HasCtxGrade.prim (B := PosAffineGradedBase) (0, 1)
      (HasCtxGrade.tt (B := PosAffineGradedBase) (Γ := [CoreTy.unit]))
  have hErased : HasCtxGrade PosAffineGradedBase .nil
      (CoreExpr.lam Usage.zero (0, 1) (CoreExpr.prim (0, 1) CoreExpr.tt)) (0, 0) :=
    HasCtxGrade.lam (B := PosAffineGradedBase) Usage.zero (0, 1) hErasedBody
  have hAmpBody : HasCtxGrade PosAffineGradedBase
      (GradeVec.cons (τ := CoreTy.unit) (Usage.used (1, 0)) GradeVec.nil)
      (CoreExpr.prim (1, 0) (CoreExpr.var CoreVar.zero)) (1, 0) := by
    exact HasCtxGrade.prim (B := PosAffineGradedBase) (1, 0)
      (HasCtxGrade.var (B := PosAffineGradedBase) (CoreVar.zero (Γ := []) (τ := CoreTy.unit)))
  have hBeta := coreTT_beta_subject_reduction PosAffineGradedBase hAmpBody
    (HasCtxGrade.tt (B := PosAffineGradedBase) (Γ := []))
  refine ⟨hErased, hBeta.1, hBeta.2, coreTT_ctx_base_change posAffineToQuant hBeta.2⟩

/-! ### 9. Big-Step Operational Semantics with Effect Costs (`BigStep`) & Soundness -/

/--
  Operational values of closed `CoreTT(B)` terms:
  unit, pairs of values, and function closures (`lam`).
-/
inductive IsVal {R : Type} : {τ : CoreTy R} → CoreExpr R [] τ → Prop where
  | tt   : IsVal CoreExpr.tt
  | pair {τ₁ τ₂ : CoreTy R} {e₁ : CoreExpr R [] τ₁} {e₂ : CoreExpr R [] τ₂} :
      IsVal e₁ → IsVal e₂ → IsVal (CoreExpr.pair e₁ e₂)
  | lam  {τ₁ τ₂ : CoreTy R} (q : Usage R) (r_f : R) (body : CoreExpr R [τ₁] τ₂) :
      IsVal (CoreExpr.lam q r_f body)

/--
  Call-by-value big-step operational semantics `BigStep B e v r` recording the
  actual cumulative effect `r : B.R` incurred while evaluating closed term `e` to
  value `v`:
    * `prim r_op e`: evaluates `e` to `v` with cost `r_e`, then performs primitive
      effect `r_op`, yielding sequential cost `r_op · r_e`;
    * `letIn e₁ e₂`: evaluates `e₁` to value `v₁` (`r₁`), substitutes `v₁` into `e₂`
      and evaluates to `v₂` (`r₂`), yielding non-commutative sequential cost `r₂ · r₁`;
    * `app e_f e_a`: evaluates `e_f` to `λ x. body` (`r_f`) and `e_a` to `v_a` (`r_a`),
      then substitutes `v_a` into `body` (`r_b`), yielding `r_b · (r_f ∨ r_a)`.
-/
inductive BigStep (B : GradedBase) : {τ : CoreTy B.R} → CoreExpr B.R [] τ → CoreExpr B.R [] τ → B.R → Prop where
  | tt : BigStep B CoreExpr.tt CoreExpr.tt B.one
  | lam {τ₁ τ₂ : CoreTy B.R} (q : Usage B.R) (r_f : B.R) (body : CoreExpr B.R [τ₁] τ₂) :
      BigStep B (CoreExpr.lam q r_f body) (CoreExpr.lam q r_f body) B.one
  | prim {τ : CoreTy B.R} (r_op : B.R) {e v : CoreExpr B.R [] τ} {r_e : B.R} :
      BigStep B e v r_e →
      BigStep B (CoreExpr.prim r_op e) v (B.mul r_op r_e)
  | pair {τ₁ τ₂ : CoreTy B.R} {e₁ v₁ : CoreExpr B.R [] τ₁} {e₂ v₂ : CoreExpr B.R [] τ₂} {r₁ r₂ : B.R} :
      BigStep B e₁ v₁ r₁ →
      BigStep B e₂ v₂ r₂ →
      BigStep B (CoreExpr.pair e₁ e₂) (CoreExpr.pair v₁ v₂) (B.sync r₁ r₂)
  | fst {τ₁ τ₂ : CoreTy B.R} {e : CoreExpr B.R [] (CoreTy.prod τ₁ τ₂)}
        {v₁ : CoreExpr B.R [] τ₁} {v₂ : CoreExpr B.R [] τ₂} {r : B.R} :
      BigStep B e (CoreExpr.pair v₁ v₂) r →
      BigStep B (CoreExpr.fst e) v₁ r
  | snd {τ₁ τ₂ : CoreTy B.R} {e : CoreExpr B.R [] (CoreTy.prod τ₁ τ₂)}
        {v₁ : CoreExpr B.R [] τ₁} {v₂ : CoreExpr B.R [] τ₂} {r : B.R} :
      BigStep B e (CoreExpr.pair v₁ v₂) r →
      BigStep B (CoreExpr.snd e) v₂ r
  | letIn {τ₁ τ₂ : CoreTy B.R} {e₁ v₁ : CoreExpr B.R [] τ₁}
          {e₂ : CoreExpr B.R [τ₁] τ₂} {v₂ : CoreExpr B.R [] τ₂} {r₁ r₂ : B.R} :
      BigStep B e₁ v₁ r₁ →
      BigStep B (subst0 e₂ v₁) v₂ r₂ →
      BigStep B (CoreExpr.letIn e₁ e₂) v₂ (B.mul r₂ r₁)
  | app {τ₁ τ₂ : CoreTy B.R} {q : Usage B.R} {r_f : B.R}
        {e_f : CoreExpr B.R [] (CoreTy.arr q r_f τ₁ τ₂)}
        {body : CoreExpr B.R [τ₁] τ₂}
        {e_a v_a : CoreExpr B.R [] τ₁} {v : CoreExpr B.R [] τ₂}
        {r₁ r₂ r_b : B.R} :
      BigStep B e_f (CoreExpr.lam q r_f body) r₁ →
      BigStep B e_a v_a r₂ →
      BigStep B (subst0 body v_a) v r_b →
      BigStep B (CoreExpr.app e_f e_a) v (B.mul r_b (B.sync r₁ r₂))

theorem bigStep_produces_val (B : GradedBase) {τ : CoreTy B.R}
    {e v : CoreExpr B.R [] τ} {r : B.R} (he : BigStep B e v r) : IsVal v := by
  induction he with
  | tt => exact IsVal.tt
  | lam q r_f body => exact IsVal.lam q r_f body
  | prim _ _ ih => exact ih
  | pair _ _ ih₁ ih₂ => exact IsVal.pair ih₁ ih₂
  | fst _ ih => cases ih with | pair h₁ _ => exact h₁
  | snd _ ih => cases ih with | pair _ h₂ => exact h₂
  | letIn _ _ _ ih₂ => exact ih₂
  | app _ _ _ _ _ ihb => exact ihb

/-! Clean inversion lemmas for `HasCtxGrade B Δ e r` by induction over general `Γ, Δ, e, r`. -/

private theorem inv_lam_gen (B : GradedBase) {Γ : CoreCtx B.R} {τ : CoreTy B.R}
    {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ τ} {r : B.R}
    (ht : HasCtxGrade B Δ e r) :
    ∀ {τ₁ τ₂ : CoreTy B.R} {q : Usage B.R} {r_f : B.R} {body : CoreExpr B.R [τ₁] τ₂}
      (_ : Γ = []) (_ : τ = CoreTy.arr q r_f τ₁ τ₂),
      HEq e (CoreExpr.lam q r_f body) →
      HasCtxGrade B (GradeVec.cons q .nil) body r_f := by
  induction ht with
  | lam _ _ hbody =>
    intro _ _ _ _ _ hΓ hτ he
    subst hΓ; cases hτ; cases he; cases ‹GradeVec B.R []›
    exact hbody
  | sub _ _ _ ih =>
    intro _ _ _ _ _ hΓ hτ he
    exact ih hΓ hτ he
  | _ =>
    intro _ _ _ _ _ hΓ hτ he
    subst hΓ; try cases hτ; try cases he

private theorem inv_lam (B : GradedBase) {τ₁ τ₂ : CoreTy B.R} {q : Usage B.R} {r_f r : B.R}
    {body : CoreExpr B.R [τ₁] τ₂}
    (ht : HasCtxGrade B .nil (CoreExpr.lam q r_f body) r) :
    HasCtxGrade B (GradeVec.cons q .nil) body r_f :=
  inv_lam_gen B ht rfl rfl HEq.rfl

private theorem inv_pair_gen (B : GradedBase) {Γ : CoreCtx B.R} {τ : CoreTy B.R}
    {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ τ} {r : B.R}
    (ht : HasCtxGrade B Δ e r) :
    ∀ {τ₁ τ₂ : CoreTy B.R} {e₁ : CoreExpr B.R [] τ₁} {e₂ : CoreExpr B.R [] τ₂}
      (_ : Γ = []) (_ : τ = CoreTy.prod τ₁ τ₂),
      HEq e (CoreExpr.pair e₁ e₂) →
      ∃ r₁ r₂, HasCtxGrade B .nil e₁ r₁ ∧ HasCtxGrade B .nil e₂ r₂ ∧ B.le (B.sync r₁ r₂) r := by
  induction ht with
  | pair h1 h2 =>
    intro _ _ _ _ hΓ hτ he
    subst hΓ; cases hτ; cases he; cases ‹GradeVec B.R []›; cases ‹GradeVec B.R []›
    exact ⟨_, _, h1, h2, B.le_refl _⟩
  | sub _ _ hle ih =>
    intro _ _ _ _ hΓ hτ he
    rcases ih hΓ hτ he with ⟨r1, r2, h1, h2, hs⟩
    exact ⟨r1, r2, h1, h2, B.le_trans hs hle⟩
  | _ =>
    intro _ _ _ _ hΓ hτ he
    subst hΓ; try cases hτ; try cases he

private theorem inv_pair (B : GradedBase) {τ₁ τ₂ : CoreTy B.R}
    {e₁ : CoreExpr B.R [] τ₁} {e₂ : CoreExpr B.R [] τ₂} {r : B.R}
    (ht : HasCtxGrade B .nil (CoreExpr.pair e₁ e₂) r) :
    ∃ r₁ r₂, HasCtxGrade B .nil e₁ r₁ ∧ HasCtxGrade B .nil e₂ r₂ ∧ B.le (B.sync r₁ r₂) r :=
  inv_pair_gen B ht rfl rfl HEq.rfl

private theorem inv_prim_gen (B : GradedBase) {Γ : CoreCtx B.R} {τ : CoreTy B.R}
    {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ τ} {r : B.R}
    (ht : HasCtxGrade B Δ e r) :
    ∀ {r_op : B.R} {e₀ : CoreExpr B.R [] τ} (_ : Γ = []),
      HEq e (CoreExpr.prim r_op e₀) →
      ∃ r_e, HasCtxGrade B .nil e₀ r_e ∧ B.le (B.mul r_op r_e) r := by
  induction ht with
  | prim _ hsub =>
    intro _ _ hΓ he
    subst hΓ; cases he; cases ‹GradeVec B.R []›
    exact ⟨_, hsub, B.le_refl _⟩
  | sub _ _ hle ih =>
    intro _ _ hΓ he
    rcases ih hΓ he with ⟨re, hre, hm⟩
    exact ⟨re, hre, B.le_trans hm hle⟩
  | _ =>
    intro _ _ hΓ he
    subst hΓ; cases he

private theorem inv_prim (B : GradedBase) {τ : CoreTy B.R} {r_op r : B.R}
    {e₀ : CoreExpr B.R [] τ}
    (ht : HasCtxGrade B .nil (CoreExpr.prim r_op e₀) r) :
    ∃ r_e, HasCtxGrade B .nil e₀ r_e ∧ B.le (B.mul r_op r_e) r :=
  inv_prim_gen B ht rfl HEq.rfl

private theorem inv_fst_gen (B : GradedBase) {Γ : CoreCtx B.R} {τ : CoreTy B.R}
    {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ τ} {r : B.R}
    (ht : HasCtxGrade B Δ e r) :
    ∀ {τ₂ : CoreTy B.R} {e₀ : CoreExpr B.R [] (CoreTy.prod τ τ₂)} (_ : Γ = []),
      HEq e (CoreExpr.fst e₀) →
      ∃ r_p, HasCtxGrade B .nil e₀ r_p ∧ B.le r_p r := by
  induction ht with
  | fst hsub =>
    intro _ _ hΓ he
    subst hΓ; cases he; cases ‹GradeVec B.R []›
    exact ⟨_, hsub, B.le_refl _⟩
  | sub _ _ hle ih =>
    intro _ _ hΓ he
    rcases ih hΓ he with ⟨rp, hrp, hm⟩
    exact ⟨rp, hrp, B.le_trans hm hle⟩
  | _ =>
    intro _ _ hΓ he
    subst hΓ; cases he

private theorem inv_fst (B : GradedBase) {τ₁ τ₂ : CoreTy B.R}
    {e₀ : CoreExpr B.R [] (CoreTy.prod τ₁ τ₂)} {r : B.R}
    (ht : HasCtxGrade B .nil (CoreExpr.fst e₀) r) :
    ∃ r_p, HasCtxGrade B .nil e₀ r_p ∧ B.le r_p r :=
  inv_fst_gen B ht rfl HEq.rfl

private theorem inv_snd_gen (B : GradedBase) {Γ : CoreCtx B.R} {τ : CoreTy B.R}
    {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ τ} {r : B.R}
    (ht : HasCtxGrade B Δ e r) :
    ∀ {τ₁ : CoreTy B.R} {e₀ : CoreExpr B.R [] (CoreTy.prod τ₁ τ)} (_ : Γ = []),
      HEq e (CoreExpr.snd e₀) →
      ∃ r_p, HasCtxGrade B .nil e₀ r_p ∧ B.le r_p r := by
  induction ht with
  | snd hsub =>
    intro _ _ hΓ he
    subst hΓ; cases he; cases ‹GradeVec B.R []›
    exact ⟨_, hsub, B.le_refl _⟩
  | sub _ _ hle ih =>
    intro _ _ hΓ he
    rcases ih hΓ he with ⟨rp, hrp, hm⟩
    exact ⟨rp, hrp, B.le_trans hm hle⟩
  | _ =>
    intro _ _ hΓ he
    subst hΓ; cases he

private theorem inv_snd (B : GradedBase) {τ₁ τ₂ : CoreTy B.R}
    {e₀ : CoreExpr B.R [] (CoreTy.prod τ₁ τ₂)} {r : B.R}
    (ht : HasCtxGrade B .nil (CoreExpr.snd e₀) r) :
    ∃ r_p, HasCtxGrade B .nil e₀ r_p ∧ B.le r_p r :=
  inv_snd_gen B ht rfl HEq.rfl

private theorem inv_letIn_gen (B : GradedBase) {Γ : CoreCtx B.R} {τ : CoreTy B.R}
    {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ τ} {r : B.R}
    (ht : HasCtxGrade B Δ e r) :
    ∀ {τ₁ : CoreTy B.R} {e₁ : CoreExpr B.R [] τ₁} {e₂ : CoreExpr B.R [τ₁] τ} (_ : Γ = []),
      HEq e (CoreExpr.letIn e₁ e₂) →
      ∃ q r₁ r₂, HasCtxGrade B .nil e₁ r₁ ∧
        HasCtxGrade B (GradeVec.cons q .nil) e₂ r₂ ∧ B.le (B.mul r₂ r₁) r := by
  induction ht with
  | letIn h1 h2 =>
    intro _ _ _ hΓ he
    subst hΓ; cases he; cases ‹GradeVec B.R []›; cases ‹GradeVec B.R []›
    exact ⟨_, _, _, h1, h2, B.le_refl _⟩
  | sub _ _ hle ih =>
    intro _ _ _ hΓ he
    rcases ih hΓ he with ⟨q, r1, r2, h1, h2, hm⟩
    exact ⟨q, r1, r2, h1, h2, B.le_trans hm hle⟩
  | _ =>
    intro _ _ _ hΓ he
    subst hΓ; cases he

private theorem inv_letIn (B : GradedBase) {τ₁ τ₂ : CoreTy B.R}
    {e₁ : CoreExpr B.R [] τ₁} {e₂ : CoreExpr B.R [τ₁] τ₂} {r : B.R}
    (ht : HasCtxGrade B .nil (CoreExpr.letIn e₁ e₂) r) :
    ∃ q r₁ r₂, HasCtxGrade B .nil e₁ r₁ ∧
      HasCtxGrade B (GradeVec.cons q .nil) e₂ r₂ ∧ B.le (B.mul r₂ r₁) r :=
  inv_letIn_gen B ht rfl HEq.rfl

private theorem inv_app_gen (B : GradedBase) {Γ : CoreCtx B.R} {τ : CoreTy B.R}
    {Δ : GradeVec B.R Γ} {e : CoreExpr B.R Γ τ} {r : B.R}
    (ht : HasCtxGrade B Δ e r) :
    ∀ {τ₁ : CoreTy B.R} {q : Usage B.R} {r_f : B.R}
      {e_f : CoreExpr B.R [] (CoreTy.arr q r_f τ₁ τ)} {e_a : CoreExpr B.R [] τ₁} (_ : Γ = []),
      HEq e (CoreExpr.app e_f e_a) →
      ∃ r₁ r₂, HasCtxGrade B .nil e_f r₁ ∧ HasCtxGrade B .nil e_a r₂ ∧
        B.le (B.mul r_f (B.sync r₁ r₂)) r := by
  induction ht with
  | app hf ha =>
    intro _ _ _ _ _ hΓ he
    subst hΓ; cases he; cases ‹GradeVec B.R []›; cases ‹GradeVec B.R []›
    exact ⟨_, _, hf, ha, B.le_refl _⟩
  | sub _ _ hle ih =>
    intro _ _ _ _ _ hΓ he
    rcases ih hΓ he with ⟨r1, r2, hf, ha, hm⟩
    exact ⟨r1, r2, hf, ha, B.le_trans hm hle⟩
  | _ =>
    intro _ _ _ _ _ hΓ he
    subst hΓ; cases he

private theorem inv_app (B : GradedBase) {τ₁ τ₂ : CoreTy B.R} {q : Usage B.R} {r_f r : B.R}
    {e_f : CoreExpr B.R [] (CoreTy.arr q r_f τ₁ τ₂)} {e_a : CoreExpr B.R [] τ₁}
    (ht : HasCtxGrade B .nil (CoreExpr.app e_f e_a) r) :
    ∃ r₁ r₂, HasCtxGrade B .nil e_f r₁ ∧ HasCtxGrade B .nil e_a r₂ ∧
      B.le (B.mul r_f (B.sync r₁ r₂)) r :=
  inv_app_gen B ht rfl HEq.rfl

private theorem val_has_unit_grade (B : GradedBase) {τ : CoreTy B.R}
    {v : CoreExpr B.R [] τ} (hv : IsVal v) :
    ∀ {r : B.R}, HasCtxGrade B .nil v r → HasCtxGrade B .nil v B.one := by
  induction hv with
  | tt => intro _ _; exact HasCtxGrade.tt
  | lam q r_f body => intro _ ht; exact HasCtxGrade.lam q r_f (inv_lam B ht)
  | pair _ _ ih₁ ih₂ =>
    intro _ ht
    rcases inv_pair B ht with ⟨_, _, h1, h2, _⟩
    exact HasCtxGrade.sub (HasCtxGrade.pair (ih₁ h1) (ih₂ h2)) (leVec_refl B .nil)
      (B.sync_le (B.le_refl B.one) (B.le_refl B.one))

/--
  **NON-TAUTOLOGICAL OPERATIONAL SOUNDNESS THEOREM (`coreTT_operational_soundness`)**:
  For EVERY closed well-typed `CoreTT(B)` program `[] ⊢ e :^r τ` and EVERY
  big-step operational evaluation `e ⇓ v` incurring actual runtime effect `r_run : B.R`:
    1. `v` is well-typed with pure value grade `B.one` (`HasCtxGrade B .nil v B.one`), AND
    2. The static type-and-effect grade `r` UPPER-BOUNDS the actual operational cost:
       `B.le r_run r`!
  Unlike `evalWitness`, `BigStep` evaluates higher-order β-redexes via value substitution.
-/
theorem coreTT_operational_soundness (B : GradedBase) {τ : CoreTy B.R}
    {e v : CoreExpr B.R [] τ} {r_run : B.R}
    (hstep : BigStep B e v r_run) :
    ∀ {r : B.R}, HasCtxGrade B .nil e r →
      HasCtxGrade B .nil v B.one ∧ B.le r_run r := by
  induction hstep with
  | tt =>
    intro r _; exact ⟨HasCtxGrade.tt, B.one_le r⟩
  | lam q r_f body =>
    intro r ht; exact ⟨HasCtxGrade.lam q r_f (inv_lam B ht), B.one_le r⟩
  | prim r_op _ ih =>
    intro r ht
    rcases inv_prim B ht with ⟨re, hre, hrle⟩
    rcases ih hre with ⟨hv, hrun⟩
    exact ⟨hv, B.le_trans (B.mul_mono (B.le_refl r_op) hrun) hrle⟩
  | pair _ _ ih₁ ih₂ =>
    intro r ht
    rcases inv_pair B ht with ⟨r1, r2, h1, h2, hsync⟩
    rcases ih₁ h1 with ⟨hv1, hr1⟩
    rcases ih₂ h2 with ⟨hv2, hr2⟩
    have hvpair := HasCtxGrade.sub (HasCtxGrade.pair hv1 hv2) (leVec_refl B .nil)
      (B.sync_le (B.le_refl B.one) (B.le_refl B.one))
    exact ⟨hvpair, B.le_trans (B.sync_mono hr1 hr2) hsync⟩
  | @fst _ _ _ v₁ _ _ hsp ih =>
    intro r ht
    rcases inv_fst B ht with ⟨rp, hrp, hrle⟩
    rcases ih hrp with ⟨hvpair, hrun⟩
    rcases inv_pair B hvpair with ⟨_, _, hv1, _, _⟩
    have hval1 : IsVal v₁ := by cases bigStep_produces_val B hsp with | pair h1 _ => exact h1
    exact ⟨val_has_unit_grade B hval1 hv1, B.le_trans hrun hrle⟩
  | @snd _ _ _ _ v₂ _ hsp ih =>
    intro r ht
    rcases inv_snd B ht with ⟨rp, hrp, hrle⟩
    rcases ih hrp with ⟨hvpair, hrun⟩
    rcases inv_pair B hvpair with ⟨_, _, _, hv2, _⟩
    have hval2 : IsVal v₂ := by cases bigStep_produces_val B hsp with | pair _ h2 => exact h2
    exact ⟨val_has_unit_grade B hval2 hv2, B.le_trans hrun hrle⟩
  | letIn _ _ ih₁ ih₂ =>
    intro r ht
    rcases inv_letIn B ht with ⟨_, r1, r2, h1, h2, hmul⟩
    rcases ih₁ h1 with ⟨hv1, hr1⟩
    rcases ih₂ (coreTT_subst0_value B h2 hv1) with ⟨hv2, hr2⟩
    exact ⟨hv2, B.le_trans (B.mul_mono hr2 hr1) hmul⟩
  | app _ _ _ ihf iha ihb =>
    intro r ht
    rcases inv_app B ht with ⟨r1, r2, hf, ha, hmul⟩
    rcases ihf hf with ⟨hvlam, hr1⟩
    rcases iha ha with ⟨hva, hr2⟩
    rcases ihb (coreTT_subst0_value B (inv_lam B hvlam) hva) with ⟨hv, hrb⟩
    exact ⟨hv, B.le_trans (B.mul_mono hrb (B.sync_mono hr1 hr2)) hmul⟩

end EffectiveHomology.CoreTT
