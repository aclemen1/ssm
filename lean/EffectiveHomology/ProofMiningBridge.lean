/-
  EffectiveHomology.ProofMiningBridge
  Pont formel (Lean 4 pur, 0 sorry, 0 axiom) entre :
    - le monoide de stabilisation non commutatif (Calculation, ▷, ⊥) et la monade `EffM`
      d'homologie effective quantitative (Article 1),
    - et la metastabilite quantitative de Tao (2008) / proof mining de Kohlenbach (2008)
      en logique mathematique et analyse constructive.
-/
import EffectiveHomology.Calculation

namespace EffectiveHomology

/-! ### 1. Metastabilite quantitative (Tao 2008 / Kohlenbach 2008) -/

/-- Predicat de metastabilite quantitative avec borne explicite `Φ : (Nat → Nat) → Nat` :
    pour toute fonction de contre-exemple `F : Nat → Nat`, il existe un palier `N ≤ Φ F`
    sur lequel la relation de proximite `Close i j` tient sur tout l'intervalle `[N, F N]`. -/
def IsMetastable (Close : Nat → Nat → Prop) (Φ : (Nat → Nat) → Nat) : Prop :=
  ∀ F : Nat → Nat, ∃ N, N ≤ Φ F ∧
    ∀ i j, N ≤ i → i ≤ F N → N ≤ j → j ≤ F N → Close i j

/-- Une suite admet un module de stabilisation (Cauchy effectif) `N₀` pour `Close`
    si `Close i j` vaut pour tous `i, j ≥ N₀`. -/
def StabilizesAt (Close : Nat → Nat → Prop) (N₀ : Nat) : Prop :=
  ∀ i j, N₀ ≤ i → N₀ ≤ j → Close i j

/-- Tout module de stabilisation effectif donne immediatement un module de metastabilite constant. -/
theorem stabilizesAt_implies_metastable {Close : Nat → Nat → Prop} {N₀ : Nat}
    (h : StabilizesAt Close N₀) :
    IsMetastable Close (fun _ => N₀) := by
  intro F
  exact ⟨N₀, Nat.le_refl _, fun i j hi _ hj _ => h i j hi hj⟩

/-- Monotonie des bornes de metastabilite : toute borne `Ψ ≥ Φ` reste valide. -/
theorem IsMetastable.mono {Close : Nat → Nat → Prop} {Φ Ψ : (Nat → Nat) → Nat}
    (h : IsMetastable Close Φ) (hle : ∀ F, Φ F ≤ Ψ F) :
    IsMetastable Close Ψ := by
  intro F
  obtain ⟨N, hN, hC⟩ := h F
  exact ⟨N, Nat.le_trans hN (hle F), hC⟩

/-! ### 2. Principe fini de convergence de Tao (suites 0/1 monotones) :
       metastabilite UNIFORME vs impossibilite d'un module de Cauchy uniforme (Specker) -/

/-- Une suite binaire croissante `f : Nat → Bool` (0 puis 1 au plus une fois) est
    toujours metastable avec la borne UNIFORME `Φ(F) = F 0` (independant de `f` !). -/
theorem monotone_bool_uniform_metastable (f : Nat → Bool)
    (hmono : ∀ i j, i ≤ j → f i = true → f j = true) :
    IsMetastable (fun i j => f i = f j) (fun F => max 0 (F 0)) := by
  intro F
  by_cases h0 : f (F 0) = false
  · -- Si f(F 0) = false, alors par monotonie f(i) = false sur tout [0, F 0] !
    refine ⟨0, Nat.zero_le _, ?_⟩
    intro i j _ hi _ hj
    have hfi : f i = false := by
      cases h : f i with
      | false => rfl
      | true =>
        have := hmono i (F 0) hi h
        rw [h0] at this; cases this
    have hfj : f j = false := by
      cases h : f j with
      | false => rfl
      | true =>
        have := hmono j (F 0) hj h
        rw [h0] at this; cases this
    rw [hfi, hfj]
  · -- Sinon f(F 0) = true, donc par monotonie f(i) = true pour tout i >= F 0 !
    have ht : f (F 0) = true := by
      cases h : f (F 0) with
      | true => rfl
      | false => exact absurd h h0
    refine ⟨F 0, Nat.le_max_right 0 (F 0), ?_⟩
    intro i j hi _ hj _
    rw [hmono (F 0) i hi ht, hmono (F 0) j hj ht]

/-- Impossibilite d'un module de Cauchy uniforme (analogue discret de Specker / `no_uniform_bound_without_modulus`) :
    aucune constante `N₀` ne borne le temps de stabilisation de toutes les suites binaires croissantes. -/
theorem no_uniform_cauchy_modulus_for_monotone_bool :
    ¬ ∃ N₀ : Nat, ∀ f : Nat → Bool,
      (∀ i j, i ≤ j → f i = true → f j = true) →
      StabilizesAt (fun i j => f i = f j) N₀ := by
  rintro ⟨N₀, h⟩
  let f : Nat → Bool := fun i => decide (N₀ + 1 ≤ i)
  have hmono : ∀ i j, i ≤ j → f i = true → f j = true := by
    intro i j hij hi
    simp only [f, decide_eq_true_eq] at hi ⊢
    omega
  have hstab := h f hmono N₀ (N₀ + 1) (Nat.le_refl _) (by omega)
  simp only [f] at hstab
  have h1 : decide (N₀ + 1 ≤ N₀) = false := decide_eq_false (by omega)
  have h2 : decide (N₀ + 1 ≤ N₀ + 1) = true := decide_eq_true (Nat.le_refl _)
  rw [h1, h2] at hstab
  cases hstab

/-! ### 3. Plongement du monoide `(Calculation, ▷, ⊥)` et de la monade `EffM` dans le Proof Mining -/

/-- Un calcul `σ : Calculation` certifie une stabilisation de Cauchy a l'echelle `k`
    si le systeme se stabilise au plus tard au rang `σ.α k` (et son rayon de reponse est `σ.β`). -/
def CalcStabilizes (σ : Calculation) (Close : Nat → Nat → Prop) (k : Nat) : Prop :=
  StabilizesAt Close (σ.α k)

/-- Conjonction de deux stabilisations gouvernees par `σ₁` et `σ₂` :
    dans la monade `EffM`, `σ₁ ▷ σ₂` borne automatiquement la stabilisation conjointe
    (car `σ₁ ≤ σ₁ ▷ σ₂` et `σ₂ ≤ σ₁ ▷ σ₂` sur la composante `α`). -/
theorem calc_extComp_joint_metastable
    {σ₁ σ₂ : Calculation} {C₁ C₂ : Nat → Nat → Prop} {k : Nat}
    (h₁ : CalcStabilizes σ₁ C₁ k) (h₂ : CalcStabilizes σ₂ C₂ k) :
    IsMetastable (fun i j => C₁ i j ∧ C₂ i j) (fun _ => (σ₁ ▷ σ₂).α k) := by
  apply stabilizesAt_implies_metastable
  intro i j hi hj
  have hle1 : σ₁.α k ≤ (σ₁ ▷ σ₂).α k := Nat.le_max_left _ _
  have hle2 : σ₂.α k ≤ (σ₁ ▷ σ₂).α k := Nat.le_max_right _ _
  exact ⟨h₁ i j (Nat.le_trans hle1 hi) (Nat.le_trans hle1 hj),
         h₂ i j (Nat.le_trans hle2 hi) (Nat.le_trans hle2 hj)⟩

/-- Enveloppe monadique `EffM` pour le proof mining : tout calcul `m : EffM α`
    porte une borne de metastabilite `fun _ => m.calcBound.α k` qui se compose
    automatiquement le long de `EffM.bind`. -/
theorem effM_bind_metastable_bound {α β : Type} (m : EffM α) (f : α → EffM β)
    {C₁ C₂ : Nat → Nat → Prop} {k : Nat}
    (hm : CalcStabilizes m.calcBound C₁ k)
    (hf : CalcStabilizes (f m.val).calcBound C₂ k) :
    IsMetastable (fun i j => C₁ i j ∧ C₂ i j) (fun _ => (EffM.bind m f).calcBound.α k) := by
  have h := calc_extComp_joint_metastable hf hm
  apply IsMetastable.mono (Close := fun i j => C₁ i j ∧ C₂ i j)
  · intro F
    obtain ⟨N, hN, hC⟩ := h F
    exact ⟨N, hN, fun i j hi1 hi2 hj1 hj2 => ⟨(hC i j hi1 hi2 hj1 hj2).2, (hC i j hi1 hi2 hj1 hj2).1⟩⟩
  · intro _; exact Nat.le_refl _

/-- Iteration a `m` etapes d'une fonction `f : Nat → Nat`. -/
def iterFn (f : Nat → Nat) : Nat → Nat → Nat
  | 0,     x => x
  | m + 1, x => f (iterFn f m x)

/-- Iteration a `m` etapes d'une transformation de borne `σ` (ex. suite exacte / filtration /
    iteration d'operateurs en proof mining) : la borne resultante domine `iterFn σ.β m` ! -/
def iterCalc : Nat → Calculation → Calculation
  | 0,     _ => Calculation.bot
  | m + 1, σ => σ ▷ iterCalc m σ

theorem iterCalc_beta_eq (σ : Calculation) :
    ∀ m k, (iterCalc m σ).β k = iterFn σ.β m k := by
  intro m
  induction m with
  | zero => intro k; rfl
  | succ m ih =>
    intro k
    simp only [iterCalc, Calculation.extComp, iterFn]
    exact congrArg σ.β (ih k)

end EffectiveHomology
