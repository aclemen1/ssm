/-
  EffectiveHomology.FilteredSpectral
  Generalisation d'EffM aux suites spectrales avec differentielles d_r :
  1. Filtrations croissantes sur AbGrp et morphismes abaissant la filtration de k (`LowersFilt`)
  2. Theoreme du Lemme de Perturbation Basique Filtre (Filtered BPL) sur `AlgReduction` :
     - preservation de la filtration par S₁, S₂, f', g', h'
     - abaissement strict de la filtration par Φ et par la correction de differentielle `f ∘ Φ ∘ g`
  3. Monade indexee de suite spectrale `SpecSeqM : IndexedMonad Nat` construite EN UNE LIGNE
     par `IxStateT` + `FullStackM` de `MonadStack.lean` (0 loi de monade redemontree !)
  4. Verificateur decidable noyau pur (`decide`) pour les temoins zig-zag de differentielles d_r
     d'un complexe filtre fini sur ℤ, avec preuve formelle de correction (`zigzag_witness_sound`)
     et premiers certificats `decide` (transgressions d_2 et d_3).

  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.Reduction
import EffectiveHomology.MonadStack
import EffectiveHomology.ExactCouple

namespace EffectiveHomology.FilteredSpectral

open EffectiveHomology
open EffectiveHomology.AddHom
open EffectiveHomology.MonadStack

/-! ### 1. Filtrations croissantes sur `AbGrp` et morphismes filtres -/

/-- Filtration croissante 0 = F_{-1} ⊆ F_0 ⊆ F_1 ⊆ ... sur un groupe abelien G. -/
structure Filtration (G : AbGrp) where
  mem  : Nat → G.carrier → Prop
  zero : ∀ p, mem p G.zero
  add  : ∀ p {x y}, mem p x → mem p y → mem p (G.add x y)
  neg  : ∀ p {x}, mem p x → mem p (G.neg x)
  mono : ∀ {p q x}, p ≤ q → mem p x → mem q x

namespace Filtration

theorem sub {G : AbGrp} (F : Filtration G) (p : Nat) {x y : G.carrier}
    (hx : F.mem p x) (hy : F.mem p y) : F.mem p (G.sub x y) :=
  F.add p hx (F.neg p hy)

end Filtration

/-- Un morphisme `u : A → B` preserve les filtrations (`u(F_p A) ⊆ F_p B`). -/
def PreservesFilt {A B : AbGrp} (FA : Filtration A) (FB : Filtration B) (u : AddHom A B) : Prop :=
  ∀ p x, FA.mem p x → FB.mem p (u.fn x)

/--
  Un morphisme `u : A → B` abaisse la filtration d'au moins `k` :
  - pour `p ≥ k` : `u(F_p A) ⊆ F_{p - k} B`
  - pour `p < k` : `u(F_p A) = {0}` (car F_{-1} = 0).
-/
def LowersFilt {A B : AbGrp} (FA : Filtration A) (FB : Filtration B) (k : Nat)
    (u : AddHom A B) : Prop :=
  ∀ p x, FA.mem p x →
    if k ≤ p then FB.mem (p - k) (u.fn x) else u.fn x = B.zero

theorem lowersFilt_zero_iff {A B : AbGrp} {FA : Filtration A} {FB : Filtration B}
    {u : AddHom A B} :
    LowersFilt FA FB 0 u ↔ PreservesFilt FA FB u := by
  constructor
  · intro h p x hx
    have hp := h p x hx
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero] at hp
    exact hp
  · intro h p x hx
    simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    exact h p x hx

theorem lowersFilt_implies_preserves {A B : AbGrp} {FA : Filtration A} {FB : Filtration B}
    {k : Nat} {u : AddHom A B} (h : LowersFilt FA FB k u) :
    PreservesFilt FA FB u := by
  intro p x hx
  have hp := h p x hx
  split at hp
  · exact FB.mono (Nat.sub_le p k) hp
  · rw [hp]; exact FB.zero p

theorem preservesFilt_id {A : AbGrp} (FA : Filtration A) :
    PreservesFilt FA FA (idHom A) :=
  fun _ _ hx => hx

theorem preservesFilt_zero {A B : AbGrp} (FA : Filtration A) (FB : Filtration B) :
    PreservesFilt FA FB (zeroHom A B) :=
  fun p _ _ => FB.zero p

theorem preservesFilt_comp {A B C : AbGrp}
    {FA : Filtration A} {FB : Filtration B} {FC : Filtration C}
    {u : AddHom B C} {v : AddHom A B}
    (hu : PreservesFilt FB FC u) (hv : PreservesFilt FA FB v) :
    PreservesFilt FA FC (comp u v) :=
  fun p x hx => hu p (v.fn x) (hv p x hx)

theorem preservesFilt_add {A B : AbGrp} {FA : Filtration A} {FB : Filtration B}
    {u v : AddHom A B} (hu : PreservesFilt FA FB u) (hv : PreservesFilt FA FB v) :
    PreservesFilt FA FB (addHom u v) :=
  fun p x hx => FB.add p (hu p x hx) (hv p x hx)

theorem preservesFilt_neg {A B : AbGrp} {FA : Filtration A} {FB : Filtration B}
    {u : AddHom A B} (hu : PreservesFilt FA FB u) :
    PreservesFilt FA FB (negHom u) :=
  fun p x hx => FB.neg p (hu p x hx)

theorem preservesFilt_sub {A B : AbGrp} {FA : Filtration A} {FB : Filtration B}
    {u v : AddHom A B} (hu : PreservesFilt FA FB u) (hv : PreservesFilt FA FB v) :
    PreservesFilt FA FB (subHom u v) :=
  preservesFilt_add hu (preservesFilt_neg hv)

theorem preservesFilt_powEnd {A : AbGrp} {FA : Filtration A} {u : AddHom A A}
    (hu : PreservesFilt FA FA u) : ∀ n, PreservesFilt FA FA (powEnd u n)
  | 0 => preservesFilt_id FA
  | n + 1 => preservesFilt_comp hu (preservesFilt_powEnd hu n)

theorem preservesFilt_geomSum {A : AbGrp} {FA : Filtration A} {u : AddHom A A}
    (hu : PreservesFilt FA FA u) : ∀ n, PreservesFilt FA FA (geomSum u n)
  | 0 => preservesFilt_zero FA FA
  | n + 1 => preservesFilt_add (preservesFilt_id FA) (preservesFilt_comp hu (preservesFilt_geomSum hu n))

/-- Composition d'un morphisme preservant la filtration a gauche avec un morphisme abaissant de k. -/
theorem preserves_comp_lowers {A B C : AbGrp}
    {FA : Filtration A} {FB : Filtration B} {FC : Filtration C}
    {k : Nat} {u : AddHom B C} {v : AddHom A B}
    (hu : PreservesFilt FB FC u) (hv : LowersFilt FA FB k v) :
    LowersFilt FA FC k (comp u v) := by
  intro p x hx
  have hp := hv p x hx
  split at hp
  · next hkp =>
    simp only [hkp, ↓reduceIte]
    exact hu (p - k) (v.fn x) hp
  · next hkp =>
    simp only [hkp, ↓reduceIte]
    change u.fn (v.fn x) = C.zero
    rw [hp, u.map_zero]

/-- Composition d'un morphisme abaissant de k a gauche avec un morphisme preservant la filtration. -/
theorem lowers_comp_preserves {A B C : AbGrp}
    {FA : Filtration A} {FB : Filtration B} {FC : Filtration C}
    {k : Nat} {u : AddHom B C} {v : AddHom A B}
    (hu : LowersFilt FB FC k u) (hv : PreservesFilt FA FB v) :
    LowersFilt FA FC k (comp u v) := by
  intro p x hx
  exact hu p (v.fn x) (hv p x hx)

/-- Composition de deux morphismes abaissant la filtration de k₁ et k₂ : abaisse de k₁ + k₂ ! -/
theorem lowers_comp_lowers {A B C : AbGrp}
    {FA : Filtration A} {FB : Filtration B} {FC : Filtration C}
    {k₁ k₂ : Nat} {u : AddHom B C} {v : AddHom A B}
    (hu : LowersFilt FB FC k₁ u) (hv : LowersFilt FA FB k₂ v) :
    LowersFilt FA FC (k₁ + k₂) (comp u v) := by
  intro p x hx
  have hvx := hv p x hx
  by_cases h12 : k₁ + k₂ ≤ p
  · simp only [h12, ↓reduceIte]
    have h2 : k₂ ≤ p := Nat.le_trans (Nat.le_add_left k₂ k₁) h12
    simp only [h2, ↓reduceIte] at hvx
    have h1 : k₁ ≤ p - k₂ := by omega
    have hux := hu (p - k₂) (v.fn x) hvx
    simp only [h1, ↓reduceIte] at hux
    have hsub : p - k₂ - k₁ = p - (k₁ + k₂) := by omega
    rw [hsub] at hux
    exact hux
  · simp only [h12, ↓reduceIte]
    by_cases h2 : k₂ ≤ p
    · simp only [h2, ↓reduceIte] at hvx
      have h1 : ¬ (k₁ ≤ p - k₂) := by omega
      have hux := hu (p - k₂) (v.fn x) hvx
      simp only [h1, ↓reduceIte] at hux
      exact hux
    · simp only [h2, ↓reduceIte] at hvx
      change u.fn (v.fn x) = C.zero
      rw [hvx, u.map_zero]

/-- Puissance n-ieme d'un endomorphisme abaissant la filtration de 1 : abaisse de n ! -/
theorem lowers_powEnd_one {A : AbGrp} {FA : Filtration A} {u : AddHom A A}
    (hu : LowersFilt FA FA 1 u) : ∀ n, LowersFilt FA FA n (powEnd u n)
  | 0 => lowersFilt_zero_iff.mpr (preservesFilt_id FA)
  | n + 1 => by
    have h := lowers_comp_lowers hu (lowers_powEnd_one hu n)
    have heq : 1 + n = n + 1 := Nat.add_comm 1 n
    rw [heq] at h
    exact h

/-! ### 2. Theoreme du Lemme de Perturbation Basique Filtre (Filtered BPL) -/

/-- Une reduction algebrique filtree (R, F_C, F_Chat) ou d, d_hat, f, g, h preservent la filtration. -/
structure FilteredReduction {C C_hat : AbGrp} (R : AlgReduction C C_hat) where
  FC    : Filtration C
  FChat : Filtration C_hat
  d_filt     : PreservesFilt FC FC R.d
  d_hat_filt : PreservesFilt FChat FChat R.d_hat
  f_filt     : PreservesFilt FC FChat R.f
  g_filt     : PreservesFilt FChat FC R.g
  h_filt     : PreservesFilt FC FC R.h

/-- Perturbation filtree d'ordre ≥ r₀ (typiquement r₀ = 1) sur une reduction filtree. -/
structure FilteredPerturbation {C C_hat : AbGrp} {R : AlgReduction C C_hat}
    (FR : FilteredReduction R) (P : NilpotentPerturbation R) (r₀ : Nat) where
  δ_lowers : LowersFilt FR.FC FR.FC r₀ P.δ

namespace FilteredPerturbation

theorem δ_preserves {C C_hat : AbGrp} {R : AlgReduction C C_hat}
    {FR : FilteredReduction R} {P : NilpotentPerturbation R} {r₀ : Nat}
    (FP : FilteredPerturbation FR P r₀) :
    PreservesFilt FR.FC FR.FC P.δ :=
  lowersFilt_implies_preserves FP.δ_lowers

theorem S₁_preserves {C C_hat : AbGrp} {R : AlgReduction C C_hat}
    {FR : FilteredReduction R} {P : NilpotentPerturbation R} {r₀ : Nat}
    (FP : FilteredPerturbation FR P r₀) :
    PreservesFilt FR.FC FR.FC P.S₁ :=
  preservesFilt_geomSum (preservesFilt_neg (preservesFilt_comp FP.δ_preserves FR.h_filt)) P.N

theorem S₂_preserves {C C_hat : AbGrp} {R : AlgReduction C C_hat}
    {FR : FilteredReduction R} {P : NilpotentPerturbation R} {r₀ : Nat}
    (FP : FilteredPerturbation FR P r₀) :
    PreservesFilt FR.FC FR.FC P.S₂ :=
  preservesFilt_geomSum (preservesFilt_neg (preservesFilt_comp FR.h_filt FP.δ_preserves)) (P.N + 1)

/-- L'operateur somme Φ = S₁ ∘ δ abaisse la filtration d'au moins r₀ ! -/
theorem phi_lowers {C C_hat : AbGrp} {R : AlgReduction C C_hat}
    {FR : FilteredReduction R} {P : NilpotentPerturbation R} {r₀ : Nat}
    (FP : FilteredPerturbation FR P r₀) :
    LowersFilt FR.FC FR.FC r₀ P.phi :=
  preserves_comp_lowers FP.S₁_preserves FP.δ_lowers

/--
  La correction de differentielle `δ_hat = f ∘ Φ ∘ g` induite par le BPL
  abaisse la filtration d'au moins `r₀` : elle encode exactement les differentielles
  superieures `d_{r₀}, d_{r₀+1}, ...` de la suite spectrale !
-/
theorem diff_correction_lowers {C C_hat : AbGrp} {R : AlgReduction C C_hat}
    {FR : FilteredReduction R} {P : NilpotentPerturbation R} {r₀ : Nat}
    (FP : FilteredPerturbation FR P r₀) :
    LowersFilt FR.FChat FR.FChat r₀ (comp R.f (comp P.phi R.g)) :=
  preserves_comp_lowers FR.f_filt (lowers_comp_preserves FP.phi_lowers FR.g_filt)

/--
  THEOREME DU BPL FILTRE :
  La reduction perturbee `P.bpl_reduction` reste une reduction filtree
  pour LES MEMES filtrations `(FR.FC, FR.FChat)` !
-/
def filtered_bpl {C C_hat : AbGrp} {R : AlgReduction C C_hat}
    (FR : FilteredReduction R) (P : NilpotentPerturbation R) {r₀ : Nat}
    (FP : FilteredPerturbation FR P r₀) :
    FilteredReduction P.bpl_reduction where
  FC := FR.FC
  FChat := FR.FChat
  d_filt := preservesFilt_add FR.d_filt FP.δ_preserves
  d_hat_filt := preservesFilt_add FR.d_hat_filt (lowersFilt_implies_preserves FP.diff_correction_lowers)
  f_filt := preservesFilt_comp FR.f_filt FP.S₁_preserves
  g_filt := preservesFilt_comp FP.S₂_preserves FR.g_filt
  h_filt := preservesFilt_comp FR.h_filt FP.S₁_preserves

/--
  Formule d'ordre k de la serie de perturbation BPL :
  si δ abaisse la filtration de 1, le k-ieme terme `f ∘ (-δ h)^k ∘ δ ∘ g`
  abaisse la filtration d'au moins `k + 1` (il contribue uniquement aux pages `r ≥ k + 1` !).
-/
theorem bpl_term_lowers {C C_hat : AbGrp} {R : AlgReduction C C_hat}
    {FR : FilteredReduction R} {P : NilpotentPerturbation R}
    (FP : FilteredPerturbation FR P 1) (k : Nat) :
    LowersFilt FR.FChat FR.FChat (k + 1)
      (comp R.f (comp (powEnd (negHom (comp P.δ R.h)) k) (comp P.δ R.g))) := by
  have hneg : LowersFilt FR.FC FR.FC 1 (negHom (comp P.δ R.h)) := by
    intro p x hx
    have h := lowers_comp_preserves FP.δ_lowers FR.h_filt p x hx
    split at h
    · next h1p =>
      simp only [h1p, ↓reduceIte]
      exact FR.FC.neg (p - 1) h
    · next h1p =>
      simp only [h1p, ↓reduceIte]
      change C.neg ((comp P.δ R.h).fn x) = C.zero
      rw [h, C.neg_zero]
  have hpow := lowers_powEnd_one hneg k
  have hδg := lowers_comp_preserves FP.δ_lowers FR.g_filt
  exact preserves_comp_lowers FR.f_filt (lowers_comp_lowers hpow hδg)

end FilteredPerturbation

/-! ### 3. Monade indexee de suites spectrales `SpecSeqM` (via `MonadStack.lean`) -/

/-- Provenance certifiee d'une differentielle d_r dans une suite spectrale generale. -/
inductive SpecDiffSource where
  | filteredBPL (page : Nat) (pertTerms : Nat)
  | zigZagWitness (page p q : Nat)
  | exactCouple (page : Nat)
  | algebraicOracle (name : String) (page : Nat)
  deriving Repr, DecidableEq

/-- Temoin d'une differentielle `d_r : E_r^{p,q} → E_r^{p-r, q+r-1}`. -/
structure SpecDiffWitness where
  page    : Nat
  srcP    : Nat
  srcQ    : Nat
  source  : SpecDiffSource
  nonzero : Bool
  deriving Repr, DecidableEq

/-- Obstruction lors de la determination d'une differentielle d_r (indetermination ou budget). -/
inductive SpecObstruction where
  | fuelExhausted (page : Nat)
  | undeterminedDiff (page p q : Nat) (reason : String)
  | invalidZigZag (page p q : Nat)
  deriving Repr, DecidableEq

/-- Etat d'une suite spectrale a la page `r` (parametre par l'indice de page `r : Nat`). -/
structure SpectralPageState (r : Nat) where
  stabBound   : Calculation
  dimsSummary : List (Nat × Nat × Nat)  -- liste de (p, q, rang/dim de E_r^{p,q})
  collapsed   : Bool

/--
  Monade indexee de suite spectrale `SpecSeqM : IndexedMonad Nat` :
  obtenue EN UNE LIGNE par composition modulaire de `IxStateT` et `FullStackM`
  (Beck + Writer quantitatif + Trace de temoins + Except Obstruction + Reader Fuel).
  ZERO loi de monade redemontree a la main !
-/
def SpecSeqM : IndexedMonad Nat :=
  IxStateT SpectralPageState (FullStackM SpecDiffWitness SpecObstruction)

/-- Transition typée de la page `r` a la page `r + 1` avec mise a jour de `homCalc` et trace. -/
def advancePage (r : Nat) (nextDims : List (Nat × Nat × Nat))
    (witnesses : List SpecDiffWitness) (isCollapsed : Bool)
    (snfCalls elemOps : Nat) : SpecSeqM.F r (r + 1) Unit :=
  fun st fuel =>
    if fuel = 0 then
      (Except.error (SpecObstruction.fuelExhausted r), (Calculation.bot, OracleCost.zero))
    else
      let nextBound := Calculation.homCalc st.stabBound st.stabBound st.stabBound
      let nextState : SpectralPageState (r + 1) :=
        { stabBound := nextBound
          dimsSummary := nextDims
          collapsed := isCollapsed }
      let stepCost : OracleCost := ⟨snfCalls, elemOps⟩
      (Except.ok (((), nextState), witnesses), (nextBound, stepCost))

/--
  Theoreme de coherence de la stabilisation :
  l'evolution de `stabBound` dans `advancePage` coincide exactement avec `Calculation.pageIter`
  et donc preserve `β` invariant sur tout nombre `R` de pages (`pageIter_beta`).
-/
theorem advancePage_stab_matches_pageIter (r : Nat) (σ₀ : Calculation)
    (st : SpectralPageState r) (h : st.stabBound = Calculation.pageIter σ₀ r) :
    Calculation.homCalc st.stabBound st.stabBound st.stabBound =
    Calculation.pageIter σ₀ (r + 1) := by
  rw [h]
  rfl

/-! ### 4. Verificateur noyau pur (`decide`) de temoins zig-zag sur un complexe filtre fini -/

/-- Generateur d'un complexe filtre fini libre sur ℤ, muni de son bidegre `(p, q)`. -/
structure FiltGen where
  p : Nat  -- degre filtrant
  q : Nat  -- degre complementaire (degre total n = p + q)
  deriving Repr, DecidableEq

/-- Complexe filtre fini libre sur ℤ : generateurs + matrice differentielle sparse (row, col, coeff). -/
structure FiniteFilteredComplex where
  gens  : List FiltGen
  diff  : List (Nat × Nat × Int)  -- (i, j, c) signifie c * e_i apparait dans d(e_j)
  deriving Repr, DecidableEq

/-- Evaluation sparse de `d(v)` pour un vecteur dense `v : List Int` (longueur = gens.length). -/
def evalSparseDiff (n : Nat) (diff : List (Nat × Nat × Int)) (v : List Int) : List Int :=
  (List.range n).map fun i =>
    diff.foldl (fun acc entry =>
      if entry.1 == i then
        acc + entry.2.2 * (v.getD entry.2.1 0)
      else
        acc) 0

/-- Verifie purement que tous les coefficients de `d` abaissent ou preservent `p` et baissent `p+q` de 1. -/
def checkFilteredDiff (C : FiniteFilteredComplex) : Bool :=
  C.diff.all fun (i, j, c) =>
    if c == 0 then true
    else
      match C.gens[i]?, C.gens[j]? with
      | some gi, some gj =>
        gi.p ≤ gj.p && (gi.p + gi.q + 1 == gj.p + gj.q)
      | _, _ => false

/-- Vecteur de base `e_j` en dimension `n`. -/
def basisVec (n j : Nat) : List Int :=
  (List.range n).map fun i => if i == j then 1 else 0

/-- Verifie purement `d² = 0` sur tous les generateurs de base. -/
def checkDSquaredZero (C : FiniteFilteredComplex) : Bool :=
  let n := C.gens.length
  (List.range n).all fun j =>
    let dj := evalSparseDiff n C.diff (basisVec n j)
    let ddj := evalSparseDiff n C.diff dj
    ddj.all (· == 0)

/-- Teste si une chaine `v` appartient a `F_p` (tous les coefficients de filtration > p sont nuls). -/
def inFiltration (C : FiniteFilteredComplex) (p : Nat) (v : List Int) : Bool :=
  (List.range C.gens.length).all fun i =>
    match C.gens[i]? with
    | some g => if g.p > p then v.getD i 0 == 0 else true
    | none => true

/-- Projection d'une chaine `v ∈ F_p` sur le gradue associe `gr_p = F_p / F_{p-1}`. -/
def projGr (C : FiniteFilteredComplex) (p : Nat) (v : List Int) : List Int :=
  (List.range C.gens.length).map fun i =>
    match C.gens[i]? with
    | some g => if g.p == p then v.getD i 0 else 0
    | none => 0

/--
  Temoin zig-zag explicite d'une differentielle `d_r([x]) = [y]` en filtration `p` :
  une chaine `z ∈ F_p` telle que :
  1. `projGr p z = x` (z releve x modulo F_{p-1}),
  2. `d(z) ∈ F_{p - r}` (annulation exacte de tous les termes de filtration > p - r),
  3. `projGr (p - r) (d z) = y` (partie principale de d(z) dans gr_{p-r}).
-/
structure ZigZagCert where
  page : Nat      -- r ≥ 1
  p    : Nat      -- degre filtrant source (avec r ≤ p)
  x    : List Int -- representant dans gr_p
  y    : List Int -- image attendue dans gr_{p - r}
  z    : List Int -- releve zig-zag explicite dans F_p
  deriving Repr, DecidableEq

/-- Verificateur booleen pur (`decide`) d'un certificat zig-zag de differentielle `d_r([x]) = [y]`. -/
def verifyZigZag (C : FiniteFilteredComplex) (cert : ZigZagCert) : Bool :=
  let n := C.gens.length
  let dz := evalSparseDiff n C.diff cert.z
  checkFilteredDiff C &&
  checkDSquaredZero C &&
  (cert.page ≥ 1) &&
  (cert.page ≤ cert.p) &&
  (cert.z.length == n) &&
  inFiltration C cert.p cert.z &&
  (projGr C cert.p cert.z == cert.x) &&
  inFiltration C (cert.p - cert.page) dz &&
  (projGr C (cert.p - cert.page) dz == cert.y)

/--
  THEOREME DE CORRECTION DU VERIFICATEUR ZIG-ZAG :
  Si `verifyZigZag C cert = true`, alors :
  1. `(C, d)` est un complexe filtre valide (`d² = 0`, `d(F_p) ⊆ F_p`),
  2. `cert.z ∈ Z_p^r = {z ∈ F_p | d(z) ∈ F_{p-r}}`,
  3. `projGr p z = x` et `projGr (p-r) (d z) = y`, ce qui prouve `d_r([x]) = [y]` dans `E_r(C)`.
-/
theorem zigzag_witness_sound (C : FiniteFilteredComplex) (cert : ZigZagCert)
    (h : verifyZigZag C cert = true) :
    checkFilteredDiff C = true ∧
    checkDSquaredZero C = true ∧
    inFiltration C cert.p cert.z = true ∧
    projGr C cert.p cert.z = cert.x ∧
    inFiltration C (cert.p - cert.page) (evalSparseDiff C.gens.length C.diff cert.z) = true ∧
    projGr C (cert.p - cert.page) (evalSparseDiff C.gens.length C.diff cert.z) = cert.y := by
  unfold verifyZigZag at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, _⟩, _⟩, _⟩, h6⟩, h7⟩, h8⟩, h9⟩
  exact ⟨h1, h2, h6, h7, h8, h9⟩

/-! ### 5. Premiers certificats noyau pur (`decide`) : transgressions d_2 et d_3 -/

/--
  Modele de Serre minimal de la fibration de Hopf `S¹ → S³ → S²` :
  E_1 = C_*(S²) ⊗ C_*(S¹) avec generateurs :
  - e_0 : (p=0, q=0)  [1]
  - e_1 : (p=0, q=1)  [u_1, fibre S¹]
  - e_2 : (p=2, q=0)  [x_2, base S²]
  - e_3 : (p=2, q=1)  [x_2 ⊗ u_1, classe fondamentale S³]
  La transgression d_2(x_2) = u_1 tue e_1 et e_2, laissant H_*(S³) = ℤ[0] ⊕ ℤ[3].
-/
def hopfS1S3S2 : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨0, 1⟩, ⟨2, 0⟩, ⟨2, 1⟩]
    diff := [(1, 2, 1)] }

def hopfS1S3S2_d2_cert : ZigZagCert :=
  { page := 2
    p := 2
    x := [0, 0, 1, 0]
    y := [0, 1, 0, 0]
    z := [0, 0, 1, 0] }

theorem cert_hopf_d2 : verifyZigZag hopfS1S3S2 hopfS1S3S2_d2_cert = true := by
  decide

/--
  Modele filtre non trivial avec zig-zag authentique (d_1 ≠ 0 compensé pour atteindre d_3 !) :
  Complexe a 6 generateurs ou `x = e_5` de bidegre `(3, 0)` a un bord `d_1` non nul en filtration 2
  annule par un terme correctif `z_corr = -e_3` de filtration 2, devoilant une transgression `d_3`
  non nulle vers `e_1` de bidegre `(0, 2)` :
  - e_0 : (0, 0)
  - e_1 : (0, 2)  [cible de d_3]
  - e_2 : (1, 1)  [intermediaire]
  - e_3 : (2, 1)  [correctif zig-zag de filtration 2]
  - e_4 : (2, 0)  [cible de d_1(e_5) et d_0(e_3)]
  - e_5 : (3, 0)  [source de d_3]
  Differentielle :
    d(e_5) = e_4 + e_2      (saut 1 + saut 2)
    d(e_3) = e_4 + e_2 - e_1 (saut 0 + saut 1 + saut 2)
    d(e_4) = 0, d(e_2) = 0, d(e_1) = 0, d(e_0) = 0.
  On a d² = 0, et pour z = e_5 - e_3 ∈ F_3 :
    projGr 3 z = e_5, et d(z) = (e_4 + e_2) - (e_4 + e_2 - e_1) = e_1 ∈ F_0 !
  Donc d_3([e_5]) = [e_1] par zig-zag authentique !
-/
def zigZagD3Model : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨0, 2⟩, ⟨1, 1⟩, ⟨2, 1⟩, ⟨2, 0⟩, ⟨3, 0⟩]
    diff := [(4, 5, 1), (2, 5, 1), (4, 3, 1), (2, 3, 1), (1, 3, -1)] }

def zigZagD3_cert : ZigZagCert :=
  { page := 3
    p := 3
    x := [0, 0, 0, 0, 0, 1]
    y := [0, 1, 0, 0, 0, 0]
    z := [0, 0, 0, -1, 0, 1] }

theorem cert_zigzag_d3 : verifyZigZag zigZagD3Model zigZagD3_cert = true := by
  decide

end EffectiveHomology.FilteredSpectral
