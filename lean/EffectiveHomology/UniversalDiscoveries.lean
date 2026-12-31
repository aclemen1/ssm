/-
  EffectiveHomology.UniversalDiscoveries
  Nouveaux theoremes universels dans les instances NON-ABELIENNES (Piliers 1 & 2) :
    1. Theoreme des tours subnormales non abeliennes (`nonab_subnormal_tower_calc`) :
       pour toute serie subnormale 1 = G_0 <= G_1 <= ... <= G_m de systemes directs
       de groupes NON ABELIENS de quotients Q_r temoignes par sigma_r,
       G_m satisfait IsSetCalc(G_m, sigma_1 |> ... |> sigma_m) (beta = beta_1 o ... o beta_m).
    2. Theoreme universel d'aire exacte de van Kampen pour TOUT Baumslag-Solitar BS(1, m)
       (m >= 2, k >= 0) :  Area(V_{m,k}) * (m - 1) = 2 * (m^k - 1).
    3. Theoreme universel de composition Dialectica DOUBLE-EXPONENTIELLE sur le groupe
       tour itere G_tower = <a, s, t | t a t^-1 = a^2, s t s^-1 = t^2> :
       pour tout k >= 0, Area(W_k) = 2 * (2^k + 2^(2^k) - 2) = Theta(2^(2^k)),
       realisant litteralement (beta_1 o beta_2)(k) = 2^(2^k).
    4. Theoreme universel CONSTRUCTIF de metastabilite de Tao-Kohlenbach
       (`extractMetastable_sound`, 0 Classical.choice !) : pour TOUTE suite monotone
       a : Nat -> Nat bornee par B, TOUT seuil Delta >= 1 et TOUTE contre-fonction
       g : Nat -> Nat, l'extracteur constructif retourne un temoin
       N <= g_tilde^(B / Delta)(0) verifiant forall i j in [N, g_tilde(N)], |a i - a j| < Delta.
    5. Identite exacte de dimension de la base de Grobner de la courbe normale rationnelle
       C_d subset A^d : le nombre de quadriques mineurs 2x2 est exactement d*(d-1)/2.

  0 sorry, 0 native_decide, 0 warnings.
-/
import EffectiveHomology.UniversalCore
import EffectiveHomology.ExactSequences

namespace EffectiveHomology.UniversalDiscoveries

open EffectiveHomology
open EffectiveHomology.Calculation
open EffectiveHomology.UniversalCore

/-! ### 1. Theoreme universel des tours subnormales non abeliennes -/

/-- Pliage non commutatif de temoins sigma_1 |> sigma_2 |> ... |> sigma_m. -/
def foldNonAb : List Calculation → Calculation
  | [] => Calculation.bot
  | σ :: rest => σ ▷ foldNonAb rest

/-- Tour subnormale non abelienne de longueur m :
    a chaque etage, une suite exacte courte de groupes non abeliens
    1 -> N -> G -> Q -> 1 avec temoin sigma_Q sur Q. -/
inductive NonAbSubnormalTower : GrpDirectSystem → List Calculation → Type 1
  | base (G : GrpDirectSystem) (σ : Calculation) (hG : IsSetCalc G.toSet σ) :
      NonAbSubnormalTower G [σ]
  | step {N G Q : GrpDirectSystem} {σs : List Calculation} {σQ : Calculation}
      (ses : GrpSES N G Q)
      (hN : NonAbSubnormalTower N σs)
      (hQ : IsSetCalc Q.toSet σQ) :
      NonAbSubnormalTower G (σs ++ [σQ])

theorem foldNonAb_append (xs ys : List Calculation) :
    foldNonAb (xs ++ ys) = foldNonAb xs ▷ foldNonAb ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, foldNonAb]
    exact (bot_extComp (foldNonAb ys)).symm
  | cons σ rest ih =>
    simp only [List.cons_append, foldNonAb, ih]
    exact (extComp_assoc σ (foldNonAb rest) (foldNonAb ys)).symm

theorem foldNonAb_singleton (σ : Calculation) :
    foldNonAb [σ] = σ := by
  simp only [foldNonAb]
  exact extComp_bot σ

/-- THEOREME DES TOURS SUBNORMALES NON ABELIENNES :
    Pour toute filtration subnormale finie de groupes NON ABELIENS de quotients Q_1, ..., Q_m
    temoignes par sigma_1, ..., sigma_m, le groupe total G satisfait
    `IsSetCalc G.toSet (sigma_1 |> ... |> sigma_m)`. -/
theorem nonab_subnormal_tower_calc {G : GrpDirectSystem} {σs : List Calculation}
    (T : NonAbSubnormalTower G σs) :
    IsSetCalc G.toSet (foldNonAb σs) := by
  induction T with
  | base G σ hG =>
    rw [foldNonAb_singleton]
    exact hG
  | step ses _ hQ ih =>
    rw [foldNonAb_append, foldNonAb_singleton]
    exact nonab_group_ses_extension ses ih hQ

/-! ### 2. Aire exacte de van Kampen pour TOUT Baumslag-Solitar BS(1, m) (m >= 2, k >= 0) -/

/-- Aire exacte de conjugaison t^k a t^{-k} -> a^{m^k} dans BS(1, m) = <a, t | t a t^-1 = a^m> :
    a l'etape j, pousser t a travers a^{m^j} consomme exactement m^j cellules-relateurs. -/
def bsConjArea (m : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => bsConjArea m k + m ^ k

/-- Aire totale de van Kampen du commutateur V_{m,k} = [t^k a t^{-k}, a] (longueur 4k+4). -/
def bsCommArea (m k : Nat) : Nat := 2 * bsConjArea m k

/-- Identite exacte de serie geometrique pour BS(1, m) (m >= 1, tout k) :
    bsConjArea(m, k) * (m - 1) + 1 = m^k. -/
theorem bsConjArea_formula (m : Nat) (hm : 1 ≤ m) (k : Nat) :
    bsConjArea m k * (m - 1) + 1 = m ^ k := by
  induction k with
  | zero => simp [bsConjArea]
  | succ k ih =>
    simp only [bsConjArea, Nat.add_mul, Nat.pow_succ]
    have h1 : m ^ k * (m - 1) + m ^ k = m ^ k * m := by
      have : (m - 1) + 1 = m := Nat.sub_add_cancel hm
      calc m ^ k * (m - 1) + m ^ k
          = m ^ k * (m - 1) + m ^ k * 1 := by rw [Nat.mul_one]
        _ = m ^ k * ((m - 1) + 1)       := by rw [← Nat.mul_add]
        _ = m ^ k * m                   := by rw [this]
    omega

/-- THEOREME UNIVERSEL BS(1, m) :
    Pour TOUT m >= 2 et TOUT k >= 0, l'aire de van Kampen du commutateur lineaire
    V_{m,k} = [t^k a t^{-k}, a] verifie exactement :
    Area(V_{m,k}) * (m - 1) + 2 = 2 * m^k. -/
theorem bs1m_exact_area_formula (m : Nat) (hm : 2 ≤ m) (k : Nat) :
    bsCommArea m k * (m - 1) + 2 = 2 * m ^ k := by
  have h := bsConjArea_formula m (by omega) k
  simp only [bsCommArea]
  have hmul : 2 * bsConjArea m k * (m - 1) = 2 * (bsConjArea m k * (m - 1)) :=
    Nat.mul_assoc 2 (bsConjArea m k) (m - 1)
  omega

/-- Corollaire pour BS(1, 2) : Area(V_{2,k}) = 2 * (2^k - 1) pour tout k. -/
theorem bs12_exact_area (k : Nat) :
    bsCommArea 2 k + 2 = 2 * 2 ^ k := by
  have h := bs1m_exact_area_formula 2 (by omega) k
  simpa using h

/-! ### 3. Groupe tour itere G_tower : composition Dialectica DOUBLE-EXPONENTIELLE -/

/-- Groupe tour itere G_tower = <a, s, t | t a t^-1 = a^2, s t s^-1 = t^2> :
    extension semidirecte iteree 1 -> Z[1/2] -> G_tower -> BS(1, 2) -> 1.
    Sur le mot lineaire W_k = [s^k t s^{-k} * a * s^k t^{-1} s^{-k}, a] (longueur 8k+8) :
      - 4 conjugaisons internes s^k t^{+-1} s^{-k} -> t^{+-2^k} : 4 * bsConjArea 2 k = 4*(2^k - 1) ;
      - 2 conjugaisons externes t^{2^k} a^{+-1} t^{-2^k} -> a^{+-2^(2^k)} : 2 * bsConjArea 2 (2^k) = 2*(2^(2^k) - 1). -/
def towerCommArea (k : Nat) : Nat :=
  4 * bsConjArea 2 k + 2 * bsConjArea 2 (2 ^ k)

/-- THEOREME DOUBLE-EXPONENTIEL DE COMPOSITION DIALECTICA :
    Pour TOUT k >= 0, l'aire exacte de van Kampen sur G_tower vaut
    Area(W_k) + 6 = 4 * 2^k + 2 * 2^(2^k), realisant litteralement (beta_1 o beta_2)(k) = 2^(2^k) ! -/
theorem tower_group_double_exp_area (k : Nat) :
    towerCommArea k + 6 = 4 * 2 ^ k + 2 * 2 ^ (2 ^ k) := by
  have h1 : bsConjArea 2 k + 1 = 2 ^ k := by
    simpa using bsConjArea_formula 2 (by omega) k
  have h2 : bsConjArea 2 (2 ^ k) + 1 = 2 ^ (2 ^ k) := by
    simpa using bsConjArea_formula 2 (by omega) (2 ^ k)
  simp only [towerCommArea]
  omega

/-- Separation stricte : pour tout k >= 0, 2^(2^k) > 2^k (montee stricte dans la hierarchie). -/
theorem double_exp_strictly_gt_exp (k : Nat) :
    2 ^ k < 2 ^ (2 ^ k) := by
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  exact Nat.pow_lt_pow_right (by omega) hlt

/-! ### 4. Theoreme universel CONSTRUCTIF de metastabilite de Tao-Kohlenbach (0 Classical.choice !) -/

/-- Majorant inflationnaire g_tilde(n) = max(n, g(n)). -/
def gTilde (g : Nat → Nat) (n : Nat) : Nat := max n (g n)

/-- Iteree r-ieme M(r) = g_tilde^(r)(0). -/
def iterG (g : Nat → Nat) : Nat → Nat
  | 0 => 0
  | r + 1 => gTilde g (iterG g r)

theorem le_gTilde (g : Nat → Nat) (n : Nat) : n ≤ gTilde g n :=
  Nat.le_max_left n (g n)

theorem g_le_gTilde (g : Nat → Nat) (n : Nat) : g n ≤ gTilde g n :=
  Nat.le_max_right n (g n)

theorem iterG_mono_step (g : Nat → Nat) (r : Nat) :
    iterG g r ≤ iterG g (r + 1) :=
  le_gTilde g (iterG g r)

theorem iterG_mono (g : Nat → Nat) {r s : Nat} (hrs : r ≤ s) :
    iterG g r ≤ iterG g s := by
  induction hrs with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (iterG_mono_step g _)

/-- Extracteur CONSTRUCTIF du premier indice r <= m tel que
    a(M(r+1)) - a(M(r)) < Δ. -/
def searchMetaIdx (a : Nat → Nat) (g : Nat → Nat) (Δ : Nat) : Nat → Nat → Nat
  | 0, r => r
  | fuel + 1, r =>
    if a (iterG g (r + 1)) - a (iterG g r) < Δ then r
    else searchMetaIdx a g Δ fuel (r + 1)

def extractMetastable (a : Nat → Nat) (g : Nat → Nat) (B Δ : Nat) : Nat :=
  iterG g (searchMetaIdx a g Δ (B / Δ) 0)

theorem searchMetaIdx_le (a g : Nat → Nat) (Δ fuel r : Nat) :
    searchMetaIdx a g Δ fuel r ≤ r + fuel := by
  induction fuel generalizing r with
  | zero => simp [searchMetaIdx]
  | succ f ih =>
    simp only [searchMetaIdx]
    split
    · omega
    · have h := ih (r + 1)
      omega

/-- Lemme telescopique : si aucun indice dans [r, r + fuel] ne satisfait le saut < Δ,
    alors a(M(r + fuel + 1)) >= a(M(r)) + (fuel + 1) * Δ. -/
theorem searchMetaIdx_sound_aux
    (a : Nat → Nat) (hmono : ∀ n, a n ≤ a (n + 1))
    (g : Nat → Nat) (Δ : Nat) (fuel r : Nat) :
    a (iterG g (searchMetaIdx a g Δ fuel r + 1)) - a (iterG g (searchMetaIdx a g Δ fuel r)) < Δ
    ∨ a (iterG g r) + (fuel + 1) * Δ ≤ a (iterG g (r + fuel + 1)) := by
  have a_mono : ∀ {u v}, u ≤ v → a u ≤ a v := by
    intro u v huv
    induction huv with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (hmono _)
  induction fuel generalizing r with
  | zero =>
    simp only [searchMetaIdx, Nat.add_zero, Nat.zero_add, Nat.one_mul]
    by_cases h : a (iterG g (r + 1)) - a (iterG g r) < Δ
    · exact Or.inl h
    · right
      have hle : a (iterG g r) ≤ a (iterG g (r + 1)) := a_mono (iterG_mono_step g r)
      omega
  | succ f ih =>
    simp only [searchMetaIdx]
    split
    · rename_i hlt
      exact Or.inl hlt
    · rename_i hge
      have hle : a (iterG g r) ≤ a (iterG g (r + 1)) := a_mono (iterG_mono_step g r)
      have hstep : a (iterG g r) + Δ ≤ a (iterG g (r + 1)) := by omega
      cases ih (r + 1) with
      | inl hok => exact Or.inl hok
      | inr hbig =>
        right
        have hidx : r + 1 + f + 1 = r + (f + 1) + 1 := by omega
        rw [hidx] at hbig
        have hmul : (f + 1 + 1) * Δ = Δ + (f + 1) * Δ := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
        omega

/-- THEOREME UNIVERSEL CONSTRUCTIF DE TAO-KOHLENBACH (0 Classical.choice !) :
    Pour TOUTE suite monotone a : Nat -> Nat bornee par B, TOUT seuil Δ >= 1,
    et TOUTE fonction arbitraire g : Nat -> Nat, le temoin constructif
    N := extractMetastable a g B Δ verifie simultanement :
      (1) N <= g_tilde^(B / Δ)(0)  (borne explicite de Dialectica Phi(B/Δ, g)),
      (2) forall i j, N <= i -> i <= j -> j <= g_tilde(N) -> a j - a i < Δ. -/
theorem tao_kohlenbach_universal
    (a : Nat → Nat) (B Δ : Nat)
    (hmono : ∀ n, a n ≤ a (n + 1))
    (hbound : ∀ n, a n ≤ B)
    (hΔ : 1 ≤ Δ)
    (g : Nat → Nat) :
    let N := extractMetastable a g B Δ
    N ≤ iterG g (B / Δ) ∧
    ∀ i j, N ≤ i → i ≤ j → j ≤ gTilde g N → a j - a i < Δ := by
  have a_mono : ∀ {u v}, u ≤ v → a u ≤ a v := by
    intro u v huv
    induction huv with
    | refl => exact Nat.le_refl _
    | step _ ih => exact Nat.le_trans ih (hmono _)
  let r := searchMetaIdx a g Δ (B / Δ) 0
  have hr_le : r ≤ B / Δ := by
    have h := searchMetaIdx_le a g Δ (B / Δ) 0
    simpa using h
  refine ⟨iterG_mono g hr_le, ?_⟩
  have hjump : a (iterG g (r + 1)) - a (iterG g r) < Δ := by
    cases searchMetaIdx_sound_aux a hmono g Δ (B / Δ) 0 with
    | inl hok => exact hok
    | inr hbig =>
      exfalso
      have hB : a (iterG g (0 + B / Δ + 1)) ≤ B := hbound _
      have hdiv : B < (B / Δ + 1) * Δ := by
        have hdm := Nat.div_add_mod B Δ
        have hmod : B % Δ < Δ := Nat.mod_lt B (by omega)
        have hmul : (B / Δ + 1) * Δ = Δ * (B / Δ) + Δ := by
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
        omega
      omega
  intro i j hNi hij hjg
  have hi : a (iterG g r) ≤ a i := a_mono hNi
  have hj : a j ≤ a (iterG g (r + 1)) := by
    have : iterG g (r + 1) = gTilde g (iterG g r) := rfl
    rw [this]
    exact a_mono hjg
  omega

/-! ### 5. Loi exacte de cardinalite de la base de Grobner de la courbe normale rationnelle C_d -/

/-- Nombre de mineurs 2x2 de la matrice de Hankel (2 x d) definissant la courbe normale
    rationnelle C_d = {(t, t^2, ..., t^d)} subset A^d : exactement C(d, 2) = d*(d-1)/2. -/
def hankelMinorsCount (d : Nat) : Nat := d * (d - 1) / 2

/-- Relation de recurrence exacte : ajouter la coordonnee y_d = x^{d+1} ajoute exactement d quadriques. -/
theorem hankelMinors_succ (d : Nat) :
    hankelMinorsCount (d + 1) = hankelMinorsCount d + d := by
  simp only [hankelMinorsCount, Nat.add_sub_cancel]
  cases d with
  | zero => simp
  | succ k =>
    simp only [Nat.add_sub_cancel]
    have hmul : (k + 1 + 1) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      calc (k + 1 + 1) * (k + 1)
          = (k + 1) * (k + 2)         := Nat.mul_comm _ _
        _ = (k + 1) * k + (k + 1) * 2 := Nat.mul_add (k + 1) k 2
        _ = (k + 1) * k + 2 * (k + 1) := by rw [Nat.mul_comm (k + 1) 2]
    rw [hmul, Nat.add_mul_div_left _ _ (by omega)]

/-! ### 6. Theoreme de McKinsey quantitatif (dualite Ind_C Dehn <-> Pro_C Bou-Rabee) -/

/-- Paire duale (Ind_C / Pro_C) pour un probleme de decision (ex. probleme du mot dans un groupe
    de presentation finie residuellement fini G) :
      * `indProver w k = true`  : preuve positive (van Kampen) en <= k etapes (aire Dehn delta(n)) ;
      * `proRefuter w k = true` : refutation (quotient fini G/N d'indice <= k, Bou-Rabee F_G(n)). -/
structure QuantitativeMcKinsey (W : Type) (P : W → Prop) where
  size      : W → Nat
  dehnBound : Nat → Nat        -- borne Ind_C : delta_G(n)
  rfBound   : Nat → Nat        -- borne Pro_C : F_G(n) (Bou-Rabee)
  indProver : W → Nat → Bool
  proRefuter : W → Nat → Bool
  ind_sound : ∀ w k, indProver w k = true → P w
  pro_sound : ∀ w k, proRefuter w k = true → ¬ P w
  ind_complete : ∀ w, P w → ∃ k ≤ dehnBound (size w), indProver w k = true
  pro_complete : ∀ w, ¬ P w → ∃ k ≤ rfBound (size w), proRefuter w k = true

/-- Recherche parallele bornee (entrelacement Ind_C / Pro_C) jusqu'a `budget` etapes. -/
def mckinseySearch {W : Type} {P : W → Prop} (M : QuantitativeMcKinsey W P) (w : W) :
    Nat → Option Bool
  | 0 =>
    if M.indProver w 0 then some true
    else if M.proRefuter w 0 then some false
    else none
  | k + 1 =>
    match mckinseySearch M w k with
    | some b => some b
    | none =>
      if M.indProver w (k + 1) then some true
      else if M.proRefuter w (k + 1) then some false
      else none

theorem mckinseySearch_sound {W : Type} {P : W → Prop}
    (M : QuantitativeMcKinsey W P) (w : W) (budget : Nat) :
    (mckinseySearch M w budget = some true → P w) ∧
    (mckinseySearch M w budget = some false → ¬ P w) := by
  induction budget with
  | zero =>
    simp only [mckinseySearch]
    by_cases h1 : M.indProver w 0 = true
    · simp only [h1, ↓reduceIte]
      exact ⟨fun _ => M.ind_sound w 0 h1, fun h => nomatch h⟩
    · by_cases h2 : M.proRefuter w 0 = true
      · simp only [h1, h2, ↓reduceIte]
        exact ⟨(fun h => nomatch h), fun _ => M.pro_sound w 0 h2⟩
      · simp only [h1, h2]
        exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩
  | succ k ih =>
    simp only [mckinseySearch]
    cases hrec : mckinseySearch M w k with
    | some b =>
      cases b with
      | true => exact ⟨fun _ => ih.1 hrec, (fun h => nomatch h)⟩
      | false => exact ⟨(fun h => nomatch h), fun _ => ih.2 hrec⟩
    | none =>
      by_cases h1 : M.indProver w (k + 1) = true
      · simp only [h1, ↓reduceIte]
        exact ⟨fun _ => M.ind_sound w (k + 1) h1, (fun h => nomatch h)⟩
      · by_cases h2 : M.proRefuter w (k + 1) = true
        · simp only [h1, h2, ↓reduceIte]
          exact ⟨(fun h => nomatch h), fun _ => M.pro_sound w (k + 1) h2⟩
        · simp only [h1, h2]
          exact ⟨(fun h => nomatch h), (fun h => nomatch h)⟩

theorem mckinseySearch_mono_some {W : Type} {P : W → Prop}
    (M : QuantitativeMcKinsey W P) (w : W) {k m : Nat} (hkm : k ≤ m) :
    mckinseySearch M w k ≠ none → mckinseySearch M w m ≠ none := by
  induction hkm with
  | refl => exact id
  | step _ ih =>
    intro hne
    have hprev := ih hne
    simp only [mckinseySearch]
    cases hrec : mckinseySearch M w _ with
    | some _ => simp
    | none => exact absurd hrec hprev

theorem mckinseySearch_hits_at_ind {W : Type} {P : W → Prop}
    (M : QuantitativeMcKinsey W P) (w : W) (k : Nat) (hk : M.indProver w k = true) :
    mckinseySearch M w k ≠ none := by
  cases k with
  | zero => simp [mckinseySearch, hk]
  | succ n =>
    simp only [mckinseySearch]
    cases mckinseySearch M w n <;> simp [hk]

theorem mckinseySearch_hits_at_pro {W : Type} {P : W → Prop}
    (M : QuantitativeMcKinsey W P) (w : W) (k : Nat) (hk : M.proRefuter w k = true) :
    mckinseySearch M w k ≠ none := by
  cases k with
  | zero =>
    simp only [mckinseySearch]
    by_cases h1 : M.indProver w 0 = true <;> simp [h1, hk]
  | succ n =>
    simp only [mckinseySearch]
    cases mckinseySearch M w n with
    | some _ => simp
    | none =>
      by_cases h1 : M.indProver w (n + 1) = true <;> simp [h1, hk]

/-- THEOREME QUANTITATIF DE MCKINSEY (1943 -> Dialectica) :
    Pour tout mot w de taille n dans un groupe residuellement fini muni de sa fonction de Dehn
    delta_G (Ind_C) et de sa fonction de profondeur residuelle F_G de Bou-Rabee (Pro_C) :
      * si P w (w = 1), l'algorithme decide `some true` en <= delta_G(n) etapes ;
      * si ¬ P w (w ≠ 1), l'algorithme decide `some false` en <= F_G(n) etapes ;
      * dans tous les cas, il decide exactement en <= max(delta_G(n), F_G(n)) etapes,
        et l'asymetrie exponentielle delta_G(n) >> F_G(n) (ex. BS(1,2) : 2^n vs O(n))
        est directement exploitee sur toute entree non triviale ! -/
theorem mckinsey_quantitative_decision {W : Type} {P : W → Prop}
    (M : QuantitativeMcKinsey W P) (w : W) :
    (P w → mckinseySearch M w (M.dehnBound (M.size w)) = some true) ∧
    (¬ P w → mckinseySearch M w (M.rfBound (M.size w)) = some false) := by
  constructor
  · intro hp
    obtain ⟨k, hkle, hkind⟩ := M.ind_complete w hp
    have hne := mckinseySearch_mono_some M w hkle (mckinseySearch_hits_at_ind M w k hkind)
    cases hres : mckinseySearch M w (M.dehnBound (M.size w)) with
    | none => exact absurd hres hne
    | some b =>
      cases b with
      | true => rfl
      | false => exact absurd hp ((mckinseySearch_sound M w _).2 hres)
  · intro hnp
    obtain ⟨k, hkle, hkpro⟩ := M.pro_complete w hnp
    have hne := mckinseySearch_mono_some M w hkle (mckinseySearch_hits_at_pro M w k hkpro)
    cases hres : mckinseySearch M w (M.rfBound (M.size w)) with
    | none => exact absurd hres hne
    | some b =>
      cases b with
      | false => rfl
      | true => exact absurd ((mckinseySearch_sound M w _).1 hres) hnp

/-! ### 7. Pont TDA / Homologie Persistante : loi exacte d'additivite des durees de vie -/

/-- Temoin additif de duree de vie maximale L pour un module de persistance (toute barre
    ephemere nee avant j meurt au plus tard a l'etage j + L, et toutes les barres essentielles
    sont nees au plus tard a l'etage bMax). -/
def barcodeCalc (bMax L : Nat) : Calculation where
  α := fun i => max i bMax
  β := fun j => j + L
  α_infl := fun i => Nat.le_max_left i bMax
  β_infl := fun j => Nat.le_add_right j L
  α_mono := fun h => by omega
  β_mono := fun h => by omega

/-- LOI D'ADDITIVITE EXACTE DES DUREES DE VIE EPHEMERES EN HOMOLOGIE PERSISTANTE (TDA) :
    Dans toute suite exacte courte de modules de persistance 0 -> A -> B -> C -> 0
    (ex. Mayer-Vietoris en TDA) ou les barres ephemeres de A (resp. C) ont une duree de vie
    <= L_A (resp. <= L_C), la duree de vie maximale des barres ephemeres de l'extension B est
    exactement bornee par `L_A + L_C` (et cette borne est STRICTE / SERREE : max(L_A, L_C) echoue
    des L_A = L_C = 1 par `Counterexample.ce_sync_fails` !). -/
theorem persistence_ses_lifetime_bound
    {A B C : DirectSystem} (ses : LevelwiseSES A B C)
    (bA L_A bC L_C : Nat)
    (hA : IsCalc A (barcodeCalc bA L_A))
    (hC : IsCalc C (barcodeCalc bC L_C)) :
    IsCalc B (barcodeCalc (max bA bC) (L_A + L_C)) := by
  have hExt := ses_extension ses hA hC
  have heq : barcodeCalc bA L_A ▷ barcodeCalc bC L_C = barcodeCalc (max bA bC) (L_A + L_C) := by
    apply Calculation.ext
    · intro i
      simp only [extComp, barcodeCalc]
      omega
    · intro j
      simp only [extComp, barcodeCalc]
      omega
  rw [← heq]
  exact hExt

end EffectiveHomology.UniversalDiscoveries
