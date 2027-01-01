/-
  EffectiveHomology.ProMittagLeffler
  Dual quantitatif Pro_C(Omega) de Ind_C(Omega) :
  1. Systemes inverses `InverseSystem` dans (Omega^op)^N (tours de Postnikov, tours d'Adams,
     completions p-adiques) et morphismes `InvSysHom`
  2. Condition de Mittag-Leffler quantitative `IsMLCalc P σ` : stabilisation explicite des
     images im(π_{j,k}) pour k ≥ β(j)
  3. Theoreme de la loi non commutative DUALE pour une suite exacte courte 0 → A → B → C → 0
     de systemes inverses (`ml_ses_extension`) : β_B = β_C ∘ β_A (ordre inverse de Ind_C(Omega) !)
  4. Theoreme fondamental (`ml_implies_lim1_zero`) : tout systeme inverse admettant un temoin
     de Mittag-Leffler quantitatif σ ∈ C verifie lim^1(P) = 0, avec releve explicite !

  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.DirectSystem
import EffectiveHomology.Calculation

namespace EffectiveHomology.ProMittagLeffler

open EffectiveHomology
open EffectiveHomology.Calculation

/-! ### 1. Systemes inverses dans (Ω^op)^ℕ (Pro_C(Ω)) -/

/-- Systeme inverse P_0 ← P_1 ← P_2 ← ... de groupes abeliens (ex. tour de Postnikov ou d'Adams). -/
structure InverseSystem where
  obj  : Nat → AbGrp
  proj : (n : Nat) → AddHom (obj (n + 1)) (obj n)

namespace InverseSystem

/-- Morphisme identite sur un AbGrp. -/
private def idAddHom (G : AbGrp) : AddHom G G where
  fn := id
  map_zero := rfl
  map_add := fun _ _ => rfl

/-- Morphisme de transition compose π_{j, k} : P_k → P_j pour j ≤ k. -/
def πTo (P : InverseSystem) (j : Nat) : (k : Nat) → j ≤ k → AddHom (P.obj k) (P.obj j)
  | 0, h =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    hj ▸ idAddHom (P.obj 0)
  | m + 1, h =>
    if hjm : j ≤ m then
      AddHom.comp (P.πTo j m hjm) (P.proj m)
    else
      have hj : j = m + 1 := by omega
      hj ▸ idAddHom (P.obj (m + 1))

theorem πTo_refl (P : InverseSystem) (j : Nat) (x : (P.obj j).carrier) :
    (P.πTo j j (Nat.le_refl j)).fn x = x := by
  cases j with
  | zero => rfl
  | succ m =>
    have hnot : ¬ (m + 1 ≤ m) := by omega
    simp [πTo, hnot, idAddHom]

theorem πTo_succ (P : InverseSystem) {j m : Nat} (h : j ≤ m) (x : (P.obj (m + 1)).carrier) :
    (P.πTo j (m + 1) (Nat.le_succ_of_le h)).fn x = (P.πTo j m h).fn ((P.proj m).fn x) := by
  simp [πTo, h, AddHom.comp]

theorem πTo_step (P : InverseSystem) (j : Nat) (x : (P.obj (j + 1)).carrier) :
    (P.πTo j (j + 1) (Nat.le_succ j)).fn x = (P.proj j).fn x := by
  rw [P.πTo_succ (Nat.le_refl j), P.πTo_refl]

theorem πTo_comp (P : InverseSystem) {i j k : Nat} (hij : i ≤ j) (hjk : j ≤ k)
    (x : (P.obj k).carrier) :
    (P.πTo i j hij).fn ((P.πTo j k hjk).fn x) = (P.πTo i k (Nat.le_trans hij hjk)).fn x := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj
    have hi : i = 0 := Nat.eq_zero_of_le_zero hij
    subst hi
    rw [P.πTo_refl, P.πTo_refl]
  | succ m ih =>
    by_cases hjm : j ≤ m
    · rw [P.πTo_succ hjm, ih hjm ((P.proj m).fn x), P.πTo_succ (Nat.le_trans hij hjm)]
    · have hj : j = m + 1 := by omega
      subst hj
      rw [P.πTo_refl]

theorem πTo_map_zero (P : InverseSystem) {j k : Nat} (h : j ≤ k) :
    (P.πTo j k h).fn (P.obj k).zero = (P.obj j).zero :=
  (P.πTo j k h).map_zero

theorem πTo_map_add (P : InverseSystem) {j k : Nat} (h : j ≤ k) (x y : (P.obj k).carrier) :
    (P.πTo j k h).fn ((P.obj k).add x y) =
      (P.obj j).add ((P.πTo j k h).fn x) ((P.πTo j k h).fn y) :=
  (P.πTo j k h).map_add x y

theorem πTo_map_sub (P : InverseSystem) {j k : Nat} (h : j ≤ k) (x y : (P.obj k).carrier) :
    (P.πTo j k h).fn ((P.obj k).sub x y) =
      (P.obj j).sub ((P.πTo j k h).fn x) ((P.πTo j k h).fn y) :=
  (P.πTo j k h).map_sub x y

end InverseSystem

/-- Morphisme de systemes inverses f : P → Q dans (Ω^op)^ℕ. -/
structure InvSysHom (P Q : InverseSystem) where
  at_  : (n : Nat) → AddHom (P.obj n) (Q.obj n)
  comm : ∀ n (x : (P.obj (n + 1)).carrier),
           (at_ n).fn ((P.proj n).fn x) = (Q.proj n).fn ((at_ (n + 1)).fn x)

theorem InvSysHom.comm_πTo {P Q : InverseSystem} (f : InvSysHom P Q)
    {j k : Nat} (h : j ≤ k) (x : (P.obj k).carrier) :
    (f.at_ j).fn ((P.πTo j k h).fn x) = (Q.πTo j k h).fn ((f.at_ k).fn x) := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    rw [P.πTo_refl, Q.πTo_refl]
  | succ m ih =>
    by_cases hjm : j ≤ m
    · rw [P.πTo_succ hjm, Q.πTo_succ hjm, ih hjm, f.comm]
    · have hj : j = m + 1 := by omega
      subst hj
      rw [P.πTo_refl, Q.πTo_refl]

/-! ### 2. Condition de Mittag-Leffler quantitative `IsMLCalc` -/

/--
  Temoin de Mittag-Leffler quantitatif `IsMLCalc P σ` :
  pour tout `j`, des que `k ≥ σ.β j` et `m ≥ k`, les images `im(π_{j,k})` et `im(π_{j,m})`
  coincident : tout element atteignable depuis le niveau `k` se releve jusqu'au niveau `m`.
-/
structure IsMLCalc (P : InverseSystem) (σ : Calculation) : Prop where
  ml_stab : ∀ (j k m : Nat) (hjk : j ≤ k) (hkm : k ≤ m),
    σ.β j ≤ k →
    ∀ (x : (P.obj k).carrier),
      ∃ (y : (P.obj m).carrier),
        (P.πTo j m (Nat.le_trans hjk hkm)).fn y = (P.πTo j k hjk).fn x

/-- Affaiblissement monotone : si σ₁ ≤ σ₂, tout temoin ML pour σ₁ est valide pour σ₂. -/
theorem IsMLCalc.weaken {P : InverseSystem} {σ₁ σ₂ : Calculation}
    (h : σ₁ ≤ σ₂) (hML : IsMLCalc P σ₁) : IsMLCalc P σ₂ where
  ml_stab := fun j k m hjk hkm hk x =>
    hML.ml_stab j k m hjk hkm (Nat.le_trans (h.2 j) hk) x

/-! ### 3. Loi non commutative DUALE pour les extensions dans Pro_C(Ω) -/

/-- Suite exacte courte niveau par niveau 0 → A → B → C → 0 de systemes inverses. -/
structure InvShortExact (A B C : InverseSystem) where
  i       : InvSysHom A B
  p       : InvSysHom B C
  i_inj   : ∀ n {x y}, (i.at_ n).fn x = (i.at_ n).fn y → x = y
  p_surj  : ∀ n (c : (C.obj n).carrier), ∃ b, (p.at_ n).fn b = c
  exact   : ∀ n (b : (B.obj n).carrier),
              (p.at_ n).fn b = (C.obj n).zero ↔ ∃ a, (i.at_ n).fn a = b

/--
  THEOREME DE DUALITE NON COMMUTATIVE DANS Pro_C(Ω) :
  Pour une suite exacte courte 0 → A → B → C → 0 de systemes inverses,
  si A satisfait ML avec σ_A et C satisfait ML avec σ_C, alors B satisfait ML
  avec le produit INVERSE `σ_C ▷ σ_A` (c'est-a-dire `β_B = β_C ∘ β_A`,
  exact dual de `β_B = β_A ∘ β_C` dans `Ind_C(Ω)`) !
-/
theorem ml_ses_extension {A B C : InverseSystem} (ses : InvShortExact A B C)
    {σA σC : Calculation} (hA : IsMLCalc A σA) (hC : IsMLCalc C σC) :
    IsMLCalc B (σC ▷ σA) where
  ml_stab := by
    intro j k m hjk hkm hk b_k
    let j' := σA.β j
    have hjj' : j ≤ j' := σA.β_infl j
    have hj'k : j' ≤ k := Nat.le_trans (σC.β_infl j') hk
    have hj'm : j' ≤ m := Nat.le_trans hj'k hkm
    -- Etape 1 : ML de C au niveau j' = β_A(j), puisque k ≥ β_C(j')
    obtain ⟨c_m, hcm⟩ := hC.ml_stab j' k m hj'k hkm hk ((ses.p.at_ k).fn b_k)
    -- Etape 2 : relever c_m a b_m ∈ B_m
    obtain ⟨b_m, hbm⟩ := ses.p_surj m c_m
    -- Etape 3 : la difference au niveau j' est dans ker(p_{j'}) = im(i_{j'})
    let diffB := (B.obj j').sub ((B.πTo j' k hj'k).fn b_k) ((B.πTo j' m hj'm).fn b_m)
    have hker : (ses.p.at_ j').fn diffB = (C.obj j').zero := by
      change (ses.p.at_ j').fn ((B.obj j').sub ((B.πTo j' k hj'k).fn b_k) ((B.πTo j' m hj'm).fn b_m)) = _
      rw [(ses.p.at_ j').map_sub, ses.p.comm_πTo hj'k, ses.p.comm_πTo hj'm, hbm, hcm,
          (C.obj j').sub_self]
    obtain ⟨a_j', haj'⟩ := (ses.exact j' diffB).mp hker
    -- Etape 4 : ML de A au niveau j, puisque j' = β_A(j) ≤ m
    obtain ⟨a_m, ham⟩ := hA.ml_stab j j' m hjj' hj'm (Nat.le_refl j') a_j'
    -- Etape 5 : corriger b_m par i_m(a_m)
    refine ⟨(B.obj m).add b_m ((ses.i.at_ m).fn a_m), ?_⟩
    rw [B.πTo_map_add (Nat.le_trans hjk hkm), ← ses.i.comm_πTo (Nat.le_trans hjk hkm), ham]
    rw [ses.i.comm_πTo hjj', haj']
    change (B.obj j).add ((B.πTo j m (Nat.le_trans hjk hkm)).fn b_m)
             ((B.πTo j j' hjj').fn ((B.obj j').sub ((B.πTo j' k hj'k).fn b_k)
                                                   ((B.πTo j' m hj'm).fn b_m))) = _
    rw [B.πTo_map_sub hjj', B.πTo_comp hjj' hj'k, B.πTo_comp hjj' hj'm]
    let u := (B.πTo j m (Nat.le_trans hjk hkm)).fn b_m
    let v := (B.πTo j k hjk).fn b_k
    change (B.obj j).add u ((B.obj j).add v ((B.obj j).neg u)) = v
    rw [(B.obj j).add_comm v ((B.obj j).neg u), ← (B.obj j).add_assoc,
        (B.obj j).add_neg, (B.obj j).zero_add]

/-! ### 4. Theoreme fondamental : Mittag-Leffler quantitatif ⟹ lim¹(P) = 0 -/

/-- Somme finie ∑_{t=0}^{len-1} π_{n, n+t}(b_{n+t}) dans P_n. -/
def tailSum (P : InverseSystem) (b : (n : Nat) → (P.obj n).carrier) (n : Nat) :
    (len : Nat) → (P.obj n).carrier
  | 0 => (P.obj n).zero
  | len + 1 =>
    (P.obj n).add
      (tailSum P b n len)
      ((P.πTo n (n + len) (Nat.le_add_right n len)).fn (b (n + len)))

/-- Somme decalee ∑_{t=0}^{len-1} π_{n, start+t}(b_{start+t}) dans P_n (pour n ≤ start). -/
def rangeSum (P : InverseSystem) (b : (n : Nat) → (P.obj n).carrier)
    (n start : Nat) (hns : n ≤ start) : (len : Nat) → (P.obj n).carrier
  | 0 => (P.obj n).zero
  | len + 1 =>
    (P.obj n).add
      (rangeSum P b n start hns len)
      ((P.πTo n (start + len) (Nat.le_trans hns (Nat.le_add_right start len))).fn (b (start + len)))

theorem rangeSum_in_image (P : InverseSystem) (b : (n : Nat) → (P.obj n).carrier)
    (n start : Nat) (hns : n ≤ start) (len : Nat) :
    ∃ (u : (P.obj start).carrier),
      (P.πTo n start hns).fn u = rangeSum P b n start hns len := by
  induction len with
  | zero =>
    exact ⟨(P.obj start).zero, P.πTo_map_zero hns⟩
  | succ l ih =>
    obtain ⟨u, hu⟩ := ih
    let term := (P.πTo start (start + l) (Nat.le_add_right start l)).fn (b (start + l))
    refine ⟨(P.obj start).add u term, ?_⟩
    rw [P.πTo_map_add hns, hu, P.πTo_comp hns (Nat.le_add_right start l)]
    rfl

private theorem ab_neg_neg (G : AbGrp) (x : G.carrier) : G.neg (G.neg x) = x := by
  have h1 : G.add (G.neg (G.neg x)) (G.add (G.neg x) x) = G.add (G.neg (G.neg x)) G.zero := by
    rw [G.add_comm (G.neg x) x, G.add_neg]
  rw [G.add_zero, ← G.add_assoc, G.add_comm (G.neg (G.neg x)) (G.neg x), G.add_neg, G.zero_add] at h1
  exact h1.symm

private theorem πTo_b_congr (P : InverseSystem) (b : (n : Nat) → (P.obj n).carrier)
    {n k₁ k₂ : Nat} (hk : k₁ = k₂) (h₁ : n ≤ k₁) (h₂ : n ≤ k₂) :
    (P.πTo n k₁ h₁).fn (b k₁) = (P.πTo n k₂ h₂).fn (b k₂) := by
  subst hk; rfl

private theorem rangeSum_start_congr (P : InverseSystem) (b : (n : Nat) → (P.obj n).carrier)
    {n s₁ s₂ : Nat} (hs : s₁ = s₂) (h₁ : n ≤ s₁) (h₂ : n ≤ s₂) (len : Nat) :
    rangeSum P b n s₁ h₁ len = rangeSum P b n s₂ h₂ len := by
  subst hs; rfl

theorem rangeSum_split (P : InverseSystem) (b : (n : Nat) → (P.obj n).carrier)
    (n start : Nat) (hns : n ≤ start) (a c : Nat) :
    rangeSum P b n start hns (a + c) =
      (P.obj n).add
        (rangeSum P b n start hns a)
        (rangeSum P b n (start + a) (Nat.le_trans hns (Nat.le_add_right start a)) c) := by
  induction c with
  | zero =>
    simp [rangeSum, (P.obj n).add_zero]
  | succ l ih =>
    have hadd : a + (l + 1) = (a + l) + 1 := by omega
    rw [hadd]
    change (P.obj n).add (rangeSum P b n start hns (a + l)) _ =
           (P.obj n).add (rangeSum P b n start hns a)
             ((P.obj n).add (rangeSum P b n (start + a) _ l) _)
    rw [ih, (P.obj n).add_assoc]
    congr 1
    congr 1
    exact πTo_b_congr P b (by omega) _ _

theorem rangeSum_succ_left (P : InverseSystem) (b : (n : Nat) → (P.obj n).carrier)
    (n : Nat) (len : Nat) :
    rangeSum P b n n (Nat.le_refl n) (len + 1) =
      (P.obj n).add (b n)
        ((P.proj n).fn (rangeSum P b (n + 1) (n + 1) (Nat.le_refl (n + 1)) len)) := by
  induction len with
  | zero =>
    simp [rangeSum, P.πTo_refl, (P.obj n).zero_add, (P.obj n).add_zero, (P.proj n).map_zero]
  | succ l ih =>
    change (P.obj n).add (rangeSum P b n n (Nat.le_refl n) (l + 1)) _ =
           (P.obj n).add (b n) ((P.proj n).fn ((P.obj (n + 1)).add (rangeSum P b (n + 1) (n + 1) _ l) _))
    rw [ih, (P.proj n).map_add, (P.obj n).add_assoc]
    congr 1
    congr 1
    have hstep := P.πTo_comp (Nat.le_succ n) (Nat.le_add_right (n + 1) l) (b (n + 1 + l))
    rw [P.πTo_step] at hstep
    rw [hstep]
    exact πTo_b_congr P b (by omega) _ _

/-- Suite strictement croissante de seuils ML : k_0 = β(0), k_{n+1} = max(k_n + 1, β(n+1)). -/
def mlThresh (σ : Calculation) : Nat → Nat
  | 0 => σ.β 0
  | n + 1 => max (mlThresh σ n + 1) (σ.β (n + 1))

theorem mlThresh_ge_beta (σ : Calculation) (n : Nat) : σ.β n ≤ mlThresh σ n := by
  cases n with
  | zero => exact Nat.le_refl _
  | succ m => exact Nat.le_max_right _ _

theorem mlThresh_ge_self (σ : Calculation) (n : Nat) : n ≤ mlThresh σ n :=
  Nat.le_trans (σ.β_infl n) (mlThresh_ge_beta σ n)

theorem mlThresh_lt_succ (σ : Calculation) (n : Nat) : mlThresh σ n < mlThresh σ (n + 1) :=
  Nat.lt_of_lt_of_le (Nat.lt_succ_self (mlThresh σ n)) (Nat.le_max_left _ _)

/--
  Theoreme : `lim¹(P) = 0` pour tout systeme inverse muni d'un temoin ML quantitatif σ ∈ C.
  Explicitement : pour toute suite `b : ∀ n, P_n`, il existe `x : ∀ n, P_n` telle que
    `x_n - π_{n, n+1}(x_{n+1}) = b_n` pour tout `n ∈ ℕ` !
-/
theorem ml_implies_lim1_zero (P : InverseSystem) {σ : Calculation} (hML : IsMLCalc P σ)
    (b : (n : Nat) → (P.obj n).carrier) :
    ∃ (x : (n : Nat) → (P.obj n).carrier),
      ∀ n, (P.obj n).sub (x n) ((P.proj n).fn (x (n + 1))) = b n := by
  let K := mlThresh σ
  -- s_n = ∑_{r=n}^{K(n)-1} π_{n,r}(b_r) ∈ P_n
  let s : (n : Nat) → (P.obj n).carrier := fun n =>
    rangeSum P b n n (Nat.le_refl n) (K n - n)
  -- w_n = ∑_{r=K(n)}^{K(n+1)-1} π_{n,r}(b_r) ∈ im(π_{n, K(n)}) ⊆ P_n
  have hw_in_I : ∀ n, ∃ u : (P.obj (K n)).carrier,
      (P.πTo n (K n) (mlThresh_ge_self σ n)).fn u =
        rangeSum P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n) := fun n =>
    rangeSum_in_image P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n)
  -- Identite cle : s_n - π(s_{n+1}) = b_n - w_n  (i.e. (s_n - π(s_{n+1})) + w_n = b_n)
  have hs_id : ∀ n,
      (P.obj n).add ((P.obj n).sub (s n) ((P.proj n).fn (s (n + 1))))
                    (rangeSum P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n)) = b n := by
    intro n
    have hKn : n ≤ K n := mlThresh_ge_self σ n
    have hKlt : K n < K (n + 1) := mlThresh_lt_succ σ n
    have hlen : K (n + 1) - n = (K n - n) + (K (n + 1) - K n) := by omega
    have hlen2 : K (n + 1) - n = (K (n + 1) - (n + 1)) + 1 := by omega
    have hsplit := rangeSum_split P b n n (Nat.le_refl n) (K n - n) (K (n + 1) - K n)
    have heqStart : n + (K n - n) = K n := by omega
    have hleft := rangeSum_succ_left P b n (K (n + 1) - (n + 1))
    rw [← hlen2, hlen] at hleft
    -- hleft : rangeSum n n ((K n - n) + (K(n+1) - K n)) = b n + proj (s (n+1))
    -- hsplit : rangeSum n n ((K n - n) + (K(n+1) - K n)) = s n + rangeSum n (n + (K n - n)) (K(n+1) - K n)
    have htot : (P.obj n).add (s n) (rangeSum P b n (K n) hKn (K (n + 1) - K n)) =
                (P.obj n).add (b n) ((P.proj n).fn (s (n + 1))) := by
      have hsub : rangeSum P b n (n + (K n - n)) (Nat.le_trans (Nat.le_refl n) (Nat.le_add_right n (K n - n))) (K (n + 1) - K n) =
                  rangeSum P b n (K n) hKn (K (n + 1) - K n) :=
        rangeSum_start_congr P b heqStart _ _ _
      rw [hsub] at hsplit
      rw [← hsplit, hleft]
    let sn := s n
    let psn := (P.proj n).fn (s (n + 1))
    let wn := rangeSum P b n (K n) hKn (K (n + 1) - K n)
    change (P.obj n).add ((P.obj n).add sn ((P.obj n).neg psn)) wn = b n
    rw [(P.obj n).add_assoc, (P.obj n).add_comm ((P.obj n).neg psn) wn,
        ← (P.obj n).add_assoc, htot, (P.obj n).add_assoc, (P.obj n).add_neg, (P.obj n).add_zero]
  -- Construction recursive de y_n ∈ I_n = im(π_{n, K(n)}) telle que y_n - π(y_{n+1}) = w_n
  have hstep_lift : ∀ n (y_n : (P.obj n).carrier),
      (∃ u : (P.obj (K n)).carrier, (P.πTo n (K n) (mlThresh_ge_self σ n)).fn u = y_n) →
      ∃ (y_next : (P.obj (n + 1)).carrier),
        (∃ v : (P.obj (K (n + 1))).carrier,
          (P.πTo (n + 1) (K (n + 1)) (mlThresh_ge_self σ (n + 1))).fn v = y_next) ∧
        (P.obj n).sub y_n ((P.proj n).fn y_next) =
          rangeSum P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n) := by
    intro n y_n ⟨uy, huy⟩
    obtain ⟨uw, huw⟩ := hw_in_I n
    -- y_n - w_n = π_{n, K(n)}(uy - uw) ∈ I_n
    have hKn_le : K n ≤ K (n + 1) := Nat.le_of_lt (mlThresh_lt_succ σ n)
    -- Par ML au niveau n (car K(n) ≥ β(n)), on releve (uy - uw) de K(n) a K(n+1) !
    obtain ⟨v, hv⟩ := hML.ml_stab n (K n) (K (n + 1))
      (mlThresh_ge_self σ n) hKn_le (mlThresh_ge_beta σ n) ((P.obj (K n)).sub uy uw)
    let y_next := (P.πTo (n + 1) (K (n + 1)) (mlThresh_ge_self σ (n + 1))).fn v
    refine ⟨y_next, ⟨v, rfl⟩, ?_⟩
    have hproj : (P.proj n).fn y_next =
        (P.obj n).sub y_n (rangeSum P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n)) := by
      have hc := P.πTo_comp (Nat.le_succ n) (mlThresh_ge_self σ (n + 1)) v
      rw [P.πTo_step] at hc
      change (P.proj n).fn ((P.πTo (n + 1) (K (n + 1)) (mlThresh_ge_self σ (n + 1))).fn v) = _
      rw [hc]
      have hv' : (P.πTo n (K (n + 1)) (Nat.le_trans (Nat.le_succ n) (mlThresh_ge_self σ (n + 1)))).fn v =
                 (P.πTo n (K n) (mlThresh_ge_self σ n)).fn ((P.obj (K n)).sub uy uw) := hv
      rw [hv', P.πTo_map_sub (mlThresh_ge_self σ n), huy, huw]
    rw [hproj]
    let wn := rangeSum P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n)
    change (P.obj n).add y_n ((P.obj n).neg ((P.obj n).add y_n ((P.obj n).neg wn))) = wn
    rw [(P.obj n).neg_add_dist, ab_neg_neg (P.obj n) wn, ← (P.obj n).add_assoc,
        (P.obj n).add_neg, (P.obj n).zero_add]
  -- Choix recursif de la suite (y_n, preuve y_n ∈ I_n)
  let YPair (n : Nat) := { y : (P.obj n).carrier //
    ∃ u : (P.obj (K n)).carrier, (P.πTo n (K n) (mlThresh_ge_self σ n)).fn u = y }
  let buildY : (n : Nat) → YPair n := fun n =>
    Nat.rec
      ⟨(P.obj 0).zero, ⟨(P.obj (K 0)).zero, P.πTo_map_zero (mlThresh_ge_self σ 0)⟩⟩
      (fun m cur =>
        let h := Classical.choose (hstep_lift m cur.1 cur.2)
        let hspec := Classical.choose_spec (hstep_lift m cur.1 cur.2)
        ⟨h, hspec.1⟩)
      n
  have hy_eq : ∀ n,
      (P.obj n).sub (buildY n).1 ((P.proj n).fn (buildY (n + 1)).1) =
        rangeSum P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n) := by
    intro n
    exact (Classical.choose_spec (hstep_lift n (buildY n).1 (buildY n).2)).2
  -- Solution finale : x_n = s_n + y_n !
  refine ⟨fun n => (P.obj n).add (s n) (buildY n).1, ?_⟩
  intro n
  rw [(P.proj n).map_add]
  let sn := s n
  let yn := (buildY n).1
  let psn := (P.proj n).fn (s (n + 1))
  let pyn := (P.proj n).fn (buildY (n + 1)).1
  change (P.obj n).add ((P.obj n).add sn yn) ((P.obj n).neg ((P.obj n).add psn pyn)) = b n
  rw [(P.obj n).neg_add_dist]
  have hrearr :
      (P.obj n).add ((P.obj n).add sn yn) ((P.obj n).add ((P.obj n).neg psn) ((P.obj n).neg pyn)) =
      (P.obj n).add ((P.obj n).add sn ((P.obj n).neg psn)) ((P.obj n).add yn ((P.obj n).neg pyn)) := by
    rw [(P.obj n).add_assoc sn yn, ← (P.obj n).add_assoc yn ((P.obj n).neg psn),
        (P.obj n).add_comm yn ((P.obj n).neg psn), (P.obj n).add_assoc ((P.obj n).neg psn) yn,
        ← (P.obj n).add_assoc sn ((P.obj n).neg psn)]
  rw [hrearr]
  change (P.obj n).add ((P.obj n).sub (s n) ((P.proj n).fn (s (n + 1))))
                       ((P.obj n).sub (buildY n).1 ((P.proj n).fn (buildY (n + 1)).1)) = b n
  rw [hy_eq n]
  exact hs_id n

/-! ### 5. Fully Constructive (ZERO `Classical.choice`) `lim¹ = 0` with Effective Lifting -/

/--
  An effective Mittag-Leffler lifting operator on an abelian inverse system `P`
  (computable on finite/CAP abelian groups by SNF/linear search, ZERO `Classical.choice`).
-/
structure EffectiveAbML (P : InverseSystem) (σ : Calculation) where
  lift : ∀ (j k m : Nat), j ≤ k → k ≤ m → σ.β j ≤ k → (P.obj k).carrier → (P.obj m).carrier
  lift_spec : ∀ (j k m : Nat) (hjk : j ≤ k) (hkm : k ≤ m) (hβ : σ.β j ≤ k) (x : (P.obj k).carrier),
    (P.πTo j m (Nat.le_trans hjk hkm)).fn (lift j k m hjk hkm hβ x) = (P.πTo j k hjk).fn x

private theorem rangeSum_piTo_explicit (P : InverseSystem) (b : (n : Nat) → (P.obj n).carrier)
    (n start : Nat) (hns : n ≤ start) (len : Nat) :
    (P.πTo n start hns).fn (rangeSum P b start start (Nat.le_refl start) len) =
      rangeSum P b n start hns len := by
  induction len with
  | zero => exact P.πTo_map_zero hns
  | succ l ih =>
    change (P.πTo n start hns).fn
      ((P.obj start).add (rangeSum P b start start (Nat.le_refl start) l)
        ((P.πTo start (start + l) (Nat.le_add_right start l)).fn (b (start + l)))) = _
    rw [P.πTo_map_add hns, ih, P.πTo_comp hns (Nat.le_add_right start l)]
    rfl

/--
  FULLY CONSTRUCTIVE `lim¹(P) = 0` (`ml_lim1_zero_dec`, ZERO `Classical.choice`!):
  Given an effective lifting operator `eML` on `P`, for every right-hand side `b`,
  we explicitly compute a solution `x : ∀ n, (P.obj n).carrier` with
  `x n - π_n(x (n+1)) = b n` for ALL `n ∈ ℕ`, without invoking `Classical.choice`!
-/
theorem ml_lim1_zero_dec {P : InverseSystem} {σ : Calculation}
    (eML : EffectiveAbML P σ) (b : ∀ n, (P.obj n).carrier) :
    ∃ x : ∀ n, (P.obj n).carrier,
      ∀ n, (P.obj n).sub (x n) ((P.proj n).fn (x (n + 1))) = b n := by
  let K := mlThresh σ
  let s : ∀ n, (P.obj n).carrier := fun n =>
    rangeSum P b n n (Nat.le_refl n) (K n - n)
  let uw : ∀ n, (P.obj (K n)).carrier := fun n =>
    rangeSum P b (K n) (K n) (Nat.le_refl (K n)) (K (n + 1) - K n)
  have huw : ∀ n, (P.πTo n (K n) (mlThresh_ge_self σ n)).fn (uw n) =
      rangeSum P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n) := fun n =>
    rangeSum_piTo_explicit P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n)
  have hs_id : ∀ n,
      (P.obj n).add ((P.obj n).sub (s n) ((P.proj n).fn (s (n + 1))))
        (rangeSum P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n)) = b n := by
    intro n
    have hKn : n ≤ K n := mlThresh_ge_self σ n
    have hKlt : K n < K (n + 1) := mlThresh_lt_succ σ n
    have hlen : K (n + 1) - n = (K n - n) + (K (n + 1) - K n) := by omega
    have hlen2 : K (n + 1) - n = (K (n + 1) - (n + 1)) + 1 := by omega
    have hsplit := rangeSum_split P b n n (Nat.le_refl n) (K n - n) (K (n + 1) - K n)
    have heqStart : n + (K n - n) = K n := by omega
    have hleft := rangeSum_succ_left P b n (K (n + 1) - (n + 1))
    rw [← hlen2, hlen] at hleft
    have htot : (P.obj n).add (s n) (rangeSum P b n (K n) hKn (K (n + 1) - K n)) =
                (P.obj n).add (b n) ((P.proj n).fn (s (n + 1))) := by
      have hsub : rangeSum P b n (n + (K n - n)) (Nat.le_trans (Nat.le_refl n) (Nat.le_add_right n (K n - n))) (K (n + 1) - K n) =
                  rangeSum P b n (K n) hKn (K (n + 1) - K n) :=
        rangeSum_start_congr P b heqStart _ _ _
      rw [hsub] at hsplit
      rw [← hsplit, hleft]
    let sn := s n
    let psn := (P.proj n).fn (s (n + 1))
    let wn := rangeSum P b n (K n) hKn (K (n + 1) - K n)
    change (P.obj n).add ((P.obj n).add sn ((P.obj n).neg psn)) wn = b n
    rw [(P.obj n).add_assoc, (P.obj n).add_comm ((P.obj n).neg psn) wn,
        ← (P.obj n).add_assoc, htot, (P.obj n).add_assoc, (P.obj n).add_neg, (P.obj n).add_zero]
  -- CHOICE-FREE recursive construction of `u_n ∈ P_{K n}` directly via `eML.lift`!
  let buildU : ∀ n, (P.obj (K n)).carrier := fun n =>
    Nat.rec (P.obj (K 0)).zero
      (fun m u_m =>
        eML.lift m (K m) (K (m + 1)) (mlThresh_ge_self σ m)
          (Nat.le_of_lt (mlThresh_lt_succ σ m)) (mlThresh_ge_beta σ m)
          ((P.obj (K m)).sub u_m (uw m)))
      n
  let buildY : ∀ n, (P.obj n).carrier := fun n =>
    (P.πTo n (K n) (mlThresh_ge_self σ n)).fn (buildU n)
  have hy_eq : ∀ n,
      (P.obj n).sub (buildY n) ((P.proj n).fn (buildY (n + 1))) =
        rangeSum P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n) := by
    intro n
    have hproj : (P.proj n).fn (buildY (n + 1)) =
        (P.obj n).sub (buildY n) (rangeSum P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n)) := by
      have hc := P.πTo_comp (Nat.le_succ n) (mlThresh_ge_self σ (n + 1)) (buildU (n + 1))
      rw [P.πTo_step] at hc
      change (P.proj n).fn ((P.πTo (n + 1) (K (n + 1)) (mlThresh_ge_self σ (n + 1))).fn (buildU (n + 1))) = _
      rw [hc]
      have hv := eML.lift_spec n (K n) (K (n + 1)) (mlThresh_ge_self σ n)
        (Nat.le_of_lt (mlThresh_lt_succ σ n)) (mlThresh_ge_beta σ n)
        ((P.obj (K n)).sub (buildU n) (uw n))
      have hv' : (P.πTo n (K (n + 1)) (Nat.le_trans (Nat.le_succ n) (mlThresh_ge_self σ (n + 1)))).fn (buildU (n + 1)) =
                 (P.πTo n (K n) (mlThresh_ge_self σ n)).fn ((P.obj (K n)).sub (buildU n) (uw n)) := hv
      rw [hv', P.πTo_map_sub (mlThresh_ge_self σ n), huw n]
    rw [hproj]
    let yn := buildY n
    let wn := rangeSum P b n (K n) (mlThresh_ge_self σ n) (K (n + 1) - K n)
    change (P.obj n).add yn ((P.obj n).neg ((P.obj n).add yn ((P.obj n).neg wn))) = wn
    rw [(P.obj n).neg_add_dist, ab_neg_neg (P.obj n) wn, ← (P.obj n).add_assoc,
        (P.obj n).add_neg, (P.obj n).zero_add]
  refine ⟨fun n => (P.obj n).add (s n) (buildY n), ?_⟩
  intro n
  rw [(P.proj n).map_add]
  let sn := s n
  let yn := buildY n
  let psn := (P.proj n).fn (s (n + 1))
  let pyn := (P.proj n).fn (buildY (n + 1))
  change (P.obj n).add ((P.obj n).add sn yn) ((P.obj n).neg ((P.obj n).add psn pyn)) = b n
  rw [(P.obj n).neg_add_dist]
  have hrearr :
      (P.obj n).add ((P.obj n).add sn yn) ((P.obj n).add ((P.obj n).neg psn) ((P.obj n).neg pyn)) =
      (P.obj n).add ((P.obj n).add sn ((P.obj n).neg psn)) ((P.obj n).add yn ((P.obj n).neg pyn)) := by
    rw [(P.obj n).add_assoc sn yn, ← (P.obj n).add_assoc yn ((P.obj n).neg psn),
        (P.obj n).add_comm yn ((P.obj n).neg psn), (P.obj n).add_assoc ((P.obj n).neg psn) yn,
        ← (P.obj n).add_assoc sn ((P.obj n).neg psn)]
  rw [hrearr]
  change (P.obj n).add ((P.obj n).sub (s n) ((P.proj n).fn (s (n + 1))))
                       ((P.obj n).sub (buildY n) ((P.proj n).fn (buildY (n + 1)))) = b n
  rw [hy_eq n]
  exact hs_id n

end EffectiveHomology.ProMittagLeffler
