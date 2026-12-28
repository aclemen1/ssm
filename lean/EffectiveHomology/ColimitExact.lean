/-
  EffectiveHomology.ColimitExact
  1. Suites exactes a partir d'un module d'exactitude N_ex (exactes a la colimite avec borne fermee) :
     - shiftCalc N_ex σ : decale α par max N_ex sans toucher β
     - exactFrom_ses_extension / cokernel / kernel
     - exactFrom_five_lemma
  2. Theoreme d'impossibilite (borne inferieure) :
     sans module N_ex, aucun calcul σ ne peut borner uniformement une suite exacte a la colimite
     a partir des seuls calculs (σA, σC).
-/
import EffectiveHomology.ExactSequences
import EffectiveHomology.Counterexample

namespace EffectiveHomology

open Calculation

/-- Decale l'indice precoce d'un calcul par un seuil N_ex, en laissant β inchange. -/
def shiftCalc (N_ex : Nat) (σ : Calculation) : Calculation where
  α := fun i => max N_ex (σ.α i)
  β := σ.β
  α_infl := fun i => Nat.le_trans (σ.α_infl i) (Nat.le_max_right _ _)
  α_mono := fun h => max_le_max (Nat.le_refl N_ex) (σ.α_mono h)
  β_infl := σ.β_infl
  β_mono := σ.β_mono

theorem shiftCalc_ge (N_ex : Nat) (σ : Calculation) (i : Nat) :
    N_ex ≤ (shiftCalc N_ex σ).α i :=
  Nat.le_max_left N_ex (σ.α i)

theorem le_shiftCalc (N_ex : Nat) (σ : Calculation) : σ ≤ shiftCalc N_ex σ :=
  ⟨fun i => Nat.le_max_right N_ex (σ.α i), fun _ => Nat.le_refl _⟩

theorem IsCalc.shift {A : DirectSystem} {σ : Calculation}
    (h : IsCalc A σ) (N_ex : Nat) : IsCalc A (shiftCalc N_ex σ) :=
  h.weaken (le_shiftCalc N_ex σ)

/-! ### 1. Suites exactes courtes a partir d'un module N_ex -/

/-- Suite 0 → A --f--> B --g--> C → 0 dans Ω^ℕ, exacte pour tout i ≥ N_ex. -/
structure ExactFromSES (N_ex : Nat) (A B C : DirectSystem) where
  f : SysHom A B
  g : SysHom B C
  f_inj : ∀ i, N_ex ≤ i → ∀ a, (f.at_ i).fn a = (B.obj i).zero → a = (A.obj i).zero
  g_surj : ∀ i, N_ex ≤ i → ∀ c, ∃ b, (g.at_ i).fn b = c
  exact_fg : ∀ i, N_ex ≤ i → ∀ b, (g.at_ i).fn b = (C.obj i).zero ↔ ∃ a, (f.at_ i).fn a = b

/-- Extension exacte a partir de N_ex : borne fermee shiftCalc N_ex (σA ▷ σC). -/
theorem exactFrom_ses_extension {N_ex : Nat} {A B C : DirectSystem}
    (ses : ExactFromSES N_ex A B C)
    {σA σC : Calculation} (hA : IsCalc A σA) (hC : IsCalc C σC) :
    IsCalc B (shiftCalc N_ex (σA ▷ σC)) where
  epi_stab := by
    intro i j hj m x
    have hNj : N_ex ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hjAC : max (σA.α i) (σC.α i) ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    have hjA : σA.α i ≤ j := Nat.le_trans (Nat.le_max_left _ _) hjAC
    have hjC : σC.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hjAC
    obtain ⟨k₁, hjk₁, hmk₁, c_j, hc⟩ := hC.epi_stab i j hjC m ((ses.g.at_ m).fn x)
    obtain ⟨b_j, hgb⟩ := ses.g_surj j hNj c_j
    have hNk₁ : N_ex ≤ k₁ := Nat.le_trans hNj hjk₁
    let d := (B.obj k₁).sub ((B.φTo m k₁ hmk₁).fn x) ((B.φTo j k₁ hjk₁).fn b_j)
    have hgd : (ses.g.at_ k₁).fn d = (C.obj k₁).zero := by
      dsimp [d]
      rw [(ses.g.at_ k₁).map_sub, ses.g.comm_φTo hmk₁, ses.g.comm_φTo hjk₁, hgb, hc]
      exact (C.obj k₁).sub_self _
    obtain ⟨a₁, ha₁⟩ := (ses.exact_fg k₁ hNk₁ d).mp hgd
    obtain ⟨k₂, hjk₂, hk₁k₂, a_j, ha₂⟩ := hA.epi_stab i j hjA k₁ a₁
    refine ⟨k₂, hjk₂, Nat.le_trans hmk₁ hk₁k₂, (B.obj j).add b_j ((ses.f.at_ j).fn a_j), ?_⟩
    rw [B.φTo_map_add hjk₂, ← ses.f.comm_φTo hjk₂, ha₂, ses.f.comm_φTo hk₁k₂, ha₁]
    dsimp [d]
    rw [B.φTo_map_sub hk₁k₂, B.φTo_trans hmk₁ hk₁k₂, B.φTo_trans hjk₁ hk₁k₂]
    unfold AbGrp.sub
    rw [(B.obj k₂).add_comm ((B.φTo m k₂ _).fn x), ← (B.obj k₂).add_assoc,
        (B.obj k₂).add_neg, (B.obj k₂).zero_add]
  ker_stab := by
    intro i j hj l hjl hl b ⟨m, hjm, hbm⟩
    have hNj : N_ex ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hjAC : max (σA.α i) (σC.α i) ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    have hjA : σA.α i ≤ j := Nat.le_trans (Nat.le_max_left _ _) hjAC
    have hjC : σC.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hjAC
    let k := σC.β j
    have hjk : j ≤ k := σC.β_infl j
    have hkl : k ≤ l := Nat.le_trans (σA.β_infl k) hl
    have hNk : N_ex ≤ k := Nat.le_trans hNj hjk
    have hgb_zero : (C.φTo j k hjk).fn ((ses.g.at_ j).fn b) = (C.obj k).zero := by
      apply hC.ker_stab i j hjC k hjk (Nat.le_refl k)
      refine ⟨m, hjm, ?_⟩
      rw [← ses.g.comm_φTo hjm, hbm, (ses.g.at_ m).map_zero]
    rw [← ses.g.comm_φTo hjk] at hgb_zero
    obtain ⟨a_k, hak⟩ := (ses.exact_fg k hNk _).mp hgb_zero
    have hkA : σA.α i ≤ k := Nat.le_trans hjA hjk
    have ha_zero : (A.φTo k l hkl).fn a_k = (A.obj l).zero := by
      apply hA.ker_stab i k hkA l hkl hl
      let m' := max k m
      have hkm' : k ≤ m' := Nat.le_max_left k m
      have hmm' : m ≤ m' := Nat.le_max_right k m
      have hNm' : N_ex ≤ m' := Nat.le_trans hNk hkm'
      refine ⟨m', hkm', ?_⟩
      apply ses.f_inj m' hNm'
      rw [ses.f.comm_φTo hkm', hak, B.φTo_trans hjk hkm',
          ← B.φTo_trans hjm hmm', hbm, B.φTo_map_zero hmm']
    rw [← B.φTo_trans hjk hkl, ← hak, ← ses.f.comm_φTo hkl, ha_zero, (ses.f.at_ l).map_zero]

/-- Conoyau exact a partir de N_ex : borne fermee shiftCalc N_ex (cokerCalc σA σB). -/
theorem exactFrom_ses_cokernel {N_ex : Nat} {A B C : DirectSystem}
    (ses : ExactFromSES N_ex A B C)
    {σA σB : Calculation} (hA : IsCalc A σA) (hB : IsCalc B σB) :
    IsCalc C (shiftCalc N_ex (cokerCalc σA σB)) where
  epi_stab := by
    intro i j hj m c
    have hNj : N_ex ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hjAB : max (σA.α i) (σB.α i) ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    have hjB : σB.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hjAB
    -- Pousser c au rang m' = max m N_ex pour pouvoir utiliser g_surj
    let m' := max m N_ex
    have hmm' : m ≤ m' := Nat.le_max_left m N_ex
    have hNm' : N_ex ≤ m' := Nat.le_max_right m N_ex
    obtain ⟨b_m', hbm'⟩ := ses.g_surj m' hNm' ((C.φTo m m' hmm').fn c)
    obtain ⟨k, hjk, hm'k, b_j, hbj⟩ := hB.epi_stab i j hjB m' b_m'
    refine ⟨k, hjk, Nat.le_trans hmm' hm'k, (ses.g.at_ j).fn b_j, ?_⟩
    rw [← ses.g.comm_φTo hjk, hbj, ses.g.comm_φTo hm'k, hbm', C.φTo_trans hmm' hm'k]
  ker_stab := by
    intro i j hj k hjk hk c ⟨m, hjm, hcm⟩
    have hNj : N_ex ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hjAB : max (σA.α i) (σB.α i) ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    have hjA : σA.α i ≤ j := Nat.le_trans (Nat.le_max_left _ _) hjAB
    have hjB : σB.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hjAB
    have hNm : N_ex ≤ m := Nat.le_trans hNj hjm
    have hNk : N_ex ≤ k := Nat.le_trans hNj hjk
    obtain ⟨b_j, hbj⟩ := ses.g_surj j hNj c
    have hgm : (ses.g.at_ m).fn ((B.φTo j m hjm).fn b_j) = (C.obj m).zero := by
      rw [ses.g.comm_φTo hjm, hbj, hcm]
    obtain ⟨a_m, ham⟩ := (ses.exact_fg m hNm _).mp hgm
    obtain ⟨r, hjr, hmr, a_j, har⟩ := hA.epi_stab i j hjA m a_m
    have hdiff : (B.φTo j k hjk).fn ((B.obj j).sub b_j ((ses.f.at_ j).fn a_j)) = (B.obj k).zero := by
      apply hB.ker_stab i j hjB k hjk hk
      refine ⟨r, hjr, ?_⟩
      rw [B.φTo_map_sub hjr, ← ses.f.comm_φTo hjr, har, ses.f.comm_φTo hmr, ham,
          B.φTo_trans hjm hmr, (B.obj r).sub_self]
    rw [B.φTo_map_sub hjk] at hdiff
    have heq : (B.φTo j k hjk).fn b_j = (B.φTo j k hjk).fn ((ses.f.at_ j).fn a_j) :=
      (B.obj k).eq_of_sub_eq_zero hdiff
    rw [← hbj, ← ses.g.comm_φTo hjk, heq, ← ses.f.comm_φTo hjk]
    exact (ses.exact_fg k hNk _).mpr ⟨_, rfl⟩

/-- Noyau exact a partir de N_ex : borne fermee kerCalc (shiftCalc N_ex σB) (shiftCalc N_ex σC). -/
theorem exactFrom_ses_kernel {N_ex : Nat} {A B C : DirectSystem}
    (ses : ExactFromSES N_ex A B C)
    {σB σC : Calculation} (hB : IsCalc B σB) (hC : IsCalc C σC) :
    IsCalc A (kerCalc (shiftCalc N_ex σB) (shiftCalc N_ex σC)) where
  epi_stab := by
    intro i j hj m a_m
    let j₁ := max (max N_ex (σB.α i)) (max N_ex (σC.α i))
    have hNj₁ : N_ex ≤ j₁ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hj₁B : σB.α i ≤ j₁ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have hj₁C : σC.α i ≤ j₁ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hj₁j : j₁ ≤ j := Nat.le_trans (σC.β_infl j₁) hj
    have hNj : N_ex ≤ j := Nat.le_trans hNj₁ hj₁j
    -- Pousser a_m au rang m' = max m N_ex pour que g_{m'} ∘ f_{m'} = 0
    let m' := max m N_ex
    have hmm' : m ≤ m' := Nat.le_max_left m N_ex
    have hNm' : N_ex ≤ m' := Nat.le_max_right m N_ex
    let a_m' := (A.φTo m m' hmm').fn a_m
    obtain ⟨r, hj₁r, hm'r, b₁, hb₁⟩ := hB.epi_stab i j₁ hj₁B m' ((ses.f.at_ m').fn a_m')
    have hgj : (C.φTo j₁ j hj₁j).fn ((ses.g.at_ j₁).fn b₁) = (C.obj j).zero := by
      apply hC.ker_stab i j₁ hj₁C j hj₁j hj
      refine ⟨r, hj₁r, ?_⟩
      rw [← ses.g.comm_φTo hj₁r, hb₁, ses.g.comm_φTo hm'r]
      have hgf : (ses.g.at_ m').fn ((ses.f.at_ m').fn a_m') = (C.obj m').zero :=
        (ses.exact_fg m' hNm' _).mpr ⟨a_m', rfl⟩
      rw [hgf, C.φTo_map_zero hm'r]
    rw [← ses.g.comm_φTo hj₁j] at hgj
    obtain ⟨a_j, haj⟩ := (ses.exact_fg j hNj _).mp hgj
    let s := max j r
    have hjs : j ≤ s := Nat.le_max_left j r
    have hrs : r ≤ s := Nat.le_max_right j r
    have hm's : m' ≤ s := Nat.le_trans hm'r hrs
    have hms : m ≤ s := Nat.le_trans hmm' hm's
    have hNs : N_ex ≤ s := Nat.le_trans hNj hjs
    refine ⟨s, hjs, hms, a_j, ?_⟩
    apply (AddHom.inj_iff_ker_trivial (ses.f.at_ s)).mpr (ses.f_inj s hNs)
    rw [ses.f.comm_φTo hjs, ses.f.comm_φTo hms, haj, B.φTo_trans hj₁j hjs,
        ← B.φTo_trans hj₁r hrs, hb₁, B.φTo_trans hm'r hrs]
    dsimp [a_m']
    rw [ses.f.comm_φTo hmm', B.φTo_trans hmm' hm's]
  ker_stab := by
    intro i j hj k hjk hk a_j ⟨m, hjm, ham⟩
    have hNj : N_ex ≤ j :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _))
        (Nat.le_trans (σC.β_infl _) hj)
    have hjB : σB.α i ≤ j :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        (Nat.le_trans (σC.β_infl _) hj)
    have hNk : N_ex ≤ k := Nat.le_trans hNj hjk
    apply ses.f_inj k hNk
    rw [ses.f.comm_φTo hjk]
    apply hB.ker_stab i j hjB k hjk hk
    refine ⟨m, hjm, ?_⟩
    rw [← ses.f.comm_φTo hjm, ham, (ses.f.at_ m).map_zero]

/-! ### 2. Lemme des cinq a partir d'un module N_ex -/

/-- Suite a 5 termes exacte pour tout i ≥ N_ex. -/
structure ExactFromFive (N_ex : Nat) (A₁ A₂ A₃ A₄ A₅ : DirectSystem) where
  f₁ : SysHom A₁ A₂
  f₂ : SysHom A₂ A₃
  f₃ : SysHom A₃ A₄
  f₄ : SysHom A₄ A₅
  ex₂ : ∀ i, N_ex ≤ i → ∀ x, (f₂.at_ i).fn x = (A₃.obj i).zero ↔ ∃ y, (f₁.at_ i).fn y = x
  ex₃ : ∀ i, N_ex ≤ i → ∀ x, (f₃.at_ i).fn x = (A₄.obj i).zero ↔ ∃ y, (f₂.at_ i).fn y = x
  ex₄ : ∀ i, N_ex ≤ i → ∀ x, (f₄.at_ i).fn x = (A₅.obj i).zero ↔ ∃ y, (f₃.at_ i).fn y = x

/-- Lemme des cinq avec module N_ex : aucune recherche necessaire ! -/
theorem exactFrom_five_lemma {N_ex : Nat} {A₁ A₂ A₃ A₄ A₅ : DirectSystem}
    (seq : ExactFromFive N_ex A₁ A₂ A₃ A₄ A₅)
    {σ₁ σ₂ σ₄ σ₅ : Calculation}
    (h₁ : IsCalc A₁ σ₁) (h₂ : IsCalc A₂ σ₂) (h₄ : IsCalc A₄ σ₄) (h₅ : IsCalc A₅ σ₅) :
    IsCalc A₃ (fiveCalc (shiftCalc N_ex σ₁) (shiftCalc N_ex σ₂)
                        (shiftCalc N_ex σ₄) (shiftCalc N_ex σ₅)) where
  epi_stab := by
    intro i j hj m x₃
    have hj12 : max (max N_ex (σ₁.α i)) (max N_ex (σ₂.α i)) ≤ j :=
      Nat.le_trans (Nat.le_max_left _ _) hj
    have hj₂ : σ₂.α i ≤ j :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hj12)
    have hj45 : σ₅.β (max (max N_ex (σ₄.α i)) (max N_ex (σ₅.α i))) ≤ j :=
      Nat.le_trans (Nat.le_max_right _ _) hj
    let j₁ := max (max N_ex (σ₄.α i)) (max N_ex (σ₅.α i))
    have hNj₁ : N_ex ≤ j₁ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _)
    have hj₁4 : σ₄.α i ≤ j₁ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)
    have hj₁5 : σ₅.α i ≤ j₁ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hj₁j : j₁ ≤ j := Nat.le_trans (σ₅.β_infl j₁) hj45
    have hNj : N_ex ≤ j := Nat.le_trans hNj₁ hj₁j
    let m' := max m N_ex
    have hmm' : m ≤ m' := Nat.le_max_left m N_ex
    have hNm' : N_ex ≤ m' := Nat.le_max_right m N_ex
    let x₃' := (A₃.φTo m m' hmm').fn x₃
    obtain ⟨r, hj₁r, hm'r, x₄, hx₄⟩ := h₄.epi_stab i j₁ hj₁4 m' ((seq.f₃.at_ m').fn x₃')
    have hf₄j : (A₅.φTo j₁ j hj₁j).fn ((seq.f₄.at_ j₁).fn x₄) = (A₅.obj j).zero := by
      apply h₅.ker_stab i j₁ hj₁5 j hj₁j hj45
      refine ⟨r, hj₁r, ?_⟩
      rw [← seq.f₄.comm_φTo hj₁r, hx₄, seq.f₄.comm_φTo hm'r]
      have h43 : (seq.f₄.at_ m').fn ((seq.f₃.at_ m').fn x₃') = (A₅.obj m').zero :=
        (seq.ex₄ m' hNm' _).mpr ⟨x₃', rfl⟩
      rw [h43, A₅.φTo_map_zero hm'r]
    rw [← seq.f₄.comm_φTo hj₁j] at hf₄j
    obtain ⟨y₃, hy₃⟩ := (seq.ex₄ j hNj _).mp hf₄j
    let s := max j r
    have hjs : j ≤ s := Nat.le_max_left j r
    have hrs : r ≤ s := Nat.le_max_right j r
    have hm's : m' ≤ s := Nat.le_trans hm'r hrs
    have hms : m ≤ s := Nat.le_trans hmm' hm's
    have hNs : N_ex ≤ s := Nat.le_trans hNj hjs
    let d := (A₃.obj s).sub ((A₃.φTo m s hms).fn x₃) ((A₃.φTo j s hjs).fn y₃)
    have hfd : (seq.f₃.at_ s).fn d = (A₄.obj s).zero := by
      dsimp [d]
      rw [(seq.f₃.at_ s).map_sub, seq.f₃.comm_φTo hms, seq.f₃.comm_φTo hjs, hy₃,
          A₄.φTo_trans hj₁j hjs, ← A₄.φTo_trans hj₁r hrs, hx₄, A₄.φTo_trans hm'r hrs]
      dsimp [x₃']
      rw [seq.f₃.comm_φTo hmm', A₄.φTo_trans hmm' hm's]
      exact (A₄.obj s).sub_self _
    obtain ⟨a₂, ha₂⟩ := (seq.ex₃ s hNs d).mp hfd
    obtain ⟨t, hjt, hst, b₂, hb₂⟩ := h₂.epi_stab i j hj₂ s a₂
    refine ⟨t, hjt, Nat.le_trans hms hst, (A₃.obj j).add y₃ ((seq.f₂.at_ j).fn b₂), ?_⟩
    rw [A₃.φTo_map_add hjt, ← seq.f₂.comm_φTo hjt, hb₂, seq.f₂.comm_φTo hst, ha₂]
    dsimp [d]
    rw [A₃.φTo_map_sub hst, A₃.φTo_trans hms hst, A₃.φTo_trans hjs hst]
    unfold AbGrp.sub
    rw [(A₃.obj t).add_comm ((A₃.φTo m t _).fn x₃), ← (A₃.obj t).add_assoc,
        (A₃.obj t).add_neg, (A₃.obj t).zero_add]
  ker_stab := by
    intro i j hj l hjl hl x₃ ⟨m, hjm, hxm⟩
    have hj12 : max (max N_ex (σ₁.α i)) (max N_ex (σ₂.α i)) ≤ j :=
      Nat.le_trans (Nat.le_max_left _ _) hj
    have hNj : N_ex ≤ j :=
      Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans (Nat.le_max_left _ _) hj12)
    have hj₁ : σ₁.α i ≤ j :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_left _ _) hj12)
    have hj₂ : σ₂.α i ≤ j :=
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) hj12)
    have hj45 : σ₅.β (max (max N_ex (σ₄.α i)) (max N_ex (σ₅.α i))) ≤ j :=
      Nat.le_trans (Nat.le_max_right _ _) hj
    have hj₄ : σ₄.α i ≤ j :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _))
        (Nat.le_trans (σ₅.β_infl _) hj45)
    let k := σ₄.β j
    have hjk : j ≤ k := σ₄.β_infl j
    have hkl : k ≤ l := Nat.le_trans (σ₂.β_infl k) hl
    have hNk : N_ex ≤ k := Nat.le_trans hNj hjk
    have hNl : N_ex ≤ l := Nat.le_trans hNk hkl
    have hf₃k : (A₄.φTo j k hjk).fn ((seq.f₃.at_ j).fn x₃) = (A₄.obj k).zero := by
      apply h₄.ker_stab i j hj₄ k hjk (Nat.le_refl k)
      refine ⟨m, hjm, ?_⟩
      rw [← seq.f₃.comm_φTo hjm, hxm, (seq.f₃.at_ m).map_zero]
    rw [← seq.f₃.comm_φTo hjk] at hf₃k
    obtain ⟨x₂, hx₂⟩ := (seq.ex₃ k hNk _).mp hf₃k
    let m' := max k m
    have hkm' : k ≤ m' := Nat.le_max_left k m
    have hmm' : m ≤ m' := Nat.le_max_right k m
    have hNm' : N_ex ≤ m' := Nat.le_trans hNk hkm'
    have hf₂m' : (seq.f₂.at_ m').fn ((A₂.φTo k m' hkm').fn x₂) = (A₃.obj m').zero := by
      rw [seq.f₂.comm_φTo hkm', hx₂, A₃.φTo_trans hjk hkm', ← A₃.φTo_trans hjm hmm',
          hxm, A₃.φTo_map_zero hmm']
    obtain ⟨y₁, hy₁⟩ := (seq.ex₂ m' hNm' _).mp hf₂m'
    have hk₁ : σ₁.α i ≤ k := Nat.le_trans hj₁ hjk
    have hk₂ : σ₂.α i ≤ k := Nat.le_trans hj₂ hjk
    obtain ⟨r, hkr, hm'r, z₁, hz₁⟩ := h₁.epi_stab i k hk₁ m' y₁
    have hdiff : (A₂.φTo k l hkl).fn ((A₂.obj k).sub x₂ ((seq.f₁.at_ k).fn z₁)) = (A₂.obj l).zero := by
      apply h₂.ker_stab i k hk₂ l hkl hl
      refine ⟨r, hkr, ?_⟩
      rw [A₂.φTo_map_sub hkr, ← seq.f₁.comm_φTo hkr, hz₁, seq.f₁.comm_φTo hm'r, hy₁,
          A₂.φTo_trans hkm' hm'r, (A₂.obj r).sub_self]
    rw [A₂.φTo_map_sub hkl] at hdiff
    have heq : (A₂.φTo k l hkl).fn x₂ = (A₂.φTo k l hkl).fn ((seq.f₁.at_ k).fn z₁) :=
      (A₂.obj l).eq_of_sub_eq_zero hdiff
    rw [← A₃.φTo_trans hjk hkl, ← hx₂, ← seq.f₂.comm_φTo hkl, heq, ← seq.f₁.comm_φTo hkl]
    exact (seq.ex₂ l hNl _).mpr ⟨_, rfl⟩

/-! ### 3. Theoreme d'impossibilite sans module N_ex -/

/-- Groupe trivial 0. -/
abbrev ZeroGrp : AbGrp where
  carrier := Unit
  zero := ()
  add := fun _ _ => ()
  neg := fun _ => ()
  add_assoc := fun _ _ _ => rfl
  zero_add := fun _ => rfl
  add_zero := fun _ => rfl
  add_neg := fun _ => rfl
  add_comm := fun _ _ => rfl

/-- Systeme identiquement nul (calcul ⊥). -/
def ZeroSys : DirectSystem where
  obj := fun _ => ZeroGrp
  step := fun _ => AddHom.idHom ZeroGrp

theorem zeroSys_isCalc : IsCalc ZeroSys Calculation.bot :=
  zero_isCalc (fun _ _ => rfl)

/-- Groupe ℤ/2 si i < N, et groupe trivial {0} si i ≥ N (sans cast dependant !). -/
def DelayedZ2Grp (N i : Nat) : AbGrp where
  carrier := { x : Fin 2 // i < N ∨ x = ⟨0, by decide⟩ }
  zero := ⟨⟨0, by decide⟩, Or.inr rfl⟩
  add := fun a b =>
    ⟨⟨(a.1.val + b.1.val) % 2, Nat.mod_lt _ (by decide)⟩, by
      rcases a.2 with h | ha
      · exact Or.inl h
      · rcases b.2 with h | hb
        · exact Or.inl h
        · right; apply Fin.ext; rw [ha, hb]; rfl⟩
  neg := fun a => a
  add_assoc := fun a b c => by
    apply Subtype.ext; apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add := fun a => by
    apply Subtype.ext; apply Fin.ext; dsimp
    have := a.1.isLt; omega
  add_zero := fun a => by
    apply Subtype.ext; apply Fin.ext; dsimp
    have := a.1.isLt; omega
  add_neg := fun a => by
    apply Subtype.ext; apply Fin.ext; dsimp; omega
  add_comm := fun a b => by
    apply Subtype.ext; apply Fin.ext; dsimp; rw [Nat.add_comm]

/-- Systeme B_delay(N) : ℤ/2 pour i < N, puis 0 pour i ≥ N (exact a partir de N !). -/
def DelayedZeroSys (N : Nat) : DirectSystem where
  obj := fun i => DelayedZ2Grp N i
  step := fun i =>
    if h1 : i + 1 < N then
      { fn := fun x => ⟨x.1, Or.inl h1⟩
        map_zero := rfl
        map_add := fun _ _ => rfl }
    else
      { fn := fun _ => ⟨⟨0, by decide⟩, Or.inr rfl⟩
        map_zero := rfl
        map_add := fun _ _ => rfl }

private theorem delayedZero_φTo_val (N : Nat) {j k : Nat} (hjk : j ≤ k) (hk : k < N)
    (x : ((DelayedZeroSys N).obj j).carrier) :
    (((DelayedZeroSys N).φTo j k hjk).fn x).1 = x.1 := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero hjk
    subst hj
    exact congrArg Subtype.val ((DelayedZeroSys N).φTo_refl 0 x)
  | succ m ih =>
    by_cases hjm : j ≤ m
    · have hm : m < N := by omega
      have hs := (DelayedZeroSys N).φTo_succ hjm x
      rw [hs]
      change (((DelayedZeroSys N).step m).fn _).1 = x.1
      dsimp [DelayedZeroSys]
      simp only [hk, ↓reduceDIte]
      exact ih hjm hm
    · have hj : j = m + 1 := by omega
      subst hj
      exact congrArg Subtype.val ((DelayedZeroSys N).φTo_refl (m + 1) x)

/-- Suite exacte a partir de N : 0 → 0 → DelayedZeroSys(N) → 0 → 0. -/
def delayedZero_exactFrom (N : Nat) : ExactFromSES N ZeroSys (DelayedZeroSys N) ZeroSys where
  f :=
    { at_ := fun i =>
        { fn := fun _ => ((DelayedZeroSys N).obj i).zero
          map_zero := rfl
          map_add := fun _ _ => rfl }
      comm := fun i _ => ((DelayedZeroSys N).step i).map_zero.symm }
  g :=
    { at_ := fun _ => { fn := fun _ => (), map_zero := rfl, map_add := fun _ _ => rfl }
      comm := fun _ _ => rfl }
  f_inj := fun _ _ _ _ => rfl
  g_surj := fun i _ _ => ⟨((DelayedZeroSys N).obj i).zero, rfl⟩
  exact_fg := fun i hi b => by
    constructor
    · intro _
      refine ⟨(), ?_⟩
      apply Subtype.ext
      rcases b.2 with hlt | hb0
      · omega
      · exact hb0.symm
    · intro _; rfl

/--
  THEOREME D'IMPOSSIBILITE (borne inferieure sans module d'exactitude N_ex) :
  Pour TOUT calcul candidat σ, il existe une suite 0 → 0 → B → 0 → 0 exacte a la colimite
  (en fait exacte a partir de N = σ.β(σ.α 0) + 1) telle que ¬ IsCalc B σ !
-/
theorem no_uniform_bound_without_modulus (σ : Calculation) :
    ∃ (B : DirectSystem) (N : Nat),
      Nonempty (ExactFromSES N ZeroSys B ZeroSys) ∧ ¬ IsCalc B σ := by
  let j := σ.α 0
  let k := σ.β j
  let N := k + 1
  refine ⟨DelayedZeroSys N, N, ⟨delayedZero_exactFrom N⟩, ?_⟩
  intro hcalc
  have hjk : j ≤ k := σ.β_infl j
  have hkN : k < N := Nat.lt_succ_self k
  have hjN : j < N := Nat.lt_of_le_of_lt hjk hkN
  let x : ((DelayedZeroSys N).obj j).carrier := ⟨⟨1, by decide⟩, Or.inl hjN⟩
  have hzeroN : ((DelayedZeroSys N).φTo j N (by omega)).fn x = ((DelayedZeroSys N).obj N).zero := by
    apply Subtype.ext
    rcases (((DelayedZeroSys N).φTo j N (by omega)).fn x).2 with hlt | h0
    · omega
    · exact h0
  have hzerok : ((DelayedZeroSys N).φTo j k hjk).fn x = ((DelayedZeroSys N).obj k).zero :=
    hcalc.ker_stab 0 j (Nat.le_refl j) k hjk (Nat.le_refl k) x ⟨N, by omega, hzeroN⟩
  have hval := congrArg (fun p => p.1.val) hzerok
  have hv2 := congrArg Fin.val (delayedZero_φTo_val N hjk hkN x)
  rw [hv2] at hval
  change (1 : Nat) = 0 at hval
  omega

end EffectiveHomology
