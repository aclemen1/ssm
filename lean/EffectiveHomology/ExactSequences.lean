/-
  EffectiveHomology.ExactSequences
  Preuves formelles (zero sorry) des bornes exactes pour :
  1. Suite exacte courte 0 → A → B → C → 0 :
     - Extension B : σA ▷ σC = (max αA αC, βA ∘ βC)
     - Conoyau C   : cokerCalc σA σB = (max αA αB, βB)
     - Noyau A     : kerCalc σB σC = (βC ∘ max αB αC, βB)
  2. Morphisme general f : A → B : ker f, im f, coker f
  3. Suite exacte a 5 termes niveau par niveau (Lemme des cinq exact)
  4. Homologie effective H̆ₙ(C_*, d_*) pour un complexe a la colimite
  5. Filtration de longueur m (composition m-uple β₁ ∘ ... ∘ βₘ)
-/
import EffectiveHomology.DirectSystem

namespace EffectiveHomology

open Calculation

/-- Suite exacte courte niveau par niveau 0 → A --f--> B --g--> C → 0 dans Ω^ℕ. -/
structure LevelwiseSES (A B C : DirectSystem) where
  f : SysHom A B
  g : SysHom B C
  f_inj : ∀ i a, (f.at_ i).fn a = (B.obj i).zero → a = (A.obj i).zero
  g_surj : ∀ i c, ∃ b, (g.at_ i).fn b = c
  exact_fg : ∀ i b, (g.at_ i).fn b = (C.obj i).zero ↔ ∃ a, (f.at_ i).fn a = b

/-! ### 1. Extension : (A, C) ⟹ B avec σA ▷ σC = (max αA αC, βA ∘ βC) -/

theorem ses_extension {A B C : DirectSystem} (ses : LevelwiseSES A B C)
    {σA σC : Calculation} (hA : IsCalc A σA) (hC : IsCalc C σC) :
    IsCalc B (σA ▷ σC) where
  epi_stab := by
    intro i j hj m x
    have hjA : σA.α i ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hjC : σC.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    -- Relever g_m(x) ∈ C_m au rang j via hC.epi_stab
    obtain ⟨k₁, hjk₁, hmk₁, c_j, hc⟩ := hC.epi_stab i j hjC m ((ses.g.at_ m).fn x)
    obtain ⟨b_j, hgb⟩ := ses.g_surj j c_j
    -- Difference d = φ^B_{m,k₁}(x) - φ^B_{j,k₁}(b_j) est dans ker(g_{k₁}) = im(f_{k₁})
    let d := (B.obj k₁).sub ((B.φTo m k₁ hmk₁).fn x) ((B.φTo j k₁ hjk₁).fn b_j)
    have hgd : (ses.g.at_ k₁).fn d = (C.obj k₁).zero := by
      dsimp [d]
      rw [(ses.g.at_ k₁).map_sub, ses.g.comm_φTo hmk₁, ses.g.comm_φTo hjk₁, hgb, hc]
      exact (C.obj k₁).sub_self _
    obtain ⟨a₁, ha₁⟩ := (ses.exact_fg k₁ d).mp hgd
    -- Relever a₁ ∈ A_{k₁} au rang j via hA.epi_stab
    obtain ⟨k₂, hjk₂, hk₁k₂, a_j, ha₂⟩ := hA.epi_stab i j hjA k₁ a₁
    -- Poser y = b_j + f_j(a_j) ∈ B_j et verifier l'egalite au rang k₂
    refine ⟨k₂, hjk₂, Nat.le_trans hmk₁ hk₁k₂, (B.obj j).add b_j ((ses.f.at_ j).fn a_j), ?_⟩
    rw [B.φTo_map_add hjk₂, ← ses.f.comm_φTo hjk₂, ha₂, ses.f.comm_φTo hk₁k₂, ha₁]
    dsimp [d]
    rw [B.φTo_map_sub hk₁k₂, B.φTo_trans hmk₁ hk₁k₂, B.φTo_trans hjk₁ hk₁k₂]
    -- b + (x - b) = x dans le groupe abelien B_{k₂}
    unfold AbGrp.sub
    rw [(B.obj k₂).add_comm ((B.φTo m k₂ _).fn x), ← (B.obj k₂).add_assoc,
        (B.obj k₂).add_neg, (B.obj k₂).zero_add]
  ker_stab := by
    intro i j hj l hjl hl b ⟨m, hjm, hbm⟩
    have hjA : σA.α i ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hjC : σC.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    -- Etape 1 : saut k = βC(j) pour annuler g_j(b) dans C_k
    let k := σC.β j
    have hjk : j ≤ k := σC.β_infl j
    have hkl : k ≤ l := Nat.le_trans (σA.β_infl k) hl
    have hgb_zero : (C.φTo j k hjk).fn ((ses.g.at_ j).fn b) = (C.obj k).zero := by
      apply hC.ker_stab i j hjC k hjk (Nat.le_refl k)
      refine ⟨m, hjm, ?_⟩
      rw [← ses.g.comm_φTo hjm, hbm, (ses.g.at_ m).map_zero]
    rw [← ses.g.comm_φTo hjk] at hgb_zero
    -- Exactitude au rang k : φ^B_{j,k}(b) = f_k(a_k)
    obtain ⟨a_k, hak⟩ := (ses.exact_fg k _).mp hgb_zero
    -- Etape 2 : a_k s'annule a la colimite (car f est mono), donc deja au rang l ≥ βA(k)
    have hkA : σA.α i ≤ k := Nat.le_trans hjA hjk
    have ha_zero : (A.φTo k l hkl).fn a_k = (A.obj l).zero := by
      apply hA.ker_stab i k hkA l hkl hl
      let m' := max k m
      have hkm' : k ≤ m' := Nat.le_max_left k m
      have hmm' : m ≤ m' := Nat.le_max_right k m
      refine ⟨m', hkm', ?_⟩
      apply ses.f_inj m'
      rw [ses.f.comm_φTo hkm', hak, B.φTo_trans hjk hkm']
      have hjm' : j ≤ m' := Nat.le_trans hjm hmm'
      rw [← B.φTo_trans hjm hmm', hbm, B.φTo_map_zero hmm']
    -- Conclure φ^B_{j,l}(b) = φ^B_{k,l}(f_k(a_k)) = f_l(φ^A_{k,l}(a_k)) = 0
    rw [← B.φTo_trans hjk hkl, ← hak, ← ses.f.comm_φTo hkl, ha_zero, (ses.f.at_ l).map_zero]

/-! ### 2. Conoyau : (A, B) ⟹ C avec cokerCalc σA σB = (max αA αB, βB) -/

theorem ses_cokernel {A B C : DirectSystem} (ses : LevelwiseSES A B C)
    {σA σB : Calculation} (hA : IsCalc A σA) (hB : IsCalc B σB) :
    IsCalc C (cokerCalc σA σB) where
  epi_stab := by
    intro i j hj m c
    have hjB : σB.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    obtain ⟨b_m, hbm⟩ := ses.g_surj m c
    obtain ⟨k, hjk, hmk, b_j, hbj⟩ := hB.epi_stab i j hjB m b_m
    refine ⟨k, hjk, hmk, (ses.g.at_ j).fn b_j, ?_⟩
    rw [← ses.g.comm_φTo hjk, hbj, ses.g.comm_φTo hmk, hbm]
  ker_stab := by
    intro i j hj k hjk hk c ⟨m, hjm, hcm⟩
    have hjA : σA.α i ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hjB : σB.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    obtain ⟨b_j, hbj⟩ := ses.g_surj j c
    have hgm : (ses.g.at_ m).fn ((B.φTo j m hjm).fn b_j) = (C.obj m).zero := by
      rw [ses.g.comm_φTo hjm, hbj, hcm]
    obtain ⟨a_m, ham⟩ := (ses.exact_fg m _).mp hgm
    obtain ⟨r, hjr, hmr, a_j, har⟩ := hA.epi_stab i j hjA m a_m
    -- b_j - f_j(a_j) s'annule dans B_r, donc deja dans B_k (k ≥ βB j)
    have hdiff : (B.φTo j k hjk).fn ((B.obj j).sub b_j ((ses.f.at_ j).fn a_j)) = (B.obj k).zero := by
      apply hB.ker_stab i j hjB k hjk hk
      refine ⟨r, hjr, ?_⟩
      rw [B.φTo_map_sub hjr, ← ses.f.comm_φTo hjr, har, ses.f.comm_φTo hmr, ham,
          B.φTo_trans hjm hmr, (B.obj r).sub_self]
    rw [B.φTo_map_sub hjk] at hdiff
    have heq : (B.φTo j k hjk).fn b_j = (B.φTo j k hjk).fn ((ses.f.at_ j).fn a_j) :=
      (B.obj k).eq_of_sub_eq_zero hdiff
    rw [← hbj, ← ses.g.comm_φTo hjk, heq, ← ses.f.comm_φTo hjk]
    exact (ses.exact_fg k _).mpr ⟨_, rfl⟩

/-! ### 3. Noyau : (B, C) ⟹ A avec kerCalc σB σC = (βC ∘ max αB αC, βB) -/

theorem ses_kernel {A B C : DirectSystem} (ses : LevelwiseSES A B C)
    {σB σC : Calculation} (hB : IsCalc B σB) (hC : IsCalc C σC) :
    IsCalc A (kerCalc σB σC) where
  epi_stab := by
    intro i j hj m a_m
    let j₁ := max (σB.α i) (σC.α i)
    have hj₁B : σB.α i ≤ j₁ := Nat.le_max_left _ _
    have hj₁C : σC.α i ≤ j₁ := Nat.le_max_right _ _
    have hj₁j : j₁ ≤ j := Nat.le_trans (σC.β_infl j₁) hj
    -- Relever f_m(a_m) ∈ B_m au rang j₁ via hB.epi_stab
    obtain ⟨r, hj₁r, hmr, b₁, hb₁⟩ := hB.epi_stab i j₁ hj₁B m ((ses.f.at_ m).fn a_m)
    -- g_{j₁}(b₁) s'annule dans C_r, donc deja dans C_j car j ≥ βC(j₁)
    have hgj : (C.φTo j₁ j hj₁j).fn ((ses.g.at_ j₁).fn b₁) = (C.obj j).zero := by
      apply hC.ker_stab i j₁ hj₁C j hj₁j hj
      refine ⟨r, hj₁r, ?_⟩
      rw [← ses.g.comm_φTo hj₁r, hb₁, ses.g.comm_φTo hmr]
      have hgf : (ses.g.at_ m).fn ((ses.f.at_ m).fn a_m) = (C.obj m).zero :=
        (ses.exact_fg m _).mpr ⟨a_m, rfl⟩
      rw [hgf, C.φTo_map_zero hmr]
    rw [← ses.g.comm_φTo hj₁j] at hgj
    obtain ⟨a_j, haj⟩ := (ses.exact_fg j _).mp hgj
    -- Comparer φ^A_{j,s}(a_j) et φ^A_{m,s}(a_m) au rang s = max j r
    let s := max j r
    have hjs : j ≤ s := Nat.le_max_left j r
    have hrs : r ≤ s := Nat.le_max_right j r
    have hms : m ≤ s := Nat.le_trans hmr hrs
    refine ⟨s, hjs, hms, a_j, ?_⟩
    apply (AddHom.inj_iff_ker_trivial (ses.f.at_ s)).mpr (ses.f_inj s)
    rw [ses.f.comm_φTo hjs, ses.f.comm_φTo hms, haj, B.φTo_trans hj₁j hjs]
    rw [← B.φTo_trans hj₁r hrs, hb₁, B.φTo_trans hmr hrs]
  ker_stab := by
    intro i j hj k hjk hk a_j ⟨m, hjm, ham⟩
    have hjB : σB.α i ≤ j :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (σC.β_infl _)) hj
    apply ses.f_inj k
    rw [ses.f.comm_φTo hjk]
    apply hB.ker_stab i j hjB k hjk hk
    refine ⟨m, hjm, ?_⟩
    rw [← ses.f.comm_φTo hjm, ham, (ses.f.at_ m).map_zero]

/-! ### 4. Suite exacte a 5 termes niveau par niveau (Lemme des cinq exact) -/

structure LevelwiseFive (A₁ A₂ A₃ A₄ A₅ : DirectSystem) where
  f₁ : SysHom A₁ A₂
  f₂ : SysHom A₂ A₃
  f₃ : SysHom A₃ A₄
  f₄ : SysHom A₄ A₅
  ex₂ : ∀ i x, (f₂.at_ i).fn x = (A₃.obj i).zero ↔ ∃ y, (f₁.at_ i).fn y = x
  ex₃ : ∀ i x, (f₃.at_ i).fn x = (A₄.obj i).zero ↔ ∃ y, (f₂.at_ i).fn y = x
  ex₄ : ∀ i x, (f₄.at_ i).fn x = (A₅.obj i).zero ↔ ∃ y, (f₃.at_ i).fn y = x

/--
  Lemme des cinq exact niveau par niveau :
  A₃ admet directement le calcul fiveCalc σ₁ σ₂ σ₄ σ₅ = (cokerCalc σ₁ σ₂) ▷ (kerCalc σ₄ σ₅)
  sans aucune recherche !
-/
theorem exact_five_lemma {A₁ A₂ A₃ A₄ A₅ : DirectSystem}
    (seq : LevelwiseFive A₁ A₂ A₃ A₄ A₅)
    {σ₁ σ₂ σ₄ σ₅ : Calculation}
    (h₁ : IsCalc A₁ σ₁) (h₂ : IsCalc A₂ σ₂) (h₄ : IsCalc A₄ σ₄) (h₅ : IsCalc A₅ σ₅) :
    IsCalc A₃ (fiveCalc σ₁ σ₂ σ₄ σ₅) where
  epi_stab := by
    intro i j hj m x₃
    have hj12 : max (σ₁.α i) (σ₂.α i) ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hj₂ : σ₂.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj12
    have hj45 : σ₅.β (max (σ₄.α i) (σ₅.α i)) ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    let j₁ := max (σ₄.α i) (σ₅.α i)
    have hj₁4 : σ₄.α i ≤ j₁ := Nat.le_max_left _ _
    have hj₁5 : σ₅.α i ≤ j₁ := Nat.le_max_right _ _
    have hj₁j : j₁ ≤ j := Nat.le_trans (σ₅.β_infl j₁) hj45
    -- Relever f₃(x₃) ∈ A₄(m) au rang j₁
    obtain ⟨r, hj₁r, hmr, x₄, hx₄⟩ := h₄.epi_stab i j₁ hj₁4 m ((seq.f₃.at_ m).fn x₃)
    -- f₄(x₄) s'annule dans A₅(r), donc deja dans A₅(j) car j ≥ β₅(j₁)
    have hf₄j : (A₅.φTo j₁ j hj₁j).fn ((seq.f₄.at_ j₁).fn x₄) = (A₅.obj j).zero := by
      apply h₅.ker_stab i j₁ hj₁5 j hj₁j hj45
      refine ⟨r, hj₁r, ?_⟩
      rw [← seq.f₄.comm_φTo hj₁r, hx₄, seq.f₄.comm_φTo hmr]
      have h43 : (seq.f₄.at_ m).fn ((seq.f₃.at_ m).fn x₃) = (A₅.obj m).zero :=
        (seq.ex₄ m _).mpr ⟨x₃, rfl⟩
      rw [h43, A₅.φTo_map_zero hmr]
    rw [← seq.f₄.comm_φTo hj₁j] at hf₄j
    obtain ⟨y₃, hy₃⟩ := (seq.ex₄ j _).mp hf₄j
    -- Au rang s = max j r, φ(x₃) - φ(y₃) est dans ker(f₃) = im(f₂)
    let s := max j r
    have hjs : j ≤ s := Nat.le_max_left j r
    have hrs : r ≤ s := Nat.le_max_right j r
    have hms : m ≤ s := Nat.le_trans hmr hrs
    let d := (A₃.obj s).sub ((A₃.φTo m s hms).fn x₃) ((A₃.φTo j s hjs).fn y₃)
    have hfd : (seq.f₃.at_ s).fn d = (A₄.obj s).zero := by
      dsimp [d]
      rw [(seq.f₃.at_ s).map_sub, seq.f₃.comm_φTo hms, seq.f₃.comm_φTo hjs, hy₃,
          A₄.φTo_trans hj₁j hjs, ← A₄.φTo_trans hj₁r hrs, hx₄, A₄.φTo_trans hmr hrs]
      exact (A₄.obj s).sub_self _
    obtain ⟨a₂, ha₂⟩ := (seq.ex₃ s d).mp hfd
    -- Relever a₂ ∈ A₂(s) au rang j via h₂.epi_stab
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
    have hj12 : max (σ₁.α i) (σ₂.α i) ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj
    have hj₁ : σ₁.α i ≤ j := Nat.le_trans (Nat.le_max_left _ _) hj12
    have hj₂ : σ₂.α i ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj12
    have hj45 : σ₅.β (max (σ₄.α i) (σ₅.α i)) ≤ j := Nat.le_trans (Nat.le_max_right _ _) hj
    have hj₄ : σ₄.α i ≤ j :=
      Nat.le_trans (Nat.le_trans (Nat.le_max_left _ _) (σ₅.β_infl _)) hj45
    -- Etape 1 : saut k = β₄(j) pour annuler f₃(x₃) dans A₄(k)
    let k := σ₄.β j
    have hjk : j ≤ k := σ₄.β_infl j
    have hkl : k ≤ l := Nat.le_trans (σ₂.β_infl k) hl
    have hf₃k : (A₄.φTo j k hjk).fn ((seq.f₃.at_ j).fn x₃) = (A₄.obj k).zero := by
      apply h₄.ker_stab i j hj₄ k hjk (Nat.le_refl k)
      refine ⟨m, hjm, ?_⟩
      rw [← seq.f₃.comm_φTo hjm, hxm, (seq.f₃.at_ m).map_zero]
    rw [← seq.f₃.comm_φTo hjk] at hf₃k
    obtain ⟨x₂, hx₂⟩ := (seq.ex₃ k _).mp hf₃k
    -- Au rang m' = max k m, f₂(φ(x₂)) = 0, donc φ(x₂) = f₁(y₁)
    let m' := max k m
    have hkm' : k ≤ m' := Nat.le_max_left k m
    have hmm' : m ≤ m' := Nat.le_max_right k m
    have hf₂m' : (seq.f₂.at_ m').fn ((A₂.φTo k m' hkm').fn x₂) = (A₃.obj m').zero := by
      rw [seq.f₂.comm_φTo hkm', hx₂, A₃.φTo_trans hjk hkm', ← A₃.φTo_trans hjm hmm',
          hxm, A₃.φTo_map_zero hmm']
    obtain ⟨y₁, hy₁⟩ := (seq.ex₂ m' _).mp hf₂m'
    -- Relever y₁ ∈ A₁(m') au rang k (k ≥ j ≥ α₁(i))
    have hk₁ : σ₁.α i ≤ k := Nat.le_trans hj₁ hjk
    have hk₂ : σ₂.α i ≤ k := Nat.le_trans hj₂ hjk
    obtain ⟨r, hkr, hm'r, z₁, hz₁⟩ := h₁.epi_stab i k hk₁ m' y₁
    -- x₂ - f₁(z₁) s'annule dans A₂(r), donc deja dans A₂(l) car l ≥ β₂(k)
    have hdiff : (A₂.φTo k l hkl).fn ((A₂.obj k).sub x₂ ((seq.f₁.at_ k).fn z₁)) = (A₂.obj l).zero := by
      apply h₂.ker_stab i k hk₂ l hkl hl
      refine ⟨r, hkr, ?_⟩
      rw [A₂.φTo_map_sub hkr, ← seq.f₁.comm_φTo hkr, hz₁, seq.f₁.comm_φTo hm'r, hy₁,
          A₂.φTo_trans hkm' hm'r, (A₂.obj r).sub_self]
    rw [A₂.φTo_map_sub hkl] at hdiff
    have heq : (A₂.φTo k l hkl).fn x₂ = (A₂.φTo k l hkl).fn ((seq.f₁.at_ k).fn z₁) :=
      (A₂.obj l).eq_of_sub_eq_zero hdiff
    rw [← A₃.φTo_trans hjk hkl, ← hx₂, ← seq.f₂.comm_φTo hkl, heq, ← seq.f₁.comm_φTo hkl]
    exact (seq.ex₂ l _).mpr ⟨_, rfl⟩

/-! ### 5. Homologie effective H̆ₙ(C_*, d_*) pour un complexe a la colimite -/

/--
  Donnees d'un complexe a la colimite C_{n+1} --d_prev--> C_n --d_curr--> C_{n-1} :
  d_curr ∘ d_prev = 0 a la colimite (pas necessairement niveau par niveau !).
-/
structure ColimitComplex (C_prev C_curr C_next : DirectSystem) where
  d_prev : SysHom C_prev C_curr
  d_curr : SysHom C_curr C_next
  dd_colim_zero : ∀ i (x : (C_prev.obj i).carrier),
    ∃ (k : Nat) (hik : i ≤ k),
      (C_next.φTo i k hik).fn ((d_curr.at_ i).fn ((d_prev.at_ i).fn x)) = (C_next.obj k).zero

/--
  Relation d'equivalence sur les cycles ker(d_curr_i) :
  z₁ ~ z₂  ⟺  z₁ - z₂ ∈ im(d_prev_i) (qui est alors automatiquement dans im(d_prev_i) ∩ ker(d_curr_i)).
-/
abbrev CycleSub (cc : ColimitComplex C_prev C_curr C_next) (i : Nat) : Type _ :=
  { z : (C_curr.obj i).carrier // (cc.d_curr.at_ i).fn z = (C_next.obj i).zero }

def HomRel (cc : ColimitComplex C_prev C_curr C_next) (i : Nat)
    (z₁ z₂ : CycleSub cc i) : Prop :=
  ∃ u : (C_prev.obj i).carrier,
    (cc.d_prev.at_ i).fn u = (C_curr.obj i).sub z₁.1 z₂.1

def homSetoid (cc : ColimitComplex C_prev C_curr C_next) (i : Nat) :
    Setoid (CycleSub cc i) where
  r := HomRel cc i
  iseqv :=
    { refl := fun z => ⟨(C_prev.obj i).zero, by rw [(cc.d_prev.at_ i).map_zero, (C_curr.obj i).sub_self]⟩
      symm := fun {z₁ z₂} ⟨u, hu⟩ =>
        ⟨(C_prev.obj i).neg u, by
          rw [(cc.d_prev.at_ i).map_neg, hu]
          unfold AbGrp.sub
          apply (C_curr.obj i).eq_of_sub_eq_zero
          -- -(z1 + -z2) - (z2 + -z1) = 0
          have h0 : (C_curr.obj i).add ((C_curr.obj i).add z₁.1 ((C_curr.obj i).neg z₂.1))
                      ((C_curr.obj i).add z₂.1 ((C_curr.obj i).neg z₁.1)) = (C_curr.obj i).zero := by
            rw [(C_curr.obj i).add_assoc, ← (C_curr.obj i).add_assoc ((C_curr.obj i).neg z₂.1),
                (C_curr.obj i).neg_add, (C_curr.obj i).zero_add, (C_curr.obj i).add_neg]
          have h1 : (C_curr.obj i).add ((C_curr.obj i).neg ((C_curr.obj i).add z₁.1 ((C_curr.obj i).neg z₂.1)))
                      ((C_curr.obj i).add ((C_curr.obj i).add z₁.1 ((C_curr.obj i).neg z₂.1))
                        ((C_curr.obj i).add z₂.1 ((C_curr.obj i).neg z₁.1))) =
                    (C_curr.obj i).add ((C_curr.obj i).neg ((C_curr.obj i).add z₁.1 ((C_curr.obj i).neg z₂.1)))
                      (C_curr.obj i).zero := congrArg _ h0
          rw [← (C_curr.obj i).add_assoc, (C_curr.obj i).neg_add, (C_curr.obj i).zero_add,
              (C_curr.obj i).add_zero] at h1
          rw [← h1, (C_curr.obj i).sub_self]⟩
      trans := fun {z₁ z₂ z₃} ⟨u, hu⟩ ⟨v, hv⟩ =>
        ⟨(C_prev.obj i).add u v, by
          rw [(cc.d_prev.at_ i).map_add, hu, hv]
          unfold AbGrp.sub
          rw [(C_curr.obj i).add_assoc, ← (C_curr.obj i).add_assoc ((C_curr.obj i).neg z₂.1),
              (C_curr.obj i).neg_add, (C_curr.obj i).zero_add]⟩ }

/-- Groupe abelien H̆ₙ(C_*, d_*) au rang i. -/
def HbreveObj (cc : ColimitComplex C_prev C_curr C_next) (i : Nat) : AbGrp where
  carrier := Quotient (homSetoid cc i)
  zero := Quotient.mk (homSetoid cc i) ⟨(C_curr.obj i).zero, (cc.d_curr.at_ i).map_zero⟩
  add := Quotient.lift₂
    (fun a b => Quotient.mk (homSetoid cc i)
      ⟨(C_curr.obj i).add a.1 b.1, by rw [(cc.d_curr.at_ i).map_add, a.2, b.2, (C_next.obj i).zero_add]⟩)
    (by
      intro a₁ b₁ a₂ b₂ ⟨u, hu⟩ ⟨v, hv⟩
      apply Quotient.sound
      refine ⟨(C_prev.obj i).add u v, ?_⟩
      rw [(cc.d_prev.at_ i).map_add, hu, hv]
      exact (C_curr.obj i).sub_add_sub a₁.1 a₂.1 b₁.1 b₂.1)
  neg := Quotient.lift
    (fun a => Quotient.mk (homSetoid cc i)
      ⟨(C_curr.obj i).neg a.1, by rw [(cc.d_curr.at_ i).map_neg, a.2, (C_next.obj i).neg_zero]⟩)
    (by
      intro a b ⟨u, hu⟩
      apply Quotient.sound
      refine ⟨(C_prev.obj i).neg u, ?_⟩
      rw [(cc.d_prev.at_ i).map_neg, hu]
      let G := C_curr.obj i
      change G.neg (G.sub a.1 b.1) = G.sub (G.neg a.1) (G.neg b.1)
      have h0 : G.add (G.sub a.1 b.1) (G.sub (G.neg a.1) (G.neg b.1)) = G.zero := by
        unfold AbGrp.sub
        rw [G.add_assoc, G.add_comm (G.neg a.1), ← G.add_assoc (G.neg b.1),
            G.add_neg, G.zero_add, G.add_neg]
      have h1 := congrArg (G.add (G.neg (G.sub a.1 b.1))) h0
      rw [← G.add_assoc, G.neg_add, G.zero_add, G.add_zero] at h1
      exact h1.symm)
  add_assoc := fun a b c => by
    refine Quotient.inductionOn₃ a b c fun x y z => ?_
    apply congrArg (Quotient.mk _)
    exact Subtype.ext ((C_curr.obj i).add_assoc x.1 y.1 z.1)
  zero_add := fun a => by
    refine Quotient.inductionOn a fun x => ?_
    apply congrArg (Quotient.mk _)
    exact Subtype.ext ((C_curr.obj i).zero_add x.1)
  add_zero := fun a => by
    refine Quotient.inductionOn a fun x => ?_
    apply congrArg (Quotient.mk _)
    exact Subtype.ext ((C_curr.obj i).add_zero x.1)
  add_neg := fun a => by
    refine Quotient.inductionOn a fun x => ?_
    apply congrArg (Quotient.mk _)
    exact Subtype.ext ((C_curr.obj i).add_neg x.1)
  add_comm := fun a b => by
    refine Quotient.inductionOn₂ a b fun x y => ?_
    apply congrArg (Quotient.mk _)
    exact Subtype.ext ((C_curr.obj i).add_comm x.1 y.1)

/-- Systeme direct d'homologie effective H̆ₙ(C_*, d_*). -/
def HbreveSys (cc : ColimitComplex C_prev C_curr C_next) : DirectSystem where
  obj := HbreveObj cc
  step := fun i =>
    { fn := Quotient.lift
        (fun z => Quotient.mk (homSetoid cc (i + 1))
          ⟨(C_curr.step i).fn z.1, by rw [cc.d_curr.comm, z.2, (C_next.step i).map_zero]⟩)
        (by
          intro z₁ z₂ ⟨u, hu⟩
          apply Quotient.sound
          refine ⟨(C_prev.step i).fn u, ?_⟩
          rw [cc.d_prev.comm, hu, (C_curr.step i).map_sub])
      map_zero := by
        apply congrArg (Quotient.mk _)
        exact Subtype.ext (C_curr.step i).map_zero
      map_add := fun a b => by
        refine Quotient.inductionOn₂ a b fun x y => ?_
        apply congrArg (Quotient.mk _)
        exact Subtype.ext ((C_curr.step i).map_add x.1 y.1) }

theorem HbreveSys_φTo (cc : ColimitComplex C_prev C_curr C_next)
    {j k : Nat} (h : j ≤ k) (z : CycleSub cc j) :
    ((HbreveSys cc).φTo j k h).fn (Quotient.mk (homSetoid cc j) z) =
      Quotient.mk (homSetoid cc k)
        ⟨(C_curr.φTo j k h).fn z.1, by rw [cc.d_curr.comm_φTo h, z.2, C_next.φTo_map_zero h]⟩ := by
  induction k with
  | zero =>
    have hj : j = 0 := Nat.eq_zero_of_le_zero h
    subst hj
    have hr := (HbreveSys cc).φTo_refl 0 (Quotient.mk (homSetoid cc 0) z)
    refine hr.trans ?_
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    exact (C_curr.φTo_refl 0 z.1).symm
  | succ m ih =>
    by_cases hjm : j ≤ m
    · have hs := (HbreveSys cc).φTo_succ hjm (Quotient.mk (homSetoid cc j) z)
      refine hs.trans ?_
      rw [ih hjm]
      change Quotient.mk (homSetoid cc (m + 1)) _ = _
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      exact (C_curr.φTo_succ hjm z.1).symm
    · have hj : j = m + 1 := by omega
      subst hj
      have hr := (HbreveSys cc).φTo_refl (m + 1) (Quotient.mk (homSetoid cc (m + 1)) z)
      refine hr.trans ?_
      apply congrArg (Quotient.mk _)
      apply Subtype.ext
      exact (C_curr.φTo_refl (m + 1) z.1).symm

/--
  THEOREME D'HOMOLOGIE EFFECTIVE (Section 4 corrigee et renforcee) :
  Pour un complexe a la colimite C_{n+1} → C_n → C_{n-1} avec calculs σ_{n+1}, σ_n, σ_{n-1},
  H̆ₙ(C_*, d_*) admet directement (sans recherche !) le calcul :
      α = β_{n-1} ∘ max(α_{n+1}, α_n, α_{n-1}),   β = β_n.
  En particulier β ne croit PAS !
-/
theorem effective_homology {C_prev C_curr C_next : DirectSystem}
    (cc : ColimitComplex C_prev C_curr C_next)
    {σ_prev σ_curr σ_next : Calculation}
    (h_prev : IsCalc C_prev σ_prev)
    (h_curr : IsCalc C_curr σ_curr)
    (h_next : IsCalc C_next σ_next) :
    IsCalc (HbreveSys cc) (homCalc σ_prev σ_curr σ_next) where
  epi_stab := by
    intro i j hj m q
    refine Quotient.inductionOn q fun z_m => ?_
    let j₁ := max (σ_prev.α i) (max (σ_curr.α i) (σ_next.α i))
    have hj₁_curr : σ_curr.α i ≤ j₁ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hj₁_next : σ_next.α i ≤ j₁ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
    have hj₁j : j₁ ≤ j := Nat.le_trans (σ_next.β_infl j₁) hj
    -- Relever z_m ∈ C_n(m) au rang j₁ via h_curr.epi_stab
    obtain ⟨r, hj₁r, hmr, c₁, hc₁⟩ := h_curr.epi_stab i j₁ hj₁_curr m z_m.1
    -- d_curr(c₁) s'annule dans C_{n-1}(r), donc deja dans C_{n-1}(j) car j ≥ β_{n-1}(j₁)
    have hdj : (C_next.φTo j₁ j hj₁j).fn ((cc.d_curr.at_ j₁).fn c₁) = (C_next.obj j).zero := by
      apply h_next.ker_stab i j₁ hj₁_next j hj₁j hj
      refine ⟨r, hj₁r, ?_⟩
      rw [← cc.d_curr.comm_φTo hj₁r, hc₁, cc.d_curr.comm_φTo hmr, z_m.2, C_next.φTo_map_zero hmr]
    rw [← cc.d_curr.comm_φTo hj₁j] at hdj
    let z_j : CycleSub cc j := ⟨(C_curr.φTo j₁ j hj₁j).fn c₁, hdj⟩
    let s := max j r
    have hjs : j ≤ s := Nat.le_max_left j r
    have hrs : r ≤ s := Nat.le_max_right j r
    have hms : m ≤ s := Nat.le_trans hmr hrs
    refine ⟨s, hjs, hms, Quotient.mk (homSetoid cc j) z_j, ?_⟩
    rw [HbreveSys_φTo cc hjs, HbreveSys_φTo cc hms]
    apply congrArg (Quotient.mk _)
    apply Subtype.ext
    dsimp [z_j]
    rw [C_curr.φTo_trans hj₁j hjs, ← C_curr.φTo_trans hj₁r hrs, hc₁, C_curr.φTo_trans hmr hrs]
  ker_stab := by
    intro i j hj k hjk hk q ⟨m, hjm, hqm⟩
    refine Quotient.inductionOn q (fun z_j hqm => ?_) hqm
    rw [HbreveSys_φTo cc hjm] at hqm
    -- [φ_{j,m}(z_j)] = [0] dans H̆_n(m) signifie ∃ u_m ∈ C_{n+1}(m), d_prev(u_m) = φ_{j,m}(z_j)
    have hrel : HomRel cc m ⟨(C_curr.φTo j m hjm).fn z_j.1, _⟩ ⟨(C_curr.obj m).zero, _⟩ :=
      Quotient.exact hqm
    rcases hrel with ⟨u_m, hum⟩
    have hum' : (cc.d_prev.at_ m).fn u_m = (C_curr.φTo j m hjm).fn z_j.1 := by
      simpa [AbGrp.sub_zero] using hum
    let j₁ := max (σ_prev.α i) (max (σ_curr.α i) (σ_next.α i))
    have hj₁_prev : σ_prev.α i ≤ j₁ := Nat.le_max_left _ _
    have hj₁_curr : σ_curr.α i ≤ j₁ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
    have hj₁j : j₁ ≤ j := Nat.le_trans (σ_next.β_infl j₁) hj
    have hj_prev : σ_prev.α i ≤ j := Nat.le_trans hj₁_prev hj₁j
    have hj_curr : σ_curr.α i ≤ j := Nat.le_trans hj₁_curr hj₁j
    -- Relever u_m ∈ C_{n+1}(m) au rang j via h_prev.epi_stab !
    obtain ⟨r, hjr, hmr, u_j, huj⟩ := h_prev.epi_stab i j hj_prev m u_m
    -- Alors z_j - d_prev(u_j) s'annule dans C_n(r), donc deja dans C_n(k) car k ≥ β_n(j) !
    have hdiff : (C_curr.φTo j k hjk).fn ((C_curr.obj j).sub z_j.1 ((cc.d_prev.at_ j).fn u_j)) =
                 (C_curr.obj k).zero := by
      apply h_curr.ker_stab i j hj_curr k hjk hk
      refine ⟨r, hjr, ?_⟩
      rw [C_curr.φTo_map_sub hjr, ← cc.d_prev.comm_φTo hjr, huj, cc.d_prev.comm_φTo hmr,
          hum', C_curr.φTo_trans hjm hmr, (C_curr.obj r).sub_self]
    rw [HbreveSys_φTo cc hjk]
    apply Quotient.sound
    refine ⟨(C_prev.φTo j k hjk).fn u_j, ?_⟩
    rw [cc.d_prev.comm_φTo hjk]
    rw [C_curr.φTo_map_sub hjk] at hdiff
    have heq : (C_curr.φTo j k hjk).fn z_j.1 =
               (C_curr.φTo j k hjk).fn ((cc.d_prev.at_ j).fn u_j) :=
      (C_curr.obj k).eq_of_sub_eq_zero hdiff
    show (C_curr.φTo j k hjk).fn ((cc.d_prev.at_ j).fn u_j) =
         (C_curr.obj k).sub ((C_curr.φTo j k hjk).fn z_j.1) (C_curr.obj k).zero
    rw [(C_curr.obj k).sub_zero, heq]

/-! ### 6. Filtration de longueur m (aboutissement d'une suite spectrale) -/

/--
  Filtration de longueur m : 0 = F₀ ⊂ F₁ ⊂ ... ⊂ Fₘ = H avec gradues G_p = F_p / F_{p-1}.
  Si chaque gradue G_p admet un calcul σ_p, alors H admet le calcul foldExtRev [σ_m, ..., σ_1]
  dont l'indice tardif est la composition β₁ ∘ β₂ ∘ ... ∘ βₘ.
-/
inductive Filtration : List DirectSystem → DirectSystem → Type _ where
  | nil (Z : DirectSystem) (hZ : ∀ i (x : (Z.obj i).carrier), x = (Z.obj i).zero) :
      Filtration [] Z
  | cons {G F_prev F_curr : DirectSystem} {gs : List DirectSystem}
      (ses : LevelwiseSES F_prev F_curr G)
      (tail : Filtration gs F_prev) :
      Filtration (G :: gs) F_curr

/-- Calcul ⊥ pour un systeme identiquement nul. -/
theorem zero_isCalc {Z : DirectSystem}
    (hZ : ∀ i (x : (Z.obj i).carrier), x = (Z.obj i).zero) :
    IsCalc Z Calculation.bot where
  epi_stab := fun _ j _ m _ =>
    ⟨max j m, Nat.le_max_left _ _, Nat.le_max_right _ _, (Z.obj j).zero,
      (hZ (max j m) _).trans (hZ (max j m) _).symm⟩
  ker_stab := fun _ _ _ k _ _ _ _ => hZ k _

/--
  Note sur l'ordre de composition : dans 0 → F_{p-1} → F_p → G_p → 0,
  l'extension compose σ(F_{p-1}) ▷ σ(G_p), donc pour une filtration
  0 = F₀ ⊂ F₁ ⊂ ... ⊂ Fₘ, on obtient σ(G₁) ▷ σ(G₂) ▷ ... ▷ σ(Gₘ).
-/
def foldExtRev : List Calculation → Calculation
  | [] => Calculation.bot
  | σ :: rest => foldExtRev rest ▷ σ

theorem filtration_calc :
    ∀ {gs : List DirectSystem} {H : DirectSystem}
      (_ : Filtration gs H) (σs : List Calculation)
      (_ : gs.length = σs.length)
      (_ : ∀ (p : Nat) (hp₁ : p < gs.length) (hp₂ : p < σs.length),
        IsCalc (gs[p]'hp₁) (σs[p]'hp₂)),
      IsCalc H (foldExtRev σs)
  | [], _, Filtration.nil Z hZ, [], _, _ => zero_isCalc hZ
  | _ :: _, _, Filtration.cons ses tail, σG :: rest, hlen, hcalc => by
    have hG : IsCalc _ σG := hcalc 0 (by simp) (by simp)
    have hPrev : IsCalc _ (foldExtRev rest) :=
      filtration_calc tail rest (Nat.succ.inj hlen) (fun p hp₁ hp₂ =>
        hcalc (p + 1) (Nat.succ_lt_succ hp₁) (Nat.succ_lt_succ hp₂))
    exact ses_extension ses hPrev hG

end EffectiveHomology
