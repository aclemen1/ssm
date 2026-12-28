/-
  EffectiveHomology.Counterexample
  Preuve machine-verifiee (zero sorry) que la synchronisation naive max
  echoue sur la suite exacte courte finie :
    i = 0 : 0 → ℤ/2       → ℤ/2 ⊕ ℤ/4 → ℤ/4 → 0
    i = 1 : 0 → ℤ/2 ⊕ ℤ/2 → ℤ/2 ⊕ ℤ/4 → ℤ/2 → 0
    i ≥ 2 : 0 → ℤ/2       → ℤ/2 ⊕ ℤ/2 → ℤ/2 → 0
  alors que la composition σA ▷ σC = (max αA αC, βA ∘ βC) reussit et est optimale.
-/
import EffectiveHomology.ExactSequences

namespace EffectiveHomology.Counterexample

open Calculation

/-- Groupe cyclique ℤ/nℤ (pour n > 0) represente par Fin n. -/
abbrev ZModG (n : Nat) (hn : 0 < n) : AbGrp where
  carrier := Fin n
  zero := ⟨0, hn⟩
  add := fun a b => ⟨(a.val + b.val) % n, Nat.mod_lt _ hn⟩
  neg := fun a => ⟨(n - a.val % n) % n, Nat.mod_lt _ hn⟩
  add_assoc := fun a b c => by
    apply Fin.ext; dsimp
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  zero_add := fun a => by
    apply Fin.ext; dsimp
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero := fun a => by
    apply Fin.ext; dsimp
    rw [Nat.mod_eq_of_lt a.isLt]
  add_neg := fun a => by
    apply Fin.ext; dsimp
    have hlt : a.val < n := a.isLt
    rw [Nat.mod_eq_of_lt hlt]
    by_cases h0 : a.val = 0
    · simp [h0]
    · have hsub : n - a.val < n := by omega
      rw [Nat.mod_eq_of_lt hsub]
      have hadd : a.val + (n - a.val) = n := by omega
      rw [hadd, Nat.mod_self]
  add_comm := fun a b => by
    apply Fin.ext; dsimp; rw [Nat.add_comm]

/-- Somme directe de deux groupes abeliens. -/
abbrev ProdG (G H : AbGrp) : AbGrp where
  carrier := G.carrier × H.carrier
  zero := (G.zero, H.zero)
  add := fun p q => (G.add p.1 q.1, H.add p.2 q.2)
  neg := fun p => (G.neg p.1, H.neg p.2)
  add_assoc := fun _ _ _ => Prod.ext (G.add_assoc _ _ _) (H.add_assoc _ _ _)
  zero_add := fun _ => Prod.ext (G.zero_add _) (H.zero_add _)
  add_zero := fun _ => Prod.ext (G.add_zero _) (H.add_zero _)
  add_neg := fun _ => Prod.ext (G.add_neg _) (H.add_neg _)
  add_comm := fun _ _ => Prod.ext (G.add_comm _ _) (H.add_comm _ _)

abbrev Z2 : AbGrp := ZModG 2 (by decide)
abbrev Z4 : AbGrp := ZModG 4 (by decide)

def mod42 : AddHom Z4 Z2 where
  fn := fun x => ⟨x.val % 2, Nat.mod_lt _ (by decide)⟩
  map_zero := rfl
  map_add := fun a b => by apply Fin.ext; dsimp; omega

/-- Systeme A : ℤ/2 --in1--> ℤ/2 ⊕ ℤ/2 --pr1--> ℤ/2 --id--> ... -/
def A_ce : DirectSystem where
  obj
    | 1 => ProdG Z2 Z2
    | _ => Z2
  step
    | 0 => { fn := fun a => (a, Z2.zero), map_zero := rfl, map_add := fun _ _ => rfl }
    | 1 => { fn := Prod.fst, map_zero := rfl, map_add := fun _ _ => rfl }
    | _ + 2 => AddHom.idHom Z2

/-- Systeme B : ℤ/2 ⊕ ℤ/4 --id--> ℤ/2 ⊕ ℤ/4 --(id,mod2)--> ℤ/2 ⊕ ℤ/2 --id--> ... -/
def B_ce : DirectSystem where
  obj
    | 0 => ProdG Z2 Z4
    | 1 => ProdG Z2 Z4
    | _ + 2 => ProdG Z2 Z2
  step
    | 0 => AddHom.idHom (ProdG Z2 Z4)
    | 1 =>
      { fn := fun p => (p.1, mod42.fn p.2)
        map_zero := rfl
        map_add := fun p q => Prod.ext rfl (mod42.map_add p.2 q.2) }
    | _ + 2 => AddHom.idHom (ProdG Z2 Z2)

/-- Systeme C : ℤ/4 --mod2--> ℤ/2 --id--> ... -/
def C_ce : DirectSystem where
  obj
    | 0 => Z4
    | _ + 1 => Z2
  step
    | 0 => mod42
    | _ + 1 => AddHom.idHom Z2

/-- Suite exacte courte niveau par niveau 0 → A_ce → B_ce → C_ce → 0. -/
def ses_ce : LevelwiseSES A_ce B_ce C_ce where
  f :=
    { at_ := fun
        | 0 => { fn := fun a => (a, Z4.zero), map_zero := rfl, map_add := fun _ _ => rfl }
        | 1 =>
          { fn := fun p => (p.1, ⟨(2 * p.2.val) % 4, Nat.mod_lt _ (by decide)⟩)
            map_zero := rfl
            map_add := fun p q => by
              apply Prod.ext
              · rfl
              · apply Fin.ext
                change (2 * ((p.2.val + q.2.val) % 2)) % 4 = (2 * p.2.val % 4 + 2 * q.2.val % 4) % 4
                omega }
        | _ + 2 => { fn := fun a => (a, Z2.zero), map_zero := rfl, map_add := fun _ _ => rfl }
      comm := fun i x => by
        match i with
        | 0 => rfl
        | 1 =>
          apply Prod.ext
          · rfl
          · apply Fin.ext; change (0 : Nat) = (2 * x.2.val % 4) % 2; omega
        | _ + 2 => rfl }
  g :=
    { at_ := fun
        | 0 => { fn := Prod.snd, map_zero := rfl, map_add := fun _ _ => rfl }
        | 1 =>
          { fn := fun p => mod42.fn p.2
            map_zero := rfl
            map_add := fun p q => mod42.map_add p.2 q.2 }
        | _ + 2 => { fn := Prod.snd, map_zero := rfl, map_add := fun _ _ => rfl }
      comm := fun i x => by
        match i with
        | 0 => rfl
        | 1 => rfl
        | _ + 2 => rfl }
  f_inj := fun i a ha => by
    match i with
    | 0 => exact congrArg Prod.fst ha
    | 1 =>
      have h1 : a.1 = Z2.zero := congrArg Prod.fst ha
      have h2 : (2 * a.2.val) % 4 = 0 := congrArg (fun p => (Prod.snd p).val) ha
      apply Prod.ext
      · exact h1
      · apply Fin.ext; change a.2.val = 0; have := a.2.isLt; omega
    | _ + 2 => exact congrArg Prod.fst ha
  g_surj := fun i c => by
    match i with
    | 0 => exact ⟨(Z2.zero, c), rfl⟩
    | 1 =>
      refine ⟨(Z2.zero, ⟨c.val, by have := c.isLt; omega⟩), ?_⟩
      apply Fin.ext; dsimp [mod42]; have := c.isLt; omega
    | _ + 2 => exact ⟨(Z2.zero, c), rfl⟩
  exact_fg := fun i b => by
    match i with
    | 0 =>
      constructor
      · intro h; exact ⟨b.1, Prod.ext rfl h.symm⟩
      · rintro ⟨a, ha⟩; exact (congrArg Prod.snd ha).symm
    | 1 =>
      constructor
      · intro h
        have hv : b.2.val % 2 = 0 := congrArg Fin.val h
        have hlt : b.2.val < 4 := b.2.isLt
        refine ⟨(b.1, ⟨b.2.val / 2, by omega⟩), ?_⟩
        apply Prod.ext
        · rfl
        · apply Fin.ext; change (2 * (b.2.val / 2)) % 4 = b.2.val; omega
      · rintro ⟨a, ha⟩
        have hv := congrArg (fun p => (Prod.snd p).val) ha
        apply Fin.ext; dsimp [mod42, C_ce] at hv ⊢
        have := a.2.isLt; omega
    | _ + 2 =>
      constructor
      · intro h; exact ⟨b.1, Prod.ext rfl h.symm⟩
      · rintro ⟨a, ha⟩; exact (congrArg Prod.snd ha).symm

/-- Calcul optimal pour A_ce : α(i) = i, β(0) = 0, β(1) = 2, β(j ≥ 2) = j. -/
def σA_ce : Calculation where
  α := id
  β := fun j => if j = 1 then 2 else j
  α_infl := fun _ => Nat.le_refl _
  α_mono := fun h => h
  β_infl := fun j => by split <;> omega
  β_mono := fun {j k} h => by split <;> split <;> omega

/-- Calcul optimal pour C_ce : α(i) = i, β(j) = max 1 j. -/
def σC_ce : Calculation where
  α := id
  β := fun j => max 1 j
  α_infl := fun _ => Nat.le_refl _
  α_mono := fun h => h
  β_infl := fun j => Nat.le_max_right 1 j
  β_mono := fun h => max_le_max (Nat.le_refl 1) h

private theorem A_φTo_ge2 (n k : Nat) (h : n + 2 ≤ k + 2) (x : Fin 2) :
    (A_ce.φTo (n + 2) (k + 2) h).fn x = x := by
  induction k with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    exact A_ce.φTo_refl 2 x
  | succ m ih =>
    by_cases hnm : n + 2 ≤ m + 2
    · exact (A_ce.φTo_succ hnm x).trans (ih hnm)
    · have hn : n = m + 1 := by omega
      subst hn
      exact A_ce.φTo_refl (m + 3) x

private theorem A_φTo_02 (x : Fin 2) :
    (A_ce.φTo 0 2 (by omega)).fn x = x := by
  have h1 := A_ce.φTo_succ (j := 0) (k := 1) (by omega) x
  have h0 := A_ce.φTo_succ (j := 0) (k := 0) (by omega) x
  have hr := A_ce.φTo_refl 0 x
  exact h1.trans (congrArg (A_ce.step 1).fn (h0.trans (congrArg (A_ce.step 0).fn hr)))

private theorem A_φTo_12 (x : Fin 2 × Fin 2) :
    (A_ce.φTo 1 2 (by omega)).fn x = x.1 := by
  have h1 := A_ce.φTo_succ (j := 1) (k := 1) (by omega) x
  have hr := A_ce.φTo_refl 1 x
  exact h1.trans (congrArg (A_ce.step 1).fn hr)

/-- Preuve que σA_ce est un calcul valide pour A_ce. -/
theorem hA_ce : IsCalc A_ce σA_ce where
  epi_stab := by
    intro _ j _ m x
    let r := max j m
    have hjk : j ≤ r + 2 := by omega
    have hmk : m ≤ r + 2 := by omega
    let v : Fin 2 := (A_ce.φTo m (r + 2) hmk).fn x
    match j with
    | 0 =>
      refine ⟨r + 2, hjk, hmk, v, ?_⟩
      have h02 : (0 : Nat) ≤ 2 := by omega
      have h2k : 2 ≤ r + 2 := by omega
      have ht := A_ce.φTo_trans h02 h2k v
      exact ht.symm.trans ((congrArg (A_ce.φTo 2 (r + 2) h2k).fn (A_φTo_02 v)).trans (A_φTo_ge2 0 r h2k v))
    | 1 =>
      refine ⟨r + 2, hjk, hmk, (v, Z2.zero), ?_⟩
      have h12 : (1 : Nat) ≤ 2 := by omega
      have h2k : 2 ≤ r + 2 := by omega
      have ht := A_ce.φTo_trans h12 h2k (v, Z2.zero)
      exact ht.symm.trans ((congrArg (A_ce.φTo 2 (r + 2) h2k).fn (A_φTo_12 (v, Z2.zero))).trans (A_φTo_ge2 0 r h2k v))
    | n + 2 =>
      refine ⟨r + 2, hjk, hmk, v, ?_⟩
      exact A_φTo_ge2 n r hjk v
  ker_stab := by
    intro _ j _ k hjk hk x ⟨m, hjm, hxm⟩
    match j with
    | 0 =>
      have hx0 : x = (A_ce.obj 0).zero := by
        match m with
        | 0 => exact (A_ce.φTo_refl 0 x).symm.trans hxm
        | 1 =>
          have hs := A_ce.φTo_succ (j := 0) (k := 0) (by omega) x
          have hr := A_ce.φTo_refl 0 x
          have h1 : (A_ce.step 0).fn x = (A_ce.obj 1).zero := by
            rw [← hr, ← hs]; exact hxm
          exact congrArg Prod.fst h1
        | n + 2 =>
          have ht := A_ce.φTo_trans (by omega : 0 ≤ 2) (by omega : 2 ≤ n + 2) x
          have h2 : (A_ce.φTo 0 (n + 2) (by omega)).fn x = x :=
            ht.symm.trans ((congrArg (A_ce.φTo 2 (n + 2) (by omega)).fn (A_φTo_02 x)).trans
              (A_φTo_ge2 0 n (by omega) x))
          exact h2.symm.trans hxm
      rw [hx0, A_ce.φTo_map_zero hjk]
    | 1 =>
      have hk2 : 2 ≤ k := by dsimp [σA_ce] at hk; exact hk
      have hx1 : x.1 = (A_ce.obj 2).zero := by
        match m with
        | 0 => omega
        | 1 =>
          have h1 := (A_ce.φTo_refl 1 x).symm.trans hxm
          exact congrArg Prod.fst h1
        | n + 2 =>
          have ht := A_ce.φTo_trans (by omega : 1 ≤ 2) (by omega : 2 ≤ n + 2) x
          have h2 : (A_ce.φTo 1 (n + 2) (by omega)).fn x = x.1 :=
            ht.symm.trans ((congrArg (A_ce.φTo 2 (n + 2) (by omega)).fn (A_φTo_12 x)).trans
              (A_φTo_ge2 0 n (by omega) x.1))
          exact h2.symm.trans hxm
      have ht := A_ce.φTo_trans (by omega : 1 ≤ 2) hk2 x
      exact ht.symm.trans ((congrArg (A_ce.φTo 2 k hk2).fn (A_φTo_12 x)).trans
        ((congrArg (A_ce.φTo 2 k hk2).fn hx1).trans (A_ce.φTo_map_zero hk2)))
    | n + 2 =>
      match m with
      | 0 => omega
      | 1 => omega
      | r + 2 =>
        have hx0 : x = (A_ce.obj (n + 2)).zero := (A_φTo_ge2 n r hjm x).symm.trans hxm
        rw [hx0, A_ce.φTo_map_zero hjk]

private theorem C_φTo_ge1 (n k : Nat) (h : n + 1 ≤ k + 1) (x : Fin 2) :
    (C_ce.φTo (n + 1) (k + 1) h).fn x = x := by
  induction k with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    exact C_ce.φTo_refl 1 x
  | succ m ih =>
    by_cases hnm : n + 1 ≤ m + 1
    · exact (C_ce.φTo_succ hnm x).trans (ih hnm)
    · have hn : n = m + 1 := by omega
      subst hn
      exact C_ce.φTo_refl (m + 2) x

/-- Preuve que σC_ce est un calcul valide pour C_ce. -/
theorem hC_ce : IsCalc C_ce σC_ce where
  epi_stab := by
    intro _ j _ m x
    let r := max j m
    have hjk : j ≤ r + 1 := by omega
    have hmk : m ≤ r + 1 := by omega
    let v : Fin 2 := (C_ce.φTo m (r + 1) hmk).fn x
    match j with
    | 0 =>
      let y0 : Fin 4 := ⟨v.val, by have := v.isLt; omega⟩
      refine ⟨r + 1, hjk, hmk, y0, ?_⟩
      have h01 : (0 : Nat) ≤ 1 := by omega
      have h1k : 1 ≤ r + 1 := by omega
      have ht := C_ce.φTo_trans h01 h1k y0
      have hstep : (C_ce.φTo 0 1 h01).fn y0 = v := by
        have hs := C_ce.φTo_succ (j := 0) (k := 0) (by omega) y0
        have hr := C_ce.φTo_refl 0 y0
        refine hs.trans ((congrArg (C_ce.step 0).fn hr).trans ?_)
        apply Fin.ext; dsimp [C_ce, mod42, y0]; have := v.isLt; omega
      exact ht.symm.trans ((congrArg (C_ce.φTo 1 (r + 1) h1k).fn hstep).trans (C_φTo_ge1 0 r h1k v))
    | n + 1 =>
      refine ⟨r + 1, hjk, hmk, v, ?_⟩
      exact C_φTo_ge1 n r hjk v
  ker_stab := by
    intro _ j _ k hjk hk x ⟨m, hjm, hxm⟩
    match j with
    | 0 =>
      have hk1 : 1 ≤ k := by dsimp [σC_ce] at hk; omega
      have h01 : (C_ce.φTo 0 1 (by omega)).fn x = (C_ce.obj 1).zero := by
        match m with
        | 0 =>
          have hx0 : x = (C_ce.obj 0).zero := (C_ce.φTo_refl 0 x).symm.trans hxm
          rw [hx0]; exact C_ce.φTo_map_zero _
        | n + 1 =>
          have ht := C_ce.φTo_trans (by omega : 0 ≤ 1) (by omega : 1 ≤ n + 1) x
          have h1 : (C_ce.φTo 0 (n + 1) (by omega)).fn x = (C_ce.φTo 0 1 (by omega)).fn x :=
            ht.symm.trans (C_φTo_ge1 0 n (by omega) _)
          exact h1.symm.trans hxm
      have ht := C_ce.φTo_trans (by omega : 0 ≤ 1) hk1 x
      exact ht.symm.trans ((congrArg (C_ce.φTo 1 k hk1).fn h01).trans (C_ce.φTo_map_zero hk1))
    | n + 1 =>
      match m with
      | 0 => omega
      | r + 1 =>
        have hx0 : x = (C_ce.obj (n + 1)).zero := (C_φTo_ge1 n r hjm x).symm.trans hxm
        rw [hx0, C_ce.φTo_map_zero hjk]

/-- THEOREME POSITIF : la composition σA_ce ▷ σC_ce est un calcul valide pour B_ce. -/
theorem ce_extComp_valid : IsCalc B_ce (σA_ce ▷ σC_ce) :=
  ses_extension ses_ce hA_ce hC_ce

/-- THEOREME NEGATIF (CONTRE-EXEMPLE FORMEL) : la synchronisation naive max ECHOUE pour B_ce ! -/
theorem ce_sync_fails : ¬ IsCalc B_ce (σA_ce ⊔ᶜ σC_ce) := by
  intro hbad
  let b0 : Fin 2 × Fin 4 := (⟨0, by decide⟩, ⟨2, by decide⟩)
  have hb2 : (B_ce.φTo 0 2 (by omega)).fn b0 = (B_ce.obj 2).zero := by
    have h2 := B_ce.φTo_succ (j := 0) (k := 1) (by omega) b0
    have h1 := B_ce.φTo_succ (j := 0) (k := 0) (by omega) b0
    have h0 := B_ce.φTo_refl 0 b0
    refine h2.trans ((congrArg (B_ce.step 1).fn (h1.trans (congrArg (B_ce.step 0).fn h0))).trans ?_)
    dsimp [B_ce, mod42, b0]; rfl
  have hzero1 : (B_ce.φTo 0 1 (by omega)).fn b0 = (B_ce.obj 1).zero :=
    hbad.ker_stab 0 0 (by decide) 1 (by omega) (by decide) b0 ⟨2, by omega, hb2⟩
  have h1 := B_ce.φTo_succ (j := 0) (k := 0) (by omega) b0
  have h0 := B_ce.φTo_refl 0 b0
  have heq : (B_ce.step 0).fn b0 = (B_ce.obj 1).zero :=
    ((congrArg (B_ce.step 0).fn h0).symm.trans h1.symm).trans hzero1
  have hv : (2 : Nat) = 0 := congrArg (fun p => (Prod.snd p).val) heq
  omega

end EffectiveHomology.Counterexample
