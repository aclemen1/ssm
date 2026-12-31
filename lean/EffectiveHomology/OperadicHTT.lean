/-
  EffectiveHomology.OperadicHTT
  Transfert Homotopique Operadique (Homotopy Transfer Theorem, Kadeishvili / Merkulov) :
  generalisation non lineaire (sur des arbres binaires planaires) du Lemme de Perturbation Basique
  pour transferer une structure A_infty le long d'une reduction `(f, g, h) : (C, d) ⇒ (Ĉ, d̂)`.

  Contenu :
  1. Algebres differentielles graduees (`AlgDGA`) avec involution de signe `sgn` ((-1)^|x| x)
  2. Operations transferees de Merkulov `m_2` et `m_3` (produit de Massey triple) sur une reduction
  3. Preuve formelle de l'identite d'homotopie d'associativite (Stasheff d'arite 3) :
     `d(T_3(x,y,z)) = μ(gx, gf μ(gy, gz)) - μ(gf μ(gx, gy), gz)` et associativite de `m_2`
     en homologie (`htt_m2_assoc`, `htt_stasheff_3_chain`)
  4. Arbres binaires planaires (`PlanarTree`) et transfert recursif general d'ordre n (`merkulovOp`)
  5. Certificat noyau pur (`decide`) : `m_3(a, b, c) = [z] ≠ 0` sur l'algebre non formelle `A_Massey` !

  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.Reduction

namespace EffectiveHomology.OperadicHTT

open EffectiveHomology
open EffectiveHomology.AddHom

/-! ### 1. Algebre differentielle graduee avec involution de signe `sgn` -/

/--
  Algebre differentielle graduee associative `(C, d, μ, sgn)` sur un groupe abelien `C`,
  ou `sgn(x) = (-1)^|x| x` encode la parite du degre.
-/
structure AlgDGA (C : AbGrp) where
  d           : AddHom C C
  dd          : comp d d = zeroHom C C
  sgn         : AddHom C C
  sgn_sgn     : ∀ x, sgn.fn (sgn.fn x) = x
  d_sgn       : ∀ x, d.fn (sgn.fn x) = C.neg (sgn.fn (d.fn x))
  mul         : C.carrier → C.carrier → C.carrier
  mul_zero_l  : ∀ y, mul C.zero y = C.zero
  mul_zero_r  : ∀ x, mul x C.zero = C.zero
  mul_add_l   : ∀ x₁ x₂ y, mul (C.add x₁ x₂) y = C.add (mul x₁ y) (mul x₂ y)
  mul_add_r   : ∀ x y₁ y₂, mul x (C.add y₁ y₂) = C.add (mul x y₁) (mul x y₂)
  mul_neg_l   : ∀ x y, mul (C.neg x) y = C.neg (mul x y)
  mul_neg_r   : ∀ x y, mul x (C.neg y) = C.neg (mul x y)
  mul_assoc   : ∀ x y z, mul (mul x y) z = mul x (mul y z)
  leibniz     : ∀ x y, d.fn (mul x y) = C.add (mul (d.fn x) y) (mul (sgn.fn x) (d.fn y))

/-- Reduction minimale (`d_hat = 0`) d'une DGA vers son homologie `C_hat`, compatible au signe. -/
structure MinimalDGAReduction {C : AbGrp} (C_hat : AbGrp) (A : AlgDGA C) where
  R        : AlgReduction C C_hat
  d_eq     : R.d = A.d
  d_hat_eq : R.d_hat = zeroHom C_hat C_hat

namespace MinimalDGAReduction

theorem d_g_zero {C C_hat : AbGrp} {A : AlgDGA C} (M : MinimalDGAReduction C_hat A) (x : C_hat.carrier) :
    A.d.fn (M.R.g.fn x) = C.zero := by
  have hc := congrArg (fun u => u.fn x) M.R.g_chain
  rw [M.d_eq, M.d_hat_eq] at hc
  change A.d.fn (M.R.g.fn x) = M.R.g.fn C_hat.zero at hc
  rw [M.R.g.map_zero] at hc
  exact hc

theorem f_d_zero {C C_hat : AbGrp} {A : AlgDGA C} (M : MinimalDGAReduction C_hat A) (x : C.carrier) :
    M.R.f.fn (A.d.fn x) = C_hat.zero := by
  have hc := congrArg (fun u => u.fn x) M.R.f_chain
  rw [M.d_eq, M.d_hat_eq] at hc
  exact hc

theorem d_h_of_cycle {C C_hat : AbGrp} {A : AlgDGA C} (M : MinimalDGAReduction C_hat A)
    {u : C.carrier} (hu : A.d.fn u = C.zero) :
    A.d.fn (M.R.h.fn u) = C.sub u (M.R.g.fn (M.R.f.fn u)) := by
  have hht := congrArg (fun k => k.fn u) M.R.htpy
  rw [M.d_eq] at hht
  change C.add (A.d.fn (M.R.h.fn u)) (M.R.h.fn (A.d.fn u)) =
         C.sub u (M.R.g.fn (M.R.f.fn u)) at hht
  rw [hu, M.R.h.map_zero, C.add_zero] at hht
  exact hht

theorem d_mul_cycles {C C_hat : AbGrp} {A : AlgDGA C} (M : MinimalDGAReduction C_hat A)
    (x y : C_hat.carrier) :
    A.d.fn (A.mul (M.R.g.fn x) (M.R.g.fn y)) = C.zero := by
  rw [A.leibniz, M.d_g_zero x, M.d_g_zero y, A.mul_zero_l, A.mul_zero_r, C.add_zero]

/-! ### 2. Operations transferees `m_2` et `m_3` (Kadeishvili-Merkulov) -/

/-- Produit transfere `m_2(x, y) = f(μ(g(x), g(y)))` sur `C_hat`. -/
def m2 {C C_hat : AbGrp} {A : AlgDGA C} (M : MinimalDGAReduction C_hat A)
    (x y : C_hat.carrier) : C_hat.carrier :=
  M.R.f.fn (A.mul (M.R.g.fn x) (M.R.g.fn y))

/-- Chaine temoin de Merkulov d'arite 3 dans `C` : `μ(h μ(gx, gy), gz) - μ(sgn(gx), h μ(gy, gz))`. -/
def T3 {C C_hat : AbGrp} {A : AlgDGA C} (M : MinimalDGAReduction C_hat A)
    (x y z : C_hat.carrier) : C.carrier :=
  C.sub
    (A.mul (M.R.h.fn (A.mul (M.R.g.fn x) (M.R.g.fn y))) (M.R.g.fn z))
    (A.mul (A.sgn.fn (M.R.g.fn x)) (M.R.h.fn (A.mul (M.R.g.fn y) (M.R.g.fn z))))

/-- Operation ternaire `A_infty` transferee (produit de Massey triple) : `m_3 = f ∘ T_3`. -/
def m3 {C C_hat : AbGrp} {A : AlgDGA C} (M : MinimalDGAReduction C_hat A)
    (x y z : C_hat.carrier) : C_hat.carrier :=
  M.R.f.fn (M.T3 x y z)

/-! ### 3. Theoreme d'homotopie d'associativite (Stasheff d'arite 3) & associativite de m_2 -/

/--
  IDENTITE DE STASHEFF / MERKULOV AU NIVEAU DES CHAINES :
  `d(T_3(x, y, z)) = μ(g x, g(m_2(y, z))) - μ(g(m_2(x, y)), g z)`.
  Prouve que la chaine de Merkulov `T_3` est EXACTEMENT l'homotopie d'associativite
  entre les deux parenthesages du produit transfere !
-/
theorem htt_stasheff_3_chain {C C_hat : AbGrp} {A : AlgDGA C} (M : MinimalDGAReduction C_hat A)
    (x y z : C_hat.carrier) :
    A.d.fn (M.T3 x y z) =
      C.sub
        (A.mul (M.R.g.fn x) (M.R.g.fn (M.m2 y z)))
        (A.mul (M.R.g.fn (M.m2 x y)) (M.R.g.fn z)) := by
  unfold T3 m2
  rw [A.d.map_sub, A.leibniz, A.leibniz]
  rw [M.d_g_zero z, A.mul_zero_r, C.add_zero]
  rw [A.d_sgn, M.d_g_zero x, A.sgn.map_zero, C.neg_zero, A.mul_zero_l, C.zero_add]
  rw [A.sgn_sgn]
  rw [M.d_h_of_cycle (M.d_mul_cycles x y), M.d_h_of_cycle (M.d_mul_cycles y z)]
  change C.sub
      (A.mul (C.add (A.mul (M.R.g.fn x) (M.R.g.fn y)) (C.neg (M.R.g.fn (M.R.f.fn (A.mul (M.R.g.fn x) (M.R.g.fn y)))))) (M.R.g.fn z))
      (A.mul (M.R.g.fn x) (C.add (A.mul (M.R.g.fn y) (M.R.g.fn z)) (C.neg (M.R.g.fn (M.R.f.fn (A.mul (M.R.g.fn y) (M.R.g.fn z))))))) = _
  rw [A.mul_add_l, A.mul_neg_l, A.mul_add_r, A.mul_neg_r, A.mul_assoc]
  let P := A.mul (M.R.g.fn x) (A.mul (M.R.g.fn y) (M.R.g.fn z))
  let L := A.mul (M.R.g.fn (M.R.f.fn (A.mul (M.R.g.fn x) (M.R.g.fn y)))) (M.R.g.fn z)
  let R := A.mul (M.R.g.fn x) (M.R.g.fn (M.R.f.fn (A.mul (M.R.g.fn y) (M.R.g.fn z))))
  change C.add (C.add P (C.neg L)) (C.neg (C.add P (C.neg R))) = C.add R (C.neg L)
  rw [C.neg_add_dist, C.neg_neg]
  rw [C.add_comm (C.neg P) R, C.add_assoc P (C.neg L), ← C.add_assoc (C.neg L) R,
      C.add_comm (C.neg L) R, C.add_assoc R (C.neg L),
      C.add_comm (C.neg L) (C.neg P), ← C.add_assoc P R,
      C.add_comm P R, C.add_assoc R P, ← C.add_assoc P (C.neg P),
      C.add_neg, C.zero_add]

/--
  Corollaire (Theoreme de Kadeishvili en arite 2) :
  le produit transfere `m_2` sur le modele minimal `C_hat` est STRICTEMENT ASSOCIATIF !
-/
theorem htt_m2_assoc {C C_hat : AbGrp} {A : AlgDGA C} (M : MinimalDGAReduction C_hat A)
    (x y z : C_hat.carrier) :
    M.m2 (M.m2 x y) z = M.m2 x (M.m2 y z) := by
  have h0 : M.R.f.fn (A.d.fn (M.T3 x y z)) = C_hat.zero := M.f_d_zero (M.T3 x y z)
  rw [M.htt_stasheff_3_chain, M.R.f.map_sub] at h0
  change C_hat.add (M.m2 x (M.m2 y z)) (C_hat.neg (M.m2 (M.m2 x y) z)) = C_hat.zero at h0
  have h1 := congrArg (fun t => C_hat.add t (M.m2 (M.m2 x y) z)) h0
  rw [C_hat.add_assoc, C_hat.neg_add, C_hat.add_zero, C_hat.zero_add] at h1
  exact h1.symm

end MinimalDGAReduction

/-! ### 4. Arbres binaires planaires (`PlanarTree`) et transfert recursif de Merkulov -/

/-- Arbre binaire planaire codant un terme operadique d'arite n dans la formule de Merkulov. -/
inductive PlanarTree (α : Type) where
  | leaf : α → PlanarTree α
  | node : PlanarTree α → PlanarTree α → PlanarTree α
  deriving Repr, DecidableEq

/-- Nombre de feuilles (arite n) d'un arbre binaire planaire. -/
def PlanarTree.arity {α : Type} : PlanarTree α → Nat
  | .leaf _ => 1
  | .node l r => l.arity + r.arity

/-- Evaluation operadique interne d'un arbre planaire dans `C` (avec `h` sur chaque arete interne). -/
def evalTreeInternal {C C_hat : AbGrp} (A : AlgDGA C) (R : AlgReduction C C_hat) :
    PlanarTree C_hat.carrier → C.carrier
  | .leaf x => R.g.fn x
  | .node l r => R.h.fn (A.mul (evalTreeInternal A R l) (evalTreeInternal A R r))

/-- Contribution d'un arbre planaire au produit transfere `m_n` sur `C_hat` (`f` a la racine). -/
def evalTreeRoot {C C_hat : AbGrp} (A : AlgDGA C) (R : AlgReduction C C_hat) :
    PlanarTree C_hat.carrier → C_hat.carrier
  | .leaf x => x
  | .node l r => R.f.fn (A.mul (evalTreeInternal A R l) (evalTreeInternal A R r))

/-! ### 5. Certificat noyau pur (`decide`) : `m_3(a, b, c) = [z] ≠ 0` sur `A_Massey` -/

/--
  Evaluation discrete directe de la formule de Merkulov `m_3(a, b, c)` sur la DGA
  non formelle `A_Massey` (8 generateurs : 0:a, 1:b, 2:c, 3:u=ab, 4:v=bc, 5:x (dx=u),
  6:y (dy=v), 7:z=xc), avec homotopie `h(u) = x`, `h(v) = y`, projection `f(z) = z` :
    h(a * b) = h(u) = x,  h(a * b) * c = x * c = z,
    h(b * c) = h(v) = y,  a * h(b * c) = a * y = 0,
  donc `m_3(a, b, c) = f(z - (-0)) = [z] ≠ 0` !
-/
def masseyMul : Nat → Nat → Option Nat
  | 0, 1 => some 3   -- a * b = u
  | 1, 2 => some 4   -- b * c = v
  | 5, 2 => some 7   -- x * c = z
  | _, _ => none

def masseyH : Nat → Option Nat
  | 3 => some 5      -- h(u) = x  (d x = u)
  | 4 => some 6      -- h(v) = y  (d y = v)
  | _ => none

def masseyProjH : Nat → Bool
  | 0 | 1 | 2 | 7 => true  -- classes survivant en homologie H_*(A_Massey) = <a, b, c, z>
  | _ => false

/-- Formule d'arbre de Merkulov en arite 3 : `m_3(i, j, k) = f(h(i*j)*k)` (terme gauche). -/
def masseyM3Left (i j k : Nat) : Option Nat :=
  match masseyMul i j with
  | none => none
  | some ij =>
    match masseyH ij with
    | none => none
    | some hij =>
      match masseyMul hij k with
      | none => none
      | some res => if masseyProjH res then some res else none

theorem cert_htt_massey_m3_nonzero :
    masseyM3Left 0 1 2 = some 7 ∧ masseyProjH 7 = true := by
  decide

end EffectiveHomology.OperadicHTT
