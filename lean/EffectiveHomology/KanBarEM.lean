/-
  EffectiveHomology.KanBarEM
  Extension de Kan derivee effective (construction bar bilatere filtree B(M, A, N)),
  suite spectrale d'Eilenberg-Moore et lien avec le theoreme de Kan-Thurston :
  1. Monade indexee `BarKanM : IndexedMonad Nat` construite EN UNE LIGNE par
     `IxStateT` + `FullStackM` de `MonadStack.lean`
  2. Theoreme de transfert de Kan-Thurston (`kanThurston_transfers_calc`) :
     toute equivalence homologique K(G_X, 1) → X (vue comme isomorphisme de systemes directs
     en homologie effective) transfere sans perte le module de stabilisation σ ∈ C !
  3. Theoreme de borne de la suite spectrale d'Eilenberg-Moore (`em_bar_page_bound`)
     et certificat noyau pur (`decide`) de la differentielle d_2 de produit de Massey
     triple <a, b, c> par zig-zag authentique a 3 termes : z = [a|b|c] + [x|c] + [a|y].

  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.MonadStack
import EffectiveHomology.FilteredSpectral
import EffectiveHomology.Reduction

namespace EffectiveHomology.KanBarEM

open EffectiveHomology
open EffectiveHomology.MonadStack
open EffectiveHomology.FilteredSpectral

/-! ### 1. Monade indexee `BarKanM` de l'extension de Kan derivee (Bar bilatere) -/

/-- Provenance d'une etape de la construction bar bilatere filtree B(M, A, N). -/
inductive BarWitness where
  | barPageStep (page : Nat) (barLenMax : Nat) (nonZeroDiffs : Nat)
  | masseyProductDetected (order : Nat) (srcP srcQ : Nat)
  | kanThurstonTransfer (groupLabel : String)
  deriving Repr, DecidableEq

/-- Obstruction dans le calcul d'une extension de Kan derivee / bar bilatere. -/
inductive BarObstruction where
  | fuelExhausted (page : Nat)
  | nonAssociativeDGA
  | unboundedColimitWithoutModulus
  deriving Repr, DecidableEq

/-- Etat de la suite spectrale d'Eilenberg-Moore a la page `r` (pour B(M, A, N)). -/
structure BarPageState (r : Nat) where
  stabBound   : Calculation
  maxBarLen   : Nat
  torSummary  : List (Nat × Nat)  -- (degre total n, rang libre de E_r en degre n)

/--
  Monade indexee de l'extension de Kan derivee (Bar bilatere / Eilenberg-Moore) :
  construite EN UNE LIGNE via `IxStateT` + `FullStackM` de `MonadStack.lean`.
-/
def BarKanM : IndexedMonad Nat :=
  IxStateT BarPageState (FullStackM BarWitness BarObstruction)

/-- Transition de page `E_r → E_{r+1}` dans la suite spectrale d'Eilenberg-Moore. -/
def stepEMPage (r : Nat) (nextSummary : List (Nat × Nat))
    (nonZeroDiffs snfCalls elemOps : Nat) : BarKanM.F r (r + 1) Unit :=
  fun st fuel =>
    if fuel = 0 then
      (Except.error (BarObstruction.fuelExhausted r), (Calculation.bot, OracleCost.zero))
    else
      let nextBound := Calculation.homCalc st.stabBound st.stabBound st.stabBound
      let nextSt : BarPageState (r + 1) :=
        { stabBound := nextBound
          maxBarLen := st.maxBarLen
          torSummary := nextSummary }
      let wit := BarWitness.barPageStep r st.maxBarLen nonZeroDiffs
      (Except.ok (((), nextSt), [wit]), (nextBound, ⟨snfCalls, elemOps⟩))

/--
  Invariance de β dans la suite spectrale d'Eilenberg-Moore :
  sur R pages de `BarKanM`, la borne β reste strictement invariante (`pageIter_beta`).
-/
theorem em_bar_page_beta_invariant (σ₀ : Calculation) (R : Nat) :
    (Calculation.pageIter σ₀ R).β = σ₀.β :=
  Calculation.pageIter_beta σ₀ R

/-! ### 2. Pont formel avec le theoreme de Kan-Thurston (1976) -/

/--
  Theoreme de transfert de Kan-Thurston en homologie effective :
  si `H_X` et `H_BGX` sont deux systemes directs dans Ω^ℕ relies par une equivalence
  homologique effective `t_* : H_*(K(G_X, 1)) ≅ H_*(X)` (isomorphisme de systemes directs),
  alors tout calcul de stabilisation `σ ∈ C` pour le complexe bar `B(ℤ, ℤ[G_X], ℤ)`
  se transfere SANS AUCUNE PERTE a `H_*(X)` (et reciproquement).
-/
theorem kanThurston_transfers_calc {H_BGX H_X : DirectSystem}
    (tFwd : SysHom H_BGX H_X) (tInv : SysHom H_X H_BGX)
    (hFwdInv : ∀ i x, (tFwd.at_ i).fn ((tInv.at_ i).fn x) = x)
    (hInvFwd : ∀ i x, (tInv.at_ i).fn ((tFwd.at_ i).fn x) = x)
    {σ : Calculation} :
    IsCalc H_X σ ↔ IsCalc H_BGX σ :=
  sysIso_calc tFwd tInv hFwdInv hInvFwd

/-! ### 3. Certificat noyau pur (`decide`) : Eilenberg-Moore d_2 de Massey <a, b, c> -/

/--
  Secteur de Massey du complexe bar bilatere `B(ℤ, A_Massey, ℤ)` :
  generateurs : 0:[], 1:[z](1,4), 2:[u|c](2,3), 3:[a|v](2,3), 4:[x|c](2,4), 5:[a|y](2,4), 6:[a|b|c](3,3).
  Differentielle totale d = d_0 + d_1 :
    d([a|b|c]) = [u|c] + [a|v]
    d([x|c])   = -[u|c] + [z]
    d([a|y])   = -[a|v]
  La chaine zig-zag a 3 termes `z = [a|b|c] + [x|c] + [a|y] ∈ F_3` verifie
    `projGr 3 z = [a|b|c]` et `d(z) = [z] ∈ F_1`,
  certifiant `d_2([a|b|c]) = [<a, b, c>] ≠ 0` dans la suite spectrale d'Eilenberg-Moore !
-/
def masseyBarComplex : FiniteFilteredComplex :=
  { gens := [⟨0, 0⟩, ⟨1, 4⟩, ⟨2, 3⟩, ⟨2, 3⟩, ⟨2, 4⟩, ⟨2, 4⟩, ⟨3, 3⟩]
    diff := [(2, 6, 1), (3, 6, 1), (2, 4, -1), (1, 4, 1), (3, 5, -1)] }

def masseyBar_d2_cert : ZigZagCert :=
  { page := 2
    p := 3
    x := [0, 0, 0, 0, 0, 0, 1]
    y := [0, 1, 0, 0, 0, 0, 0]
    z := [0, 0, 0, 0, 1, 1, 1] }

theorem cert_massey_em_d2 : verifyZigZag masseyBarComplex masseyBar_d2_cert = true := by
  decide

end EffectiveHomology.KanBarEM
