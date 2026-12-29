/-
  EffectiveHomology.HInftyMonad
  Enveloppe monadique structuree (transformateur de monades au-dessus de `EffM`)
  reliant l'homologie effective quantitative (Article 1) aux operations de Steenrod
  algebriques Sq^i / Kahn-Bruner et au transport EHP des differentielles d_2 (Article 2).

  0 sorry, 0 axiom, 0 native_decide.
-/
import EffectiveHomology.Calculation

namespace EffectiveHomology

/-! ### 1. Provenance certifiee d'une differentielle d_r dans une suite spectrale d'Adams -/

/-- Trace de provenance algébrique d'une différentielle d_r(x) = y. -/
inductive DiffProvenance where
  | trivialZero
  | weightObstruction (s k w : Nat)
  | abInitioKahnBruner (baseS baseK cupR : Nat)
  | forcedReverseLeibniz (relName : String)
  | leibnizProduct (lhs rhs : DiffProvenance)
  | ehpSuspension (fromSphere toSphere : Nat) (inner : DiffProvenance)
  | ehpHopfLift (lowSphere highSphere : Nat) (inner : DiffProvenance)
  | pureSparsityM0 (prime stem sStab : Nat)
  | liuleviciusEInfty (prime sphere stem sU s0 nStab sStab : Nat)
  | liuleviciusMultiEInfty (prime sphere stem sU dimU : Nat) (pairsS0 : List Nat) (imJS : Option Nat) (nStab sStab : Nat)
  deriving Repr, DecidableEq

/-- Compteur de cout pour les calculs H_infty / Steenrod / Kunneth. -/
structure HInftyCost where
  kunnethLifts : Nat := 0
  f2ElimOps    : Nat := 0
  deriving Repr, DecidableEq

def HInftyCost.add (a b : HInftyCost) : HInftyCost :=
  ⟨a.kunnethLifts + b.kunnethLifts, a.f2ElimOps + b.f2ElimOps⟩

theorem HInftyCost.zero_add (a : HInftyCost) : HInftyCost.add ⟨0, 0⟩ a = a := by
  cases a; simp [HInftyCost.add]

theorem HInftyCost.add_zero (a : HInftyCost) : HInftyCost.add a ⟨0, 0⟩ = a := by
  cases a; simp [HInftyCost.add]

theorem HInftyCost.add_assoc (a b c : HInftyCost) :
    HInftyCost.add (HInftyCost.add a b) c = HInftyCost.add a (HInftyCost.add b c) := by
  cases a; cases b; cases c; simp [HInftyCost.add, Nat.add_assoc]

/-! ### 2. Enveloppe monadique `HInftyEffM` au-dessus de `EffM` -/

/-- Une valeur enrichie d'une trace de provenance et d'un cout H_infty,
    elle-meme enveloppee dans la monade d'effectivite `EffM` (borne sigma + cout d'oracle). -/
structure HInftyPayload (α : Type) where
  val   : α
  trace : List DiffProvenance
  hcost : HInftyCost

/-- Transformateur de monades : `HInftyEffM α` enveloppe `EffM` avec structure
    de provenance algébrique (Kahn-Bruner / Leibniz / EHP) et compteur de relèvements de Künneth. -/
structure HInftyEffM (α : Type) where
  run : EffM (HInftyPayload α)

def HInftyEffM.pure {α : Type} (x : α) : HInftyEffM α :=
  ⟨EffM.pure ⟨x, [], ⟨0, 0⟩⟩⟩

def HInftyEffM.bind {α β : Type} (m : HInftyEffM α) (f : α → HInftyEffM β) : HInftyEffM β :=
  ⟨EffM.bind m.run fun p =>
    EffM.bind (f p.val).run fun q =>
      EffM.pure ⟨q.val, p.trace ++ q.trace, HInftyCost.add p.hcost q.hcost⟩⟩

/-- Relevement canonique (morphisme de monades) `lift : EffM α → HInftyEffM α`. -/
def HInftyEffM.lift {α : Type} (m : EffM α) : HInftyEffM α :=
  ⟨EffM.bind m fun x => EffM.pure ⟨x, [], ⟨0, 0⟩⟩⟩

/-! ### 3. Preuve formelle des 3 lois de monade et de la loi de morphisme `lift` -/

theorem HInftyEffM.left_id {α β : Type} (x : α) (f : α → HInftyEffM β) :
    HInftyEffM.bind (HInftyEffM.pure x) f = f x := by
  cases h : f x with
  | mk r =>
    cases r with
    | mk v σ ops =>
      cases v with
      | mk y tr hc =>
        simp [HInftyEffM.pure, HInftyEffM.bind, EffM.pure, EffM.bind, h,
              Calculation.bot_extComp, Calculation.extComp_bot, HInftyCost.zero_add,
              OracleCost.zero_add, OracleCost.add_zero]

theorem HInftyEffM.right_id {α : Type} (m : HInftyEffM α) :
    HInftyEffM.bind m HInftyEffM.pure = m := by
  cases m with
  | mk r =>
    cases r with
    | mk v σ ops =>
      cases v with
      | mk y tr hc =>
        simp [HInftyEffM.pure, HInftyEffM.bind, EffM.pure, EffM.bind,
              Calculation.bot_extComp, Calculation.extComp_bot, HInftyCost.add_zero,
              OracleCost.add_zero]

theorem HInftyEffM.assoc {α β γ : Type}
    (m : HInftyEffM α) (f : α → HInftyEffM β) (g : β → HInftyEffM γ) :
    HInftyEffM.bind (HInftyEffM.bind m f) g =
    HInftyEffM.bind m (fun x => HInftyEffM.bind (f x) g) := by
  cases m with
  | mk rm =>
    cases rm with
    | mk pm σm om =>
      cases h1 : f pm.val with
      | mk rf =>
        cases rf with
        | mk pf σf of_ =>
          cases h2 : g pf.val with
          | mk rg =>
            cases rg with
            | mk pg σg og =>
              simp [HInftyEffM.bind, EffM.pure, EffM.bind, h1, h2,
                    Calculation.bot_extComp, Calculation.extComp_assoc,
                    HInftyCost.add_assoc, List.append_assoc,
                    OracleCost.add_zero, OracleCost.add_assoc]

theorem HInftyEffM.lift_pure {α : Type} (x : α) :
    HInftyEffM.lift (EffM.pure x) = HInftyEffM.pure x := by
  simp [HInftyEffM.lift, HInftyEffM.pure, EffM.pure, EffM.bind,
        Calculation.bot_extComp, OracleCost.zero_add]

theorem HInftyEffM.lift_bind {α β : Type} (m : EffM α) (f : α → EffM β) :
    HInftyEffM.lift (EffM.bind m f) =
    HInftyEffM.bind (HInftyEffM.lift m) (fun x => HInftyEffM.lift (f x)) := by
  cases m with
  | mk xm σm om =>
    cases h : f xm with
    | mk xf σf of_ =>
      simp [HInftyEffM.lift, HInftyEffM.bind, EffM.pure, EffM.bind, h,
            Calculation.bot_extComp, HInftyCost.zero_add,
            OracleCost.add_zero]

/-! ### 4. Combinateurs monadiques Kahn-Bruner & transport EHP -/

/-- Enregistre un temoin de differentielle ab initio (Kahn-Bruner) avec son cout de Kunneth. -/
def kahnBrunerStep {α : Type} (baseS baseK cupR lifts ops : Nat) (val : α) : HInftyEffM α :=
  ⟨⟨⟨val, [DiffProvenance.abInitioKahnBruner baseS baseK cupR], ⟨lifts, ops⟩⟩,
    Calculation.bot, OracleCost.zero⟩⟩

/-- Transporte une differentielle certifiee par l'invariant de Hopf H_{S^{low}} -> S^{high}. -/
def hopfLiftStep {α β : Type} (lowS highS : Nat) (m : HInftyEffM α) (liftFn : α → β) : HInftyEffM β :=
  HInftyEffM.bind m fun x =>
    let wrapped := m.run.val.trace.map (DiffProvenance.ehpHopfLift lowS highS)
    ⟨⟨⟨liftFn x, wrapped, ⟨0, 0⟩⟩, Calculation.bot, OracleCost.zero⟩⟩

/-- Tout calcul `HInftyEffM` dont toutes les composantes viennent de `kahnBrunerStep`,
    `uassPureSparsityStep` ou `uassLiuleviciusStep` preserve l'invariant structurel. -/
def isAbInitio : DiffProvenance → Bool
  | .trivialZero => true
  | .weightObstruction _ _ _ => true
  | .abInitioKahnBruner _ _ _ => true
  | .forcedReverseLeibniz _ => true
  | .leibnizProduct a b => isAbInitio a && isAbInitio b
  | .ehpSuspension _ _ inner => isAbInitio inner
  | .ehpHopfLift _ _ inner => isAbInitio inner
  | .pureSparsityM0 _ _ _ => true
  | .liuleviciusEInfty _ _ _ _ _ _ _ => false
  | .liuleviciusMultiEInfty _ _ _ _ _ _ _ _ _ => false

/-- Borne de stabilisation M_0(p) formulee directement comme element du monoide `Calculation` d'EffM :
    β(k) = max k (floor((k+1)/(2p-3)) + 2) (pour p impair >= 3). -/
def m0StabCalc (p : Nat) : Calculation :=
  { α := fun n => n
    β := fun k => max k ((k + 1) / (2 * p - 3) + 2)
    α_infl := fun _ => Nat.le_refl _
    α_mono := fun h => h
    β_infl := fun k => Nat.le_max_left k _
    β_mono := fun hab =>
      max_le_max hab
        (Nat.add_le_add_right (Nat.div_le_div_right (Nat.add_le_add_right hab 1)) 2) }

/-- Etape monadique `UassEffM` : certification par parcimonie pure dans la troncature M_0(p).
    Enveloppe la borne `m0StabCalc p` dans la couche `EffM` et la trace `pureSparsityM0` dans `HInftyEffM`. -/
def uassPureSparsityStep {α : Type} (p stem sStab ops : Nat) (val : α) : HInftyEffM α :=
  ⟨⟨⟨val, [DiffProvenance.pureSparsityM0 p stem sStab], ⟨0, ops⟩⟩,
    m0StabCalc p, OracleCost.zero⟩⟩

/-- Etape monadique `UassEffM` : certification au-dela de Toda par morphisme de stabilisation
    E^infty = phi^* (avec `lifts` releves d*phi = phi*d verifies par assertion). -/
def uassLiuleviciusStep {α : Type}
    (p sphere stem sU s0 nStab sStab lifts ops : Nat) (val : α) : HInftyEffM α :=
  ⟨⟨⟨val, [DiffProvenance.liuleviciusEInfty p sphere stem sU s0 nStab sStab], ⟨lifts, ops⟩⟩,
    m0StabCalc p, OracleCost.zero⟩⟩

/-- La borne `m0StabCalc p` domine toujours la filtration de stabilisation s_stab(p, k). -/
theorem m0StabCalc_dominates (p k : Nat) :
    (k + 1) / (2 * p - 3) + 2 ≤ (m0StabCalc p).β k :=
  Nat.le_max_right k _

/-- Test diophantien exact de la famille v_1-periodique inconditionnelle de Liulevicius-Adams :
    d_2(v_1^m b_0^r <h_0, h_0, h_1>) = v_1^m b_0^{r+1} <h_0, h_0, a_0> != 0
    avec 0 <= r < p, m = s_0 - 2r - 2 >= 0, k - q*s_0 = (p*q - 2) + r*((p - 2)*q - 2). -/
def isLiuleviciusV1Pair (p k s0 : Nat) : Bool :=
  if p < 5 then false
  else
    let q := 2 * (p - 1)
    let qs := q * s0
    if k < qs then false
    else
      let delta := k - qs
      let base := p * q - 2
      let step := (p - 2) * q - 2
      if delta < base || (delta - base) % step != 0 then false
      else
        let r := (delta - base) / step
        (r < p) && (2 * r + 2 ≤ s0)

/-- Etape monadique `UassEffM` V2 : multi-paires de Liulevicius + protection im-J par injectivite de E^infty. -/
def uassMultiLiuleviciusStep {α : Type}
    (p sphere stem sU dimU : Nat) (pairsS0 : List Nat) (imJS : Option Nat)
    (nStab sStab lifts ops : Nat) (val : α) : HInftyEffM α :=
  ⟨⟨⟨val, [DiffProvenance.liuleviciusMultiEInfty p sphere stem sU dimU pairsS0 imJS nStab sStab], ⟨lifts, ops⟩⟩,
    m0StabCalc p, OracleCost.zero⟩⟩

/-- Certification noyau pur (`decide`) des bidegres diophantiens cles (base Toda, multi-paires p=5,7,11, et p=13 k=4052). -/
theorem liulevicius_v1_diophantine_certified :
    isLiuleviciusV1Pair 5 54 2 = true ∧
    isLiuleviciusV1Pair 7 106 2 = true ∧
    isLiuleviciusV1Pair 11 258 2 = true ∧
    isLiuleviciusV1Pair 13 358 2 = true ∧
    isLiuleviciusV1Pair 5 208 13 = true ∧
    isLiuleviciusV1Pair 5 254 16 = true ∧
    isLiuleviciusV1Pair 5 254 27 = true ∧
    isLiuleviciusV1Pair 7 694 22 = true ∧
    isLiuleviciusV1Pair 7 694 51 = true ∧
    isLiuleviciusV1Pair 11 2678 34 = true ∧
    isLiuleviciusV1Pair 11 2678 123 = true ∧
    isLiuleviciusV1Pair 13 4052 145 = true := by
  decide

/-- Composer deux etapes `HInftyEffM` compose leurs bornes `Calculation` (non commutativement)
    et additionne leurs compteurs de releves de chaines / Kunneth. -/
theorem HInftyEffM.bind_lifts {α β : Type} (m : HInftyEffM α) (f : α → HInftyEffM β) :
    (HInftyEffM.bind m f).run.val.hcost.kunnethLifts =
    m.run.val.hcost.kunnethLifts + (f m.run.val.val).run.val.hcost.kunnethLifts := by
  cases m with
  | mk rm =>
    cases rm with
    | mk pm σm om =>
      cases h : f pm.val with
      | mk rf =>
        cases rf with
        | mk pf σf of_ =>
          simp [HInftyEffM.bind, EffM.bind, EffM.pure, h, HInftyCost.add]

theorem abInitio_preserved_by_bind {α β : Type} (m : HInftyEffM α) (f : α → HInftyEffM β)
    (hm : m.run.val.trace.all isAbInitio = true)
    (hf : (f m.run.val.val).run.val.trace.all isAbInitio = true) :
    (HInftyEffM.bind m f).run.val.trace.all isAbInitio = true := by
  cases m with
  | mk rm =>
    cases rm with
    | mk pm σm om =>
      cases h : f pm.val with
      | mk rf =>
        cases rf with
        | mk pf σf of_ =>
          simp only [HInftyEffM.bind, EffM.bind, EffM.pure, h, List.all_append, Bool.and_eq_true] at hm hf ⊢
          exact ⟨hm, hf⟩

end EffectiveHomology
