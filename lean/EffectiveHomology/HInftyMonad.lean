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

/-- Tout calcul `HInftyEffM` dont toutes les composantes viennent de `kahnBrunerStep`
    (sans aucune graine geometrique) preserve l'invariant "0 graine geometrique". -/
def isAbInitio : DiffProvenance → Bool
  | .trivialZero => true
  | .weightObstruction _ _ _ => true
  | .abInitioKahnBruner _ _ _ => true
  | .forcedReverseLeibniz _ => true
  | .leibnizProduct a b => isAbInitio a && isAbInitio b
  | .ehpSuspension _ _ inner => isAbInitio inner
  | .ehpHopfLift _ _ inner => isAbInitio inner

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
