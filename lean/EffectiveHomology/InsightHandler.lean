/-
  EffectiveHomology.InsightHandler
  Human-Scale Intelligibility & Complexity Anatomy Handler (`h_insight` / `h_talk`)
  for Quantitative Computable Cores (in the spirit of Thurston 1994).

  Separates human-scale conceptual inflections (non-commutative jumps, cut introductions,
  onset thresholds N_ex, critical torsion primes) from machine-scale certified leaves
  (`decide` matrices, sparse Ripser reductions), with machine-checked fidelity guarantees:

    1. `ZoomLevel` (`blackboard`, `lemmas`, `fullCert`) with linear order `zoomRank`;
    2. `InsightEvent`, `ComplexityAnatomy`, `ComplexityAnatomyMonoid`, and `InsightM`;
    3. `insight_handler_sound`: running `withInsight` on a valid cut library returns the
       EXACT same mathematical value as ab-initio execution, preserves `abCost`, and obeys
       `cutCost ≤ abCost` componentwise (compression ratio ≥ 1);
    4. `insight_zoom_monotone` & `insight_blackboard_sub_fullCert`: every event shown at the
       50-minute `blackboard` zoom belongs verbatim to the certified `fullCert` trace;
    5. `human_scale_leaf_separation`: the number of `blackboard`-level events equals EXACTLY
       `cutCount`, completely independent of `leafCount` and of machine-leaf matrix sizes!

  ZERO Mathlib, ZERO sorry, ZERO native_decide, ZERO Classical.choice!
-/
import EffectiveHomology.CutShortcut

namespace EffectiveHomology.InsightHandler

open EffectiveHomology
open EffectiveHomology.MonadStack
open EffectiveHomology.AsymptoticHandler
open EffectiveHomology.CutShortcut

/-! ### 1. Multi-Zoom Levels and Complexity Anatomy Monoid -/

/-- Three hierarchical zoom levels for human-scale drill-down:
    - `blackboard` (Zoom 1): 50-minute talk — only structural inflections & theorem cuts;
    - `lemmas`     (Zoom 2): intermediate lemmas, stabilization bounds, and CPU/Mem profiles;
    - `fullCert`   (Zoom 3): complete machine-level trace and `decide` leaves. -/
inductive ZoomLevel where
  | blackboard : ZoomLevel
  | lemmas     : ZoomLevel
  | fullCert   : ZoomLevel
  deriving DecidableEq, Repr

def zoomRank : ZoomLevel → Nat
  | .blackboard => 1
  | .lemmas     => 2
  | .fullCert   => 3

/-- Category distinguishing inherent mathematical complexity from eliminated algorithmic work. -/
inductive ComplexityKind where
  | inherentObstacle : ComplexityKind
  | theoremCut       : ComplexityKind
  | certifiedLeaf    : ComplexityKind
  deriving DecidableEq, Repr

/-- One structured event emitted by `h_insight` during execution of a `FreeEff` program. -/
structure InsightEvent where
  zoom   : ZoomLevel
  kind   : ComplexityKind
  label  : String
  abCpu  : Nat
  cutCpu : Nat
  trust  : TrustLevel
  deriving DecidableEq, Repr

/-- Aggregate complexity anatomy accumulated by `h_insight`. -/
structure ComplexityAnatomy where
  abCost    : ResourceCost
  cutCost   : ResourceCost
  cutCount  : Nat
  leafCount : Nat
  events    : List InsightEvent
  deriving DecidableEq, Repr

namespace ComplexityAnatomy

def zero : ComplexityAnatomy where
  abCost    := ResourceCost.zero
  cutCost   := ResourceCost.zero
  cutCount  := 0
  leafCount := 0
  events    := []

def seq (a b : ComplexityAnatomy) : ComplexityAnatomy where
  abCost    := ResourceCost.seq a.abCost b.abCost
  cutCost   := ResourceCost.seq a.cutCost b.cutCost
  cutCount  := a.cutCount + b.cutCount
  leafCount := a.leafCount + b.leafCount
  events    := a.events ++ b.events

theorem seq_zero_left (a : ComplexityAnatomy) : seq zero a = a := by
  cases a
  simp [seq, zero, ResourceCost.seq_zero_left]

theorem seq_zero_right (a : ComplexityAnatomy) : seq a zero = a := by
  cases a
  simp [seq, zero, ResourceCost.seq_zero_right]

theorem seq_assoc (a b c : ComplexityAnatomy) : seq (seq a b) c = seq a (seq b c) := by
  cases a; cases b; cases c
  simp [seq, ResourceCost.seq_assoc, Nat.add_assoc, List.append_assoc]

end ComplexityAnatomy

/-- Effective monoid of complexity-anatomy traces. -/
def ComplexityAnatomyMonoid : EffMonoid where
  carrier   := ComplexityAnatomy
  one       := ComplexityAnatomy.zero
  mul       := ComplexityAnatomy.seq
  one_mul   := ComplexityAnatomy.seq_zero_left
  mul_one   := ComplexityAnatomy.seq_zero_right
  mul_assoc := ComplexityAnatomy.seq_assoc

/-- Writer monad accumulating human-readable complexity anatomy alongside execution. -/
def InsightM : CoreMonad := WriterMonad ComplexityAnatomyMonoid

/-- Filter an event trace to a maximum zoom depth (1 = blackboard, 2 = lemmas, 3 = fullCert). -/
def filterZoom (maxZ : ZoomLevel) (evs : List InsightEvent) : List InsightEvent :=
  evs.filter (fun e => decide (zoomRank e.zoom ≤ zoomRank maxZ))

/-- Build `h_insight` directly from an ab-initio handler `hAb` and a cut library `lib`:
    every matched theorem cut emits a `blackboard`-level `theoremCut` event recording exact
    `(abCpu, cutCpu)` compression; every unmatched ab-initio step emits a `fullCert`-level
    `certifiedLeaf` event (keeping Zoom 1 strictly at human conceptual scale!). -/
def withInsight {Sig : EffectSig}
    (hAb : FreeEff.Handler Sig ResourceM)
    (lib : CutLibrary Sig) : FreeEff.Handler Sig InsightM :=
  fun op =>
    match lib op with
    | none =>
      ((hAb op).1, {
        abCost    := (hAb op).2
        cutCost   := (hAb op).2
        cutCount  := 0
        leafCount := 1
        events    := [{
          zoom   := .fullCert
          kind   := .certifiedLeaf
          label  := "ab_initio_leaf"
          abCpu  := (hAb op).2.cpuOps
          cutCpu := (hAb op).2.cpuOps
          trust  := .abInitio
        }]
      })
    | some (vCut, cCut, tag) =>
      (vCut, {
        abCost    := (hAb op).2
        cutCost   := cCut
        cutCount  := 1
        leafCount := 0
        events    := [{
          zoom   := .blackboard
          kind   := .theoremCut
          label  := tag.name
          abCpu  := (hAb op).2.cpuOps
          cutCpu := cCut.cpuOps
          trust  := tag.level
        }]
      })

theorem withInsight_none {Sig : EffectSig}
    (hAb : FreeEff.Handler Sig ResourceM) (lib : CutLibrary Sig)
    (op : Sig.Op) (h : lib op = none) :
    withInsight hAb lib op =
      ((hAb op).1, {
        abCost    := (hAb op).2
        cutCost   := (hAb op).2
        cutCount  := 0
        leafCount := 1
        events    := [{
          zoom   := .fullCert
          kind   := .certifiedLeaf
          label  := "ab_initio_leaf"
          abCpu  := (hAb op).2.cpuOps
          cutCpu := (hAb op).2.cpuOps
          trust  := .abInitio
        }]
      }) := by
  unfold withInsight
  rw [h]

theorem withInsight_some {Sig : EffectSig}
    (hAb : FreeEff.Handler Sig ResourceM) (lib : CutLibrary Sig)
    (op : Sig.Op) (vCut : Sig.Resp op) (cCut : ResourceCost) (tag : CutTag)
    (h : lib op = some (vCut, cCut, tag)) :
    withInsight hAb lib op =
      (vCut, {
        abCost    := (hAb op).2
        cutCost   := cCut
        cutCount  := 1
        leafCount := 0
        events    := [{
          zoom   := .blackboard
          kind   := .theoremCut
          label  := tag.name
          abCpu  := (hAb op).2.cpuOps
          cutCpu := cCut.cpuOps
          trust  := tag.level
        }]
      }) := by
  unfold withInsight
  rw [h]

/-! ### 2. Main Fidelity, Non-Hallucination, Compression, and Human-Scale Theorems -/

/--
  FIDELITY & NON-DEGRADATION OF `h_insight` (`insight_handler_sound`, ZERO `Classical.choice`):
  Under any valid cut library `lib`:
    1. `FreeEff.eval (withInsight hAb lib) prog` returns the EXACT same value as `hAb`;
    2. `abCost` equals the exact ab-initio `(CPU, PeakMem)` cost;
    3. `cutCost ≤ abCost` componentwise in both CPU and peak memory (compression ratio ≥ 1).
-/
theorem insight_handler_sound {Sig : EffectSig} {α : Type}
    (hAb : FreeEff.Handler Sig ResourceM)
    (lib : CutLibrary Sig) (P : CutTag → Prop)
    (hval : ValidCutLibrary hAb lib P) :
    ∀ prog : FreeEff Sig α,
      let rAb  := FreeEff.eval hAb prog
      let rIns := FreeEff.eval (withInsight hAb lib) prog
      rIns.1 = rAb.1 ∧
      rIns.2.abCost = rAb.2 ∧
      ResourceLe rIns.2.cutCost rAb.2 := by
  intro prog
  induction prog with
  | pure x =>
    exact ⟨rfl, rfl, resourceLe_refl ResourceCost.zero⟩
  | call op k ih =>
    change
      let pIns := withInsight hAb lib op
      let rIns := FreeEff.eval (withInsight hAb lib) (k pIns.1)
      let pAb  := hAb op
      let rAb  := FreeEff.eval hAb (k pAb.1)
      rIns.1 = rAb.1 ∧
      (ComplexityAnatomy.seq pIns.2 rIns.2).abCost = ResourceCost.seq pAb.2 rAb.2 ∧
      ResourceLe (ComplexityAnatomy.seq pIns.2 rIns.2).cutCost (ResourceCost.seq pAb.2 rAb.2)
    cases hLib : lib op with
    | none =>
      rw [withInsight_none hAb lib op hLib]
      have hih := ih (hAb op).1
      rcases hih with ⟨hv, hab, hle⟩
      refine ⟨hv, ?_, ?_⟩
      · simp only [ComplexityAnatomy.seq]
        rw [hab]
      · simp only [ComplexityAnatomy.seq]
        exact ⟨Nat.add_le_add_left hle.1 _, Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans hle.2 (Nat.le_max_right _ _)⟩⟩
    | some entry =>
      rcases entry with ⟨vCut, cCut, tag⟩
      rw [withInsight_some hAb lib op vCut cCut tag hLib]
      have hvCut := hval op vCut cCut tag hLib
      rcases hvCut with ⟨hveq, hcle, _⟩
      have hih := ih (hAb op).1
      rcases hih with ⟨hv, hab, hle⟩
      simp only [hveq]
      refine ⟨hv, ?_, ?_⟩
      · simp only [ComplexityAnatomy.seq]
        rw [hab]
      · simp only [ComplexityAnatomy.seq]
        exact ⟨Nat.add_le_add hcle.1 hle.1,
               Nat.max_le.mpr ⟨Nat.le_trans hcle.2 (Nat.le_max_left _ _), Nat.le_trans hle.2 (Nat.le_max_right _ _)⟩⟩

/--
  ZOOM MONOTONICITY & ZERO HALLUCINATION (`insight_zoom_monotone`, ZERO `Classical.choice`):
  Every event displayed at a coarser zoom level `z1` (e.g. `blackboard` talk) is verbatim
  present in any finer zoom level `z2` (e.g. `lemmas` or `fullCert` certified trace).
-/
theorem insight_zoom_monotone (z1 z2 : ZoomLevel) (hz : zoomRank z1 ≤ zoomRank z2)
    (evs : List InsightEvent) :
    ∀ e : InsightEvent, e ∈ filterZoom z1 evs → e ∈ filterZoom z2 evs := by
  intro e he
  unfold filterZoom at he ⊢
  rw [List.mem_filter] at he ⊢
  rcases he with ⟨hmem, hcond⟩
  refine ⟨hmem, ?_⟩
  have h1 : zoomRank e.zoom ≤ zoomRank z1 := of_decide_eq_true hcond
  exact decide_eq_true (Nat.le_trans h1 hz)

theorem insight_blackboard_sub_fullCert (evs : List InsightEvent) :
    ∀ e : InsightEvent, e ∈ filterZoom .blackboard evs → e ∈ evs := by
  intro e he
  unfold filterZoom at he
  exact (List.mem_filter.mp he).1

/--
  HUMAN-SCALE SEPARATION PRINCIPLE (`human_scale_leaf_separation`, ZERO `Classical.choice`):
  In `withInsight hAb lib`, the number of `blackboard`-level events equals EXACTLY
  `cutCount`, completely independent of `leafCount` and of machine-leaf matrix sizes!
-/
theorem human_scale_leaf_separation {Sig : EffectSig} {α : Type}
    (hAb : FreeEff.Handler Sig ResourceM)
    (lib : CutLibrary Sig) :
    ∀ prog : FreeEff Sig α,
      let r := FreeEff.eval (withInsight hAb lib) prog
      (filterZoom .blackboard r.2.events).length = r.2.cutCount := by
  intro prog
  induction prog with
  | pure x =>
    simp [FreeEff.eval, InsightM, WriterMonad, ComplexityAnatomyMonoid,
          ComplexityAnatomy.zero, filterZoom]
  | call op k ih =>
    change
      let pIns := withInsight hAb lib op
      let rIns := FreeEff.eval (withInsight hAb lib) (k pIns.1)
      (filterZoom .blackboard (pIns.2.events ++ rIns.2.events)).length =
        pIns.2.cutCount + rIns.2.cutCount
    cases hLib : lib op with
    | none =>
      rw [withInsight_none hAb lib op hLib]
      have hih := ih (hAb op).1
      simp only [filterZoom, List.filter_append, List.length_append] at hih ⊢
      rw [hih]
      have h0 : (List.filter (fun (e : InsightEvent) => decide (zoomRank e.zoom ≤ zoomRank ZoomLevel.blackboard))
        [{ zoom := ZoomLevel.fullCert, kind := ComplexityKind.certifiedLeaf,
           label := "ab_initio_leaf", abCpu := (hAb op).2.cpuOps,
           cutCpu := (hAb op).2.cpuOps, trust := TrustLevel.abInitio }]).length = 0 := by rfl
      rw [h0]
    | some entry =>
      rcases entry with ⟨vCut, cCut, tag⟩
      rw [withInsight_some hAb lib op vCut cCut tag hLib]
      have hih := ih vCut
      simp only [filterZoom, List.filter_append, List.length_append] at hih ⊢
      rw [hih]
      have h1 : (List.filter (fun (e : InsightEvent) => decide (zoomRank e.zoom ≤ zoomRank ZoomLevel.blackboard))
        [{ zoom := ZoomLevel.blackboard, kind := ComplexityKind.theoremCut,
           label := tag.name, abCpu := (hAb op).2.cpuOps,
           cutCpu := cCut.cpuOps, trust := tag.level }]).length = 1 := by rfl
      rw [h1]

end EffectiveHomology.InsightHandler
