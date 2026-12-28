/-
  Auto-generated END-TO-END Simplicial + SNF Lean 4 Certificate (Voie A)
  Space  : RP^6/RP^2
  Groups : pi_3 = Z/2, pi_4 = 0
  Every tower space X_0, X_1, ... is reconstructed directly in Lean 4 from `rpTruncated 2 6`,
  and every split chain morphism g : C_hat_*(X_k) -> C_*(X_k) + SNF homology is verified
  by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.ExtraSpaces

open EffectiveHomology.CertSNF
open EffectiveHomology.SimplicialCert

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace EffectiveHomology.EndToEnd.C5_1_1

def X0 : SSet := rpTruncated 2 6

def cocTbl1 : List (Gmsm × Int) :=
  [((Gmsm.bar [1, 1, 1]), 1)]

def X1 : SSet :=
  twistedProduct X0 (kGN 2 2)
    (cocycleToTwist X0 3 2 (lookupCocycle cocTbl1)) "X_1"

def witness_pi3 : SimplicialStageWitness :=
  { stageCert :=
      { degree        := 3
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := []
      , mIn           := [[2]]
      , snfOut        :=
          { rows := 0
          , cols := 1
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := [[1]]
          , vInv := [[1]]
          , diag := []
          }
      , dimZ          := 1
      , kerProj       := [[1]]
      , bMat          := [[2]]
      , snfIn         :=
          { rows := 1
          , cols := 1
          , mat  := [[2]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[2]]
          , v    := [[1]]
          , vInv := [[1]]
          , diag := [2]
          }
      , expectedGroup := [2]
      }
  , gPrev     := []
  , gCurr     := [[((Gmsm.bar [1, 1, 1]), 1)]]
  , gNext     := [[((Gmsm.bar [1, 1, 1, 1]), 1)]]
  , fCurrTbl  := [((Gmsm.bar [1, 1, 1]), [1])]
  }

theorem witness_pi3_valid : SimplicialStageWitness.isValid X0 witness_pi3 = true := by
  decide

def witness_pi4 : SimplicialStageWitness :=
  { stageCert :=
      { degree        := 4
      , dimPrev       := 2
      , dimCurr       := 2
      , dimNext       := 4
      , mOut          := [[0, 1], [0, 2]]
      , mIn           := [[-4, -4, 2, 3], [0, 0, 0, 0]]
      , snfOut        :=
          { rows := 2
          , cols := 2
          , mat  := [[0, 1], [0, 2]]
          , u    := [[1, 0], [-2, 1]]
          , uInv := [[1, 0], [2, 1]]
          , d    := [[1, 0], [0, 0]]
          , v    := [[0, 1], [1, 0]]
          , vInv := [[0, 1], [1, 0]]
          , diag := [1]
          }
      , dimZ          := 1
      , kerProj       := [[1, 0]]
      , bMat          := [[-4, -4, 2, 3]]
      , snfIn         :=
          { rows := 1
          , cols := 4
          , mat  := [[-4, -4, 2, 3]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[1, 0, 0, 0]]
          , v    := [[0, 0, 1, 0], [0, 1, 0, 0], [-1, 2, 2, 3], [1, 0, 0, -2]]
          , vInv := [[-4, -4, 2, 3], [0, 1, 0, 0], [1, 0, 0, 0], [-2, -2, 1, 1]]
          , diag := [1]
          }
      , expectedGroup := []
      }
  , gPrev     := [[((Gmsm.crpr (AbSm.mk 7 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1, 1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1)], [((Gmsm.crpr (AbSm.mk 0 (Gmsm.bar [1, 1, 1])) (AbSm.mk 7 (Gmsm.wbar []))), 1)]]
  , gCurr     := [[((Gmsm.crpr (AbSm.mk 15 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 15 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 15 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1)], [((Gmsm.crpr (AbSm.mk 0 (Gmsm.bar [1, 1, 1, 1])) (AbSm.mk 15 (Gmsm.wbar []))), 1), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.bar [1, 1, 1])) (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1, 1])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 15 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 2 (Gmsm.bar [1, 1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 15 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 15 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1))]]
  , gNext     := [[((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1, 1])), (AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1, 1])), (AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1, 1])), (AbSm.mk 7 (Gmsm.bar [])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 7 (Gmsm.bar [1])), (AbSm.mk 4 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 9 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 10 (Gmsm.bar [1, 1])), (AbSm.mk 7 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 11 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 12 (Gmsm.bar [1, 1])), (AbSm.mk 7 (Gmsm.bar [])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 13 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 14 (Gmsm.bar [1])), (AbSm.mk 7 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1, 1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1)], [((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1, 1, 1, 1])), (AbSm.mk 7 (Gmsm.bar [])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 7 (Gmsm.bar [1])), (AbSm.mk 4 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-2)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 11 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 2), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 13 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-2)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 14 (Gmsm.bar [1])), (AbSm.mk 7 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1, 1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 2)], [((Gmsm.crpr (AbSm.mk 3 (Gmsm.bar [1, 1, 1])) (AbSm.mk 28 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 5 (Gmsm.bar [1, 1, 1])) (AbSm.mk 26 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 6 (Gmsm.bar [1, 1, 1])) (AbSm.mk 25 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 9 (Gmsm.bar [1, 1, 1])) (AbSm.mk 22 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 10 (Gmsm.bar [1, 1, 1])) (AbSm.mk 21 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 12 (Gmsm.bar [1, 1, 1])) (AbSm.mk 19 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 17 (Gmsm.bar [1, 1, 1])) (AbSm.mk 14 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 18 (Gmsm.bar [1, 1, 1])) (AbSm.mk 13 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 20 (Gmsm.bar [1, 1, 1])) (AbSm.mk 11 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 24 (Gmsm.bar [1, 1, 1])) (AbSm.mk 7 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1)], [((Gmsm.crpr (AbSm.mk 0 (Gmsm.bar [1, 1, 1, 1, 1])) (AbSm.mk 31 (Gmsm.wbar []))), 1), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.bar [1, 1, 1, 1])) (AbSm.mk 28 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 3 (Gmsm.bar [1, 1, 1])) (AbSm.mk 28 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 5 (Gmsm.bar [1, 1, 1])) (AbSm.mk 26 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.bar [1, 1, 1, 1])) (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1, 1, 1])), (AbSm.mk 0 (Gmsm.bar [1, 1])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 9 (Gmsm.bar [1, 1, 1])) (AbSm.mk 22 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 12 (Gmsm.bar [1, 1, 1])) (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1, 1, 1])), (AbSm.mk 0 (Gmsm.bar [1, 1])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 12 (Gmsm.bar [1, 1, 1])) (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 1 (Gmsm.bar [1, 1])), (AbSm.mk 0 (Gmsm.bar [1, 1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 17 (Gmsm.bar [1, 1, 1])) (AbSm.mk 14 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 20 (Gmsm.bar [1, 1, 1])) (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1, 1, 1])), (AbSm.mk 0 (Gmsm.bar [1, 1])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1, 1])), (AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 4 (Gmsm.bar [1, 1, 1])), (AbSm.mk 4 (Gmsm.bar [1, 1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 4 (Gmsm.bar [1, 1, 1])), (AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 4 (Gmsm.bar [1, 1, 1])), (AbSm.mk 7 (Gmsm.bar [])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1, 1])), (AbSm.mk 4 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1, 1])), (AbSm.mk 4 (Gmsm.bar [1, 1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1, 1])), (AbSm.mk 7 (Gmsm.bar [])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 7 (Gmsm.bar [1])), (AbSm.mk 4 (Gmsm.bar [1, 1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 7 (Gmsm.bar [1])), (AbSm.mk 4 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 2), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 10 (Gmsm.bar [1, 1])), (AbSm.mk 2 (Gmsm.bar [1, 1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 10 (Gmsm.bar [1, 1])), (AbSm.mk 7 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 11 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1, 1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 11 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-2)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 13 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 13 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1, 1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), 1), ((Gmsm.crpr (AbSm.mk 31 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 14 (Gmsm.bar [1])), (AbSm.mk 7 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1, 1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), (-1))]]
  , fCurrTbl  := [((Gmsm.crpr (AbSm.mk 0 (Gmsm.bar [1, 1, 1, 1])) (AbSm.mk 15 (Gmsm.wbar []))), [0, 1]), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.bar [1, 1, 1])) (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1, 1])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), [0, 0]), ((Gmsm.crpr (AbSm.mk 15 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 2 (Gmsm.bar [1, 1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), [0, 0]), ((Gmsm.crpr (AbSm.mk 15 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), [0, 0]), ((Gmsm.crpr (AbSm.mk 15 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]))), [0, 0]), ((Gmsm.crpr (AbSm.mk 15 (Gmsm.bar [])) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]))), [1, 0])]
  }

theorem witness_pi4_valid : SimplicialStageWitness.isValid X1 witness_pi4 = true := by
  decide

end EffectiveHomology.EndToEnd.C5_1_1
