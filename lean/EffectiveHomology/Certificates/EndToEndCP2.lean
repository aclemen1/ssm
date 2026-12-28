/-
  Auto-generated END-TO-END Simplicial + SNF Lean 4 Certificate (Voie A)
  Space  : CP^2
  Groups : pi_2 = Z, pi_3 = 0, pi_4 = 0, pi_5 = Z, pi_6 = Z/2
  Every tower space X_0, X_1, ... is reconstructed directly in Lean 4 from `cpSpace`,
  and every split chain morphism g : C_hat_*(X_k) -> C_*(X_k) + SNF homology is verified
  by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.ExtraSpaces

open EffectiveHomology.CertSNF
open EffectiveHomology.SimplicialCert

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace EffectiveHomology.EndToEnd.CP2

def X0 : SSet := cpSpace

def cocTbl1 : List (Gmsm × Int) :=
  [((Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]), 1), ((Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [2])), (AbSm.mk 0 (Gmsm.bar []))]), 2)]

def X1 : SSet :=
  twistedProduct X0 (kGN 0 1)
    (cocycleToTwist X0 2 0 (lookupCocycle cocTbl1)) "X_1"

def cocTbl2 : List (Gmsm × Int) :=
  []

def X2 : SSet :=
  twistedProduct X1 (kGN 0 4)
    (cocycleToTwist X1 5 0 (lookupCocycle cocTbl2)) "X_2"

def witness_pi2 : SimplicialStageWitness :=
  { stageCert :=
      { degree        := 2
      , dimPrev       := 0
      , dimCurr       := 2
      , dimNext       := 3
      , mOut          := []
      , mIn           := [[-2, 2, 0], [1, -1, 0]]
      , snfOut        :=
          { rows := 0
          , cols := 2
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := [[1, 0], [0, 1]]
          , vInv := [[1, 0], [0, 1]]
          , diag := []
          }
      , dimZ          := 2
      , kerProj       := [[1, 0], [0, 1]]
      , bMat          := [[-2, 2, 0], [1, -1, 0]]
      , snfIn         :=
          { rows := 2
          , cols := 3
          , mat  := [[-2, 2, 0], [1, -1, 0]]
          , u    := [[0, 1], [1, 2]]
          , uInv := [[-2, 1], [1, 0]]
          , d    := [[1, 0, 0], [0, 0, 0]]
          , v    := [[1, 1, 0], [0, 1, 0], [0, 0, 1]]
          , vInv := [[1, -1, 0], [0, 1, 0], [0, 0, 1]]
          , diag := [1]
          }
      , expectedGroup := [0]
      }
  , gPrev     := []
  , gCurr     := [[((Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]), 1)], [((Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [2])), (AbSm.mk 0 (Gmsm.bar []))]), 1)]]
  , gNext     := [[((Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1, 1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))]), 1)], [((Gmsm.wbar [(AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]), 1)], [((Gmsm.wbar [(AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]), 1)]]
  , fCurrTbl  := [((Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))]), [1, 0]), ((Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [2])), (AbSm.mk 0 (Gmsm.bar []))]), [0, 1])]
  }

theorem witness_pi2_valid : SimplicialStageWitness.isValid X0 witness_pi2 = true := by
  decide

def witness_pi3 : SimplicialStageWitness :=
  { stageCert :=
      { degree        := 3
      , dimPrev       := 0
      , dimCurr       := 0
      , dimNext       := 0
      , mOut          := []
      , mIn           := []
      , snfOut        :=
          { rows := 0
          , cols := 0
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := []
          , vInv := []
          , diag := []
          }
      , dimZ          := 0
      , kerProj       := []
      , bMat          := []
      , snfIn         :=
          { rows := 0
          , cols := 0
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := []
          , vInv := []
          , diag := []
          }
      , expectedGroup := []
      }
  , gPrev     := []
  , gCurr     := []
  , gNext     := []
  , fCurrTbl  := []
  }

theorem witness_pi3_valid : SimplicialStageWitness.isValid X1 witness_pi3 = true := by
  decide

def witness_pi4 : SimplicialStageWitness :=
  { stageCert :=
      { degree        := 4
      , dimPrev       := 0
      , dimCurr       := 0
      , dimNext       := 1
      , mOut          := []
      , mIn           := []
      , snfOut        :=
          { rows := 0
          , cols := 0
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := []
          , vInv := []
          , diag := []
          }
      , dimZ          := 0
      , kerProj       := []
      , bMat          := []
      , snfIn         :=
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
      , expectedGroup := []
      }
  , gPrev     := []
  , gCurr     := []
  , gNext     := [[((Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1]))), 1)]]
  , fCurrTbl  := []
  }

theorem witness_pi4_valid : SimplicialStageWitness.isValid X1 witness_pi4 = true := by
  decide

def witness_pi5 : SimplicialStageWitness :=
  { stageCert :=
      { degree        := 5
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 0
      , mOut          := []
      , mIn           := [[]]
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
      , bMat          := [[]]
      , snfIn         :=
          { rows := 1
          , cols := 0
          , mat  := [[]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[]]
          , v    := []
          , vInv := []
          , diag := []
          }
      , expectedGroup := [0]
      }
  , gPrev     := []
  , gCurr     := [[((Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1]))), 1)]]
  , gNext     := []
  , fCurrTbl  := [((Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1]))), [0]), ((Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1]))), [1])]
  }

theorem witness_pi5_valid : SimplicialStageWitness.isValid X1 witness_pi5 = true := by
  decide

def witness_pi6 : SimplicialStageWitness :=
  { stageCert :=
      { degree        := 6
      , dimPrev       := 1
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := [[0]]
      , mIn           := [[2]]
      , snfOut        :=
          { rows := 1
          , cols := 1
          , mat  := [[0]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[0]]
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
  , gPrev     := [[((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), 1), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), (-1)), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 30 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), 1), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), (-1)), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), 1), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 29 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), (-1)), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), 1), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), (-1)), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 27 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), 1), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), (-1)), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), 1), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 23 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), (-1)), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), 1), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), (-1)), ((Gmsm.crpr (AbSm.mk 0 (Gmsm.crpr (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 15 (Gmsm.bar [1])))) (AbSm.mk 31 (Gmsm.wbar []))), 1), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.crpr (AbSm.mk 9 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 6 (Gmsm.bar [1, 1])))) (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 12 (Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 6 (Gmsm.bar [1])))) (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 15 (Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [1])))) (AbSm.mk 16 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 20 (Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])) (AbSm.mk 6 (Gmsm.bar [1])))) (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), 1), ((Gmsm.crpr (AbSm.mk 23 (Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [1])))) (AbSm.mk 8 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), 1), ((Gmsm.crpr (AbSm.mk 27 (Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [1])))) (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 29 (Gmsm.crpr (AbSm.mk 1 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [1])))) (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), 1)]]
  , gCurr     := [[((Gmsm.crpr (AbSm.mk 63 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), 1), ((Gmsm.crpr (AbSm.mk 63 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 63 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), 1)]]
  , gNext     := [[((Gmsm.crpr (AbSm.mk 127 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 7 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 12 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 31 (Gmsm.wbar [])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), 1), ((Gmsm.crpr (AbSm.mk 127 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 11 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 10 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 31 (Gmsm.wbar [])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 127 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 13 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 9 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 31 (Gmsm.wbar [])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), 1), ((Gmsm.crpr (AbSm.mk 127 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 14 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 4 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 31 (Gmsm.wbar [])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 127 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 19 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 6 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 31 (Gmsm.wbar [])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), 1), ((Gmsm.crpr (AbSm.mk 127 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 21 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 5 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 31 (Gmsm.wbar [])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 127 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 22 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 2 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 31 (Gmsm.wbar [])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), 1), ((Gmsm.crpr (AbSm.mk 127 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 25 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 3 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 31 (Gmsm.wbar [])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), 1), ((Gmsm.crpr (AbSm.mk 127 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 26 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 31 (Gmsm.wbar [])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), (-1)), ((Gmsm.crpr (AbSm.mk 127 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 28 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 31 (Gmsm.wbar [])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), 1)]]
  , fCurrTbl  := [((Gmsm.crpr (AbSm.mk 63 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 3 (Gmsm.bar [1])), (AbSm.mk 2 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), [0]), ((Gmsm.crpr (AbSm.mk 63 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 5 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [1])), (AbSm.mk 1 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), [0]), ((Gmsm.crpr (AbSm.mk 63 (Gmsm.crpr (AbSm.mk 0 (Gmsm.wbar [])) (AbSm.mk 0 (Gmsm.bar [])))) (AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 0 (Gmsm.wbar [(AbSm.mk 6 (Gmsm.bar [1])), (AbSm.mk 3 (Gmsm.bar [])), (AbSm.mk 0 (Gmsm.bar [1])), (AbSm.mk 0 (Gmsm.bar []))])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))])), (AbSm.mk 15 (Gmsm.wbar [])), (AbSm.mk 7 (Gmsm.wbar [])), (AbSm.mk 3 (Gmsm.wbar [])), (AbSm.mk 1 (Gmsm.wbar [])), (AbSm.mk 0 (Gmsm.wbar []))]))), [1])]
  }

theorem witness_pi6_valid : SimplicialStageWitness.isValid X2 witness_pi6 = true := by
  decide

end EffectiveHomology.EndToEnd.CP2
