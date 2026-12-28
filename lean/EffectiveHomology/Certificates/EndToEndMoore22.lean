/-
  Auto-generated END-TO-END Simplicial + SNF Lean 4 Certificate (Voie A)
  Space  : M(Z/2,2)
  Groups : pi_2 = Z/2, pi_3 = Z/4
  Every tower space X_0, X_1, ... is reconstructed directly in Lean 4 from `mooreSpace 2 2`,
  and every split chain morphism g : C_hat_*(X_k) -> C_*(X_k) + SNF homology is verified
  by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.ExtraSpaces

open EffectiveHomology.CertSNF
open EffectiveHomology.SimplicialCert

set_option maxRecDepth 200000
set_option maxHeartbeats 8000000

namespace EffectiveHomology.EndToEnd.Moore22

def X0 : SSet := mooreSpace 2 2

def cocTbl1 : List (Gmsm × Int) :=
  [((Gmsm.base 2001), 1)]

def X1 : SSet :=
  twistedProduct X0 (kGN 2 1)
    (cocycleToTwist X0 2 2 (lookupCocycle cocTbl1)) "X_1"

def witness_pi2 : SimplicialStageWitness :=
  { stageCert :=
      { degree        := 2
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
  , gCurr     := [[((Gmsm.base 2001), 1)]]
  , gNext     := [[((Gmsm.base 3001), 1)]]
  , fCurrTbl  := [((Gmsm.base 2001), [1])]
  }

theorem witness_pi2_valid : SimplicialStageWitness.isValid X0 witness_pi2 = true := by
  decide

def witness_pi3 : SimplicialStageWitness :=
  { stageCert :=
      { degree        := 3
      , dimPrev       := 2
      , dimCurr       := 3
      , dimNext       := 3
      , mOut          := [[0, 0, -1], [0, 0, 2]]
      , mIn           := [[2, 1, -1], [0, 2, 2], [0, 0, 0]]
      , snfOut        :=
          { rows := 2
          , cols := 3
          , mat  := [[0, 0, -1], [0, 0, 2]]
          , u    := [[-1, 0], [2, 1]]
          , uInv := [[-1, 0], [2, 1]]
          , d    := [[1, 0, 0], [0, 0, 0]]
          , v    := [[0, 0, 1], [0, 1, 0], [1, 0, 0]]
          , vInv := [[0, 0, 1], [0, 1, 0], [1, 0, 0]]
          , diag := [1]
          }
      , dimZ          := 2
      , kerProj       := [[0, 1, 0], [1, 0, 0]]
      , bMat          := [[0, 2, 2], [2, 1, -1]]
      , snfIn         :=
          { rows := 2
          , cols := 3
          , mat  := [[0, 2, 2], [2, 1, -1]]
          , u    := [[0, 1], [-1, 2]]
          , uInv := [[2, -1], [1, 0]]
          , d    := [[1, 0, 0], [0, 4, 0]]
          , v    := [[0, 1, 1], [1, -2, -1], [0, 0, 1]]
          , vInv := [[2, 1, -1], [1, 0, -1], [0, 0, 1]]
          , diag := [1, 4]
          }
      , expectedGroup := [4]
      }
  , gPrev     := [[((Gmsm.crpr (AbSm.mk 3 (Gmsm.base 0)) (AbSm.mk 0 (Gmsm.bar [1, 1]))), 1)], [((Gmsm.crpr (AbSm.mk 0 (Gmsm.base 2001)) (AbSm.mk 3 (Gmsm.bar []))), 1)]]
  , gCurr     := [[((Gmsm.crpr (AbSm.mk 7 (Gmsm.base 0)) (AbSm.mk 0 (Gmsm.bar [1, 1, 1]))), 1)], [((Gmsm.crpr (AbSm.mk 1 (Gmsm.base 2001)) (AbSm.mk 6 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.base 2001)) (AbSm.mk 5 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.base 2001)) (AbSm.mk 3 (Gmsm.bar [1]))), 1)], [((Gmsm.crpr (AbSm.mk 0 (Gmsm.base 3001)) (AbSm.mk 7 (Gmsm.bar []))), 1), ((Gmsm.crpr (AbSm.mk 1 (Gmsm.base 2001)) (AbSm.mk 6 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.base 2001)) (AbSm.mk 5 (Gmsm.bar [1]))), (-1))]]
  , gNext     := [[((Gmsm.crpr (AbSm.mk 15 (Gmsm.base 0)) (AbSm.mk 0 (Gmsm.bar [1, 1, 1, 1]))), 1)], [((Gmsm.crpr (AbSm.mk 3 (Gmsm.base 2001)) (AbSm.mk 12 (Gmsm.bar [1, 1]))), 1), ((Gmsm.crpr (AbSm.mk 5 (Gmsm.base 2001)) (AbSm.mk 10 (Gmsm.bar [1, 1]))), (-1)), ((Gmsm.crpr (AbSm.mk 6 (Gmsm.base 2001)) (AbSm.mk 9 (Gmsm.bar [1, 1]))), 1), ((Gmsm.crpr (AbSm.mk 9 (Gmsm.base 2001)) (AbSm.mk 6 (Gmsm.bar [1, 1]))), 1), ((Gmsm.crpr (AbSm.mk 10 (Gmsm.base 2001)) (AbSm.mk 5 (Gmsm.bar [1, 1]))), (-1)), ((Gmsm.crpr (AbSm.mk 12 (Gmsm.base 2001)) (AbSm.mk 3 (Gmsm.bar [1, 1]))), 1)], [((Gmsm.crpr (AbSm.mk 1 (Gmsm.base 3001)) (AbSm.mk 14 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.base 3001)) (AbSm.mk 13 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.base 3001)) (AbSm.mk 11 (Gmsm.bar [1]))), (-1)), ((Gmsm.crpr (AbSm.mk 8 (Gmsm.base 3001)) (AbSm.mk 7 (Gmsm.bar [1]))), 1), ((Gmsm.crpr (AbSm.mk 9 (Gmsm.base 2001)) (AbSm.mk 6 (Gmsm.bar [1, 1]))), 1), ((Gmsm.crpr (AbSm.mk 10 (Gmsm.base 2001)) (AbSm.mk 5 (Gmsm.bar [1, 1]))), (-1))]]
  , fCurrTbl  := [((Gmsm.crpr (AbSm.mk 0 (Gmsm.base 3001)) (AbSm.mk 7 (Gmsm.bar []))), [0, 0, 1]), ((Gmsm.crpr (AbSm.mk 1 (Gmsm.base 2001)) (AbSm.mk 6 (Gmsm.bar [1]))), [0, 0, 0]), ((Gmsm.crpr (AbSm.mk 2 (Gmsm.base 2001)) (AbSm.mk 5 (Gmsm.bar [1]))), [0, 0, 0]), ((Gmsm.crpr (AbSm.mk 4 (Gmsm.base 2001)) (AbSm.mk 3 (Gmsm.bar [1]))), [0, 1, 0]), ((Gmsm.crpr (AbSm.mk 7 (Gmsm.base 0)) (AbSm.mk 0 (Gmsm.bar [1, 1, 1]))), [1, 0, 0])]
  }

theorem witness_pi3_valid : SimplicialStageWitness.isValid X1 witness_pi3 = true := by
  decide

end EffectiveHomology.EndToEnd.Moore22
