/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : S^4
  Groups : pi_4 = Z, pi_5 = Z/2, pi_6 = Z/2, pi_7 = Z/12 + Z
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_S4_4_7 : WhiteheadCert :=
  { spaceName := "S^4"
  , pLocal    := none
  , stages    :=
    [ { degree        := 4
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
    , { degree        := 5
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := []
      , mIn           := [[-2]]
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
      , bMat          := [[-2]]
      , snfIn         :=
          { rows := 1
          , cols := 1
          , mat  := [[-2]]
          , u    := [[-1]]
          , uInv := [[-1]]
          , d    := [[2]]
          , v    := [[1]]
          , vInv := [[1]]
          , diag := [2]
          }
      , expectedGroup := [2]
      }
    , { degree        := 6
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 3
      , mOut          := []
      , mIn           := [[2, 0, 2]]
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
      , bMat          := [[2, 0, 2]]
      , snfIn         :=
          { rows := 1
          , cols := 3
          , mat  := [[2, 0, 2]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[2, 0, 0]]
          , v    := [[1, 0, -1], [0, 1, 0], [0, 0, 1]]
          , vInv := [[1, 0, 1], [0, 1, 0], [0, 0, 1]]
          , diag := [2]
          }
      , expectedGroup := [2]
      }
    , { degree        := 7
      , dimPrev       := 2
      , dimCurr       := 4
      , dimNext       := 11
      , mOut          := [[0, -1, 0, -1], [0, 2, 0, 2]]
      , mIn           := [[-2, 4, 4, -2, 8, 0, 2, 37, -2, 0, -5], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 6, 0, 0, -6], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
      , snfOut        :=
          { rows := 2
          , cols := 4
          , mat  := [[0, -1, 0, -1], [0, 2, 0, 2]]
          , u    := [[-1, 0], [2, 1]]
          , uInv := [[-1, 0], [2, 1]]
          , d    := [[1, 0, 0, 0], [0, 0, 0, 0]]
          , v    := [[0, 1, 0, 0], [1, 0, 0, -1], [0, 0, 1, 0], [0, 0, 0, 1]]
          , vInv := [[0, 1, 0, 1], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
          , diag := [1]
          }
      , dimZ          := 3
      , kerProj       := [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
      , bMat          := [[-2, 4, 4, -2, 8, 0, 2, 37, -2, 0, -5], [0, 0, 0, 0, 0, 0, 0, 6, 0, 0, -6], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
      , snfIn         :=
          { rows := 3
          , cols := 11
          , mat  := [[-2, 4, 4, -2, 8, 0, 2, 37, -2, 0, -5], [0, 0, 0, 0, 0, 0, 0, 6, 0, 0, -6], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
          , u    := [[1, 0, 0], [-6, 1, 0], [0, 0, 1]]
          , uInv := [[1, 0, 0], [6, 1, 0], [0, 0, 1]]
          , d    := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 12, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
          , v    := [[18, 37, 2, -1, 4, 0, 1, 2, -1, 0, 16], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
          , vInv := [[-2, 4, 4, -2, 8, 0, 2, 37, -2, 0, -5], [1, -2, -2, 1, -4, 0, -1, -18, 1, 0, 2], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
          , diag := [1, 12]
          }
      , expectedGroup := [12, 0]
      }
    ]
  }

theorem cert_S4_4_7_valid : cert_S4_4_7.isValid = true := by
  decide

end EffectiveHomology.Certificates
