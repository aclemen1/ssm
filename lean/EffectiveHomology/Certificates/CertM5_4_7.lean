/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : M(Z/5,4) (5-local)
  Groups : pi_4 = Z/5, pi_5 = 0, pi_6 = 0, pi_7 = Z/5
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_Moore_5_4_7_5loc : WhiteheadCert :=
  { spaceName := "M(Z/5,4)"
  , pLocal    := some 5
  , stages    :=
    [ { degree        := 4
      , dimPrev       := 0
      , dimCurr       := 4
      , dimNext       := 4
      , mOut          := []
      , mIn           := [[2, 1, 1, 1], [-1, 1, 0, 0], [0, -1, 1, 0], [0, 0, -1, 1]]
      , snfOut        :=
          { rows := 0
          , cols := 4
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
          , vInv := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
          , diag := []
          }
      , dimZ          := 4
      , kerProj       := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
      , bMat          := [[2, 1, 1, 1], [-1, 1, 0, 0], [0, -1, 1, 0], [0, 0, -1, 1]]
      , snfIn         :=
          { rows := 4
          , cols := 4
          , mat  := [[2, 1, 1, 1], [-1, 1, 0, 0], [0, -1, 1, 0], [0, 0, -1, 1]]
          , u    := [[1, 0, 0, 0], [1, -1, 0, 0], [1, -2, -1, 0], [1, -3, -2, -1]]
          , uInv := [[1, 0, 0, 0], [1, -1, 0, 0], [-1, 2, -1, 0], [0, -1, 2, -1]]
          , d    := [[1, 0, 0, 0], [0, 1, 0, 0], [0, 0, 1, 0], [0, 0, 0, 5]]
          , v    := [[0, 0, 0, 1], [1, -1, 0, 1], [0, 1, -1, 1], [0, 0, 1, -4]]
          , vInv := [[2, 1, 1, 1], [3, 0, 1, 1], [4, 0, 0, 1], [1, 0, 0, 0]]
          , diag := [1, 1, 1, 5]
          }
      , expectedGroup := [5]
      }
    , { degree        := 5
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
    , { degree        := 6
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
    , { degree        := 7
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 7
      , mOut          := []
      , mIn           := [[-25, 0, 0, 0, 0, 0, 10]]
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
      , bMat          := [[-25, 0, 0, 0, 0, 0, 10]]
      , snfIn         :=
          { rows := 1
          , cols := 7
          , mat  := [[-25, 0, 0, 0, 0, 0, 10]]
          , u    := [[-1]]
          , uInv := [[-1]]
          , d    := [[5, 0, 0, 0, 0, 0, 0]]
          , v    := [[1, 0, 0, 0, 0, 0, 2], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [2, 0, 0, 0, 0, 0, 5]]
          , vInv := [[5, 0, 0, 0, 0, 0, -2], [0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [-2, 0, 0, 0, 0, 0, 1]]
          , diag := [5]
          }
      , expectedGroup := [5]
      }
    ]
  }

theorem cert_Moore_5_4_7_5loc_valid : cert_Moore_5_4_7_5loc.isValid = true := by
  decide

end EffectiveHomology.Certificates
