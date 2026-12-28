/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : M(Z/5,3) (5-local)
  Groups : pi_3 = Z/5, pi_4 = 0, pi_5 = 0, pi_6 = Z/5, pi_7 = 0, pi_8 = Z/5
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_Moore_5_3_8 : WhiteheadCert :=
  { spaceName := "M(Z/5,3)"
  , pLocal    := some 5
  , stages    :=
    [ { degree        := 3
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
    , { degree        := 4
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
    , { degree        := 5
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
    , { degree        := 6
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := []
      , mIn           := [[-5]]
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
      , bMat          := [[-5]]
      , snfIn         :=
          { rows := 1
          , cols := 1
          , mat  := [[-5]]
          , u    := [[-1]]
          , uInv := [[-1]]
          , d    := [[5]]
          , v    := [[1]]
          , vInv := [[1]]
          , diag := [5]
          }
      , expectedGroup := [5]
      }
    , { degree        := 7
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
    , { degree        := 8
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 8
      , mOut          := []
      , mIn           := [[0, 0, 0, 0, 0, 0, 0, 5]]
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
      , bMat          := [[0, 0, 0, 0, 0, 0, 0, 5]]
      , snfIn         :=
          { rows := 1
          , cols := 8
          , mat  := [[0, 0, 0, 0, 0, 0, 0, 5]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[5, 0, 0, 0, 0, 0, 0, 0]]
          , v    := [[0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
          , vInv := [[0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0], [1, 0, 0, 0, 0, 0, 0, 0]]
          , diag := [5]
          }
      , expectedGroup := [5]
      }
    ]
  }

theorem cert_Moore_5_3_8_valid : cert_Moore_5_3_8.isValid = true := by
  decide

end EffectiveHomology.Certificates
