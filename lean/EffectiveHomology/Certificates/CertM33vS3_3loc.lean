/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : (M(Z/3,3) v S^3) (3-local)
  Groups : pi_3 = Z/3 + Z, pi_4 = 0, pi_5 = Z/3, pi_6 = Z/3 + Z/3 + Z/3
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_M33vS3_3loc : WhiteheadCert :=
  { spaceName := "(M(Z/3,3) v S^3)"
  , pLocal    := some 3
  , stages    :=
    [ { degree        := 3
      , dimPrev       := 0
      , dimCurr       := 3
      , dimNext       := 2
      , mOut          := []
      , mIn           := [[2, 1], [-1, 1], [0, 0]]
      , snfOut        :=
          { rows := 0
          , cols := 3
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
          , vInv := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
          , diag := []
          }
      , dimZ          := 3
      , kerProj       := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
      , bMat          := [[2, 1], [-1, 1], [0, 0]]
      , snfIn         :=
          { rows := 3
          , cols := 2
          , mat  := [[2, 1], [-1, 1], [0, 0]]
          , u    := [[1, 0, 0], [1, -1, 0], [0, 0, 1]]
          , uInv := [[1, 0, 0], [1, -1, 0], [0, 0, 1]]
          , d    := [[1, 0], [0, 3], [0, 0]]
          , v    := [[0, 1], [1, -2]]
          , vInv := [[2, 1], [1, 0]]
          , diag := [1, 3]
          }
      , expectedGroup := [3, 0]
      }
    , { degree        := 4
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
    , { degree        := 5
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 4
      , mOut          := []
      , mIn           := [[0, 0, 3, 0]]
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
      , bMat          := [[0, 0, 3, 0]]
      , snfIn         :=
          { rows := 1
          , cols := 4
          , mat  := [[0, 0, 3, 0]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[3, 0, 0, 0]]
          , v    := [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]
          , vInv := [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]
          , diag := [3]
          }
      , expectedGroup := [3]
      }
    , { degree        := 6
      , dimPrev       := 2
      , dimCurr       := 4
      , dimNext       := 9
      , mOut          := [[0, 0, 1, 0], [0, 0, 3, 0]]
      , mIn           := [[0, 3, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, -9, -27, 3, 6, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -3]]
      , snfOut        :=
          { rows := 2
          , cols := 4
          , mat  := [[0, 0, 1, 0], [0, 0, 3, 0]]
          , u    := [[1, 0], [-3, 1]]
          , uInv := [[1, 0], [3, 1]]
          , d    := [[1, 0, 0, 0], [0, 0, 0, 0]]
          , v    := [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]
          , vInv := [[0, 0, 1, 0], [0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]
          , diag := [1]
          }
      , dimZ          := 3
      , kerProj       := [[0, 1, 0, 0], [1, 0, 0, 0], [0, 0, 0, 1]]
      , bMat          := [[0, 0, 0, -9, -27, 3, 6, 0, 0], [0, 3, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -3]]
      , snfIn         :=
          { rows := 3
          , cols := 9
          , mat  := [[0, 0, 0, -9, -27, 3, 6, 0, 0], [0, 3, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, -3]]
          , u    := [[1, 0, 0], [0, 1, 0], [0, 0, -1]]
          , uInv := [[1, 0, 0], [0, 1, 0], [0, 0, -1]]
          , d    := [[3, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 0, 0, 0, 0, 0, 0, 0], [0, 0, 3, 0, 0, 0, 0, 0, 0]]
          , v    := [[0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 3, 9, 0, -2, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0]]
          , vInv := [[0, 0, 0, -3, -9, 1, 2, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0]]
          , diag := [3, 3, 3]
          }
      , expectedGroup := [3, 3, 3]
      }
    ]
  }

theorem cert_M33vS3_3loc_valid : cert_M33vS3_3loc.isValid = true := by
  decide

end EffectiveHomology.Certificates
