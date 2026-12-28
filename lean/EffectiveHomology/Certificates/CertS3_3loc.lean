/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : S^3 (3-local)
  Groups : pi_3 = Z, pi_4 = Z/2, pi_5 = 0, pi_6 = Z/3, pi_7 = 0, pi_8 = Z/4, pi_9 = Z/3
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_S3_3loc_3_9 : WhiteheadCert :=
  { spaceName := "S^3"
  , pLocal    := some 3
  , stages    :=
    [ { degree        := 3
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
    , { degree        := 4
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
    , { degree        := 5
      , dimPrev       := 1
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := [[2]]
      , mIn           := [[0]]
      , snfOut        :=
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
      , dimPrev       := 1
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := [[0]]
      , mIn           := [[3]]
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
      , bMat          := [[3]]
      , snfIn         :=
          { rows := 1
          , cols := 1
          , mat  := [[3]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[3]]
          , v    := [[1]]
          , vInv := [[1]]
          , diag := [3]
          }
      , expectedGroup := [3]
      }
    , { degree        := 7
      , dimPrev       := 0
      , dimCurr       := 0
      , dimNext       := 2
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
          , cols := 2
          , mat  := []
          , u    := []
          , uInv := []
          , d    := []
          , v    := [[1, 0], [0, 1]]
          , vInv := [[1, 0], [0, 1]]
          , diag := []
          }
      , expectedGroup := []
      }
    , { degree        := 8
      , dimPrev       := 0
      , dimCurr       := 2
      , dimNext       := 4
      , mOut          := []
      , mIn           := [[0, 0, 9, 2], [0, 0, 2, 0]]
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
      , bMat          := [[0, 0, 9, 2], [0, 0, 2, 0]]
      , snfIn         :=
          { rows := 2
          , cols := 4
          , mat  := [[0, 0, 9, 2], [0, 0, 2, 0]]
          , u    := [[1, 0], [2, -1]]
          , uInv := [[1, 0], [2, -1]]
          , d    := [[1, 0, 0, 0], [0, 4, 0, 0]]
          , v    := [[0, 0, 0, 1], [0, 0, 1, 0], [1, -2, 0, 0], [-4, 9, 0, 0]]
          , vInv := [[0, 0, 9, 2], [0, 0, 4, 1], [0, 1, 0, 0], [1, 0, 0, 0]]
          , diag := [1, 4]
          }
      , expectedGroup := [4]
      }
    , { degree        := 9
      , dimPrev       := 2
      , dimCurr       := 4
      , dimNext       := 12
      , mOut          := [[0, 0, 9, 2], [0, 0, 2, 0]]
      , mIn           := [[-2, 6, 0, 9, 0, 0, 0, 0, 0, 0, -15, -10], [0, 0, -3, 0, -3, 9, 27, 0, 27, 27, 9, 6], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
      , snfOut        :=
          { rows := 2
          , cols := 4
          , mat  := [[0, 0, 9, 2], [0, 0, 2, 0]]
          , u    := [[1, 0], [2, -1]]
          , uInv := [[1, 0], [2, -1]]
          , d    := [[1, 0, 0, 0], [0, 4, 0, 0]]
          , v    := [[0, 0, 0, 1], [0, 0, 1, 0], [1, -2, 0, 0], [-4, 9, 0, 0]]
          , vInv := [[0, 0, 9, 2], [0, 0, 4, 1], [0, 1, 0, 0], [1, 0, 0, 0]]
          , diag := [1, 4]
          }
      , dimZ          := 2
      , kerProj       := [[0, 1, 0, 0], [1, 0, 0, 0]]
      , bMat          := [[0, 0, -3, 0, -3, 9, 27, 0, 27, 27, 9, 6], [-2, 6, 0, 9, 0, 0, 0, 0, 0, 0, -15, -10]]
      , snfIn         :=
          { rows := 2
          , cols := 12
          , mat  := [[0, 0, -3, 0, -3, 9, 27, 0, 27, 27, 9, 6], [-2, 6, 0, 9, 0, 0, 0, 0, 0, 0, -15, -10]]
          , u    := [[0, 1], [-1, 0]]
          , uInv := [[0, -1], [1, 0]]
          , d    := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
          , v    := [[4, 0, 3, 9, 0, 0, 0, 0, 0, 0, -3, -5], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, -1, 3, 9, 0, 9, 9, 3, 2], [1, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
          , vInv := [[-2, 6, 0, 9, 0, 0, 0, 0, 0, 0, -15, -10], [0, 0, 1, 0, 1, -3, -9, 0, -9, -9, -3, -2], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [1, -3, 0, -4, 0, 0, 0, 0, 0, 0, 7, 5], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
          , diag := [1, 3]
          }
      , expectedGroup := [3]
      }
    ]
  }

theorem cert_S3_3loc_3_9_valid : cert_S3_3loc_3_9.isValid = true := by
  decide

end EffectiveHomology.Certificates
