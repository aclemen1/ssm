/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : S^3 (5-local)
  Groups : pi_3 = Z, pi_4 = Z/2, pi_5 = 0, pi_6 = Z/3, pi_7 = 0, pi_8 = Z/4, pi_9 = 0, pi_10 = Z/5
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_S3_5loc_3_10 : WhiteheadCert :=
  { spaceName := "S^3"
  , pLocal    := some 5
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
      , dimPrev       := 1
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := [[3]]
      , mIn           := [[0]]
      , snfOut        :=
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
      , dimPrev       := 1
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := [[0]]
      , mIn           := [[4]]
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
      , bMat          := [[4]]
      , snfIn         :=
          { rows := 1
          , cols := 1
          , mat  := [[4]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[4]]
          , v    := [[1]]
          , vInv := [[1]]
          , diag := [4]
          }
      , expectedGroup := [4]
      }
    , { degree        := 9
      , dimPrev       := 1
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := [[4]]
      , mIn           := [[0]]
      , snfOut        :=
          { rows := 1
          , cols := 1
          , mat  := [[4]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[4]]
          , v    := [[1]]
          , vInv := [[1]]
          , diag := [4]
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
    , { degree        := 10
      , dimPrev       := 1
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := [[0]]
      , mIn           := [[5]]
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
      , bMat          := [[5]]
      , snfIn         :=
          { rows := 1
          , cols := 1
          , mat  := [[5]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[5]]
          , v    := [[1]]
          , vInv := [[1]]
          , diag := [5]
          }
      , expectedGroup := [5]
      }
    ]
  }

theorem cert_S3_5loc_3_10_valid : cert_S3_5loc_3_10.isValid = true := by
  decide

end EffectiveHomology.Certificates
