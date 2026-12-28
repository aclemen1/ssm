/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : CP^3
  Groups : pi_2 = Z, pi_3 = 0, pi_4 = 0, pi_5 = 0, pi_6 = 0, pi_7 = Z
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_CP3_2_7 : WhiteheadCert :=
  { spaceName := "CP^3"
  , pLocal    := none
  , stages    :=
    [ { degree        := 2
      , dimPrev       := 0
      , dimCurr       := 3
      , dimNext       := 10
      , mOut          := []
      , mIn           := [[0, -2, -1, -1, 2, 1, 1, 0, 0, 0], [0, 1, -1, -1, -1, 1, 1, 0, 0, 0], [0, 0, 1, 1, 0, -1, -1, 0, 0, 0]]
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
      , bMat          := [[0, -2, -1, -1, 2, 1, 1, 0, 0, 0], [0, 1, -1, -1, -1, 1, 1, 0, 0, 0], [0, 0, 1, 1, 0, -1, -1, 0, 0, 0]]
      , snfIn         :=
          { rows := 3
          , cols := 10
          , mat  := [[0, -2, -1, -1, 2, 1, 1, 0, 0, 0], [0, 1, -1, -1, -1, 1, 1, 0, 0, 0], [0, 0, 1, 1, 0, -1, -1, 0, 0, 0]]
          , u    := [[-1, 0, 0], [0, 1, 1], [-1, -2, -3]]
          , uInv := [[-1, 0, 0], [-1, 3, 1], [1, -2, -1]]
          , d    := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
          , v    := [[0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 1, 0, 0, 0, 0, 0], [1, -2, 0, -1, 0, 1, 1, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
          , vInv := [[0, 2, 1, 1, -2, -1, -1, 0, 0, 0], [0, 1, 0, 0, -1, 0, 0, 0, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1]]
          , diag := [1, 1]
          }
      , expectedGroup := [0]
      }
    , { degree        := 3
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
    ]
  }

theorem cert_CP3_2_7_valid : cert_CP3_2_7.isValid = true := by
  decide

end EffectiveHomology.Certificates
