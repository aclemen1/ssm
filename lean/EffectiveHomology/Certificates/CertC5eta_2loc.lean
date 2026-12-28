/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : Sigma(CP^2) (2-local)
  Groups : pi_3 = Z, pi_4 = 0, pi_5 = Z, pi_6 = Z/2, pi_7 = Z, pi_8 = Z/2 + Z/396
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_S1CP2_8 : WhiteheadCert :=
  { spaceName := "Sigma(CP^2)"
  , pLocal    := some 2
  , stages    :=
    [ { degree        := 3
      , dimPrev       := 0
      , dimCurr       := 2
      , dimNext       := 3
      , mOut          := []
      , mIn           := [[2, -2, 0], [-1, 1, 0]]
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
      , bMat          := [[2, -2, 0], [-1, 1, 0]]
      , snfIn         :=
          { rows := 2
          , cols := 3
          , mat  := [[2, -2, 0], [-1, 1, 0]]
          , u    := [[0, -1], [1, 2]]
          , uInv := [[2, 1], [-1, 0]]
          , d    := [[1, 0, 0], [0, 0, 0]]
          , v    := [[1, 1, 0], [0, 1, 0], [0, 0, 1]]
          , vInv := [[1, -1, 0], [0, 1, 0], [0, 0, 1]]
          , diag := [1]
          }
      , expectedGroup := [0]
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
    , { degree        := 6
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 2
      , mOut          := []
      , mIn           := [[2, -2]]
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
      , bMat          := [[2, -2]]
      , snfIn         :=
          { rows := 1
          , cols := 2
          , mat  := [[2, -2]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[2, 0]]
          , v    := [[1, 1], [0, 1]]
          , vInv := [[1, -1], [0, 1]]
          , diag := [2]
          }
      , expectedGroup := [2]
      }
    , { degree        := 7
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 1
      , mOut          := []
      , mIn           := [[0]]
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
      , bMat          := [[0]]
      , snfIn         :=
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
      , expectedGroup := [0]
      }
    , { degree        := 8
      , dimPrev       := 1
      , dimCurr       := 2
      , dimNext       := 8
      , mOut          := [[0, 0]]
      , mIn           := [[66, 0, 0, 0, 12, 12, 2, 52], [0, 0, 0, 0, 36, 36, 72, 288]]
      , snfOut        :=
          { rows := 1
          , cols := 2
          , mat  := [[0, 0]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[0, 0]]
          , v    := [[1, 0], [0, 1]]
          , vInv := [[1, 0], [0, 1]]
          , diag := []
          }
      , dimZ          := 2
      , kerProj       := [[1, 0], [0, 1]]
      , bMat          := [[66, 0, 0, 0, 12, 12, 2, 52], [0, 0, 0, 0, 36, 36, 72, 288]]
      , snfIn         :=
          { rows := 2
          , cols := 8
          , mat  := [[66, 0, 0, 0, 12, 12, 2, 52], [0, 0, 0, 0, 36, 36, 72, 288]]
          , u    := [[1, 0], [36, -1]]
          , uInv := [[1, 0], [36, -1]]
          , d    := [[2, 0, 0, 0, 0, 0, 0, 0], [0, 396, 0, 0, 0, 0, 0, 0]]
          , v    := [[0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, -1, -6, -4], [0, 0, 0, 0, 0, 1, 0, 0], [1, -6, 0, 0, 0, 0, 3, -2], [0, 0, 0, 0, 0, 0, 0, 1]]
          , vInv := [[33, 0, 0, 0, 6, 6, 1, 26], [6, 0, 0, 0, 1, 1, 0, 4], [0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0], [1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1]]
          , diag := [2, 396]
          }
      , expectedGroup := [2, 396]
      }
    ]
  }

theorem cert_S1CP2_8_valid : cert_S1CP2_8.isValid = true := by
  decide

end EffectiveHomology.Certificates
