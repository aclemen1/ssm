/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : CP^2
  Groups : pi_2 = Z, pi_3 = 0, pi_4 = 0, pi_5 = Z, pi_6 = Z/2, pi_7 = Z/2, pi_8 = Z/24
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_CP2_2_8 : WhiteheadCert :=
  { spaceName := "CP^2"
  , pLocal    := none
  , stages    :=
    [ { degree        := 2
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
    , { degree        := 7
      , dimPrev       := 0
      , dimCurr       := 1
      , dimNext       := 3
      , mOut          := []
      , mIn           := [[-2, -2, 0]]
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
      , bMat          := [[-2, -2, 0]]
      , snfIn         :=
          { rows := 1
          , cols := 3
          , mat  := [[-2, -2, 0]]
          , u    := [[-1]]
          , uInv := [[-1]]
          , d    := [[2, 0, 0]]
          , v    := [[1, -1, 0], [0, 1, 0], [0, 0, 1]]
          , vInv := [[1, 1, 0], [0, 1, 0], [0, 0, 1]]
          , diag := [2]
          }
      , expectedGroup := [2]
      }
    , { degree        := 8
      , dimPrev       := 2
      , dimCurr       := 4
      , dimNext       := 12
      , mOut          := [[0, -1, -1, 0], [0, -2, -2, 0]]
      , mIn           := [[2, -4, -4, -2, 8, 0, 2, -17, -2, 0, -19, -62], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6, 21]]
      , snfOut        :=
          { rows := 2
          , cols := 4
          , mat  := [[0, -1, -1, 0], [0, -2, -2, 0]]
          , u    := [[-1, 0], [-2, 1]]
          , uInv := [[-1, 0], [-2, 1]]
          , d    := [[1, 0, 0, 0], [0, 0, 0, 0]]
          , v    := [[0, 1, 0, 0], [1, 0, -1, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
          , vInv := [[0, 1, 1, 0], [1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
          , diag := [1]
          }
      , dimZ          := 3
      , kerProj       := [[1, 0, 0, 0], [0, 0, 1, 0], [0, 0, 0, 1]]
      , bMat          := [[2, -4, -4, -2, 8, 0, 2, -17, -2, 0, -19, -62], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6, 21]]
      , snfIn         :=
          { rows := 3
          , cols := 12
          , mat  := [[2, -4, -4, -2, 8, 0, 2, -17, -2, 0, -19, -62], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2], [0, 0, 0, 0, 0, 0, 0, 6, 0, 0, 6, 21]]
          , u    := [[-1, 0, 0], [6, -10, 1], [12, -21, 2]]
          , uInv := [[-1, 0, 0], [0, 2, -1], [6, 21, -10]]
          , d    := [[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
          , v    := [[8, 31, -355, 1, -4, 0, -1, 2, 1, 0, 1, 2], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, -1, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, -12, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
          , vInv := [[-2, 4, 4, 2, -8, 0, -2, 17, 2, 0, 19, 62], [12, -24, -24, -12, 48, 0, 12, -96, -12, 0, -108, -371], [1, -2, -2, -1, 4, 0, 1, -8, -1, 0, -9, -31], [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]
          , diag := [1, 1, 24]
          }
      , expectedGroup := [24]
      }
    ]
  }

theorem cert_CP2_2_8_valid : cert_CP2_2_8.isValid = true := by
  decide

end EffectiveHomology.Certificates
