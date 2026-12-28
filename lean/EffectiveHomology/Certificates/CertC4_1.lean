/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : CP^2_cup_2
  Groups : pi_2 = Z/2, pi_3 = 0, pi_4 = Z/2 + Z, pi_5 = Z/2 + Z/2 + Z/4
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_S0CP2m2_5 : WhiteheadCert :=
  { spaceName := "CP^2_cup_2"
  , pLocal    := none
  , stages    :=
    [ { degree        := 2
      , dimPrev       := 0
      , dimCurr       := 2
      , dimNext       := 4
      , mOut          := []
      , mIn           := [[-2, 2, 0, 2], [1, -1, 0, 0]]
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
      , bMat          := [[-2, 2, 0, 2], [1, -1, 0, 0]]
      , snfIn         :=
          { rows := 2
          , cols := 4
          , mat  := [[-2, 2, 0, 2], [1, -1, 0, 0]]
          , u    := [[0, 1], [1, 2]]
          , uInv := [[-2, 1], [1, 0]]
          , d    := [[1, 0, 0, 0], [0, 2, 0, 0]]
          , v    := [[1, 0, 0, 1], [0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0]]
          , vInv := [[1, -1, 0, 0], [0, 0, 0, 1], [0, 0, 1, 0], [0, 1, 0, 0]]
          , diag := [1, 2]
          }
      , expectedGroup := [2]
      }
    , { degree        := 3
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
    , { degree        := 4
      , dimPrev       := 0
      , dimCurr       := 2
      , dimNext       := 2
      , mOut          := []
      , mIn           := [[-2, 0], [-2, 0]]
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
      , bMat          := [[-2, 0], [-2, 0]]
      , snfIn         :=
          { rows := 2
          , cols := 2
          , mat  := [[-2, 0], [-2, 0]]
          , u    := [[-1, 0], [-1, 1]]
          , uInv := [[-1, 0], [-1, 1]]
          , d    := [[2, 0], [0, 0]]
          , v    := [[1, 0], [0, 1]]
          , vInv := [[1, 0], [0, 1]]
          , diag := [2]
          }
      , expectedGroup := [2, 0]
      }
    , { degree        := 5
      , dimPrev       := 1
      , dimCurr       := 3
      , dimNext       := 9
      , mOut          := [[0, 0, 0]]
      , mIn           := [[-2, 0, 0, 4, 0, 4, 4, 8, 6], [0, -2, 4, 4, 6, -48, 4, 8, -20], [0, 0, 0, 0, 8, -24, 0, 0, -12]]
      , snfOut        :=
          { rows := 1
          , cols := 3
          , mat  := [[0, 0, 0]]
          , u    := [[1]]
          , uInv := [[1]]
          , d    := [[0, 0, 0]]
          , v    := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
          , vInv := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
          , diag := []
          }
      , dimZ          := 3
      , kerProj       := [[1, 0, 0], [0, 1, 0], [0, 0, 1]]
      , bMat          := [[-2, 0, 0, 4, 0, 4, 4, 8, 6], [0, -2, 4, 4, 6, -48, 4, 8, -20], [0, 0, 0, 0, 8, -24, 0, 0, -12]]
      , snfIn         :=
          { rows := 3
          , cols := 9
          , mat  := [[-2, 0, 0, 4, 0, 4, 4, 8, 6], [0, -2, 4, 4, 6, -48, 4, 8, -20], [0, 0, 0, 0, 8, -24, 0, 0, -12]]
          , u    := [[-1, 0, 0], [0, -1, 0], [0, 0, -1]]
          , uInv := [[-1, 0, 0], [0, -1, 0], [0, 0, -1]]
          , d    := [[2, 0, 0, 0, 0, 0, 0, 0, 0], [0, 2, 0, 0, 0, 0, 0, 0, 0], [0, 0, 4, 0, 0, 0, 0, 0, 0]]
          , v    := [[1, 0, 3, 2, 0, 2, 2, 4, 6], [0, 1, -7, 2, 2, -15, 2, 4, -11], [0, 0, 0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 3, 0, 0, 3], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 1, 0, 0, 0, 0, 0, 2]]
          , vInv := [[1, 0, 0, -2, 0, -2, -2, -4, -3], [0, 1, -2, -2, -3, 24, -2, -4, 10], [0, 0, 0, 0, -2, 6, 0, 0, 3], [0, 0, 0, 1, 0, 0, 0, 0, 0], [0, 0, 1, 0, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 1, -3, 0, 0, -1]]
          , diag := [2, 2, 4]
          }
      , expectedGroup := [2, 2, 4]
      }
    ]
  }

theorem cert_S0CP2m2_5_valid : cert_S0CP2m2_5.isValid = true := by
  decide

end EffectiveHomology.Certificates
