/-
  Auto-generated SSM (Serre-Schoen Machine) Lean 4 Certificate
  Space  : CP^2_cup_3
  Groups : pi_2 = Z/3, pi_3 = 0, pi_4 = Z, pi_5 = Z/54
  Verified by the pure Lean 4 kernel (`decide`, 0 sorry, 0 axiom, 0 native_decide).
-/
import EffectiveHomology.CertSNF

open EffectiveHomology.CertSNF

namespace EffectiveHomology.Certificates

def cert_S0CP2m3_5 : WhiteheadCert :=
  { spaceName := "CP^2_cup_3"
  , pLocal    := none
  , stages    :=
    [ { degree        := 2
      , dimPrev       := 0
      , dimCurr       := 3
      , dimNext       := 5
      , mOut          := []
      , mIn           := [[-2, 2, 0, 2, 1], [1, -1, 0, 0, 0], [0, 0, 0, -1, 1]]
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
      , bMat          := [[-2, 2, 0, 2, 1], [1, -1, 0, 0, 0], [0, 0, 0, -1, 1]]
      , snfIn         :=
          { rows := 3
          , cols := 5
          , mat  := [[-2, 2, 0, 2, 1], [1, -1, 0, 0, 0], [0, 0, 0, -1, 1]]
          , u    := [[1, 0, 0], [0, -1, 0], [1, 2, -1]]
          , uInv := [[1, 0, 0], [0, -1, 0], [1, -2, -1]]
          , d    := [[1, 0, 0, 0, 0], [0, 1, 0, 0, 0], [0, 0, 3, 0, 0]]
          , v    := [[0, 0, 0, 0, 1], [0, 1, 0, 0, 1], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [1, -2, -2, 0, 0]]
          , vInv := [[-2, 2, 0, 2, 1], [-1, 1, 0, 0, 0], [0, 0, 0, 1, 0], [0, 0, 1, 0, 0], [1, 0, 0, 0, 0]]
          , diag := [1, 1, 3]
          }
      , expectedGroup := [3]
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
      , mIn           := [[-2, 0], [-3, 0]]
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
      , bMat          := [[-2, 0], [-3, 0]]
      , snfIn         :=
          { rows := 2
          , cols := 2
          , mat  := [[-2, 0], [-3, 0]]
          , u    := [[1, -1], [-3, 2]]
          , uInv := [[-2, -1], [-3, -1]]
          , d    := [[1, 0], [0, 0]]
          , v    := [[1, 0], [0, 1]]
          , vInv := [[1, 0], [0, 1]]
          , diag := [1]
          }
      , expectedGroup := [0]
      }
    , { degree        := 5
      , dimPrev       := 2
      , dimCurr       := 3
      , dimNext       := 7
      , mOut          := [[0, -2, 0], [0, -3, 0]]
      , mIn           := [[-2, 18, 0, 0, 0, 0, 0], [0, 0, 0, 0, 0, 0, 0], [0, 27, 0, 0, 0, 0, -27]]
      , snfOut        :=
          { rows := 2
          , cols := 3
          , mat  := [[0, -2, 0], [0, -3, 0]]
          , u    := [[1, -1], [-3, 2]]
          , uInv := [[-2, -1], [-3, -1]]
          , d    := [[1, 0, 0], [0, 0, 0]]
          , v    := [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
          , vInv := [[0, 1, 0], [1, 0, 0], [0, 0, 1]]
          , diag := [1]
          }
      , dimZ          := 2
      , kerProj       := [[1, 0, 0], [0, 0, 1]]
      , bMat          := [[-2, 18, 0, 0, 0, 0, 0], [0, 27, 0, 0, 0, 0, -27]]
      , snfIn         :=
          { rows := 2
          , cols := 7
          , mat  := [[-2, 18, 0, 0, 0, 0, 0], [0, 27, 0, 0, 0, 0, -27]]
          , u    := [[-1, 1], [-27, 26]]
          , uInv := [[26, -1], [27, -1]]
          , d    := [[1, 0, 0, 0, 0, 0, 0], [0, 54, 0, 0, 0, 0, 0]]
          , v    := [[-4, 9, 0, 0, 0, 0, 9], [1, -2, 0, 0, 0, 0, 1], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1]]
          , vInv := [[2, 9, 0, 0, 0, 0, -27], [1, 4, 0, 0, 0, 0, -13], [0, 0, 1, 0, 0, 0, 0], [0, 0, 0, 1, 0, 0, 0], [0, 0, 0, 0, 1, 0, 0], [0, 0, 0, 0, 0, 1, 0], [0, 0, 0, 0, 0, 0, 1]]
          , diag := [1, 54]
          }
      , expectedGroup := [54]
      }
    ]
  }

theorem cert_S0CP2m3_5_valid : cert_S0CP2m3_5.isValid = true := by
  decide

end EffectiveHomology.Certificates
