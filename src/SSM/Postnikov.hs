{-# LANGUAGE BangPatterns #-}
{-# LANGUAGE ScopedTypeVariables #-}
{-# LANGUAGE TypeApplications #-}

module SSM.Postnikov
  ( CohomClass (..)
  , PostnikovStage (..)
  , cohomologyClasses
  , buildPostnikovStage
  , runPostnikovDemo
  ) where

import Data.Map.Strict qualified as M
import SSM.Chain
import SSM.EMSpaces
import SSM.SNF
import SSM.Simplicial
import SSM.Spectral
import SSM.Whitehead (twistedCartesianProduct)
import Text.Printf (printf)

-- ---------------------------------------------------------------------------
-- 1. Effective cohomology H^m(X; Z/modVal) via Universal Coefficients + SNF
-- ---------------------------------------------------------------------------

data CohomClass = CohomClass
  { ccDeg     :: !Int
  , ccModulus :: !Int    -- ^ 0 for Z, d >= 2 for Z/dZ
  , ccCocycle :: ![Int]  -- ^ Values on `basisOf cx m`
  , ccLabel   :: !String
  } deriving (Eq, Show)

-- | Extract cohomology generators of H^m(C; Z/coeffMod) directly from the
--   effective chain complex `cx` (using Hom(H_m(C), G) via fundamental cocycles).
--   For `coeffMod == 0` (Z): free summands of H_m.
--   For `coeffMod == d >= 2`: summands of H_m whose modulus is 0 or divisible by d.
cohomologyClasses :: ChainComplex Int -> Int -> Int -> [CohomClass]
cohomologyClasses cx m coeffMod =
  let (HomologyResult summands, _) = homologyOf cx m
  in [ CohomClass m coeffMod (scaleCocycle s) (labelOf idx s)
     | (idx, s) <- zip [1 :: Int ..] summands
     , compatible (summandModulus s)
     ]
  where
    compatible sMod
      | coeffMod == 0 = sMod == 0
      | otherwise     = sMod == 0 || sMod `mod` coeffMod == 0
    scaleCocycle s
      | coeffMod == 0 = summandCocycle s
      | otherwise     = map (`mod` coeffMod) (summandCocycle s)
    labelOf idx s =
      let grp = if coeffMod == 0 then "Z" else "Z/" ++ show coeffMod
      in printf "k_%d^(%d) in H^%d(-; %s) [from H_%d=%s]"
           idx idx m grp m (if summandModulus s == 0 then "Z" else "Z/" ++ show (summandModulus s))

-- ---------------------------------------------------------------------------
-- 2. Constructive Postnikov stage P_n = P_{n-1} x_{k_{n+1}} K(pi_n, n)
-- ---------------------------------------------------------------------------

data PostnikovStage = PostnikovStage
  { psName       :: !String
  , psSpace      :: !SimplicialSet
  , psFiltered   :: !(Reduction Int)  -- ^ Un-morsed EZ+BPL reduction (carries exact Serre filtration!)
  , psCompressed :: !(Reduction Int)  -- ^ Morse-compressed reduction for next stage / cohomology
  , psMaxDeg     :: !Int
  }

-- | Build the Postnikov principal fibration
--     K(Z/piMod, n) -> P_n -> P_{n-1}
--   classified by an explicit k-invariant cocycle `kCoc` in Z^{n+1}(P_{n-1}; Z/piMod)
--   evaluated on `basisOf (redBot redPrev) (n + 1)` and scaled by `kScale`.
buildPostnikovStage
  :: EMOracle Int
  -> SimplicialSet
  -> Reduction Int
  -> Int             -- ^ Homotopy degree n (fiber is K(pi_n, n), k-invariant has degree n+1)
  -> Int             -- ^ piMod: 0 for Z, d >= 2 for Z/dZ
  -> [Int]           -- ^ Cocycle values on basisOf (redBot redPrev) (n+1)
  -> Int             -- ^ Integer multiplier (e.g. 1 for generator, m for m * k)
  -> Int             -- ^ maxDeg
  -> String          -- ^ Stage name
  -> PostnikovStage
buildPostnikovStage oracle baseSS redPrev n piMod kCoc kScale maxDeg name =
  let degK   = n + 1
      basisK = basisOf (redBot redPrev) degK
      idxOf  = M.fromList (zip basisK [0 :: Int ..])
      scaled = [ if piMod > 0 then (kScale * c) `mod` piMod else kScale * c | c <- kCoc ]
      cocMap = M.fromList (zip [0 :: Int ..] scaled)

      tauOnGmsm = memo1 $ \bGmsm ->
        let fb  = redF redPrev degK (GSimplex bGmsm)
            val = M.foldlWithKey'
                    (\acc g c -> acc + c * (cocMap M.! (idxOf M.! g)))
                    0 fb
        in if piMod > 0 then val `mod` piMod else val

      (fGrp, redFiber) = emCompressed oracle piMod n (maxDeg + 1)
      twistFn          = cocycleToTwistingOperator baseSS degK piMod tauOnGmsm
      pSpace           = twistedCartesianProduct baseSS fGrp twistFn name
      redFilt          = ezTwistedReduction baseSS (abSS fGrp) redPrev redFiber pSpace
      !_               = verifyD2 (redBot redFilt) maxDeg
      morseR           = morseReduceEffective (redBot redFilt) (maxDeg + 1)
      redComp          = composeReduction redFilt morseR
      !_               = verifyD2 (redBot redComp) maxDeg
  in PostnikovStage name pSpace redFilt redComp maxDeg

-- | Compute homotopy groups pi_{minK..maxK} of ANY space with effective homology
--   (including infinite simplicial sets such as Postnikov towers P_n!).
whiteheadFromEffective
  :: EMOracle Int
  -> SimplicialSet
  -> Reduction Int
  -> Int
  -> Int
  -> [(Int, HomologyResult)]
whiteheadFromEffective oracle sp0 red0 minK maxK = go minK sp0 red0
  where
    go k curSp curRed
      | k > maxK = []
      | otherwise =
          let (homK, _) = homologyOf (redBot curRed) k
              summands  = homSummands homK
          in if k == maxK || null summands
             then (k, homK) : go (k + 1) curSp curRed
             else
               let (nextSp, nextRed) = foldl' (killOne k) (curSp, curRed) summands
               in (k, homK) : go (k + 1) nextSp nextRed

    killOne m (b, redB) summand =
      let modVal = summandModulus summand
          coc    = summandCocycle summand
          st     = buildPostnikovStage oracle b redB (m - 1) modVal coc 1 maxK
                     (ssName b ++ "<" ++ show (m + 1) ++ ">")
      in (psSpace st, psCompressed st)

-- ---------------------------------------------------------------------------
-- 3. Complete demonstration: Serre SS (d_2, d_3, d_4, d_5) & Postnikov towers
-- ---------------------------------------------------------------------------

printReport :: SpectralReport -> IO ()
printReport rep = do
  printf "=== Suite spectrale filtree : %s ===\n" (srName rep)
  printf "  H_* total : %s\n"
    (unwords [ "H_" ++ show n ++ "=" ++ s | (n, s) <- srTotalH rep, s /= "0" ])
  mapM_ (\(r, groups, diffs) -> do
    if not (null diffs) || r == 1 || r == srMaxPage rep
      then do
        printf "  [Page E_%d] groupes non nuls : %s\n" r
          (unwords [ printf "(%d,%d):%s" p q (showPageGroup pg) | ((p, q), pg) <- groups ])
        mapM_ (\d ->
          printf "    -> d_%d : E_%d^(%d,%d)[%s] -> E_%d^(%d,%d)%s  image = %s  (zig-zag |z|=%d)\n"
            (dePage d) (dePage d) (deSrcP d) (deSrcQ d)
            (if deSrcMod d == 0 then "Z" else "Z/" ++ show (deSrcMod d))
            (dePage d) (deTgtP d) (deTgtQ d)
            (show (deTgtMods d))
            (show (deImage d))
            (length (filter (/= 0) (zzZ (deWitness d))))) diffs
      else pure ()) (srPages rep)
  putStrLn ""

runPostnikovDemo :: Maybe FilePath -> IO ()
runPostnikovDemo mCertOut = do
  let oracle = mkEMOracle @Int True
  putStrLn "======================================================================"
  putStrLn "  SSM-Haskell : Suites Spectrales Filtrees (d_r) & Tours de Postnikov"
  putStrLn "======================================================================\n"

  -- 1. Real Serre SS of Hopf fibration K(Z,1) -> S^2 x_tau K(Z,1) (= S^3) -> S^2
  let s2 = sphere 2
      redS2 = identityReduction (ssChainCx @Int s2)
      k2S2 = head (cohomologyClasses (redBot redS2) 2 0)
      hopfStage = buildPostnikovStage oracle s2 redS2 1 0 (ccCocycle k2S2) 1 4 "Hopf(S^2 x K(Z,1))"
      fcHopf = fromTensorComplex "Serre(K(Z,1) -> S^3 -> S^2)" (redBot (psFiltered hopfStage)) 4
      !_ = either error id (verifyFilteredCx fcHopf)
      repHopf = computeSpectralSequence fcHopf 3
  printReport repHopf

  -- 2. Real Serre SS of Whitehead stage X_4(S^3) : K(Z,2) -> X_4(S^3) -> S^3 (d_3 with x2 -> pi_4(S^3) = Z/2!)
  let s3 = sphere 3
      redS3 = identityReduction (ssChainCx @Int s3)
      k3S3 = head (cohomologyClasses (redBot redS3) 3 0)
      x4S3 = buildPostnikovStage oracle s3 redS3 2 0 (ccCocycle k3S3) 1 5 "X_4(S^3) = S^3 x K(Z,2)"
      fcX4S3 = fromTensorComplex "Serre(K(Z,2) -> X_4(S^3) -> S^3)" (redBot (psFiltered x4S3)) 5
      !_ = either error id (verifyFilteredCx fcX4S3)
      repX4S3 = computeSpectralSequence fcX4S3 4
  printReport repX4S3

  -- 3. Postnikov tower P_3(S^2) = K(Z,2) x_{k_3} K(Z,3) with extracted k_3 in H^4(K(Z,2); Z) = Z
  let (kz2Grp, redKZ2) = emCompressed oracle 0 2 7
      k3Classes = cohomologyClasses (redBot redKZ2) 4 0
      k3Gen     = head k3Classes
  printf "[Extraction k-invariant] %s  cocycle = %s\n\n" (ccLabel k3Gen) (show (ccCocycle k3Gen))
  let p3S2 = buildPostnikovStage oracle (abSS kz2Grp) redKZ2 3 0 (ccCocycle k3Gen) 1 6 "P_3(S^2)"
      fcP3S2 = fromTensorComplex "Serre(K(Z,3) -> P_3(S^2) -> K(Z,2))" (redBot (psFiltered p3S2)) 6
      !_ = either error id (verifyFilteredCx fcP3S2)
      repP3S2 = computeSpectralSequence fcP3S2 5
  printReport repP3S2

  -- 3b. Verify homotopy groups of infinite Postnikov space P_3(S^2) via effective Whitehead tower!
  putStrLn "--- Calcul effectif pi_2..pi_5(P_3(S^2)) (espace simplicial infini !) ---"
  let piP3S2 = whiteheadFromEffective oracle (psSpace p3S2) (psCompressed p3S2) 2 5
  printf "  pi_2..pi_5(P_3(S^2)) = %s\n\n"
    (show [ (k, showHomology h) | (k, h) <- piP3S2 ])

  -- 3c. Twisted k-invariant: P_3(S^2; 3 * iota_2^2) -> H_4 = Z/3 (meme pi_* mais H_* different!)
  let p3Twisted = buildPostnikovStage oracle (abSS kz2Grp) redKZ2 3 0 (ccCocycle k3Gen) 3 5 "P_3(3*iota_2^2)"
      fcP3Tw = fromTensorComplex "Serre(K(Z,3) -> P_3(3*iota_2^2) -> K(Z,2))" (redBot (psFiltered p3Twisted)) 5
      !_ = either error id (verifyFilteredCx fcP3Tw)
      repP3Tw = computeSpectralSequence fcP3Tw 5
  printReport repP3Tw
  let piP3Tw = whiteheadFromEffective oracle (psSpace p3Twisted) (psCompressed p3Twisted) 2 4
  printf "  pi_2..pi_4(P_3(3*iota_2^2)) = %s  (memes pi_*, mais H_3 = Z/3 vs 0 !)\n\n"
    (show [ (k, showHomology h) | (k, h) <- piP3Tw ])

  -- 4. Postnikov tower P_4(S^3) = K(Z,3) x_{Sq^2 iota_3} K(Z/2,4) up to deg 7 (exact H_6!)
  let (kz3Grp, redKZ3) = emCompressed oracle 0 3 8
      k4S3Classes = cohomologyClasses (redBot redKZ3) 5 2
      k4S3Gen     = head k4S3Classes
  printf "[Extraction k-invariant] %s  cocycle = %s\n\n" (ccLabel k4S3Gen) (show (ccCocycle k4S3Gen))
  let p4S3 = buildPostnikovStage oracle (abSS kz3Grp) redKZ3 4 2 (ccCocycle k4S3Gen) 1 7 "P_4(S^3)"
      fcP4S3 = fromTensorComplex "Serre(K(Z/2,4) -> P_4(S^3) -> K(Z,3))" (redBot (psFiltered p4S3)) 6
      !_ = either error id (verifyFilteredCx fcP4S3)
      repP4S3 = computeSpectralSequence fcP4S3 6
  printReport repP4S3
  let piP4S3 = whiteheadFromEffective oracle (psSpace p4S3) (psCompressed p4S3) 3 5
  printf "  pi_3..pi_5(P_4(S^3)) = %s\n\n"
    (show [ (k, showHomology h) | (k, h) <- piP4S3 ])

  -- 4b. 3-stage Postnikov tower P_5(S^3) = P_4(S^3) x_{k_5} K(Z/2, 5) with exact Serre d_6!
  let (h6P4S3, _) = homologyOf (redBot (psCompressed p4S3)) 6
      k5S3Classes = cohomologyClasses (redBot (psCompressed p4S3)) 6 2
      k5S3Gen     = head k5S3Classes
  printf "[Extraction k_5(S^3)] H_6(P_4(S^3)) = %s | %s  cocycle = %s\n\n"
    (showHomology h6P4S3) (ccLabel k5S3Gen) (show (ccCocycle k5S3Gen))
  let p5S3 = buildPostnikovStage oracle (psSpace p4S3) (psCompressed p4S3) 5 2 (ccCocycle k5S3Gen) 1 7 "P_5(S^3)"
      fcP5S3 = fromTensorComplex "Serre(K(Z/2,5) -> P_5(S^3) -> P_4(S^3))" (redBot (psFiltered p5S3)) 7
      !_ = either error id (verifyFilteredCx fcP5S3)
      repP5S3 = computeSpectralSequence fcP5S3 7
  printReport repP5S3
  let piP5S3 = whiteheadFromEffective oracle (psSpace p5S3) (psCompressed p5S3) 3 6
  printf "  pi_3..pi_6(P_5(S^3)) = %s\n\n"
    (show [ (k, showHomology h) | (k, h) <- piP5S3 ])

  -- 5. 3-stage Postnikov tower P_4(S^2) = P_3(S^2) x_{k_4} K(Z/2, 4) up to deg 7 (exact H_6!)
  let (kz2Grp7, redKZ2_7) = emCompressed oracle 0 2 8
      k3Gen7 = head (cohomologyClasses (redBot redKZ2_7) 4 0)
      p3S2_7 = buildPostnikovStage oracle (abSS kz2Grp7) redKZ2_7 3 0 (ccCocycle k3Gen7) 1 7 "P_3(S^2)_d7"
      k4S2Classes = cohomologyClasses (redBot (psCompressed p3S2_7)) 5 2
      k4S2Gen     = head k4S2Classes
  printf "[Extraction k-invariant 3e etage] %s  cocycle = %s\n\n" (ccLabel k4S2Gen) (show (ccCocycle k4S2Gen))
  let p4S2 = buildPostnikovStage oracle (psSpace p3S2_7) (psCompressed p3S2_7) 4 2 (ccCocycle k4S2Gen) 1 7 "P_4(S^2)"
      fcP4S2 = fromTensorComplex "Serre(K(Z/2,4) -> P_4(S^2) -> P_3(S^2))" (redBot (psFiltered p4S2)) 6
      !_ = either error id (verifyFilteredCx fcP4S2)
      repP4S2 = computeSpectralSequence fcP4S2 6
  printReport repP4S2
  let piP4S2 = whiteheadFromEffective oracle (psSpace p4S2) (psCompressed p4S2) 2 5
  printf "  pi_2..pi_5(P_4(S^2)) = %s\n\n"
    (show [ (k, showHomology h) | (k, h) <- piP4S2 ])

  -- 5b. 4-stage Postnikov tower P_5(S^2) = P_4(S^2) x_{k_5} K(Z/2, 5) with exact Serre d_6!
  let (h6P4S2, _) = homologyOf (redBot (psCompressed p4S2)) 6
      k5S2Classes = cohomologyClasses (redBot (psCompressed p4S2)) 6 2
      k5S2Gen     = head k5S2Classes
  printf "[Extraction k_5(S^2) 4e etage] H_6(P_4(S^2)) = %s | %s  cocycle = %s\n\n"
    (showHomology h6P4S2) (ccLabel k5S2Gen) (show (ccCocycle k5S2Gen))
  let p5S2 = buildPostnikovStage oracle (psSpace p4S2) (psCompressed p4S2) 5 2 (ccCocycle k5S2Gen) 1 7 "P_5(S^2)"
      fcP5S2 = fromTensorComplex "Serre(K(Z/2,5) -> P_5(S^2) -> P_4(S^2))" (redBot (psFiltered p5S2)) 7
      !_ = either error id (verifyFilteredCx fcP5S2)
      repP5S2 = computeSpectralSequence fcP5S2 7
  printReport repP5S2
  let piP5S2 = whiteheadFromEffective oracle (psSpace p5S2) (psCompressed p5S2) 2 6
  printf "  pi_2..pi_6(P_5(S^2)) = %s\n\n"
    (show [ (k, showHomology h) | (k, h) <- piP5S2 ])

  -- Optional Lean 4 certificate export of ALL real Serre d_2, d_3, d_4, d_5 zig-zag witnesses!
  case mCertOut of
    Nothing -> pure ()
    Just fp -> do
      let allW rep = [ deWitness d | (_, _, ds) <- srPages rep, d <- ds ]
          body = unlines
            [ "/-"
            , "  EffectiveHomology.Certificates.CertSpectralPostnikov"
            , "  Certificats noyau pur Lean 4 (decide) des differentielles de Serre d_2, d_3, d_4, d_5"
            , "  extraites ab initio par BPL filtre sur les fibrations simpliciales et tours de Postnikov :"
            , "  - Hopf S^1 -> S^3 -> S^2 (d_2)"
            , "  - Whitehead K(Z,2) -> X_4(S^3) -> S^3 (d_3 avec facteur x2 -> pi_4(S^3) = Z/2)"
            , "  - Postnikov P_3(S^2) = K(Z,2) x_{k_3} K(Z,3) (d_4)"
            , "  - Postnikov tordu P_3(3*iota_2^2) (d_4 = x3 -> H_3 = Z/3)"
            , "  - Postnikov P_4(S^3) = K(Z,3) x_{Sq^2} K(Z/2,4) (d_5)"
            , "  - Postnikov 3 etages P_5(S^3) = P_4(S^3) x_{k_5} K(Z/2,5) (d_6)"
            , "  - Postnikov 3 etages P_4(S^2) = P_3(S^2) x_{k_4} K(Z/2,4) (d_5)"
            , "  - Postnikov 4 etages P_5(S^2) = P_4(S^2) x_{k_5} K(Z/2,5) (d_6)"
            , "  0 sorry, 0 axiom, 0 native_decide."
            , "-/"
            , "import EffectiveHomology.FilteredSpectral"
            , ""
            , "namespace EffectiveHomology.Certificates.CertSpectralPostnikov"
            , "open EffectiveHomology.FilteredSpectral"
            , ""
            , renderFilteredSpectralLean "serre_hopf_s2" fcHopf (allW repHopf)
            , renderFilteredSpectralLean "serre_x4_s3" fcX4S3 (allW repX4S3)
            , renderFilteredSpectralLean "postnikov_p3_s2" fcP3S2 (allW repP3S2)
            , renderFilteredSpectralLean "postnikov_p3_s2_twist3" fcP3Tw (allW repP3Tw)
            , renderFilteredSpectralLean "postnikov_p4_s3" fcP4S3 (allW repP4S3)
            , renderFilteredSpectralLean "postnikov_p5_s3" fcP5S3 (allW repP5S3)
            , renderFilteredSpectralLean "postnikov_p4_s2" fcP4S2 (allW repP4S2)
            , renderFilteredSpectralLean "postnikov_p5_s2" fcP5S2 (allW repP5S2)
            , "end EffectiveHomology.Certificates.CertSpectralPostnikov"
            ]
      writeFile fp body
      printf "[CERT] Certificats Lean 4 ecrits dans %s\n" fp
