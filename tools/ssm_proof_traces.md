## Tour de Whitehead entiere de S^2 (pi_2..pi_5) (SSM-Haskell)

- **Enonce** : Calcul ab initio de pi_2(S^2) a pi_5(S^2) sur Z via W-bar + BPL + Morse.
- **Resultat** : pi_2=Z, pi_3=Z, pi_4=Z/2, pi_5=Z/2
- **Ressources** : CPU ab-initio = 80, CPU coupe = 20, pic memoire = 8, temps = 29 ms
- **Certificat Lean 4** : `EffectiveHomology/Certificates/EndToEndS2.lean`

- [Zoom 1: Tableau] **Etage m = 2 : pi_2(S^2) = Z** : Par Hurewicz sur l'espace (1)-connexe de la tour de Whitehead, pi_2(S^2) = H_2(X<2>) = Z. -> Lean: `EffectiveHomology/Certificates/EndToEndS2.lean::witness_pi2_valid`
  > Tuer pi_2 = Z par produit cartesien tordu X_{2} x_tau K(Z, 1) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 2)** : Dimensions effectives (C_1, C_2, C_3) = (0, 1, 0), dim Z_2 = 1. -> Lean: `EffectiveHomology/Reduction.lean::bpl_reduction`
    > Tuer pi_2 = Z par produit cartesien tordu X_{2} x_tau K(Z, 1) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
- [Zoom 1: Tableau] **Etage m = 3 : pi_3(S^2) = Z** : Par Hurewicz sur l'espace (2)-connexe de la tour de Whitehead, pi_3(S^2) = H_3(X<3>) = Z. -> Lean: `EffectiveHomology/Certificates/EndToEndS2.lean::witness_pi3_valid`
  > Tuer pi_3 = Z par produit cartesien tordu X_{3} x_tau K(Z, 2) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 3)** : Dimensions effectives (C_2, C_3, C_4) = (0, 1, 0), dim Z_3 = 1. -> Lean: `EffectiveHomology/Reduction.lean::bpl_reduction`
    > Tuer pi_3 = Z par produit cartesien tordu X_{3} x_tau K(Z, 2) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
- [Zoom 1: Tableau] **Etage m = 4 : pi_4(S^2) = Z/2** : Par Hurewicz sur l'espace (3)-connexe de la tour de Whitehead, pi_4(S^2) = H_4(X<4>) = Z/2. -> Lean: `EffectiveHomology/Certificates/EndToEndS2.lean::witness_pi4_valid`
  > Tuer pi_4 = Z/2 par produit cartesien tordu X_{4} x_tau K(Z/2, 3) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 4)** : Dimensions effectives (C_3, C_4, C_5) = (0, 1, 1), dim Z_4 = 1. -> Lean: `EffectiveHomology/Reduction.lean::bpl_reduction`
    > Tuer pi_4 = Z/2 par produit cartesien tordu X_{4} x_tau K(Z/2, 3) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
- [Zoom 1: Tableau] **Etage m = 5 : pi_5(S^2) = Z/2** : Par Hurewicz sur l'espace (4)-connexe de la tour de Whitehead, pi_5(S^2) = H_5(X<5>) = Z/2. -> Lean: `EffectiveHomology/Certificates/EndToEndS2.lean::witness_pi5_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 5)** : Dimensions effectives (C_4, C_5, C_6) = (2, 2, 4), dim Z_5 = 1. -> Lean: `EffectiveHomology/Reduction.lean::bpl_reduction`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.

## Tour de Whitehead entiere de S^3 (pi_3..pi_6) (SSM-Haskell)

- **Enonce** : Calcul ab initio de pi_3(S^3) a pi_6(S^3) sur Z (incluant Z/12 sans k-invariant).
- **Resultat** : pi_3=Z, pi_4=Z/2, pi_5=Z/2, pi_6=Z/12
- **Ressources** : CPU ab-initio = 192, CPU coupe = 48, pic memoire = 12, temps = 820 ms
- **Certificat Lean 4** : `EffectiveHomology/Certificates/EndToEndS3.lean`

- [Zoom 1: Tableau] **Etage m = 3 : pi_3(S^3) = Z** : Par Hurewicz sur l'espace (2)-connexe de la tour de Whitehead, pi_3(S^3) = H_3(X<3>) = Z. -> Lean: `EffectiveHomology/Certificates/EndToEndS3.lean::witness_pi3_valid`
  > Tuer pi_3 = Z par produit cartesien tordu X_{3} x_tau K(Z, 2) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 3)** : Dimensions effectives (C_2, C_3, C_4) = (0, 1, 0), dim Z_3 = 1. -> Lean: `EffectiveHomology/Reduction.lean::bpl_reduction`
    > Tuer pi_3 = Z par produit cartesien tordu X_{3} x_tau K(Z, 2) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
- [Zoom 1: Tableau] **Etage m = 4 : pi_4(S^3) = Z/2** : Par Hurewicz sur l'espace (3)-connexe de la tour de Whitehead, pi_4(S^3) = H_4(X<4>) = Z/2. -> Lean: `EffectiveHomology/Certificates/EndToEndS3.lean::witness_pi4_valid`
  > Tuer pi_4 = Z/2 par produit cartesien tordu X_{4} x_tau K(Z/2, 3) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 4)** : Dimensions effectives (C_3, C_4, C_5) = (0, 1, 1), dim Z_4 = 1. -> Lean: `EffectiveHomology/Reduction.lean::bpl_reduction`
    > Tuer pi_4 = Z/2 par produit cartesien tordu X_{4} x_tau K(Z/2, 3) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
- [Zoom 1: Tableau] **Etage m = 5 : pi_5(S^3) = Z/2** : Par Hurewicz sur l'espace (4)-connexe de la tour de Whitehead, pi_5(S^3) = H_5(X<5>) = Z/2. -> Lean: `EffectiveHomology/Certificates/EndToEndS3.lean::witness_pi5_valid`
  > Tuer pi_5 = Z/2 par produit cartesien tordu X_{5} x_tau K(Z/2, 4) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 5)** : Dimensions effectives (C_4, C_5, C_6) = (0, 1, 2), dim Z_5 = 1. -> Lean: `EffectiveHomology/Reduction.lean::bpl_reduction`
    > Tuer pi_5 = Z/2 par produit cartesien tordu X_{5} x_tau K(Z/2, 4) via W-bar + BPL + Eilenberg-Zilber tordu + contraction de Morse.
- [Zoom 1: Tableau] **Etage m = 6 : pi_6(S^3) = Z/12** : Par Hurewicz sur l'espace (5)-connexe de la tour de Whitehead, pi_6(S^3) = H_6(X<6>) = Z/12. -> Lean: `EffectiveHomology/Certificates/EndToEndS3.lean`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 6)** : Dimensions effectives (C_5, C_6, C_7) = (2, 3, 7), dim Z_6 = 2. -> Lean: `EffectiveHomology/Reduction.lean::bpl_reduction`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.

## Conjecture 2 (seuil critique p = 2k+1 = 3) : pi_7(M(Z/3, 4))_(3) (SSM-Haskell)

- **Enonce** : Verification ab initio du saut de rang au seuil critique p=3 ou la transpotence rencontre alpha_1.
- **Resultat** : pi_4=Z/3, pi_5=0, pi_6=0, pi_7=Z/3 + Z/3
- **Ressources** : CPU ab-initio = 4104, CPU coupe = 38, pic memoire = 9, temps = 447 ms
- **Certificat Lean 4** : `EffectiveHomology/Certificates/CertM3_4_7.lean`

- [Zoom 1: Tableau] **Etage m = 4 : pi_4(M(Z/3,4)) = Z/3** : Par Hurewicz sur l'espace (3)-connexe de la tour de Whitehead, pi_4(M(Z/3,4)) = H_4(X<4>) = Z/3. -> Lean: `EffectiveHomology/Certificates/CertM3_4_7.lean::cert_Moore_3_4_7_3loc_valid`
  > Tuer pi_4 = Z/3 sur Z_(3) via modele elementaire p-local de Cartan K(Z/3, 3) + reduction de Morse.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 4)** : Dimensions effectives (C_3, C_4, C_5) = (0, 2, 2), dim Z_4 = 2. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Tuer pi_4 = Z/3 sur Z_(3) via modele elementaire p-local de Cartan K(Z/3, 3) + reduction de Morse.
- [Zoom 1: Tableau] **Etage m = 5 : pi_5(M(Z/3,4)) = 0** : Par Hurewicz sur l'espace (4)-connexe de la tour de Whitehead, pi_5(M(Z/3,4)) = H_5(X<5>) = 0. -> Lean: `EffectiveHomology/Certificates/CertM3_4_7.lean::cert_Moore_3_4_7_3loc_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 5)** : Dimensions effectives (C_4, C_5, C_6) = (0, 0, 0), dim Z_5 = 0. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
- [Zoom 1: Tableau] **Etage m = 6 : pi_6(M(Z/3,4)) = 0** : Par Hurewicz sur l'espace (5)-connexe de la tour de Whitehead, pi_6(M(Z/3,4)) = H_6(X<6>) = 0. -> Lean: `EffectiveHomology/Certificates/CertM3_4_7.lean::cert_Moore_3_4_7_3loc_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 6)** : Dimensions effectives (C_5, C_6, C_7) = (0, 0, 2), dim Z_6 = 0. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
- [Zoom 1: Tableau] **Etage m = 7 : pi_7(M(Z/3,4)) = Z/3 + Z/3** : Par Hurewicz sur l'espace (6)-connexe de la tour de Whitehead, pi_7(M(Z/3,4)) = H_7(X<7>) = Z/3 + Z/3. -> Lean: `EffectiveHomology/Certificates/CertM3_4_7.lean::cert_Moore_3_4_7_3loc_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 7)** : Dimensions effectives (C_6, C_7, C_8) = (0, 2, 7), dim Z_7 = 2. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.

## Conjecture 2 (regime p > 2k+1 : p = 5) : pi_7(M(Z/5, 4))_(5) (SSM-Haskell)

- **Enonce** : Verification ab initio de l'absence de facteur supplementaire quand p > 2k+1.
- **Resultat** : pi_4=Z/5, pi_5=0, pi_6=0, pi_7=Z/5
- **Ressources** : CPU ab-initio = 14400, CPU coupe = 48, pic memoire = 8, temps = 1254 ms
- **Certificat Lean 4** : `EffectiveHomology/Certificates/CertM5_4_7.lean`

- [Zoom 1: Tableau] **Etage m = 4 : pi_4(M(Z/5,4)) = Z/5** : Par Hurewicz sur l'espace (3)-connexe de la tour de Whitehead, pi_4(M(Z/5,4)) = H_4(X<4>) = Z/5. -> Lean: `EffectiveHomology/Certificates/CertM5_4_7.lean::cert_Moore_5_4_7_5loc_valid`
  > Tuer pi_4 = Z/5 sur Z_(5) via modele elementaire p-local de Cartan K(Z/5, 3) + reduction de Morse.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 4)** : Dimensions effectives (C_3, C_4, C_5) = (0, 4, 4), dim Z_4 = 4. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Tuer pi_4 = Z/5 sur Z_(5) via modele elementaire p-local de Cartan K(Z/5, 3) + reduction de Morse.
- [Zoom 1: Tableau] **Etage m = 5 : pi_5(M(Z/5,4)) = 0** : Par Hurewicz sur l'espace (4)-connexe de la tour de Whitehead, pi_5(M(Z/5,4)) = H_5(X<5>) = 0. -> Lean: `EffectiveHomology/Certificates/CertM5_4_7.lean::cert_Moore_5_4_7_5loc_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 5)** : Dimensions effectives (C_4, C_5, C_6) = (0, 0, 0), dim Z_5 = 0. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
- [Zoom 1: Tableau] **Etage m = 6 : pi_6(M(Z/5,4)) = 0** : Par Hurewicz sur l'espace (5)-connexe de la tour de Whitehead, pi_6(M(Z/5,4)) = H_6(X<6>) = 0. -> Lean: `EffectiveHomology/Certificates/CertM5_4_7.lean::cert_Moore_5_4_7_5loc_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 6)** : Dimensions effectives (C_5, C_6, C_7) = (0, 0, 1), dim Z_6 = 0. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
- [Zoom 1: Tableau] **Etage m = 7 : pi_7(M(Z/5,4)) = Z/5** : Par Hurewicz sur l'espace (6)-connexe de la tour de Whitehead, pi_7(M(Z/5,4)) = H_7(X<7>) = Z/5. -> Lean: `EffectiveHomology/Certificates/CertM5_4_7.lean::cert_Moore_5_4_7_5loc_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 7)** : Dimensions effectives (C_6, C_7, C_8) = (0, 1, 7), dim Z_7 = 1. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.

## Conjecture 2 (seuil critique e = 2, m = 9) : pi_7(M(Z/9, 4))_(3) (SSM-Haskell)

- **Enonce** : Verification ab initio de pi_7(M(Z/9, 4))_(3) = Z/9 + Z/3 (facteur alpha_1 independant de e).
- **Resultat** : pi_4=Z/9, pi_5=0, pi_6=0, pi_7=Z/3 + Z/9
- **Ressources** : CPU ab-initio = 19656, CPU coupe = 182, pic memoire = 16, temps = 4901 ms
- **Certificat Lean 4** : `EffectiveHomology/Certificates/CertM9_4_7.lean`

- [Zoom 1: Tableau] **Etage m = 4 : pi_4(M(Z/9,4)) = Z/9** : Par Hurewicz sur l'espace (3)-connexe de la tour de Whitehead, pi_4(M(Z/9,4)) = H_4(X<4>) = Z/9. -> Lean: `EffectiveHomology/Certificates/CertM9_4_7.lean::cert_Moore_9_4_7_3loc_valid`
  > Tuer pi_4 = Z/9 sur Z_(3) via modele elementaire p-local de Cartan K(Z/9, 3) + reduction de Morse.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 4)** : Dimensions effectives (C_3, C_4, C_5) = (0, 8, 8), dim Z_4 = 8. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Tuer pi_4 = Z/9 sur Z_(3) via modele elementaire p-local de Cartan K(Z/9, 3) + reduction de Morse.
- [Zoom 1: Tableau] **Etage m = 5 : pi_5(M(Z/9,4)) = 0** : Par Hurewicz sur l'espace (4)-connexe de la tour de Whitehead, pi_5(M(Z/9,4)) = H_5(X<5>) = 0. -> Lean: `EffectiveHomology/Certificates/CertM9_4_7.lean::cert_Moore_9_4_7_3loc_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 5)** : Dimensions effectives (C_4, C_5, C_6) = (0, 0, 0), dim Z_5 = 0. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
- [Zoom 1: Tableau] **Etage m = 6 : pi_6(M(Z/9,4)) = 0** : Par Hurewicz sur l'espace (5)-connexe de la tour de Whitehead, pi_6(M(Z/9,4)) = H_6(X<6>) = 0. -> Lean: `EffectiveHomology/Certificates/CertM9_4_7.lean::cert_Moore_9_4_7_3loc_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 6)** : Dimensions effectives (C_5, C_6, C_7) = (0, 0, 2), dim Z_6 = 0. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
- [Zoom 1: Tableau] **Etage m = 7 : pi_7(M(Z/9,4)) = Z/3 + Z/9** : Par Hurewicz sur l'espace (6)-connexe de la tour de Whitehead, pi_7(M(Z/9,4)) = H_7(X<7>) = Z/3 + Z/9. -> Lean: `EffectiveHomology/Certificates/CertM9_4_7.lean::cert_Moore_9_4_7_3loc_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 7)** : Dimensions effectives (C_6, C_7, C_8) = (0, 2, 13), dim Z_7 = 2. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.

## Famille complexe X_{2,3} = CP^2 cup_{3i_2} e^3 : pi_5(X_{2,3})_(3) = Z/27 (SSM-Haskell)

- **Enonce** : Verification ab initio de la loi pi_{2k+1}(X_{k,m})_(m) = Z/(gcd(k+1,m) m^k) pour k=2, m=3.
- **Resultat** : pi_2=Z/3, pi_3=0, pi_4=Z, pi_5=Z/27
- **Ressources** : CPU ab-initio = 4968, CPU coupe = 46, pic memoire = 8, temps = 318 ms
- **Certificat Lean 4** : `EffectiveHomology/Certificates/CertCP2m3_5.lean`

- [Zoom 1: Tableau] **Etage m = 2 : pi_2(CP^2_cup_3) = Z/3** : Par Hurewicz sur l'espace (1)-connexe de la tour de Whitehead, pi_2(CP^2_cup_3) = H_2(X<2>) = Z/3. -> Lean: `EffectiveHomology/Certificates/CertCP2m3_5.lean::cert_S0CP2m3_5_valid`
  > Tuer pi_2 = Z/3 sur Z_(3) via modele elementaire p-local de Cartan K(Z/3, 1) + reduction de Morse.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 2)** : Dimensions effectives (C_1, C_2, C_3) = (0, 3, 5), dim Z_2 = 3. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Tuer pi_2 = Z/3 sur Z_(3) via modele elementaire p-local de Cartan K(Z/3, 1) + reduction de Morse.
- [Zoom 1: Tableau] **Etage m = 3 : pi_3(CP^2_cup_3) = 0** : Par Hurewicz sur l'espace (2)-connexe de la tour de Whitehead, pi_3(CP^2_cup_3) = H_3(X<3>) = 0. -> Lean: `EffectiveHomology/Certificates/CertCP2m3_5.lean::cert_S0CP2m3_5_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 3)** : Dimensions effectives (C_2, C_3, C_4) = (0, 0, 1), dim Z_3 = 0. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
- [Zoom 1: Tableau] **Etage m = 4 : pi_4(CP^2_cup_3) = Z** : Par Hurewicz sur l'espace (3)-connexe de la tour de Whitehead, pi_4(CP^2_cup_3) = H_4(X<4>) = Z. -> Lean: `EffectiveHomology/Certificates/CertCP2m3_5.lean::cert_S0CP2m3_5_valid`
  > Tuer pi_4 = Z sur Z_(3) via modele elementaire p-local de Cartan K(Z, 3) + reduction de Morse.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 4)** : Dimensions effectives (C_3, C_4, C_5) = (0, 1, 1), dim Z_4 = 1. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Tuer pi_4 = Z sur Z_(3) via modele elementaire p-local de Cartan K(Z, 3) + reduction de Morse.
- [Zoom 1: Tableau] **Etage m = 5 : pi_5(CP^2_cup_3) = Z/27** : Par Hurewicz sur l'espace (4)-connexe de la tour de Whitehead, pi_5(CP^2_cup_3) = H_5(X<5>) = Z/27. -> Lean: `EffectiveHomology/Certificates/CertCP2m3_5.lean::cert_S0CP2m3_5_valid`
  > Dernier etage ou groupe nul : aucune fibration supplementaire requise.
  - [Zoom 2: Lemmes] **Anatomie homologique et reduction de Morse (degre 5)** : Dimensions effectives (C_4, C_5, C_6) = (1, 1, 6), dim Z_5 = 1. -> Lean: `EffectiveHomology/CutShortcut.lean::cut_introduction_sound`
    > Dernier etage ou groupe nul : aucune fibration supplementaire requise.

