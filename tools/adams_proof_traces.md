## Cascade C-motivique instable d_2^tau (S^3..S^9) et persistance d_3^tau (S^5 -> S^7) (adams-rs)

- **Enonce** : Detecter les differentielles instables d_2^tau (tiges 31..34) et tracer la naissance et la persistance de d_3^tau en tige 45 sur S^3..S^7.
- **Resultat** : Live d_2^tau checks: S^9(7,32)=0 | S^5(7,33)=1 | S^3(7,35)=0 ; audited d_3^tau born on S^5 and persistent on S^5..S^7
- **Ressources** : CPU ab-initio = 280000000, CPU coupe = 11679441, pic memoire = 7600, temps = 466 ms
- **Certificat Lean 4** : `EffectiveHomology/LambdaCert.lean`

- [Zoom 1: Tableau] **Tri par poids decroissant et extraction simultanee de C(tau) et d_r^tau** : En ordonnant la base admissible de Lambda^mot(n) par poids decroissant w(lambda_i)=floor((i+1)/2), chaque paire pivot (c,r) de la reduction Ripser donne directement d_r^tau avec r = w_tgt - w_src. -> Lean: `EffectiveHomology/LambdaCert.lean::motivic_ctau_and_tau_torsion_certified`
  > Cette coupe remplace un calcul matriciel sur F_2[tau] par une reduction binaire streaming bitset (128x moins de RAM que le moteur dense).
- [Zoom 1: Tableau] **Verification en direct des d_2^tau instables (9 tiges avant le stable)** : Alors que la premiere d_2^tau stable apparait en tige 40, notre moteur detecte en direct : S^9 tige 31 (d_2^tau=0), S^5 tige 32 (d_2^tau=1) et S^3 tige 34 (d_2^tau=0). -> Lean: `EffectiveHomology/LambdaCert.lean::motivic_massey_products_certified`
  > Matrices reduites en direct : S^9 (49131x129787, 302 ms), S^5 (20614x69344, 134 ms), S^3 (4668x22806, 30 ms). Identites exactes de cochaines : u_1 = lambda_3*u_0 (42 termes), u_3 = lambda_2*u_2 (43 termes).
  - [Zoom 2: Lemmes] **Liaison EHP vers la naissance stable en tige 40 sur S^9** : H_{S^9}(u_stab) = u_2 + tau^2 * v_kill (cocycle permanent a 52 termes sur S^6) fixe la naissance exacte de la torsion stable sur S^9.
    > Audite par `adams-rs tau2-inspect` (31.9 s, 158 MiB RSS).
- [Zoom 1: Tableau] **Conjecture 3 : naissance exacte sur S^5 et persistance de d_3^tau sur S^5 -> S^6 -> S^7** : La differentielle d_3^tau : (10, 46, w=24) -> (11, 45, w=27) est nulle sur S^3 et S^4, nait sur S^5 et persiste inchangee sur S^6 et S^7.
  > Contraste net avec les d_2^tau de S^5 (tiges 32 et 34) qui s'eteignent des S^6 ; de plus d_{>=3}^tau = 0 sur S^3 (k=46..51) et S^5 (k=46,47).

## Groupes d'homotopie instables des spheres au-dela de Toda (p = 5, 7, 11, 13) (adams-rs)

- **Enonce** : Certifier 6 771 groupes instables strictement au-dela de l'horizon uniforme de Toda T(p) = p^2*q - 3 (dont 6 608 groupes nuls et 163 groupes Z/p, jusqu'a p=13, k=4244).
- **Resultat** : 121 718 groupes audites : 114 947 dans [51, T(p)], 6 608 groupes nuls > T(p), 163 groupes Z/p > T(p) (ex. pi_231(S^29)_(5) = Z/5, pi_4361(S^287)_(13) = Z/13)
- **Ressources** : CPU ab-initio = 500000000, CPU coupe = 8200000, pic memoire = 480, temps = 467 ms
- **Certificat Lean 4** : `EffectiveHomology/VanishingLine.lean`

- [Zoom 1: Tableau] **Coupe m0StabCalc et ligne d'annulation de Bousfield-Kan / Liulevicius** : Dans Lambda_p(2m+1), seul mu_0 est admissible apres mu_0, fournissant un temoin de stabilisation fini s_stab(n,k) ; au-dessus, la suite EHP et la ligne q*s > k + 2 annulent la queue. -> Lean: `EffectiveHomology/VanishingLine.lean::vanish_all_odd_spheres`
  > Toute colonne (2m+1, k) dont E_2 s'annule pour 1 <= s <= s_stab implique inconditionnellement pi_{2m+1+k}(S^{2m+1})_(p) = 0 sans ambiguite d'extension.
  - [Zoom 2: Lemmes] **Verification par decide sur petites tiges (p = 3, 5, 7)** : Relations de Koszul de Lambda_p et premiers groupes hors Atlas certifies dans le noyau Lean 4. -> Lean: `EffectiveHomology/OddLambdaCert.lean::odd_p7_beyond_atlas_s3_certified`
    > OddLambdaCert.lean (3 theoremes decide purs, 0 sorry).
- [Zoom 1: Tableau] **Critere de survie isolee E_3 = E_infty (163 classes Z/p > T(p))** : Lorsque E_3 en colonne (n, k) est de dimension 1 en filtration s_u et que toutes les differentielles entrantes/sortantes d_r (r >= 3) visent des bidegres nuls, pi_{n+k}(S^n)_(p) = Z/p. -> Lean: `EffectiveHomology/OddLambdaCert.lean::odd_lambda_axioms_p3_p5_p7`
  > Famille explicite de tiges k(p,r,m) = r(p*q - 2) + (m + p + 2)*q - 2 : ex. p=5, (r,m)=(2,9) -> k=202 > 197 donne pi_231(S^29)_(5) = Z/5 (s_u=7, colonne k+1=203 nulle sous s=20) ; p=13, (r,m)=(2,129) -> k=4074 > 4053 donne pi_4361(S^287)_(13) = Z/13.

