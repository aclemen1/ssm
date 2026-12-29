# SSM — Serre–Schön Machine

**SSM** (Serre–Schön Machine) is a Haskell engine and Lean 4 formal verification library that computes unstable homotopy groups $\pi_k(X)$ of finite simply connected simplicial sets **100% automatically** — with **zero hand-coded $k$-invariants** — over $\mathbb{Z}$ and over the $p$-local ring $\mathbb{Z}_{(p)}$, and emits **pure-kernel Lean 4 proof certificates** verified by `decide` (0 `sorry`, 0 `axiom`, 0 `native_decide`).

It is the companion project to [GEMM](https://github.com/aclemen1/GEMM) (Generalized Eilenberg–MacLane Machine), grounded in the monadic quantitative effective homology framework inspired by Rolf Schön's *Effective Algebraic Topology* (1991) and Rubio–Sergeraert's constructive algebraic topology.

---

## How it works

Given a 1-connected simplicial set $X$ (spheres $S^n$, Moore spaces $M(\mathbb{Z}/m, n)$, projective spaces $\mathbb{C}P^k$, wedge sums $X \vee Y$, etc.), SSM executes a completely automatic Whitehead tower:

1. **Exact Smith Normal Form (`SSM.SNF`)**: computes $H_m(\widehat{C}_*(X_m))$ over exact `Integer` arithmetic, extracting both fundamental cocycles $p_m : \widehat{C}_m \to G_m$ and full unimodular inverse certificates $(U, U^{-1}, D, V, V^{-1})$.
2. **Universal simplicial twisting operator (`SSM.EMSpaces`)**: lifts $p_m \circ f_m$ to an exact simplicial twisting operator $\tilde{\tau}_m : (X_m)_q \to K(G_m, m-1)_{q-1}$ without any human-supplied $k$-invariant, using Chinese Remainder primary splitting for composite torsion.
3. **Twisted Eilenberg–Zilber & Basic Perturbation Lemma (`SSM.Simplicial`, `SSM.Chain`)**: forms the simplicial twisted Cartesian product $X_{m+1} = X_m \times_{\tilde{\tau}_m} K(G_m, m-1)$ and automatically builds an effective chain reduction via Alexander–Whitney, Eilenberg–MacLane shuffle, Shih's homotopy, and Brown's Basic Perturbation Lemma (BPL).
4. **Polymorphic `Coeff r` & $p$-local Cartan–Morse compression (`SSM.Chain`, `SSM.Cartan`)**:
   - In integral mode, coefficients live in `Int` and discrete algebraic Morse reduction contracts $\pm 1$ pivots.
   - In $p$-local mode (`--p-local p`), coefficients live in `ZLoc p` ($\mathbb{Z}_{(p)}$ via `GHC.TypeLits`), so Morse reduction contracts **every unit in $\mathbb{Z}_{(p)}^\times$** — including binomial divided-power pivots such as $a_2 \cdot a_2 = 2 a_4$ for $p = 3$ — automatically collapsing $\overline{W}^n$ toward the minimal Cartan models of GEMM, combined with the exact closed-form Cartan bar differential on $K(\mathbb{Z}/m, 2)$.
5. **Pure-kernel Lean 4 certificates (`SSM.Certificate`, `lean/EffectiveHomology/`)**:
   - **End-to-end simplicial witnesses (`EndToEndS2..S5`)**: Lean 4 reconstructs $X_0 = S^n, X_1, X_2, \dots$ directly inside `SimplicialCert.lean` and checks $d^{C_*(X_k)} \circ g = g \circ d^{\widehat{C}}$, $f \circ g = \mathrm{id}$, and unimodular SNF homology by pure `decide`.
   - **SNF tower certificates**: Lean 4 verifies $d_m d_{m+1} = 0$, unimodularity $U U^{-1} = I, V V^{-1} = I$, $U M V = D$, and the resulting abelian group isomorphism via `stageCert_homology_sound`.

---

## Verified calculations (zero hand-coded $k$-invariants)

### End-to-end simplicial Lean 4 certificates (from minimal simplicial spaces in pure `decide`)
- $S^2$: $\pi_2..\pi_5 = \mathbb{Z},\; \mathbb{Z},\; \mathbb{Z}/2,\; \mathbb{Z}/2$ (`lean/EffectiveHomology/Certificates/EndToEndS2.lean`)
- $S^3$: $\pi_3..\pi_5 = \mathbb{Z},\; \mathbb{Z}/2,\; \mathbb{Z}/2$ (`EndToEndS3.lean`)
- $S^4$: $\pi_4..\pi_6 = \mathbb{Z},\; \mathbb{Z}/2,\; \mathbb{Z}/2$ (`EndToEndS4.lean`)
- $S^5$: $\pi_5..\pi_7 = \mathbb{Z},\; \mathbb{Z}/2,\; \mathbb{Z}/2$ (`EndToEndS5.lean`)
- $M(\mathbb{Z}/2, 2)$: $\pi_2..\pi_3 = \mathbb{Z}/2,\; \mathbb{Z}/4$ (`EndToEndMoore22.lean`)
- $\mathbb{C}P^2$: $\pi_2..\pi_6 = \mathbb{Z},\; 0,\; 0,\; \mathbb{Z},\; \mathbb{Z}/2$ (`EndToEndCP2.lean`)
- $C_5^{1,1} = \mathbb{R}P^6/\mathbb{R}P^2$: $\pi_3..\pi_4 = \mathbb{Z}/2,\; 0$ (`EndToEndC5_1_1.lean`)

### Zero-simplex algebraic Cartan–GEMM towers (`SSM.CartanTower`, exact for $k < 6p - 6$)
- $\pi_{3..11}(S^3)_{(3)} = [\mathbb{Z}, 0, 0, \mathbb{Z}/3, 0, 0, \mathbb{Z}/3, \mathbb{Z}/3, 0]$ in **0.007 s** (`CertS3_3loc_11_Cartan.lean`)
- $\pi_{3..18}(S^3)_{(5)} = [\mathbb{Z}, 0^6, \mathbb{Z}/5, 0^6, \mathbb{Z}/5, \mathbb{Z}/5]$ in **0.008 s** (`CertS3_5loc_18_Cartan.lean`)
- $\pi_{3..26}(S^3)_{(7)} = [\mathbb{Z}, 0^{10}, \mathbb{Z}/7, 0^{10}, \mathbb{Z}/7, \mathbb{Z}/7]$ in **0.013 s** (`CertS3_7loc_26_Cartan.lean`)

### Unstable & $\mathbb{C}$-Motivic Adams Spectral Sequences (`SSM.LambdaAlgebra`, `SSM.MotivicLambda`, `LambdaCert.lean`)
- **One-pass Curtis / Barannikov persistence algorithm** on $\Lambda$ and $\Lambda(n)$ (stems $0..22$, $s \le 13$ in **55.4 s**; stems $0..20$ in **14.5 s**): computes UASS $E_2^{s, n+k}(S^n)$ for all spheres simultaneously, explicit EHP differentials $d_r^{\mathrm{EHP}}$, stable permanent cycles with spheres of origin ($h_1..h_4$, $c_0, c_1, d_0, e_0, f_0, g, P d_0, P^2 h_2$), and explicit $h_0, h_1, h_2, h_3$ multiplicative structure on $\mathrm{Ext}_{\mathcal{A}}$.
- **Dual Persistence $\tau$-Bockstein engine on $\Lambda^{\mathrm{mot}}$ over $\mathbb{F}_2[\tau]$** (stems $0..22$, $s \le 13$ in **75.5 s**; stems $0..20$ in **19.5 s**, 920 MiB RSS): computes in one pass per bidegree the chromatic cofiber $C(\tau) \simeq E_2^{\mathrm{ANSS}}$ (Gheorghe–Wang–Xu), all exact $\tau$-Bockstein differentials $d_r^\tau$, full $\mathbb{C}$-motivic $\mathrm{Ext}_{\mathcal{A}^{\mathrm{mot}}}$ (automatically recovering Dugger–Isaksen's weight-11 generator $\tau g$ in stem 20), and unstable motivic $C(\tau)$ + $\tau$-Bockstein on $S^2..S^5$ (showing $h_1^4$ is $\tau$-free on $S^2$ and becomes $\tau$-torsion upon $S^2 \to S^3$).
- **Lean 4 pure-kernel verification (`lean/EffectiveHomology/LambdaCert.lean`)**: proves $\tau h_1^3 = h_0^2 h_2$, $d^2 = 0$ + motivic weight homogeneity through stem 8, UASS/stable Adams $E_2$-pages, $C(\tau) \simeq E_2^{\mathrm{ANSS}}$, $\tau h_1^4 = 0$, and the unstable birth of $\tau$-torsion at $S^2 \to S^3$ by pure `decide`.

### Higher stems, $p$-local towers, Moore spaces, projective spaces & mixed wedges (SNF Lean 4 certified)
| Space / Mode | Computed homotopy groups | Lean 4 certificate |
|---|---|---|
| $S^2$ (integral) | $\pi_2..\pi_6 = \mathbb{Z}, \mathbb{Z}, \mathbb{Z}/2, \mathbb{Z}/2, \mathbb{Z}/12$ | `CertS2.lean` |
| $S^3$ (integral) | $\pi_3..\pi_6 = \mathbb{Z}, \mathbb{Z}/2, \mathbb{Z}/2, \mathbb{Z}/12$ | `CertS3.lean` |
| $S^4$ (integral) | $\pi_4..\pi_7 = \mathbb{Z}, \mathbb{Z}/2, \mathbb{Z}/2, \mathbb{Z}/12 \oplus \mathbb{Z}$ | `CertS4.lean` |
| $S^5$ (integral, 3-stem) | $\pi_5..\pi_8 = \mathbb{Z}, \mathbb{Z}/2, \mathbb{Z}/2, \mathbb{Z}/24$ | `CertS5.lean` |
| $S^3$ (3-local over $\mathbb{Z}_{(3)}$) | $\pi_3..\pi_{10} = \mathbb{Z}, 0, 0, \mathbb{Z}/3, 0, 0, \mathbb{Z}/3, \mathbb{Z}/3$ | `CertS3_3loc_10.lean` |
| $S^3$ (5-local over $\mathbb{Z}_{(5)}$) | $\pi_3..\pi_{10} = \mathbb{Z}, 0, 0, 0, 0, 0, 0, \mathbb{Z}/5$ | `CertS3_5loc.lean` |
| $\mathbb{C}P^2$ (9 simplices from $K(\mathbb{Z},2)$) | $\pi_2..\pi_8 = \mathbb{Z}, 0, 0, \mathbb{Z}, \mathbb{Z}/2, \mathbb{Z}/2, \mathbb{Z}/24$ | `CertCP2.lean` |
| $\mathbb{C}P^3$ (84 simplices from $K(\mathbb{Z},2)$) | $\pi_2..\pi_7 = \mathbb{Z}, 0, 0, 0, 0, \mathbb{Z}$ (contracts to $S^7$) | `CertCP3.lean` |
| $M(\mathbb{Z}/2, 2)$ | $\pi_2..\pi_5 = \mathbb{Z}/2, \mathbb{Z}/4, \mathbb{Z}/4, (\mathbb{Z}/2)^3$ | `CertMoore22.lean` |
| $M(\mathbb{Z}/3, 2)_{(3)}$ | $\pi_2..\pi_6 = \mathbb{Z}/3, \mathbb{Z}/3, 0, \mathbb{Z}/9, (\mathbb{Z}/3)^3$ | `CertMoore32_3loc.lean` |
| $M(\mathbb{Z}/3, 3)_{(3)}$ | $\pi_3..\pi_8 = \mathbb{Z}/3, 0, 0, (\mathbb{Z}/3)^2, \mathbb{Z}/3, \mathbb{Z}/3$ | `CertMoore33_3loc.lean` |
| $M(\mathbb{Z}/4, 3)_{(2)}$ | $\pi_3..\pi_6 = \mathbb{Z}/4, \mathbb{Z}/2, (\mathbb{Z}/2)^2, (\mathbb{Z}/2)^2 \oplus \mathbb{Z}/8$ | `CertMoore43_2loc.lean` |
| $M(\mathbb{Z}/5, 2)_{(5)}$ | $\pi_2..\pi_6 = \mathbb{Z}/5, \mathbb{Z}/5, 0, \mathbb{Z}/5, \mathbb{Z}/5$ | `CertMoore52_5loc.lean` |
| $M(\mathbb{Z}/5, 3)_{(5)}$ | $\pi_3..\pi_8 = \mathbb{Z}/5, 0, 0, \mathbb{Z}/5, 0, \mathbb{Z}/5$ | `CertMoore53_5loc.lean` |
| $M(\mathbb{Z}/9, 2)_{(3)}$ | $\pi_2..\pi_4 = \mathbb{Z}/9, \mathbb{Z}/9, 0$ | `CertMoore92_3loc.lean` |
| $S^2 \vee S^2$ (Hilton–Milnor) | $\pi_2..\pi_4 = \mathbb{Z}^2, \mathbb{Z}^3, (\mathbb{Z}/2)^3 \oplus \mathbb{Z}^2$ | `CertS2vS2.lean` |
| $M(\mathbb{Z}/2, 2) \vee S^2$ | $\pi_2..\pi_4 = \mathbb{Z}/2 \oplus \mathbb{Z}, \mathbb{Z}/2 \oplus \mathbb{Z}/4 \oplus \mathbb{Z}, (\mathbb{Z}/2)^4 \oplus \mathbb{Z}/4$ | `CertM22vS2.lean` |
| $M(\mathbb{Z}/3, 2) \vee S^2_{(3)}$ | $\pi_2..\pi_5 = \mathbb{Z}/3 \oplus \mathbb{Z}, (\mathbb{Z}/3)^2 \oplus \mathbb{Z}, (\mathbb{Z}/3)^2, (\mathbb{Z}/3)^4 \oplus \mathbb{Z}/9$ | `CertM32vS2_3loc.lean` |
| $M(\mathbb{Z}/3, 3) \vee S^3_{(3)}$ | $\pi_3..\pi_6 = \mathbb{Z}/3 \oplus \mathbb{Z}, 0, \mathbb{Z}/3, (\mathbb{Z}/3)^3$ | `CertM33vS3_3loc.lean` |
| $M(\mathbb{Z}/2, 2) \vee M(\mathbb{Z}/2, 3)$ | $\pi_2..\pi_4 = \mathbb{Z}/2, \mathbb{Z}/2 \oplus \mathbb{Z}/4, (\mathbb{Z}/2)^2 \oplus \mathbb{Z}/4$ | `CertM22vM23.lean` |

### Chang complexes, suspended $\mathbb{C}P^k$ & unstable $n=2$ complexes $X_m = \mathbb{C}P^2 \cup_{m i_2} e^3$
| Space / Mode | Computed homotopy groups | Lean 4 certificate |
|---|---|---|
| $C_5^\eta = \Sigma\mathbb{C}P^2$ (2-local, up to $n+5$) | $\pi_3..\pi_8 = \mathbb{Z}, 0, \mathbb{Z}, \mathbb{Z}/2, \mathbb{Z}, \mathbb{Z}/2 \oplus \mathbb{Z}/4$ | `CertC5eta_2loc.lean` |
| $C_5^1 = M(\mathbb{Z}/2,3)\cup_{i_3\eta} e^5$ (2-local, Jin–Zhu 2024 check) | $\pi_3..\pi_6 = \mathbb{Z}/2, 0, \mathbb{Z}/2 \oplus \mathbb{Z}, \mathbb{Z}/2 \oplus \mathbb{Z}/4$ | `CertC5_1_2loc.lean` |
| $C_5^2 = M(\mathbb{Z}/4,3)\cup_{i_3\eta} e^5$ (2-local, Jin–Zhu 2024 check) | $\pi_3..\pi_6 = \mathbb{Z}/4, 0, \mathbb{Z}/2 \oplus \mathbb{Z}, (\mathbb{Z}/2)^2 \oplus \mathbb{Z}/4$ | `CertC5_2_2loc.lean` |
| $C_5^{1,1} = \mathbb{R}P^6/\mathbb{R}P^2$ (4-cell Chang, 5 simplices, integral) | $\pi_3..\pi_6 = \mathbb{Z}/2, 0, \mathbb{Z}/2, (\mathbb{Z}/2)^2$ | `CertC5_1_1.lean` |
| $\mathbb{R}P^7/\mathbb{R}P^2$, $\mathbb{R}P^4/\mathbb{R}P^1$, $\mathbb{R}P^5/\mathbb{R}P^1$ (4–6 simplices, integral) | $\pi_6(\mathbb{R}P^7/\mathbb{R}P^2) = \mathbb{Z}/2$, $\pi_5(\mathbb{R}P^4/\mathbb{R}P^1) = (\mathbb{Z}/2)^2$, $\pi_5(\mathbb{R}P^5/\mathbb{R}P^1) = \mathbb{Z}/2 \oplus \mathbb{Z}$ | `CertRP7_2.lean`, `CertRP4_1.lean`, `CertRP5_1.lean` |
| $\Sigma\mathbb{C}P^3$ (2-local + 3-local $\implies$ integral) | $\pi_3..\pi_8 = \mathbb{Z}, 0, \mathbb{Z}, 0, \mathbb{Z}^2, \mathbb{Z}/2 \oplus \mathbb{Z}/24$ | `CertSigmaCP3_2loc_8.lean`, `CertSigmaCP3_3loc.lean` |
| $\mathbb{C}P^3 \cup_{3 i_2} e^3$ (3-local, $\mathbf{A}_2^4$, $\mathcal{P}^1 \neq 0$) | $\pi_2..\pi_6 = \mathbb{Z}/3, 0, \mathbb{Z}, 0, \mathbb{Z}/3 \oplus \mathbb{Z}$ | `CertCP3m3_3loc_6.lean` |
| $\Sigma(\mathbb{C}P^3 \cup_{3 i_2} e^3)$ (3-local, $\simeq_{(3)} S^5 \vee (M(\mathbb{Z}/3,3)\cup_{i_3\alpha_1} e^7)$) | $\pi_3..\pi_7 = \mathbb{Z}/3, 0, \mathbb{Z}, \mathbb{Z}/3, (\mathbb{Z}/3)^2 \oplus \mathbb{Z}$ | `CertSigmaCP3m3_3loc_7.lean` |
| $X_m = \mathbb{C}P^2 \cup_{m i_2} e^3$ ($m = 2, 3, 4, 5, 7, 8, 9$, integral) | $\pi_5(X_m) \cong (\mathbb{Z}/2)^{\epsilon(m)} \oplus \mathbb{Z}/(\gcd(3,m)\cdot m^2)$ (e.g. $\mathbb{Z}/54, \mathbb{Z}/486, (\mathbb{Z}/2)^2\oplus\mathbb{Z}/64$) | `CertC4_1.lean` .. `CertCP2m9_5.lean` |
| $Y_m = \mathbb{C}P^3 \cup_{m i_2} e^3$ ($m = 2, 3, 4, 5$, integral) | $\pi_5(Y_m) = \mathbb{Z}/2$ (odd) / $(\mathbb{Z}/2)^2$ (even); $\pi_6(Y_3) = \mathbb{Z}/6 \oplus \mathbb{Z}$, $\pi_6(Y_5) = \mathbb{Z}/2 \oplus \mathbb{Z}$ | `CertCP3m2_5.lean` .. `CertCP3m5_6.lean` |

---

## Building and running

### Haskell engine (GHC 9.10+, zero external Hackage dependencies)
```bash
cabal build -O2
cabal run ssm -- sphere 5 8
cabal run ssm -- sphere 3 10 --p-local 3 --cert lean/EffectiveHomology/Certificates/CertS3_3loc_10.lean
cabal run ssm -- moore 4 3 6 --p-local 2
cabal run ssm -- cp 3 7
cabal run ssm -- susp-cp 3 1 8 --p-local 2
cabal run ssm -- cp-moore 2 9 0 5
cabal run ssm -- rp-trunc 2 6 0 6
cabal run ssm -- cartan
cabal run ssm -- cartan-tower
cabal run ssm -- lambda 22 13
cabal run ssm -- motivic 22 13
```
(Or directly with `ghc -O2 -isrc -iapp app/Main.hs -o ssm-bin`.)

### Lean 4 formal verification (Lean 4 v4.36.0, zero external dependencies)
```bash
cd lean
lake build
```
*(Tip for cold builds from scratch: compile the four heavy sphere witnesses `EndToEndS2`, `EndToEndS3`, `EndToEndS4`, `EndToEndS5` one at a time via `lake build EffectiveHomology.Certificates.EndToEndS<n>` before running `lake build`, to avoid peak parallel RAM spikes.)*

All **12 core theory modules**, **7 end-to-end simplicial witnesses**, and **47 SNF certificates** (66 modules total) compile with **0 errors, 0 warnings, 0 `sorry`, and 0 `native_decide`**.

---

## License

MIT — see [LICENSE](LICENSE).
