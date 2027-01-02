# Computable Cores & SSM — Reusable Core Libraries (Lean 4, Haskell, Rust) and First Clients

Companion repository to ***Cores: A Realizability–Dialectica Theory of Effective Mathematics*** (Alain Clément, Université de Lausanne).

The repository is organized cleanly into **domain-agnostic reusable core libraries** (`ComputableCores`) across three languages — with **zero topology or abelian assumptions baked in** — together with their **first production clients** (the Serre–Schön Machine `SSM`, the multithreaded $\mathbb{C}$-motivic & odd-primary Adams engine `adams-rs`, and four non-abelian mathematical domains).

---

## Reusable Core Libraries (`ComputableCores`)

Anyone wishing to build an effective, quantitatively bounded, proof-certifying mathematical engine can depend directly on the standalone core library in their preferred language:

| Language | Package / Target | Location | Dependencies | Verification |
|---|---|---|---|---|
| **Lean 4** | `lean_lib ComputableCores` (`import ComputableCores`) | [`lean/ComputableCores.lean`](lean/ComputableCores.lean) | Zero external (pure Lean 4.36) | `cd lean && lake build ComputableCores` (36 jobs, 0 `sorry`, 0 `native_decide`; incl. 2-category `Core`/`DialCore`, ablation, bidirectional `SpecSeqDSL`, full graded $\lambda$-calculus `CoreTT.lean` with CBV $\beta$-reduction, and typed compiler bridge `SpecSeqCoreTT.lean`) |
| **Haskell** | Cabal library `computable-cores` (`import ComputableCores`) | [`libs/computable-cores-hs/`](libs/computable-cores-hs/) | `base`, `containers` only | Zero-warning `-Wall -Werror` (`DialLens`, `FreeEff`, `HandlerQuad`, `ProseM`, `renderLatexProof`, `konigBranch`, `mckinseyDecide`, `barcodeDialecticaWitness`) |
| **Rust** | Cargo crate `computable-cores` (`use computable_cores::*`) | [`libs/computable-cores-rs/`](libs/computable-cores-rs/) | Zero external crates | `cd libs/computable-cores-rs && cargo test` (4/4 unit tests pass, incl. `prose::Prosed`; `adams-rs` depends on it directly) |

### First Clients Built on `ComputableCores`
1. **Abelian CAP Client — Effective Algebraic Topology**: `src/SSM/` (Whitehead towers, Filtered BPL, Spectral Sequences, Postnikov towers, Higher Cellular Quillen $+$, $E_\infty$ Cartan–Adem models through $p=13$, `SSM.GemmEff` 4-handler GEMM with on-the-fly LaTeX proof authoring `h_prose` and odd-prime Cartan transpotence fix, and `SSM.SpecSeqDSL` bidirectional forward/backward spectral-sequence DSL), `adams-rs/` (121,718 certified odd-primary unstable homotopy groups strictly beyond Toda 1966 + first live unstable $\tau^3$-torsion $d_3^\tau$ on $S^5$ stem 45), and `lean_lib EffectiveHomology` (**207 Lake jobs, 100 modules**).
2. **Non-Abelian & Cryptographic Clients** (`./ssm universal-instances`, `./ssm discover-nonab`, `./ssm stillman-mckinsey`, `lean/EffectiveHomology/Crypto/`):
   - **Non-Abelian $\mathrm{Pro}_{\mathcal{C}}$ Cryptanalysis (`Crypto/ProCryptanalysis.lean`)**: zero-Mathlib constructive Nair odd-LCM lower bound $\mathrm{lcm}_{\mathrm{odd}}(2k+1) \ge \binom{2k}{k} \ge 2^k$, universal exponential $\mathrm{Ind}_{\mathcal{C}}/\mathrm{Pro}_{\mathcal{C}}$ gap on $BS(1,2)$ ($\Theta(2^k)$ van Kampen area vs quadratic finite quotient $|Q| \le (2k+1)^2$ for all $k \ge 1$), constant-order wreath-product collapse $G_{\mathrm{tower}} \to W_{294} = (\mathbb{Z}/7)^2 \rtimes S_3$ (refuting double-exponential words $Z_k$ in a single order-$294$ group for all $k$), and finite-quotient conjugacy cryptanalysis ($a \not\sim_{BS(1,2)} a^{7r+3}$ in order $21$).
   - **Certified Non-Linear FHE Compiler (`Crypto/CertifiedFHECompiler.lean`, `Crypto/FHENoiseCoreTT.lean`, `Crypto/CryptoGameCore.lean`)**: full FHE language with quadratic `mulCT`, BGV `modSwitch`, and Gentry `bootstrap`; formal proof of double-exponential blowup $e_0^{2^L}$ vs BGV constant-noise invariant (`fhe_bgv_modSwitch_constant_noise`), level-indexed static verifier, certified automated LWE parameter selector (`fhe_auto_param_selector_sound`), non-linear `CoreTT(Eff_C)` bridge, plus `FinDist` + Bellare–Rogaway game-hopping prototypes (zero `Classical.choice` on the entire FHE compiler!).
   - **Geometric Group Theory**: non-abelian subnormal towers, exact double-exponential $G_{\mathrm{tower}}$ van Kampen area, and **Quantitative McKinsey $\mathrm{Ind}_{\mathcal{C}} / \mathrm{Pro}_{\mathcal{C}}$ exponential gap** (Dehn vs Bou-Rabee residual finiteness on $BS(1,2)$ and $H_3(\mathbb{Z})$).
   - **Commutative Algebra**: **zero-trust Buchberger-to-Lean-4 certificate compiler (`h_cert`)** certifying rational normal curves $C_3..C_5$, `Cyclic-3`, and **Quantitative Stillman extremal 3- & 4-quadric ideals** (`CertAutoGrobner.lean`, `CertStillman.lean`).
   - **Analysis / Proof Mining**: constructive universal Tao–Kohlenbach metastability (`tao_kohlenbach_universal`, zero `Classical.choice`).
   - **Topological Data Analysis (TDA)**: exact Dialectica barcode witness & sharp Mayer–Vietoris ephemeral lifetime additivity $L_{\mathrm{fin}}(B) \le L_{\mathrm{fin}}(A) + L_{\mathrm{fin}}(C)$ (`persistence_ses_lifetime_bound`).

---

## SSM — Serre–Schön Machine (Abelian CAP Client)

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

### Unstable & $\mathbb{C}$-Motivic Adams Spectral Sequences (`adams-rs/`, `SSM.LambdaAlgebra`, `SSM.MotivicLambda`, `LambdaCert.lean`)
- **High-performance multithreaded Rust engine (`adams-rs/`, zero crate dependencies)**: stack-allocated 21-byte `Copy` monomials + `WeightIndex` contiguous lookup + Ripser-style hybrid `BinaryHeap` sparse / `Vec<u64>` dense bitset reduction + `std::thread::scope` dynamic work-stealing across stems — **11×–15× faster and 128× less RAM** than Haskell (`motivic 22 13` in **6.88 s, 45.9 MiB RSS** vs 75.5 s, 5.73 GiB; **5.1× multithreaded speedup** on stem 34: 10.5 s vs 53.8 s).
  - **One-pass Curtis / Barannikov persistence (`curtis`)**: reaches **stems 0..26 ($s \le 12$, 15.5 s, 196 MiB)** and **stems 0..40 ($s \le 8$, 11.1 s, 939 MiB, 8 threads)** for all spheres $S^n$ simultaneously, hitting $h_4 c_0, h_2 g, i, P^2 h_3, j$, $\theta_4 = h_4^2 = [15,15]@S^{16}$ (stem 30), $h_5 = [31]@S^{32}$ (stem 31), $d_1, q$ (stem 32), and stems 33–40.
  - **Dual Persistence $\tau$-Bockstein engine (`motivic`, `tau2-inspect`)**: reaches **stem 40 ($s \le 9$, 45.1 s, 2.51 GiB, 8 threads)** — capturing the **first higher $\tau^2$-torsion differential $d_2^\tau : (8, 41, 22) \to (9, 40, 24)$ on $[4,7,3,3,5,9,3,3,3]$** alongside $\tau g^2$ at $(8, 40, 23)$ — plus the **complete unstable $\tau^2$-torsion landscape across $S^2..S^{16}$ (stems $\le 40, s \le 9$)** discovering four purely unstable $d_2^\tau$ differentials starting **9 stems earlier than stable** ($S^9$ stem 31, $S^5$ stems 32 & 34, $S^3/S^4$ stem 34). The cochain inspector (`tau2-inspect`, 31.9 s, 158 MiB) verifies the **Exact Motivic EHP Cascade Theorem**: $u_1 = \lambda_3 u_0$ (42 terms), $u_3 = \lambda_2 u_2$ (43 terms, with $d(\lambda_2) u_2 = 0$ identically), universal $d_0^\tau$ extinctions on $S^{n+1}$, and the Hopf identity $H_{S^9}(u_{\mathrm{stab}}) = u_2 + \tau^2 v_{\mathrm{kill}}$ (52-term permanent cocycle on $S^6$ birthing the stable stem-40 $d_2^\tau$ precisely on $S^9$).
  - **Odd-primary unstable $\Lambda_p$-algebra (`odd`, `odd_lambda.rs`) & minimal $\mathcal{U}_p$-resolutions (`minres`, `minres_p3.rs`) + Atlas export (`atlas_export/`)**: exact Koszul-dual odd-primary $\Lambda_p$-algebra ($p = 3, 5, 7$) with one-pass Curtis persistence + exact $M_0$-stabilization ($s_{\mathrm{stab}}(k) = \lfloor(k+1)/(2p-3)\rfloor + 2$) proving **427 unstable 5-primary groups** ($S^3..S^{25}$, $k = 51..110$), **1,078 unstable 7-primary groups** ($S^3..S^{25}$, $k = 51..150$), and **1,096 unstable 7-primary groups** ($S^3..S^{11}$, $k = 51..420$) beyond the $k = 50$ Atlas of Spheres window; plus minimal unstable Steenrod resolutions in $\mathcal{U}_p$ (0 mismatches vs `odd_lambda.rs`) pushing complete $E_2^{\mathrm{UASS}}(S^{2n+1}; \mathbb{F}_p)$ **strictly beyond Toda (2003, $k = 79$) through stem 100 at $p = 3$** (0.25–1.35 s, 4.5 MiB) and **strictly beyond Toda (1966) through stem 240 at $p = 5$ ($k > 197$) and stem 620 at $p = 7$ ($k > 585$)** (0.55–1.00 s). All reproducible JSON tables are exported in [`atlas_export/`](atlas_export/).
  - **Triple & fourfold motivic Massey products and $E_2 \to E_4 = E_\infty$ (`massey 20 7`, 0.18 s, 20.8 MiB; `quad 20 8`, 1.99 s, 212 MiB)**: verifies all 9 canonical motivic relations on cochains ($h_0^2 h_2 = \tau h_1^3$, $h_0 f_0 = \tau h_1 e_0$, $h_0 e_0 = h_2 d_0$, $h_0^3 e_0 = \tau h_1^3 d_0$, etc.), discovers **56 strictly nonzero triple** and **103 strictly nonzero fourfold** motivic Massey products (via coupled $\mathbb{F}_2$ defining-system solving: $\langle h_0, h_1, h_2, h_1^2 \rangle = c_0$, $\langle h_0, h_2^2, h_0, h_2^2 \rangle = d_0$, Adams periodicity $P = \langle -, h_0^4, h_3 \rangle$), algebraically forces $d_2(f_0) = h_0^2 e_0$, and resolves $E_2 \xrightarrow{d_2} E_3 \xrightarrow{d_3} E_4 = E_\infty$ matching all 20 exact 2-primary orders $|\pi_k(S^0)_{(2)}|$ ($k = 1..20$).
  - **Unstable Motivic Composition Theorem & unstable Massey products (`unstable-massey`, $<0.05$ s)**: proves and checks on 12,215 pairs that $\Lambda^{\mathrm{mot}}(n)^{s_1,k_1} \cdot \Lambda^{\mathrm{mot}}(n+k_1)^{s_2,k_2} \subseteq \Lambda^{\mathrm{mot}}(n)$, determines exact birth spheres $S^{n_{\min}}$ ($S^3$ for $\tau h_1^2, h_0 h_2, c_0$; $S^5$ for $h_2^2$; $S^6$ for $h_1 h_3, c_1$; $S^9$ for $h_3^2$), and constructs purely unstable Massey products including $\langle \eta_2^2, 2, \eta_4 \rangle = [1,2,1] \in E_2^{3,6}(S^2)$ (the generator of $\pi_6(S^2)_{(2)} = \mathbb{Z}/4$).
  - **Ab-initio Steenrod $\mathrm{Sq}^i$ & Kahn–Bruner $d_2$ (`steenrod-d2`, `steenrod_ext.rs`, 9.7 s, 73 MiB)**: builds Milnor $\mathcal{A}_2$ + minimal free resolution + matrix-free Künneth lifts of equivariant diagonals $\Delta_0..\Delta_8$ (100% assertion-checked) to deduce **$d_2(h_4) = h_0 h_3^2$, $d_2(h_5) = h_0 h_4^2$, $d_2(f_0) = h_0^2 e_0$, and $d_2(e_0) = h_1^2 d_0$ with ZERO geometric seeds**, wrapped in the Lean 4 monad transformer `HInftyMonad.lean`.
  - **Unstable $\mathbb{C}$-motivic $d_2$ propagation (`unstable-d2`, `unstable_d2.rs`, 4.7 s, 116 MiB)**: proves $d_2 = 0$ on 86%–96% of generators across $S^2..S^{10}$ by motivic weight ($\Delta w = 0$), lifts $d_2(f_0)$ along $H_{S^4}$ to $S^4$ stem 21, and proves that **all 5 unstable $\tau^2$-torsion target classes** ($S^9$ stem 31, $S^5$ stems 32 & 34, $S^3/S^4$ stem 34) are **100% protected from Adams $d_2$ by weight** (including $\tau z_3$ on $S^3$ stem 34).
  - **Structured monadic odd-primary campaign V2 (`campaign`, `monad_campaign.rs`, 37.9 min, 2.17 GiB peak RSS)**: wraps `EffM` stabilization bounds (`m0StabCalc` in `HInftyMonad.lean`), pure-`decide` Diophantine verification of the unconditional Liulevicius–Adams $v_1$-periodic family ($0 \le r < p$, supporting multi-pair stems), and $E^\infty$-injectivity protection against permanent image-of-$J$ classes $\alpha_{k/q}$ inside `UassEffM`, lifting and asserting $d\varphi = \varphi d$ (**384,154 verified lifts**) across 168 odd spheres ($p = 5, 7, 11, 13$). Certifies **114,947 Atlas gap-fill groups** ($k = 51..\mathrm{Toda}_{1966}$: 4,063 at $p=5$, 20,613 at $p=7$, 43,323 at $p=11$, 46,948 at $p=13$) plus **163 nonzero unstable homotopy groups strictly beyond Toda (1966)** where $\pi_k^s = 0$ — **21 at $p=5$** ($k = 202..288$, up to $\pi_{331}(S^{43})_{(5)} \cong \mathbb{Z}/5$), **75 at $p=7$** ($k = 590..960$, 5 $\beta_1$-generations up to $\pi_{1051}(S^{91})_{(7)} \cong \mathbb{Z}/7$), **52 at $p=11$** ($k = 2434..2992$, 4 $\beta_1$-generations up to $\pi_{3225}(S^{233})_{(11)} \cong \mathbb{Z}/11$), and **15 at $p=13$** ($k = 4074..4244$, first 13-primary unstable groups beyond Toda 1966 $k=4029$, up to $\pi_{4571}(S^{327})_{(13)} \cong \mathbb{Z}/13$) — alongside **6,608 vanishing unstable groups** outside the Freudenthal–Toda stable range (`atlas_export/campaign_p{5,7,11,13}_*.json`, **121,718 certified groups total**). Also includes `odd-e3` (verified double suspension $E^2$ & Yoneda actions beyond Toda).
- **Haskell reference engines (`SSM.LambdaAlgebra`, `SSM.MotivicLambda`)**: exact cross-checked implementation through stem 22 ($s \le 13$).
- **Lean 4 pure-kernel verification (`LambdaCert.lean`, `OddLambdaCert.lean`, `HInftyMonad.lean`, `VanishingLine.lean`, `SPTBordismCert.lean`, `ProofMiningBridge.lean`)**: 14 theorems proved by pure `decide` plus the structured monad transformer `HInftyEffM`, the Bousfield–Kan unstable vanishing-line proof `VanishingLine.lean` ($q s \le k + 2$ across all odd spheres $S^{2n+1}$), the fermionic SPT bordism certificates `SPTBordismCert.lean` ($\Omega_{0..7}^{\mathrm{Spin}}, \Omega_{0..7}^{\mathrm{Pin}^-} \ni \mathbb{Z}/8, \Omega_{0..7}^{\mathrm{Pin}^+} \ni \mathbb{Z}/16, \Omega_{0..7}^{\mathrm{Spin}^c}, \widetilde{\Omega}_{2..7}^{\mathrm{Spin}}(X_2)$, matching `adams-rs spt-bordism`), and the Tao–Kohlenbach proof-mining bridge `ProofMiningBridge.lean` (0 `sorry`, 0 `native_decide`):
  - `LambdaCert.lean` (6 theorems, 20.6 s, 1.45 GiB RSS): $\tau h_1^3 = h_0^2 h_2$, $d^2 = 0$ + motivic weight homogeneity through stem 8, UASS/stable Adams $E_2$-pages, $C(\tau) \simeq E_2^{\mathrm{ANSS}}$ + $\tau h_1^4 = 0$ + unstable $S^2 \to S^3$ $\tau$-torsion birth, **4 triple Massey products** ($\tau h_1^2, h_2^2, c_0, c_1$), **Unstable Motivic Composition Theorem**, **2 fourfold Massey products** ($\langle h_0, h_1, h_2, h_1^2 \rangle = c_0$, $\langle h_0, h_2^2, h_0, h_2^2 \rangle = d_0$), and the **purely unstable $S^2$ Massey product** $\langle \eta_2^2, 2, \eta_4 \rangle = [1,2,1]$.
  - `OddLambdaCert.lean` (3 theorems, 40.4 s, 2.69 GiB RSS): $d^2 = 0$ and unstable closure of $\Lambda_p(2n+1)$ for $p = 3, 5, 7$; $E_2^{\mathrm{UASS}}(S^3; \mathbb{F}_3)$ and $E_2^{\mathrm{UASS}}(S^5; \mathbb{F}_3)$ (including unstable death of $\alpha_1^2$); and pure-kernel certification of **four 7-primary unstable homotopy groups of $S^3$ beyond the $k = 50$ Atlas window**: $\pi_{60}(S^3)_{(7)} = 0$, $\pi_{61}(S^3)_{(7)} = \mathbb{Z}/7$, $\pi_{62}(S^3)_{(7)} = \mathbb{Z}/7$, and $\pi_{63}(S^3)_{(7)} = 0$.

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

### High-stem multithreaded Rust Adams / Motivic engine (`adams-rs/`, zero external crates)
```bash
cd adams-rs
cargo build --release
./target/release/adams-rs curtis  40 8 --threads=8    # All spheres UASS + Curtis EHP through stem 40 (11.1 s, 939 MiB)
./target/release/adams-rs motivic 40 9 --threads=8    # Stable C-motivic through stem 40 + first d_2^tau (45.1 s, 2.51 GiB)
./target/release/adams-rs motivic 40 9 9 --threads=8  # Unstable C-motivic S^9: stem 31 d_2^tau + birth of stem 40 d_2^tau (29.8 s)
./target/release/adams-rs massey  20 7                # Explicit cocycles, 56 triple Massey, forced d_2 (0.18 s, 21 MiB)
./target/release/adams-rs quad    20 8                # 103 fourfold Massey + E_2 -> E_4 = E_infty stems 1..20 (1.99 s, 212 MiB)
./target/release/adams-rs unstable-massey             # Unstable composition + S^{n_min} + S^2 Massey (<0.05 s)
./target/release/adams-rs tau2-inspect                # Exact cochain EHP cascade of all 5 d_2^tau (31.9 s, 158 MiB)
./target/release/adams-rs steenrod-d2 32 8            # Ab-initio Sq^i + Kahn-Bruner d_2 with 0 seeds (9.7 s, 73 MiB)
./target/release/adams-rs unstable-d2                 # Unstable C-motivic d_2 & tau^2 protection audit (4.7 s, 116 MiB)
./target/release/adams-rs odd-e3  5 240 37 3,5,7      # Exact E^2 double suspension & Yoneda past Toda (0.45 s)
./target/release/adams-rs prove-beyond-toda           # Certify 9 nonzero Z/5 & Z/7 groups past Toda 1966 (4.3 s)
./target/release/adams-rs odd     7 150 16 --threads=8 # Odd-primary Lambda_7 Curtis persistence (11.0 s, 429 MiB)
./target/release/adams-rs minres  3 88 31 3,5,7       # Minimal U_3-resolution past Toda 2003 (k=79) (0.25 s, 4.5 MiB)
./target/release/adams-rs minres  5 240 37 3,5,7,9,11 # Minimal U_5-resolution past Toda 1966 (k=197) (0.60 s, 4.3 MiB)
./target/release/adams-rs minres  7 620 56 3,5,7      # Minimal U_7-resolution past Toda 1966 (k=585) (0.55 s on S^3)
```

### Auto-generated multi-zoom HTML explorer & human-readable homotopy proof handlers
```bash
# 1. Emit live multi-zoom homotopy proofs + JSON traces from SSM-Haskell & adams-rs
cabal run ssm -- proof-traces tools/ssm_proof_traces.json tools/ssm_proof_traces.md
./adams-rs/target/release/adams-rs proof-traces tools/adams_proof_traces.json tools/adams_proof_traces.md

# 2. Rebuild the standalone offline HTML portal (clickable theorems, proofs, Lean 4 code, handler drill-down & Thurston V3 distillation)
uv run python tools/build_explorer.py \
  --tex /path/to/computable_cores_monograph.tex \
  --lean-dir lean \
  --traces tools/ssm_proof_traces.json tools/adams_proof_traces.json \
  --thurston tools/ssm_thurston_distillation.json \
  --out computable_cores_explorer.html
```

### Lean 4 formal verification (Lean 4 v4.36.0, zero external dependencies)
```bash
cd lean
lake build
```
*(Tip for cold builds from scratch: compile the four heavy sphere witnesses `EndToEndS2`, `EndToEndS3`, `EndToEndS4`, `EndToEndS5` one at a time via `lake build EffectiveHomology.Certificates.EndToEndS<n>` before running `lake build`, to avoid peak parallel RAM spikes.)*

All **16 core theory modules** (`ComputableCores`, 42 jobs) and **95 client/certificate modules** (`EffectiveHomology`, including `OddPrimeHSpaces.lean` for the all-primes $H$-space classification and tight $p$-admissible count) — **111 modules total, 229 Lake jobs** — compile with **0 errors, 0 warnings, 0 `sorry`, and 0 `native_decide`**.

---

## License

MIT — see [LICENSE](LICENSE).
