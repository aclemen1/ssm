# Verified Unstable Homotopy & Motivic Adams Tables for the Atlas of Spheres

Generated automatically from [`adams-rs`](../adams-rs/) (`odd_lambda.rs`, `minres_p3.rs`, `tau2_inspect.rs`) and cross-checked with **0 mismatches** between the Bousfield–Kan $\Lambda_p$-algebra and minimal unstable Steenrod resolutions in $\mathcal{U}_p$. Four 7-primary groups on $S^3$ beyond $k = 50$ ($\pi_{60..63}(S^3)_{(7)} = [0, \mathbb{Z}/7, \mathbb{Z}/7, 0]$) are additionally certified by the pure Lean 4 kernel (`decide`, 0 `sorry`, 0 `native_decide`) in `lean/EffectiveHomology/OddLambdaCert.lean`.

## Exported files

| File | Scope | Content |
|---|---|---|
| `atlas_p5_proved_k51_110.json` | $p=5$, $S^3..S^{25}$, $k=51..110$ | **427 rigorously proved groups** (331 zero, 96 $\mathbb{Z}/5$) beyond Atlas $k=50$ |
| `atlas_p7_proved_k51_150.json` | $p=7$, $S^3..S^{25}$, $k=51..150$ | **1078 rigorously proved groups** (958 zero, 120 $\mathbb{Z}/7$) beyond Atlas $k=50$ |
| `atlas_p7_proved_k51_420_s3_s11.json` | $p=7$, $S^3..S^{11}$, $k=51..420$ | **1096 rigorously proved groups** (901 zero, 195 $\mathbb{Z}/7$) up to stem 420 |
| `atlas_p3_uass_e2_beyond_toda_k80_100.json` | $p=3$, 10 odd spheres, $k=80..100$ | Complete $E_2^{\mathrm{UASS}}$ **strictly beyond Toda (2003, $k=79$)** |
| `atlas_p5_uass_e2_beyond_toda_k198_240.json` | $p=5$, 10 odd spheres, $k=198..240$ | Complete $E_2^{\mathrm{UASS}}$ **strictly beyond Toda (1966, $k=197$)** |
| `atlas_p7_uass_e2_beyond_toda_k586_620.json` | $p=7$, 5 odd spheres, $k=586..620$ | Complete $E_2^{\mathrm{UASS}}$ **strictly beyond Toda (1966, $k=585$)** |
| `atlas_proved_beyond_toda_1966.json` | $p=5$ ($k>197$), $p=7$ ($k>585$) | Initial **9 certified nonzero unstable groups** ($\mathbb{Z}/5, \mathbb{Z}/7$) + **161 vanishing unstable groups** strictly beyond Toda 1966 (`prove-beyond-toda`) |
| `campaign_p5_k51_440.json` | $p=5$, $S^3..S^{109}$ (54 sph.), $k=51..440$ | **`UassEffM` campaign**: **2,903 Atlas gap groups** ($k \le 197$) + **7 nonzero $\mathbb{Z}/5$** & **44 zero groups** strictly beyond Toda 1966 ($3{,}136$ asserted lifts $d\varphi = \varphi d$) |
| `campaign_p7_k51_900.json` | $p=7$, $S^3..S^{155}$ (59 sph.), $k=51..900$ | **`UassEffM` campaign**: **15,830 Atlas gap groups** ($k \le 585$) + **33 nonzero $\mathbb{Z}/7$** (4 $\beta_1$-generations up to $\pi_{969}(S^{91})_{(7)}$) & **748 zero groups** strictly beyond Toda 1966 ($57{,}222$ asserted lifts) |
| `campaign_p11_k2418_2560.json` | $p=11$, $S^{219}..S^{245}$ (14 sph.), $k=51..2560$ | **`UassEffM` campaign**: **18,620 Atlas gap groups** ($k \le 2417$) + **7 nonzero $\mathbb{Z}/11$** (first $11$-primary unstable groups beyond Toda 1966, up to $\pi_{2789}(S^{233})_{(11)}$) & **479 zero groups** ($22{,}120$ asserted lifts) |
| `atlas_unstable_motivic_tau2_s2_s16.json` | $p=2$ $\mathbb{C}$-motivic, $S^2..S^{16}$, $k \le 40$ | Complete unstable $\tau^2$-torsion ($d_2^\tau$) landscape + exact EHP cascade |

## Reproducibility
```bash
cd adams-rs && cargo build --release
./target/release/adams-rs campaign --threads=6
uv run python calc/export_atlas.py
./target/release/adams-rs tau2-inspect
```
