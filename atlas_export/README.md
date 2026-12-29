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
| `campaign_p5_k51_480.json` | $p=5$, $S^3..S^{119}$ (59 sph.), $k=51..480$ | **`UassEffM` V2**: **4,063 Atlas gap groups** ($k \le 197$) + **21 nonzero $\mathbb{Z}/5$** (10 multi-pair, 4 im-$J$-protected, up to $\pi_{331}(S^{43})_{(5)}$) & **100 zero groups** beyond Toda 1966 ($9{,}249$ asserted lifts) |
| `campaign_p7_k51_1150.json` | $p=7$, $S^3..S^{165}$ (65 sph.), $k=51..1150$ | **`UassEffM` V2**: **20,613 Atlas gap groups** ($k \le 585$) + **75 nonzero $\mathbb{Z}/7$** (28 multi-pair, 11 im-$J$-protected, 5 $\beta_1$-generations up to $\pi_{1051}(S^{91})_{(7)}$) & **1,254 zero groups** ($106{,}167$ asserted lifts) |
| `campaign_p11_k51_3000.json` | $p=11$, $S^{199}..S^{251}$ (27 sph.), $k=51..3000$ | **`UassEffM` V2**: **43,323 Atlas gap groups** ($k \le 2417$) + **52 nonzero $\mathbb{Z}/11$** (6 multi-pair, 4 $\beta_1$-generations up to $\pi_{3225}(S^{233})_{(11)}$) & **4,131 zero groups** ($197{,}051$ asserted lifts) |
| `campaign_p13_k51_4250.json` | $p=13$, $S^{287}..S^{329}$ (17 sph.), $k=51..4250$ | **`UassEffM` V2**: **46,948 Atlas gap groups** ($k \le 4029$) + **15 nonzero $\mathbb{Z}/13$** (first $13$-primary unstable groups beyond Toda 1966, up to $\pi_{4571}(S^{327})_{(13)}$) & **1,123 zero groups** ($71{,}687$ asserted lifts) |
| `atlas_unstable_motivic_tau2_s2_s16.json` | $p=2$ $\mathbb{C}$-motivic, $S^2..S^{16}$, $k \le 40$ | Complete unstable $\tau^2$-torsion ($d_2^\tau$) landscape + exact EHP cascade |

## Reproducibility
```bash
cd adams-rs && cargo build --release
./target/release/adams-rs campaign --threads=6
uv run python calc/export_atlas.py
./target/release/adams-rs tau2-inspect
```
