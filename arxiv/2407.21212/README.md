# Non-normable spaces of analytic functions (`arXiv:2407.21212v2`)

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Iván Jiménez and Dragan Vukotić, *Non-normable spaces of analytic functions* (`arXiv:2407.21212v2`, dated 01 August, 2024).

## Source & Attribution

- **Title**: Non-normable spaces of analytic functions
- **Authors**: Iván Jiménez and Dragan Vukotić (Departamento de Matemáticas, Universidad Autónoma de Madrid)
- **Source**: `arXiv:2407.21212v2` ([https://arxiv.org/abs/2407.21212](https://arxiv.org/abs/2407.21212)), `arXiv math.CV (2024)`, submitted 2024-07-30
- **Copyright**: Copyright © 2024 Iván Jiménez and Dragan Vukotić (retained by the authors under the license)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — [https://creativecommons.org/licenses/by/4.0/](https://creativecommons.org/licenses/by/4.0/) (legal code: [https://creativecommons.org/licenses/by/4.0/legalcode](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original work and this adaptation are provided as-is and without warranties of any kind (see Section 5 of CC BY 4.0).
- **Modifications / Adaptation Notice**: This Lean 4 formalization (`Papers/arxiv_2407_21212.lean`, `Papers/arxiv_2407_21212/*.lean`, and `README.md`) is an AI-generated adaptation derived from `main.tex`.
- **Non-Endorsement**: No endorsement of this formalization by Iván Jiménez, Dragan Vukotić, or the licensor is implied.

## Scope & Foundational Assumptions

- **Axioms**: Every declaration is proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and no additional axioms or unproven conjectures.
- **Carriers**: Hardy spaces $H^p(\mathbb{D})$ and Bergman spaces $A^p(\mathbb{D})$ ($0 < p < \infty$) are modeled directly on `Complex.DiskHardySpace p` and `Complex.DiskBergmanSpace p` (`PaperLib.Analysis.Complex.DiskSpace.{QuasiHardy,QuasiBergman,QuasiRadialLimit}`), with all paper declarations inside `namespace Papers.arxiv_2407_21212`. Because the Banach instances on `Complex.DiskHardySpace p` assume $1 \le p$, pointwise addition in $H^p(\mathbb{D})$ for $0 < p < 1$ is supplied by `Papers.arxiv_2407_21212.hardyAdd` via the canonical identification with `PolydiscHardy p 1`.
- **Coverage**: All formalizable preliminary properties, identities, lemmas, theorems, remarks, and examples in Sections 2 and 3 of `main.tex` are formalized. Section 1 contains informal motivation and historical references (such as Livingston's Kolmogorov-criterion proof of non-normability of $H^p$), and the closing remark in Section 3.2 mentions weighted Bergman spaces $A^p_\alpha$ informally without a formal statement.
- **Formalization notes**: None (see `## Formalization Notes`).

## Section-to-Module Mapping

| Source Section | `main.tex` | Lean Module | Key Declarations |
|:--- |:--- |:--- |:--- |
| Umbrella export | Entire note | `Papers.arxiv_2407_21212` | Re-exports `Preliminaries`, `HardyExample`, `BergmanLargeP`, `BergmanSmallP` |
| Section 2.1 | Lines 112–141 | `Papers.arxiv_2407_21212.Preliminaries` | `Papers.arxiv_2407_21212.radialMean_mono_hardy`, `Papers.arxiv_2407_21212.tendsto_radialMean_hardy`, `Papers.arxiv_2407_21212.ae_tendsto_radialLimit_hardy`, `Papers.arxiv_2407_21212.ae_tendsto_radialLimit_real_hardy`, `Papers.arxiv_2407_21212.norm_eq_integral_radialLimit_hardy`, `Papers.arxiv_2407_21212.norm_eq_intervalIntegral_radialLimit_hardy`, `Papers.arxiv_2407_21212.norm_compUnitCircle_hardy`, `Papers.arxiv_2407_21212.norm_compNeg_hardy`, `Papers.arxiv_2407_21212.norm_compSq_hardy` |
| Section 2.2 | Lines 144–195 | `Papers.arxiv_2407_21212.Preliminaries` | `Papers.arxiv_2407_21212.bergman_quasiNorm_rpow_eq_area_and_radial`, `Papers.arxiv_2407_21212.bergmanTwo_norm_sq_eq_tsum_taylor`, `Papers.arxiv_2407_21212.quasiNorm_compUnitCircle_bergman`, `Papers.arxiv_2407_21212.compNegBergman`, `Papers.arxiv_2407_21212.quasiNorm_compNeg_bergman`, `Papers.arxiv_2407_21212.bergman_integral_eq_two_mul_integral_comp_sq`, `Papers.arxiv_2407_21212.memLp_one_sub_neg_real_iff`, `Papers.arxiv_2407_21212.bergmanPowerSubOne` |
| Section 3.1 (, , concluding remark) | Lines 203–230 | `Papers.arxiv_2407_21212.HardyExample` | `Papers.arxiv_2407_21212.hardyAdd`, `Papers.arxiv_2407_21212.satisfiesHardyBound_recipOneSub_iff`, `Papers.arxiv_2407_21212.hardyRecipOneSub`, `Papers.arxiv_2407_21212.differentiableOn_one_add_div_one_sub`, `Papers.arxiv_2407_21212.satisfiesHardyBound_one_add_div_one_sub`, `Papers.arxiv_2407_21212.hardyExampleF`, `Papers.arxiv_2407_21212.hardyExampleG`, `Papers.arxiv_2407_21212.norm_hardyExampleG_eq`, `Papers.arxiv_2407_21212.hardyExampleF_add_hardyExampleG_apply_of_mem`, `Papers.arxiv_2407_21212.hardy_triangle_inequality_fails`, `Papers.arxiv_2407_21212.hardy_triangle_inequality_fails_exists`, `Papers.arxiv_2407_21212.hardyCounterRemarkK`, `Papers.arxiv_2407_21212.norm_hardyCounterRemarkK_eq`, `Papers.arxiv_2407_21212.hardyCounterRemark_norm_add_eq` |
| Section 3.2 first family (, , $1/2 \le p < 1$) | Lines 234–265 | `Papers.arxiv_2407_21212.BergmanLargeP` | `Papers.arxiv_2407_21212.bergmanLargeF`, `Papers.arxiv_2407_21212.bergmanLargeG`, `Papers.arxiv_2407_21212.bergmanLargeF_add_bergmanLargeG_apply_of_mem`, `Papers.arxiv_2407_21212.two_rpow_mul_bergmanLargeF_quasiNorm_rpow`, `Papers.arxiv_2407_21212.bergmanLargeF_add_bergmanLargeG_quasiNorm_rpow_gt`, `Papers.arxiv_2407_21212.mul_two_add_lt_two`, `Papers.arxiv_2407_21212.bergman_large_p_triangle_inequality_fails`, `Papers.arxiv_2407_21212.exists_epsilon_bergman_large_p`, `Papers.arxiv_2407_21212.unique_epsilon_bergman_large_p_iff` |
| Section 3.2 elementary inequality & second family (, , $0 < p < 1/2$, and full range $0 < p < 1$) | Lines 267–322 | `Papers.arxiv_2407_21212.BergmanSmallP` | `Papers.arxiv_2407_21212.abs_rpow_sub_rpow_ge`, `Papers.arxiv_2407_21212.bergmanSmallF`, `Papers.arxiv_2407_21212.bergmanSmallG`, `Papers.arxiv_2407_21212.bergmanSmallF_quasiNorm_rpow`, `Papers.arxiv_2407_21212.integral_one_add_norm_sq_mul_abs_re`, `Papers.arxiv_2407_21212.bergmanSmallF_add_bergmanSmallG_quasiNorm_rpow_ge`, `Papers.arxiv_2407_21212.two_rpow_mul_ten_div_three_lt_iff`, `Papers.arxiv_2407_21212.one_half_lt_bergmanSmallThreshold`, `Papers.arxiv_2407_21212.bergman_small_p_triangle_inequality_fails`, `Papers.arxiv_2407_21212.bergman_triangle_inequality_fails` |
