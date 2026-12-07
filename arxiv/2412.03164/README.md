# Formalization of *Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence* (`arXiv:2412.03164`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a complete Lean 4 formalization of every mathematical definition, theorem,
proof construction, and application in Josef Dick and Friedrich Pillichshammer's paper
*"Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence"*
(`arXiv:2412.03164`), proved entirely under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) in namespace `Papers.arxiv_2412_03164`.

## Source & Attribution

- **Title**: *Lebesgue constants for the Walsh system and the discrepancy of the van der Corput sequence*
- **Author(s)**: Josef Dick, Friedrich Pillichshammer
- **Copyright**: Copyright © 2024 Josef Dick, Friedrich Pillichshammer (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2412.03164 (`arXiv:2412.03164v1`); DOI: https://doi.org/10.1007/s00013-024-02087-6; Archiv der Mathematik
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` (`## Formalization Notes`) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Root module**: `Papers/arxiv-2412.03164.lean` (`Papers.arxiv_2412_03164`).
- **Source formalized**: `main.tex` (`arXiv:2412.03164v1`).

## Formalization Notes

None.

## Modules

| Module | Contents |
| :--- | :--- |
| [Defs.lean](Papers/arxiv_2412_03164/Defs.lean) | General Lebesgue functions/constants, `C([a, b])` operator-norm characterization, `1`-periodic real Walsh system `walshFn`, Walsh Dirichlet kernel, and `walshLebesgueConst`. |
| [WalshSystem.lean](Papers/arxiv_2412_03164/WalshSystem.lean) | `L^2([0, 1])` orthonormality (`walshFn_orthonormal`) and `L^1`/`L^2` completeness (`walshFn_complete`, `walshFn_complete_memLp_two`). |
| [DiscrepancyDefs.lean](Papers/arxiv_2412_03164/DiscrepancyDefs.lean) | Sequence discrepancy function `seqDiscrepancyFun`, star discrepancy `seqStarDisc`, Weyl equidistribution criterion, van der Corput sequence `vanDerCorput`, bit-reversal `revBinary`, and `vanDerCorputNonnormDisc`. |
| [FineFormula.lean](Papers/arxiv_2412_03164/FineFormula.lean) | Constancy of `walshLebesgueFunction`, Fine's binary formula (Eq. `(1)`), Béjian–Faure nearest-integer series `nearestIntDyadicSum` for `L_n`, and Fine Theorem 1 Item 1 recurrences. |
| [FineTheorem.lean](Papers/arxiv_2412_03164/FineTheorem.lean) | Sharp Béjian–Faure bound `L_n ≤ log n / (3 log 2) + 1`, Faure's extremizer (`Lemme 4.1`), and Fine Theorem 1 Items 2–5 (`O(log n)`, Cesàro average, `limsup`, generating function). |
| [VanDerCorputDiscrepancy.lean](Papers/arxiv_2412_03164/VanDerCorputDiscrepancy.lean) | Binary block decomposition of `{y_0, …, y_{n-1}}`, discrepancy nonnegativity, Proïnov–Atanassov integral identity `d_n = 2 n ∫_0^1 Δ`, recurrences, and Fine-type binary formula for `d_n`. |
| [CentralLimitDyadic.lean](Papers/arxiv_2412_03164/CentralLimitDyadic.lean) | Uniform dyadic-block central limit theorem (`tendsto_sSup_dyadicDistSum_cdf_gaussianReal`) via Lindeberg–Feller. |
| [CentralLimitBase.lean](Papers/arxiv_2412_03164/CentralLimitBase.lean) | Exact bridge `d_n = ∑' r, ‖n / 2^(r+1)‖` and Drmota–Larcher–Pillichshammer central limit theorem `vanDerCorputNonnormDisc_clt` for arbitrary `N`. |
| [AstashkinSemenov.lean](Papers/arxiv_2412_03164/AstashkinSemenov.lean) | Astashkin–Semenov Theorem 5 (Items 1–3) for `d_{n_t(m)}` (`astashkin_ae_tendsto`, `astashkin_dyadic_tendsto`, `astashkin_dense_extremal`). |
| [Applications.lean](Papers/arxiv_2412_03164/Applications.lean) | Theorem 2 (`d_n = L_n`), new Walsh integral/finite-sum representations of `D_n^*(Y^{vdC})`, and all bidirectional transfers (Béjian–Faure, Faure, generating function, CLT, Astashkin–Semenov). |

## Source-to-Lean Correspondence

- **Lebesgue Constants** (`main.tex` L49–58): `lebesgueFunction`, `fourierPartialSum_eq_integral`, `lebesgueFunction_eq_sSup_fourierPartialSum`, `lebesgueConstant`.
- **Walsh functions** (`main.tex` L62–82): `walshFn`, `walshFn_eq_neg_one_pow_sum`, `walshFn_periodic`, `walshFn_orthonormal`, `walshFn_complete`, `walshFn_complete_memLp_two`, `walshDirichletKernel`, `walshLebesgueFunction`, `walshLebesgueFunction_eq_const`, `walshLebesgueConst`.
- **Theorem 1 (Fine, `thm:fine`, `main.tex` L83–96)**:
  - Eq. `(1)` (`fo:LCW`): `walshLebesgueConst_eq_fine_sum`
  - Item 1: `walshLebesgueConst_two_mul`, `walshLebesgueConst_two_mul_add_one`
  - Item 2: `walshLebesgueConst_isBigO_log` (refined by `walshLebesgueConst_le_log_div_add_one`)
  - Item 3: `walshLebesgueConst_cesaro_isBigO_one`, `walshLebesgueConst_cesaro_sub_abs_le`
  - Item 4: `walshLebesgueConst_limsup`
  - Item 5: `walshLebesgueConst_genFun_complex`, `walshLebesgueConst_genFun_real`
- **Star discrepancy & van der Corput sequence** (`main.tex` L100–112): `seqDiscrepancyFun`, `seqStarDisc`, `isEquidistributedModOne_iff_tendsto_seqStarDisc`, `vanDerCorput`, `vanDerCorput_eq_sum_digits`, `vanDerCorputNonnormDisc`, `vanDerCorputStarDisc`, `vanDerCorput_isEquidistributed`, `vanDerCorputStarDisc_tendsto_zero`.
- **Theorem 2 (`thm2`, `main.tex` L114–135)**: `vanDerCorputNonnormDisc_eq_walshLebesgueConst` (via `vanDerCorput_image_range_eq_iUnion`, `seqDiscrepancyFun_vanDerCorput_nonneg`, `vanDerCorputNonnormDisc_eq_two_integral`, `vanDerCorputNonnormDisc_eq_fine_sum`).
- **Applications (`main.tex` L137–171)**:
  - Transfers of Theorem 1 Items 1–4 & Béjian–Faure / Faure `Lemme 4.1`: `vanDerCorputNonnormDisc_two_mul`, `vanDerCorputNonnormDisc_two_mul_add_one`, `vanDerCorputNonnormDisc_le_log_div_add_one`, `vanDerCorputNonnormDisc_isBigO_log`, `vanDerCorputNonnormDisc_cesaro_isBigO_one`, `vanDerCorputNonnormDisc_limsup`, `vanDerCorputNonnormDisc_isGreatest_faure_max`, `walshLebesgueConst_isGreatest_faure_max`, `vanDerCorputNonnormDisc_faureExtremizer_asymptotic`.
  - New Walsh representations of `D_n^*(Y^{vdC})`: `vanDerCorputStarDisc_eq_walshLebesgueConst_div`, `vanDerCorputStarDisc_eq_integral_walsh_avg`, `walshFn_eq_walshFn_revBinary_vanDerCorput`, `vanDerCorputStarDisc_eq_sum_walsh_revBinary`.
  - Béjian–Faure nearest-integer formulas & recurrences: `vanDerCorputNonnormDisc_eq_nearestIntDyadicSum_self`, `walshLebesgueConst_eq_nearestIntDyadicSum`, `vanDerCorputStarDisc_eq_nearestIntDyadicSum_div`, `vanDerCorputStarDisc_eq_nearestIntDyadicSum_finset_div`, `walshLebesgueConst_eq_nearestIntDyadicSum_finset`, `walshLebesgueConst_two_mul_of_nearestInt`, `walshLebesgueConst_two_mul_add_one_of_nearestInt`.
  - Generating function for `d_n`: `vanDerCorputNonnormDisc_genFun_complex`, `vanDerCorputNonnormDisc_genFun_real`.
  - Central limit theorem for `d_n` and `L_n`: `vanDerCorputNonnormDisc_clt`, `walshLebesgueConst_clt`, `walshLebesgueConst_clt_integral`, `walshLebesgueConst_clt_Ico`, `walshLebesgueConst_clt_Ico_integral`.
  - Astashkin–Semenov Theorem 5 (Items 1–3): `astashkin_ae_tendsto`, `astashkin_dyadic_tendsto`, `astashkin_dense_extremal`, `walshLebesgueConst_astashkin_ae_tendsto`, `walshLebesgueConst_astashkin_dyadic_tendsto`, `walshLebesgueConst_astashkin_dense_extremal`.
