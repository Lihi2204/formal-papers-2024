# Formalization of `arXiv:2406.12152v4`: *On the Stieltjes Approximation Error to the Logarithmic Integral*

> This formalization is of v4 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *On the Stieltjes Approximation Error to the Logarithmic Integral*
- **Author(s)**: Jonatan Gomez
- **Copyright**: Copyright © 2024 Jonatan Gomez (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2406.12152 (`arXiv:2406.12152v4`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This formalization covers all definitions, integral representations, factorial refinements, kernel estimates, unconditional discrete and continuous explicit bounds, and asymptotic theorems of Jonatan Gomez, *On the Stieltjes Approximation Error to the Logarithmic Integral* (`arXiv:2406.12152v4`), inside `namespace Papers.arxiv_2406_12152`.

- **Theorem 1 & Corollary 13**: Proved unconditionally for every $n \ge 1$ under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in `stieltjesSeqError_sharp_bounds`, `stieltjesSeqError_sub_lt_inv_six`, `stieltjesSeqError_sub_le_inv_six`, and `stieltjesSeqError_sub_isBigO`, combining certified `Nat`-scaled interval verification for $1 \le n \le 10$ (`stieltjesSeqError_sharp_bounds_le_ten`) with the Section 4 kernel estimates and telescoping tail bounds for $n \ge 10$.
- **Theorem 2 / Theorem 14**: Proved unconditionally in `stieltjesApproxError_pos`, `strictAntiOn_stieltjesApproxError`, `stieltjesApproxError_sub_isBigO`, and `stieltjesApproxError_sv_main`, establishing strict positivity, strict decreasingness on $[e, \infty)$, and $\varepsilon(x) = \frac{1}{3}\sqrt{2\pi/\log x} + O(1/\log x)$ as $x \to \infty$.
- **Theorem 3 / Theorem 15**: Proved unconditionally in `pureStieltjesApproxError_sub_isBigO`, `abs_pureStieltjesApproxError_sub_isBigO`, and `abs_pureStieltjesApproxError_sub_isBigO_intFloor`, establishing $|\varepsilon_S(x)| = \sqrt{2\pi/\log x}\,|1/3 - \alpha| + O(1/\log x)$ as $x \to \infty$ with $n = \lfloor \log x \rfloor$ and $\alpha = \log x - n$.
- **Auxiliary bounds**: `DeltaBounds.lean`, `MainBounds.lean`, `AsymptoticConjecture.lean`, and `UnimodalIntegral.lean` provide additional auxiliary estimates for $\Delta_k$, parametric two-sided bounds for $\varepsilon_n$ ($n \ge s \ge 15$), unconditional positivity $\varepsilon(x) > 0$, and explicit quantitative $O(1/k)$ / $O(1/\log x)$ remainder bounds.

## Paper-to-Module Mapping

| Paper Section / Result | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 1 (`section1.tex`): $\mathrm{li}(x)$, $\mathrm{li}_m(x)$, $\mathrm{li}_S(x)$, $\varepsilon_S(x)$, $\mathrm{li}_*(x)$, $\varepsilon(x)$; Section 2 $h_n$ (`section2.tex`, `section6.tex`) | `Papers/arxiv_2406_12152/Defs.lean` | `logIntegralTrunc`, `pureStieltjesLogIntegral`, `pureStieltjesApproxError`, `stieltjesLogIntegral`, `stieltjesApproxError`, `stieltjesSeqError`, `stieltjesPartialError`, `stieltjesKernel`, `stieltjesLowerCorr` |
| Section 2 Theorem 1 (`section2.tex`), Section 6 Corollary 13 (`section6.tex`), and Section 6.1 Lemmas 16–18 | `Papers/arxiv_2406_12152/SharpDiscreteBounds.lean` | `inv_sqrt_succ_eq`, `stieltjesKernel_fractions_low_pos`, `stieltjesLowerCorr_succ_gt`, `stieltjesSeqError_sharp_bounds`, `stieltjesSeqError_sub_lt_inv_six`, `stieltjesSeqError_sub_le_inv_six`, `stieltjesSeqError_sub_isBigO` |
| Section 2 Theorems 2–3 & Section 6 Theorems 14–15 (`section2.tex`, `section6.tex`) | `Papers/arxiv_2406_12152/PureStieltjes.lean` | `stieltjesApproxError_sub_isBigO`, `stieltjesApproxError_sv_main`, `pureStieltjesApproxError_sub_isBigO`, `abs_pureStieltjesApproxError_sub_isBigO`, `abs_pureStieltjesApproxError_sub_isBigO_intFloor` |
| Section 3 (`section3.tex`): Proposition 4, Lemma 5, Proposition 6 | `Papers/arxiv_2406_12152/Defs.lean`, `Papers/arxiv_2406_12152/PartialError.lean` | `stieltjesPartialError_eq_integral_kernel`, `stieltjesApproxError_eq_seq_sub_partialError`, `stieltjesPartialError_pos`, `stieltjesPartialError_strictMono_and_le`, `stieltjesApproxError_strictAnti`, `stieltjesApproxError_mem_Ioc_seq` |
| Section 4 (`section4.tex`): Lemmas 7–9 and sharp increment bound | `Papers/arxiv_2406_12152/KernelEstimates.lean` | `stieltjesKernelIntegralLower`, `stieltjesKernelIntegralUpper`, `stieltjesKernelBase`, `stieltjesKernelResidualLower`, `stieltjesKernelResidualUpper`, `stieltjesKernelBase_sub_le_integralLower`, `stieltjesKernelIntegralUpper_le_base_add`, `stieltjesPartialSeqError_succ_kernel_bounds`, `stieltjesPartialSeqError_succ_le_sqrt_two_pi_mul_base` |
| Section 5 (`section5.tex`): Lemmas 10–11 and auxiliary log/exp bounds | `Papers/arxiv_2406_12152/LogExpBounds.lean` | `log_add_div_bounds`, `add_half_mul_log_div_bounds`, `div_rpow_add_half_bounds`, `log_one_add_ge_quartic`, `log_one_add_le_cubic`, `isLittleO_inv_sqrt_natFloor_log_sub` |
| Section 5 Proposition 12 (`section5.tex`) and Stirling/Binet bounds | `Papers/arxiv_2406_12152/FactorialBounds.lean` | `stirling_robbins_factorial_bounds`, `stirling_binet_two_term_lt_factorial`, `factorial_div_pow_mul_exp_bounds` |
| Section 6 & Appendix A (`section6.tex`, `appendix.tex`): Certified verification of Theorem 1 for $1 \le n \le 10$ | `Papers/arxiv_2406_12152/SmallNodeBounds.lean` | `log_seven_bounds`, `eulerMascheroniConstant_bounds`, `expIntegralSeries_nat_bounds`, `stieltjesSeqError_sharp_bounds_le_ten`, `stieltjesSeqError_nonneg_le_ten` |
| Discrete error integral representation and $\lim_{k\to\infty}\varepsilon_k = 0$ (used in Section 6 proofs) | `Papers/arxiv_2406_12152/PrincipalValueTail.lean` | `stieltjesSeqError_eq_integral`, `stieltjesSeqError_pos`, `tendsto_stieltjesSeqError_atTop_zero` |
| Auxiliary $\Delta_k$ estimates, parametric $\varepsilon_n$ bounds, global quantitative bounds, and unimodal Riemann-sum lemmas | `Papers/arxiv_2406_12152/DeltaBounds.lean`, `Papers/arxiv_2406_12152/MainBounds.lean`, `Papers/arxiv_2406_12152/AsymptoticConjecture.lean`, `Papers/arxiv_2406_12152/UnimodalIntegral.lean` | `stieltjesPartialSeqError_succ_aux_bounds`, `strictAntiOn_stieltjesPartialSeqError`, `stieltjesSeqError_two_sided_bounds`, `stieltjesApproxError_pos`, `stieltjesSeqError_asymptotic_error_bound`, `stieltjesApproxError_asymptotic_error_bound`, `unimodal_riemann_sum_bounds` |
