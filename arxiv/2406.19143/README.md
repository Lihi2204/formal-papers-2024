# QSketch: An Efficient Sketch for Weighted Cardinality Estimation in Streams

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Yiyan Qi, Rundong Li, Pinghui Wang, Yufang Sun, and Rui Xing,
*"QSketch: An Efficient Sketch for Weighted Cardinality Estimation in Streams"* (`arXiv:2406.19143`).

## Source & Attribution

- **Title**: *QSketch: An Efficient Sketch for Weighted Cardinality Estimation in Streams*
- **Author(s)**: Yiyan Qi, Rundong Li, Pinghui Wang, Yufang Sun, Rui Xing
- **Copyright**: Copyright © 2024 Yiyan Qi, Rundong Li, Pinghui Wang, Yufang Sun, Rui Xing
- **Source**: https://arxiv.org/abs/2406.19143 (`arXiv:2406.19143v1`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the algorithms and mathematical theory of `arXiv:2406.19143` inside
`namespace Papers.arxiv_2406_19143` on top of `Mathlib`, `TauCeti`, and `Cslib`:

- Weighted stream model ($N_\Pi^{(t)}$, $C_\Pi^{(t)}$, $T_s^{(t)}$), RRMSE/AARE metrics (§2, §5.3),
  and dyadic quantization and clamping (§4.2).
- **Algorithm 1** (Lemiesz's sketch, §3.1): duplicate invariance, exponential register distribution,
  inverse-gamma moments, unbiasedness ($m \ge 2$), relative variance $1/(m-2)$ ($m \ge 3$), and
  $\mathrm{RRMSE} = 1/\sqrt{m-2}$.
- **Algorithm 4** (Fisher–Yates shuffle, Appendix A.1) and **FastGM** (§3.1): exact uniformity of
  Fisher–Yates, ascending exponential generation, exact early-termination equivalence, and exact
  Rényi distributional equivalence to i.i.d. $\mathrm{Exp}(w)^m$.
- **Algorithm 2** (QSketch, §4.2): early-stop update equivalence, exact discrete and truncated
  register PMFs (`eq:pri`), log-likelihood (`eq:likelihood`), positive observed Fisher information,
  unique strict global MLE, Newton–Raphson step and initialization, truncated likelihood boundary
  monotonicity, and **Theorem 1** (`\label{theorem1}`, Appendix A.2).
- **QSketch-Dyn** (§4.3) and **Theorem 4** (`\label{theorem4}`, Appendix A.3): state-change
  probability $q_R^{(t)}$, exact $2^b$-entry histogram identity, duplicate invariance,
  unbiasedness and `ENNReal` variance for all $m \ge 1$, genuine $L^2$ integrability and real-valued
  variance for all $m \ge 2$, Appendix A.3 variance bounds, sharpness at $m = 1$, and an
  unconditional product-space non-vacuity witness.

## Module Structure

- `Papers/arxiv_2406_19143.lean` — package umbrella re-exporting all six modules below.
- `Papers/arxiv_2406_19143/Defs.lean` — weighted stream primitives, RRMSE/AARE metrics, dyadic
  quantization/clamping, and exponential sampling/minimum helpers.
- `Papers/arxiv_2406_19143/Lemiesz.lean` — Algorithm 1, register distribution, inverse-gamma moments,
  unbiasedness, variance, and RRMSE.
- `Papers/arxiv_2406_19143/FastGM.lean` — Algorithm 4 (Fisher–Yates shuffle uniformity), FastGM
  ascending exponentials, early-stop loop equivalence, and exact i.i.d. $\mathrm{Exp}(w)^m$ law.
- `Papers/arxiv_2406_19143/QSketch.lean` — Algorithm 2, discrete/truncated register PMFs, MLE
  existence/uniqueness, Newton–Raphson iteration, and Theorem 1.
- `Papers/arxiv_2406_19143/QSketchDyn.lean` — QSketch-Dyn dynamics, histogram formula, duplicate
  invariance, Theorem 4 unbiasedness, and `ENNReal` `evariance` identity for all $m \ge 1$.
- `Papers/arxiv_2406_19143/QSketchDynVariance.lean` — $m \ge 2$ $L^2$ integrability, real-valued
  Theorem 4 variance, Appendix A.3 bounds and equality case, $m = 1$ sharpness witness, and
  unconditional joint non-vacuity witness.

## Formalized Results

All declarations live in `namespace Papers.arxiv_2406_19143`.

| Paper Reference (`main.tex`) | Lean Declaration(s) | Summary |
| --- | --- | --- |
| §2, eq. (1) (`main.tex:181-193`) | `distinctElements`, `weightedCardinality`, `firstTimestamps`, `weightedCardinality_eq_sum_firstTimestamps` | Weighted cardinality $C_\Pi^{(t)}$ over distinct elements and first timestamps $T_s^{(t)}$ |
| §5.3 (`main.tex:708-725`) | `rrmse`, `aare`, `rrmse_eq_sqrt_variance_div`, `rrmse_eq_sqrt_variance_div_target` | RRMSE and AARE metrics and unbiased variance relation |
| §3.1, Alg. 1 (`alg:Lemiesz`, `main.tex:199-231`) | `lemieszRegWithTop`, `lemieszReg`, `lemieszRegWithTop_eq_inf'`, `lemieszReg_hasLaw_expMeasure` | Lemiesz update, duplicate invariance, and $\mathrm{Exp}(C_\Pi^{(t)})$ register law |
| §3.1, eq. `eq:est1` (`main.tex:220-231`) | `lemieszEstimator`, `lemieszSum_hasLaw_gammaMeasure`, `lemieszInvSum_hasLaw_inverseGammaMeasure`, `lemieszEstimator_unbiased`, `lemieszEstimator_rel_variance`, `lemieszEstimator_memLp_two`, `lemieszEstimator_rrmse` | Unbiasedness ($m \ge 2$), relative variance $1/(m-2)$ ($m \ge 3$), and $\mathrm{RRMSE} = 1/\sqrt{m-2}$ |
| Appendix A.1, Alg. 4 (`alg:fisher`, `main.tex:910-930`) | `fisherYatesRun`, `fisherYatesRun_bijective`, `fisherYatesPMF`, `fisherYatesPMF_eq_uniformOfFintype`, `fisherYatesPMF_toMeasure_eq_uniformOn` | Fisher–Yates shuffle and exact uniformity over $S_m$ |
| §3.1, `equ:expv1`–`equ:expv2` (`main.tex:233-278`) | `fastGMAscending`, `fastGMAscending_strictMono`, `fastGMUpdateLoop`, `fastGMUpdateEarlyStop_eq`, `fastGM_permuted_law_eq_pi_expMeasure`, `fastGM_fisherYates_law_eq_pi_expMeasure` | FastGM ascending exponentials, exact early-stop `break`, and exact i.i.d. $\mathrm{Exp}(w)^m$ equivalence |
| §4.2, Alg. 2 (`alg:QSketch0`, `main.tex:319-386`) | `quantize`, `clampInt`, `qsketchReg`, `qsketchRegWithBot_eq_quantize`, `qsketchTruncRegIter_eq_clampInt`, `qsketchUpdateLoop`, `qsketchUpdateEarlyStop_eq` | Dyadic quantization, clamping, and exact early-stop update equivalence |
| §4.2, eq. `eq:pri` (`main.tex:387-402`, `445-456`) | `qsketch_register_pmf`, `qsketch_register_le_prob`, `qsketch_register_ge_prob`, `qsketch_register_gt_prob`, `qsketch_truncRegister_pmf_min`, `qsketch_truncRegister_pmf_max`, `qsketch_truncRegister_pmf_mid`, `qsketch_truncRegister_pmf_sum` | Exact discrete and truncated register distributions |
| §4.2, eq. `eq:likelihood` (`main.tex:403-460`) | `qsketchLikelihood`, `qsketchScore`, `qsketchObservedFisherInfo`, `qsketchNewtonStep`, `qsketchInitEst`, `hasDerivAt_log_qsketchLikelihood`, `hasDerivAt_qsketchScore`, `qsketchObservedFisherInfo_pos`, `qsketchScore_strictAntiOn`, `existsUnique_qsketchMLE`, `qsketchMLE_isStrictGlobalMax`, `qsketchTruncLikelihood_strictAntiOn_of_all_le`, `qsketchTruncLikelihood_strictMonoOn_of_all_ge` | Log-likelihood, positive Fisher information, unique strict global MLE, and truncated boundary monotonicity |
| §4.2 & App. A.2, **Theorem 1** (`theorem1`, `main.tex:464-474`, `932-955`) | `theorem1_register_truncation_prob_bound`, `theorem1_register_out_of_range_prob_bound`, `theorem1_sketch_union_bound`, `theorem1_eight_bit_example` | Per-register `< 2ε` truncation bound, out-of-range bound, $m$-register union bound `< 2mε`, and 8-bit instantiation |
| §4.3, Alg. 3 & eqs. `eq:update`, `eq:est_card` (`main.tex:476-590`) | `qsketchDynChangeProb`, `registerHistogram`, `qsketchDynChangeProb_eq_histogram`, `qsketchDynReg`, `qsketchDynEst`, `qsketchDynReg_eq_max_sup'`, `qsketchDynReg_eq_of_mem`, `qsketchDynEst_eq_of_mem` | Online state-change probability $q_R^{(t)}$, $2^b$-entry histogram identity, dynamics, and duplicate invariance |
| §4.3 & App. A.3, **Theorem 4** (`theorem4`, `main.tex:591-600`, `958-1032`) | `theorem4_expectation`, `integrable_qsketchDynEst`, `theorem4_evariance`, `integrable_inv_qsketchDynChangeProb`, `memLp_two_qsketchDynEst`, `theorem4_variance` | Unbiasedness and `evariance` for all $m \ge 1$; genuine $L^2$ integrability and exact real variance for all $m \ge 2$ |
| Appendix A.3 (`main.tex:1035-1041`) | `qsketchDyn_variance_le_bound`, `qsketchDyn_variance_lt_bound`, `qsketchDyn_variance_eq_bound_of_const_weight` | Variance upper bound (`≤` in general, `<` for non-constant weights, `=` for constant weights) |
| Sharpness & joint non-vacuity | `qsketchDyn_m_one_sharpness`, `qsketchDyn_nonvacuity_witness` | Concrete $m = 1$ divergence counterexample and concrete $m = 4$ multi-element weighted-stream witness |

## Formalization Notes

1. **Finite variance in Theorem 4 (`\label{theorem4}`, `main.tex:591-600`, `arXiv:2406.19143`) requires $m \ge 2$ registers.**
   Unbiasedness (`theorem4_expectation`), integrability (`integrable_qsketchDynEst`), and the
   extended `ENNReal` variance identity (`theorem4_evariance`) hold for every $m \ge 1$. However,
   for $m = 1$ register on a stream with two distinct unit-weight elements, the first register
   tracks a single $\mathrm{Exp}(1)$ draw $r_1$, so $q_R^{(1)} \le r_1$ for small $r_1$ and
   $\mathbb{E}[(1 - q_R^{(1)}) / q_R^{(1)}] = +\infty$. Consequently,
   $\mathrm{eVar}[\hat{C}^{(2)}_\Pi] = \infty$, $\hat{C}^{(2)}_\Pi \notin L^2$, and the
   real-valued variance equality of Theorem 4 fails at $m = 1$ (proved unconditionally in
   `qsketchDyn_m_one_sharpness`). For all $m \ge 2$, the reciprocal change probability is
   integrable (`integrable_inv_qsketchDynChangeProb`), $\hat{C}^{(t)}_\Pi \in L^2$
   (`memLp_two_qsketchDynEst`), and the exact real-valued variance identity holds
   (`theorem4_variance`).

2. **Appendix A.3 variance bound (`main.tex:1037`, `arXiv:2406.19143`) is non-strict in general.**
   In Appendix A.3, the paper writes strict inequality
   $\mathrm{Var}[\hat{C}^{(t)}_\Pi] < w_{\max}^{(t)} \sum_{i \in T_s^{(t)}} \mathbb{E}[w^{(i)} / q_R^{(i)}] - w_{\max}^{(t)} C^{(t)}_\Pi$.
   When all distinct stream elements share the same positive weight $w_0$, both sides are equal
   (`qsketchDyn_variance_eq_bound_of_const_weight`). We formalize the sharp general inequality
   `≤` in `qsketchDyn_variance_le_bound` and the strict inequality `<` whenever some distinct
   element has weight strictly below $w_{\max}^{(t)}$ in `qsketchDyn_variance_lt_bound`.

3. **Analytical recurrence of §4.3 / Appendix A.3 vs. Algorithm 3 pseudocode (`main.tex:495-572`, `arXiv:2406.19143`).**
   The analytical equations (`eq:update`, `eq:est_card`) and Theorem 4's proof in §4.3 and
   Appendix A.3 model registers without an upper truncation cap ($R^{(t)}[j] = \max(R^{(t-1)}[j], y)$)
   and evaluate $q_R^{(t)}$ on $R^{(t-1)}$, whereas Algorithm 3's pseudocode (`alg:QSketchDyn`,
   `main.tex:503-540`) caps updates at $r_{\max}$ and computes $q_R$ from the histogram array $T$
   after updating $T$. Theorem 4 is formalized for the analytical §4.3 / Appendix A.3 model, and
   the $2^b$-entry histogram formula for $q_R^{(t)}$ is proved in `qsketchDynChangeProb_eq_histogram`
   whenever register values remain in $[r_{\min}, r_{\min} + 2^b)$.

4. **Theorem 1 (`\label{theorem1}`, `main.tex:464-473`, Appendix A.2 `main.tex:932-955`, `arXiv:2406.19143`).**
   Appendix A.2 bounds the truncation event $R[j] \le r_{\min} \vee R[j] \ge r_{\max}$ by `< 2ε`
   for each individual register (`theorem1_register_truncation_prob_bound`, yielding the strict
   out-of-range bound in `theorem1_register_out_of_range_prob_bound`), and the union bound across
   all $m$ registers simultaneously is `< 2 m ε` (`theorem1_sketch_union_bound`). In the numerical
   illustration at `main.tex:473` ($r_{\min} = -127$, $r_{\max} = 127$, $\varepsilon = 0.001$), the
   symbolic upper bound evaluates to $-2^{127} \ln(0.999) \approx 1.702 \times 10^{35}$ (the paper
   text prints $3.4 \times 10^{35}$); Theorem 1's symbolic formula and the 8-bit instantiation
   (`theorem1_eight_bit_example`) are exact.
