# Formalization of `arXiv:2410.02951v2`: Non-Asymptotic Analysis of Classical Spectrum Estimators with $L$-mixing Time-series Data

Formalization in Lean 4 of Yuping Zheng and Andrew Lamperski, *Non-Asymptotic Analysis of Classical
Spectrum Estimators with $L$-mixing Time-series Data* (`arXiv:2410.02951v2`, 2025-03-13,
`main.tex`). All definitions, theorems, repairs, and counterexamples
live in `namespace Papers.arxiv_2410_02951` and are verified strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *Non-Asymptotic Analysis of Classical Spectrum Estimators with $L$-mixing Time-series Data*
- **Author(s)**: Yuping Zheng, Andrew Lamperski
- **Copyright**: Copyright © 2025 Yuping Zheng, Andrew Lamperski (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.02951 (`arXiv:2410.02951v2`); arXiv math.ST
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

Every compiled mathematical definition, lemma, proposition, theorem, and corollary in
`main.tex` (`arXiv:2410.02951v2`) is addressed in Lean 4 strictly
under standard Lean axioms:

- **Unconditionally sound claims**: `prop:comparison`, `lem:innerProd`, `lem:integral`, `cor:sum`,
  Bartlett `lem:transformMixing`, and Bartlett + overlapping-Welch (`1 ≤ K ≤ M`)
  `prop:mixingMatrices`, `theorem_main` (`paperBq`), `thm:highProb` (`paperBq`), and
  `cor:subGaussianMoments` (`paperBq`) are proved verbatim (`theorem_main` with `paperBq` is also
  proved for `K > M` whenever `1 ≤ q ≤ 1458` or `4 ≤ k ≤ 96`).
- **Refuted literal inequalities & sharp repairs**: Three literal inequalities in `v2` —
  overlapping Welch `lem:transformMixing` (`K < M`), non-overlapping `prop:mixingMatrices` (`K > M`),
  and `prop:bias` (Bartlett at `q = 1` and Welch lag weights) — are formally disproved under all
  standing assumptions (`ErrataCounterexamples.lean` and `ErrataEstimatorCounterexamples.lean`), paired
  with a joint non-vacuity witness (`Papers.arxiv_2410_02951.nonvacuity_standing_hypotheses`) and
  sharp overlap-/homogeneity-repaired proofs across all `M, K ≥ 1` (`repairedBq`, `prop_bias_*`,
  `lem_transformMixing_mixingSum_repaired`, `prop_mixingMatrices`). See
  [Refuted Key Results](#refuted-key-results) and [Formalization Notes](#formalization-notes).

Section 6 (`sec:sim`, including `Bartlett_error_high_prob_final.pdf` and
`Welch_error_high_prob_final.pdf`) presents empirical Monte Carlo plots on a 2-state Markov chain
citing Gerencsér (2002, Prop. 4.1) for the Doeblin mixing bound, and Section 7 (`sec:conclusion`)
summarizes conclusions and future work; neither introduces additional formal theorems beyond the
main analysis.

## Refuted Key Results

Three literal inequalities in `main.tex` (`arXiv:2410.02951v2`) are
refuted under all standing hypotheses using standard Lean axioms only:

1. **Lemma 3 (`\label{lem:transformMixing}`, `main.tex:599-609`, `arXiv:2410.02951v2`)**:
   Refuted for overlapping Welch (`K < M`) by
   `Papers.arxiv_2410_02951.not_lem_transformMixing_literal` (`ErrataCounterexamples.lean`).
   Bartlett (`K = M`) holds verbatim (`lem_transformMixing_bartlett`); general overlapping Welch is
   repaired in `lem_transformMixing_mixingSum_repaired`.
2. **Proposition 3 (`\label{prop:mixingMatrices}`, `main.tex:574-589`, `arXiv:2410.02951v2`)**:
   Refuted for non-overlapping (`K > M`) by
   `Papers.arxiv_2410_02951.not_prop_mixingMatrices_literal` (`ErrataEstimatorCounterexamples.lean`).
   Bartlett (`K = M`) and overlapping Welch (`1 ≤ K ≤ M`) hold verbatim
   (`prop_mixingMatrices_bartlett`, `prop_mixingMatrices_welch_overlap`); unrestricted `(M, K)` is
   repaired in `prop_mixingMatrices`.
   *Downstream results not formalized verbatim in the `K > M`, `q > 1458`, `k > 96` tail (depend on
   refuted `K > M` `\label{prop:mixingMatrices}` at `main.tex:847`)*: unrestricted `K > M`
   literal-`paperBq` cases of `\label{theorem_main}`, and
   `\label{cor:subGaussianMoments}` (`main.tex:345-418`, `arXiv:2410.02951v2`) — all `1 ≤ K ≤ M`
   literal-`paperBq` cases (`main.tex:422`), `K > M` cases with `q ≤ 1458` or `4 ≤ k ≤ 96` of
   `\label{theorem_main}` (`paperBq`), and unrestricted `repairedBq` theorems for all `M, K ≥ 1`
   are formally proved.
3. **Proposition 2 (`\label{prop:bias}`, `main.tex:430-446`, `arXiv:2410.02951v2`)**:
   Refuted in both Bartlett `q = 1` form (`Papers.arxiv_2410_02951.not_prop_bias_bartlett_q1`) and
   alternating-window Welch form (`Papers.arxiv_2410_02951.not_prop_bias_welch_literal`) in
   `ErrataEstimatorCounterexamples.lean`. Repaired (`q ≥ 2` and `1 - welchLagWeight`) in
   `prop_bias_bartlett`, `prop_bias_welch_sharp`, `prop_bias_welch`, and `prop_bias` (`Bias.lean`).

## Module Architecture

- [Papers/arxiv_2410_02951.lean](Papers/arxiv_2410_02951/): umbrella module re-exporting all eleven
  paper modules.
- [Defs.lean](Papers/arxiv_2410_02951/Defs.lean): continuous- and discrete-time $L$-mixing predicates (`IsContLMixing`,
  `IsDiscLMixing`), `floorEmbed`, spectral vectors/matrices (`spectralVec`, `spectralMatrix`),
  batch and iterative estimators (`spectralEstimator`, `iterSpectralEstimator`),
  `IsSecondOrderStationary`, `powerSpectralDensity`, `v2` `paperBq`, and `repairedBq`.
- [LMixingCalculus.lean](Papers/arxiv_2410_02951/LMixingCalculus.lean): inner-product mixing inequality
  (`lem_innerProd_sharp`, `lem_innerProd`), stochastic integral $L^{2m}$ and measurability
  regularity (`integral_smul_memLp`, `integral_smul_ae_eq_condExp`), and Fréchet derivatives of
  norm powers (`hasFDerivAt_phiNormPow`, `hasFDerivAt_phiVecPow`).
- [LMixingIntegral.lean](Papers/arxiv_2410_02951/LMixingIntegral.lean): continuous-time $L^{2m}$ stochastic integral bound
  (`lem_integral_sharp`, `lem_integral`) and discrete-time weighted sum inequalities
  (`cor_sum_sharp`, `cor_sum`, `cor_sum_real_toComplexVec`).
- [SubgaussianComparison.lean](Papers/arxiv_2410_02951/SubgaussianComparison.lean): sub-Gaussian moment bounds, causal
  filtered sub-Gaussian $L$-mixing comparison (`prop_comparison` and components), and polynomial
  growth in `q` for both `repairedBq` and `v2` `paperBq` (`cor_subGaussianMoments_polyBound`,
  `cor_subGaussianMoments_paperBq_polyBound`).
- [SpectralVecMixing.lean](Papers/arxiv_2410_02951/SpectralVecMixing.lean): general discrete $L$-mixing monotonicity
  (`discMomentBound_mono`, `discMomentBound_le_discMixingSum`, `discMixingCoeff_anti_two_mul`),
  shifted filtrations (`isDiscPastFuture_spectral`), and `lem:transformMixing`
  (`lem_transformMixing_isDiscLMixing`, `lem_transformMixing_momentBound`,
  `lem_transformMixing_momentBound_cs`, `lem_transformMixing_momentBound_sharp`,
  `lem_transformMixing_mixingSum_repaired`, `lem_transformMixing_mixingSum_cs`,
  `lem_transformMixing_bartlett`).
- [SpectralMixing.lean](Papers/arxiv_2410_02951/SpectralMixing.lean): `prop:mixingMatrices` for Bartlett (`K = M`,
  `prop_mixingMatrices_bartlett`), overlapping Welch (`1 ≤ K ≤ M`, `prop_mixingMatrices_welch_overlap`),
  tail-overlap mixing (`prop_mixingMatrices_mixingSum_tail`), and general repaired bounds
  (`prop_mixingMatrices_isDiscLMixing`, `prop_mixingMatrices_momentBound`,
  `prop_mixingMatrices_mixingSum_repaired`, `prop_mixingMatrices`).
- [Convergence.lean](Papers/arxiv_2410_02951/Convergence.lean): iterative error recursion (`iterSpectralEstimator_error_step`,
  `iterSpectralEstimator_error_expand`), literal `v2` `paperBq` bounds
  (`theorem_main_centered_sharp_paperBq`, `theorem_main_centered_paperBq`, `theorem_main_paperBq`,
  `theorem_main_batch_paperBq`, `theorem_main_bartlett_paperBq`, `theorem_main_welch_overlap_paperBq`,
  `theorem_main_centered_paperBq_of_q_le`, `theorem_main_centered_paperBq_of_k_le`), and
  unrestricted `repairedBq` bounds (`theorem_main_centered_sharp`, `theorem_main_centered`,
  `theorem_main`, `theorem_main_batch`, `theorem_main_bartlett`, `theorem_main_welch`).
- [Bias.lean](Papers/arxiv_2410_02951/Bias.lean): autocovariance spectral-norm decay (`spectralNorm_autocovariance_le`),
  summability (`summable_spectralNorm_autocovariance`), `v2` Bartlett bias bound (`prop_bias_bartlett`),
  and repaired `v2` Welch bias bounds (`prop_bias_welch_sharp`, `prop_bias_welch`, `prop_bias`).
- [HighProb.lean](Papers/arxiv_2410_02951/HighProb.lean): optimized Markov concentration (`thm_highProb_of_lpNorm_bound`,
  `thm_highProb_of_lpNorm_bound_real`), literal `v2` `paperBq` high-probability bounds and
  sub-Gaussian corollaries for `1 ≤ K ≤ M` (`thm_highProb_centered_paperBq`, `thm_highProb_paperBq`,
  `thm_highProb_batch_paperBq`, `thm_highProb_batch_real_paperBq`, `thm_highProb_bartlett_paperBq`,
  `thm_highProb_welch_overlap_paperBq`, `cor_subGaussianMoments_centered_paperBq`,
  `cor_subGaussianMoments_paperBq`), and unrestricted `repairedBq` bounds (`thm_highProb_centered`,
  `thm_highProb`, `thm_highProb_batch`, `thm_highProb_batch_real`, `thm_highProb_bartlett`,
  `thm_highProb_welch`, `cor_subGaussianMoments_centered`, `cor_subGaussianMoments`).
- [ErrataCounterexamples.lean](Papers/arxiv_2410_02951/ErrataCounterexamples.lean): shared `fairCoinProduct` and Rademacher
  moving-average helpers, joint non-vacuity witness (`nonvacuity_standing_hypotheses`), and
  disproof of literal overlapping Welch `lem:transformMixing` (`not_lem_transformMixing_literal`).
- [ErrataEstimatorCounterexamples.lean](Papers/arxiv_2410_02951/ErrataEstimatorCounterexamples.lean): standard-axiom
  disproofs of literal `K > M` `prop:mixingMatrices` (`not_prop_mixingMatrices_literal`), Bartlett
  `q = 1` `prop:bias` (`not_prop_bias_bartlett_q1`), and Welch `prop:bias`
  (`not_prop_bias_welch_literal`).

## Source-to-Lean Correspondence

| Paper label (`main.tex`, `v2`) | Status | Lean declaration(s) |
| :--- | :--- | :--- |
| `\label{sec:Setup}` (`main.tex:183-274`) | Formalized | `IsContLMixing`, `IsDiscLMixing`, `floorEmbed`, `spectralVec`, `spectralMatrix`, `spectralEstimator`, `iterSpectralEstimator`, `powerSpectralDensity` (`Defs.lean`) |
| `\label{prop:comparison}` (`main.tex:320-329`) | Formalized | `prop_comparison`, `prop_comparison_of_ae`, `prop_comparison_zeroMean`, `prop_comparison_momentBound`, `prop_comparison_mixingSum` (`SubgaussianComparison.lean`) |
| `\label{theorem_main}` (`main.tex:345-388`) | `1 ≤ K ≤ M` (`paperBq`) & all `(M, K)` (`repairedBq`) proved | Literal `paperBq`: `theorem_main_centered_sharp_paperBq`, `theorem_main_centered_paperBq`, `theorem_main_paperBq`, `theorem_main_batch_paperBq`, `theorem_main_bartlett_paperBq`, `theorem_main_welch_overlap_paperBq`, `theorem_main_centered_paperBq_of_q_le`, `theorem_main_centered_paperBq_of_k_le`; general `repairedBq`: `theorem_main_centered_sharp`, `theorem_main_centered`, `theorem_main`, `theorem_main_batch`, `theorem_main_bartlett`, `theorem_main_welch` (`Convergence.lean`) |
| `\label{thm:highProb}` (`main.tex:396-409`) | `1 ≤ K ≤ M` (`paperBq`) & all `(M, K)` (`repairedBq`) proved | `thm_highProb_of_lpNorm_bound`, `thm_highProb_of_lpNorm_bound_real`, `thm_highProb_centered_paperBq`, `thm_highProb_paperBq`, `thm_highProb_batch_paperBq`, `thm_highProb_bartlett_paperBq`, `thm_highProb_welch_overlap_paperBq`, `thm_highProb_centered`, `thm_highProb`, `thm_highProb_batch`, `thm_highProb_bartlett`, `thm_highProb_welch` (`HighProb.lean`) |
| `\label{cor:subGaussianMoments}` (`main.tex:413-418`) | `1 ≤ K ≤ M` (`paperBq`) & all `(M, K)` (`repairedBq`) proved | `cor_subGaussianMoments_polyBound`, `cor_subGaussianMoments_paperBq_polyBound` (`SubgaussianComparison.lean`); `cor_subGaussianMoments_centered_paperBq`, `cor_subGaussianMoments_paperBq`, `cor_subGaussianMoments_centered`, `cor_subGaussianMoments` (`HighProb.lean`) |
| `\label{prop:bias}` (`main.tex:430-446`) | Literal refuted; repaired & proved | Literal disproved: `not_prop_bias_bartlett_q1`, `not_prop_bias_welch_literal` (`ErrataEstimatorCounterexamples.lean`); repaired: `prop_bias_bartlett`, `prop_bias_welch_sharp`, `prop_bias_welch`, `prop_bias` (`Bias.lean`) |
| `\label{lem:innerProd}` (`main.tex:466-474`) | Formalized (sharp & paper constant) | `lem_innerProd_sharp`, `lem_innerProd` (`LMixingCalculus.lean`) |
| `\label{lem:integral}` (`main.tex:481-494`) | Formalized (sharp & paper constant) | `lem_integral_sharp`, `lem_integral` (`LMixingIntegral.lean`) |
| `\label{cor:sum}` (`main.tex:526-552`) | Formalized | `cor_sum_sharp`, `cor_sum`, `cor_sum_sharp_real_toComplexVec`, `cor_sum_real_toComplexVec` (`LMixingIntegral.lean`) |
| `\label{prop:mixingMatrices}` (`main.tex:574-589`) | `1 ≤ K ≤ M` proved; `K > M` refuted & repaired | Literal `K ≤ M`: `prop_mixingMatrices_bartlett`, `prop_mixingMatrices_welch_overlap` (`SpectralMixing.lean`); `K > M` disproved: `not_prop_mixingMatrices_literal` (`ErrataEstimatorCounterexamples.lean`); repaired: `prop_mixingMatrices_isDiscLMixing`, `prop_mixingMatrices_momentBound`, `prop_mixingMatrices_mixingSum_repaired`, `prop_mixingMatrices` (`SpectralMixing.lean`) |
| `\label{lem:transformMixing}` (`main.tex:599-609`) | Bartlett proved; Welch (`K < M`) refuted & repaired | Literal disproved: `not_lem_transformMixing_literal` (`ErrataCounterexamples.lean`); Bartlett & repaired Welch: `lem_transformMixing_isDiscLMixing`, `lem_transformMixing_isZeroMeanDisc`, `lem_transformMixing_momentBound`, `lem_transformMixing_mixingSum_repaired`, `lem_transformMixing_mixingSum_expanded`, `lem_transformMixing_bartlett` (`SpectralVecMixing.lean`) |

## Formalization Notes

This note documents mathematical discrepancies encountered between literal inequalities in Yuping
Zheng and Andrew Lamperski, *Non-Asymptotic Analysis of Classical Spectrum Estimators with
$L$-mixing Time-series Data* (`main.tex`, `arXiv:2410.02951v2`),
and what holds unconditionally under the standing assumptions. Every disproof and repaired theorem
below is formally verified in Lean 4 strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`), together with a joint non-vacuity witness
`Papers.arxiv_2410_02951.nonvacuity_standing_hypotheses` on `fairCoinProduct`.

### 1. Welch Mixing-Sum Overlap Factor in Lemma 3

- **Location**: `main.tex:599-609` (`arXiv:2410.02951v2`).
- **Literal statement**: For $q \ge 1$ and $\hat{\mathbf{y}}_i = \sum_{k=0}^{M-1} w_k \mathbf{y}[iK + k]$
  (with $\mathbf{y}[k]$ zero-mean in `v2`),
  $$\Gamma_{d,q}(\hat{\mathbf{y}}) \le 2 \frac{M}{K} M_q(\hat{\mathbf{y}}) + \Gamma_q(\mathbf{y}).$$
- **Discrepancy**: In the proof (`main.tex:634`), summing $\sum_{k=0}^{M-1} \gamma_q(\ell K + k - (M - 1), \mathbf{y})$
  over $\ell$ satisfying $\ell K \ge M - 1$ steps by $K$ rather than $1$, so each value of
  $\gamma_q(m, \mathbf{y})$ can appear up to $\lceil M / K \rceil$ times rather than once. When
  $K < M$ (overlapping Welch), the $\Gamma_q(\mathbf{y})$ term must carry the overlap multiplicity
  $\lceil M / K \rceil$, and the initial overlap sum contributes
  $2 \lceil (M - 1) / K \rceil M_q(\hat{\mathbf{y}})$ rather than $2 (M / K) M_q(\hat{\mathbf{y}})$.
- **Formal disproof**: `Papers.arxiv_2410_02951.not_lem_transformMixing_literal`
  (`Papers/arxiv_2410_02951/ErrataCounterexamples.lean`) constructs a bounded zero-mean 1-dimensional
  causal moving-average Rademacher process ($M = 25$, $K = 1$, $L = 400$, $q = 2$, $v = \mathbf{1}$,
  $s = 0$) on `fairCoinProduct` with $\Gamma_{d,2}(\hat{\mathbf{y}}) \ge 13750$ while the literal
  right-hand side is $\le 13000$.
- **Sharp repair**: `Papers.arxiv_2410_02951.lem_transformMixing_mixingSum_repaired` and
  `Papers.arxiv_2410_02951.lem_transformMixing_mixingSum_expanded`
  (`Papers/arxiv_2410_02951/SpectralVecMixing.lean`) prove the overlap-corrected bound; for the
  Bartlett case ($K = M$), `Papers.arxiv_2410_02951.lem_transformMixing_bartlett` proves the
  paper's stated bound directly (with $\lceil (M - 1)/M \rceil \le 1$ and $\lceil M / M \rceil = 1$).

### 2. Non-Overlapping Regime (`K > M`) in Proposition 3

- **Location**: `main.tex:574-589` (`arXiv:2410.02951v2`).
- **Literal statement (`v2`)**: After `v2` corrected the degree-3 prefactor bug from `v1` and added
  the zero-mean assumption, `v2` states:
  $$\Gamma_{d,q}(\hat{\mathbf{y}}(s)\hat{\mathbf{y}}(s)^\star) \le 12\sqrt{2(2q - 1) M_{2q}(\mathbf{y})\Gamma_{d,2q}(\mathbf{y})}
  \left(4 \frac{M}{K} \sqrt{2(2q - 1)M_{2q}(\mathbf{y})\Gamma_{d,2q}(\mathbf{y})} + \Gamma_{2q}(\mathbf{y})\right).$$
- **Scope and discrepancy**:
  - For **Bartlett ($K = M \ge 1$)** and **overlapping Welch ($1 \le K \le M$)**, the literal `v2`
    bound holds unconditionally (`prop_mixingMatrices_bartlett` and
    `prop_mixingMatrices_welch_overlap` in `Papers/arxiv_2410_02951/SpectralMixing.lean`).
  - When **$K > M$** (large stride / non-overlapping Welch), $M/K$ can be arbitrarily small so the
    first term vanishes, leaving only $O(\sqrt{q}\, M_{2q}(\mathbf{y})\Gamma_{2q}(\mathbf{y}))$,
    whereas the $\ell = 0$ term $\gamma_q(0, \hat{\mathbf{y}}\hat{\mathbf{y}}^\star)$ can scale
    linearly as $\Omega(q)$ for sub-Gaussian sums of $M$ i.i.d. coordinates.
- **Formal disproof (`K > M`)**: `Papers.arxiv_2410_02951.not_prop_mixingMatrices_literal`
  (`Papers/arxiv_2410_02951/ErrataEstimatorCounterexamples.lean`) exhibits an i.i.d. Rademacher
  process ($M = 20000$, $K = 10^8$, $q = 20000$, $v = \mathbf{1}$, $s = 0$) on `fairCoinProduct`
  where $\Gamma_{d,20000}(\hat{\mathbf{y}}\hat{\mathbf{y}}^\star) \ge 9999.5$ while the literal `v2`
  right-hand side is $< 7561$.
- **Sharp repair**: `Papers.arxiv_2410_02951.prop_mixingMatrices_mixingSum_tail`,
  `prop_mixingMatrices_mixingSum_repaired`, and `prop_mixingMatrices`
  (`Papers/arxiv_2410_02951/SpectralMixing.lean`) hold for all $M, K \ge 1$.

### 3. Constant $b_q$ in Theorem 1, Theorem 2, and Corollary 1

- **Location**: `main.tex:345-418` (`arXiv:2410.02951v2`), with Remark 2 at `main.tex:422` noting the
  standard Welch/Bartlett setup $K \le M$.
- **Revision `v1` → `v2` and remaining `K > M` dependency**:
  `arXiv:2410.02951v2` added the zero-mean hypothesis, replaced $\bar{z}$ with
  $\mathbb{E}[\hat{\Phi}_k(s)]$, and fixed the degree-3 homogeneity bug in `paperBq` (`Defs.lean`).
  - For **all $1 \le K \le M$** (Bartlett and overlapping Welch), `Convergence.lean` and `HighProb.lean`
    formally prove the literal `v2` `paperBq` theorems (`theorem_main_centered_sharp_paperBq`,
    `theorem_main_centered_paperBq`, `theorem_main_paperBq`, `theorem_main_batch_paperBq`,
    `theorem_main_bartlett_paperBq`, `theorem_main_welch_overlap_paperBq`,
    `thm_highProb_centered_paperBq`, `thm_highProb_paperBq`, `thm_highProb_batch_paperBq`,
    `thm_highProb_bartlett_paperBq`, `thm_highProb_welch_overlap_paperBq`,
    `cor_subGaussianMoments_centered_paperBq`, `cor_subGaussianMoments_paperBq`), using the sharp
    tail-overlap matrix mixing bound (`prop_mixingMatrices_mixingSum_tail`).
  - Even for $K > M$, `theorem_main_centered_paperBq_of_q_le` (`1 \le q \le 1458`) and
    `theorem_main_centered_paperBq_of_k_le` (`4 \le k \le 96`) prove the literal `v2` `paperBq`
    bound directly.
  - Because `main.tex:847` derives `\label{theorem_main}` by substituting the `K > M`-refuted
    `\label{prop:mixingMatrices}` into `cor:sum`, literal `paperBq` in the remaining tail
    ($K > M$, $q > 1458$, $k > 96$) is not established by the paper's $L$-mixing integral proof;
    the unrestricted `repairedBq` theorems (`theorem_main*`, `thm_highProb*`,
    `cor_subGaussianMoments*`) hold across all $M, K \ge 1$, $k \ge 4$, and $q \ge 1$.

### 4. Moment Order and Welch Lag Weight in Proposition 2

- **Location**: `main.tex:430-446` (`arXiv:2410.02951v2`), specifically `main.tex:436-443`.
- **Revision `v1` → `v2`**: `v2` removed the superfluous factor of $2$ in front of $M_q(\mathbf{y})$,
  which `Bias.lean` matches (`prop_bias_bartlett`, `prop_bias_welch`, `prop_bias`). Two issues remain
  in literal `main.tex:436-443`:
- **Discrepancy (a) — Omitted conditions $k \ge 1$ and $q \ge 2$**:
  Literal `prop:bias` writes $M_q(\mathbf{y})$ without requiring $q \ge 2$ (or fixing $M_2(\mathbf{y})$),
  and leaves $k \ge 1$ implicit ($k = 0$ gives $\hat{\Phi}_0 = 0$). Since the proof bounds
  $\|R[d]\|_2 \le M_2(\mathbf{y})\gamma_2(|d|, \mathbf{y})$ (`main.tex:878`), substituting
  $M_q(\mathbf{y})$ requires $M_2(\mathbf{y}) \le M_q(\mathbf{y})$, i.e., $q \ge 2$.
  - *Formal disproof*: `Papers.arxiv_2410_02951.not_prop_bias_bartlett_q1`
    (`Papers/arxiv_2410_02951/ErrataEstimatorCounterexamples.lean`) constructs a bounded MA(1)
    process on $\mathbb{Z} \to \mathrm{Fin}\,200$ ($M = k = 1$, $q = 1$, $s = 0$) where the bias is
    $2$ while the literal `v2` right-hand side is $\le 2/5$.
- **Discrepancy (b) — Missing `1 -` in the Welch lag weight**:
  Literal `main.tex:442` writes $\sum_{i=|d|}^{M-1} \frac{v_{i-|d|} v_i}{\|v\|_2^2}$ in place of
  $1 - \sum_{i=|d|}^{M-1} \frac{v_{i-|d|} v_i}{\|v\|_2^2}$. The literal inner product can be
  strictly negative for sign-alternating windows $v$, making the right-hand side strictly negative
  when $|d| \ge M$ mixing terms vanish.
  - *Formal disproof*: `Papers.arxiv_2410_02951.not_prop_bias_welch_literal`
    (`Papers/arxiv_2410_02951/ErrataEstimatorCounterexamples.lean`) disproves the literal `v2` Welch
    bias bound even at $q = 2$ ($M = K = 4$, $k = 1$, $s = 0$, $v = [1, -1, 1, -1]$ on a lag-1
    Rademacher MA process), yielding $\mathrm{RHS} = -1/2 < 0 \le \mathrm{LHS}$.
- **Sharp repair**: `Papers/arxiv_2410_02951/Bias.lean` proves the sharp $M_2(\mathbf{y})$ Welch
  bound `prop_bias_welch_sharp` (using $1 - \mathrm{welchLagWeight}\,v\,|d| \ge 0$), the $q \ge 2$
  Bartlett bound `prop_bias_bartlett` ($1 \le M$, $1 \le k$, $2 \le q$), the repaired Welch bound
  `prop_bias_welch`, and the combined theorem `prop_bias`.

### 5. Minor Source Notation Notes

- At `main.tex:469`, the conjugate-exponent relation reads
  $\frac{1}{p} + \frac{1}{q}$ with `= 1` omitted; formalized with `(hpq : p⁻¹ + q⁻¹ = 1)` in
  `lem_innerProd_sharp` and `lem_innerProd` (`LMixingCalculus.lean`).
- At `main.tex:487`, the mixing integral is written $\Gamma_{2m}(\mathbf{u})$
  without the $L$-norm subscript (corresponding to `contMixingSum μ ℱplus u (2 * m)`), and at
  `main.tex:500` $\alpha_t$ stands for $f_t$.
- `lem_innerProd_sharp` (`LMixingCalculus.lean`) and `lem_integral_sharp` (`LMixingIntegral.lean`)
  also prove tighter constants (removing a superfluous factor of $2$ and $\sqrt{2}$ respectively)
  alongside the paper's constant versions `lem_innerProd` and `lem_integral`.
