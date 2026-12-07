# InfoMat: A Tool for the Analysis and Visualization Sequential Information Transfer

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Source & Attribution

- **Title**: *InfoMat: A Tool for the Analysis and Visualization Sequential Information Transfer*
- **Author(s)**: Dor Tsur, Haim Permuter
- **Copyright**: Copyright © 2024 Dor Tsur, Haim Permuter (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.16463 (`arXiv:2405.16463v1`); arXiv cs.IT (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Verification Scope

This directory contains a complete, `sorry`-free Lean 4 formalization of the mathematical definitions, matrix decompositions, information conservation laws, closed-form Gaussian formulas, Wishart/Bartlett estimator guarantees, conditional mutual information invariance results, and mutual-information vs. Gaussian-mutual-information gap bounds from `arXiv:2405.16463v1` (`ISIT.tex`).

All declarations reside in `namespace Papers.arxiv_2405_16463` and are proved unconditionally under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`). Three mathematical discrepancies in `arXiv:2405.16463v1` (in the statements of Propositions 1 and 3 and in the intermediate KL-difference step of Appendix E) are documented in [Formalization Notes](#formalization-notes), proved false by compiling `Bool`-valued counterexamples, and repaired with exact identities. Empirical heatmap visualizations, neural-network training benchmarks (`Figs/*`), and software simulations in Section 5 are non-theorem experimental illustrations outside the formal mathematical scope, while the structural properties proved in Section 5 (diagonal InfoMat under cross-time independence and invariance under coordinatewise diffeomorphisms/homeomorphisms) are formalized.

## Module Structure

- [`Papers/arxiv_2405_16463/Defs.lean`](Papers/arxiv_2405_16463/Defs.lean): Causal prefix (`seqPrefix`), sliding history window (`seqWindow`), the $m \times m$ Information Matrix (`infoMat`, `infoMatReal`), Massey's directed information (`directedInfo`), $k$-step delayed directed information (`delayedDirectedInfo`), Schreiber's transfer entropy (`transferEntropy`), and Amblard–Michel's instantaneous information (`instantaneousInfo`).
- [`Papers/arxiv_2405_16463/ConservationLaws.lean`](Papers/arxiv_2405_16463/ConservationLaws.lean): Transpose symmetry (`infoMat_transpose`), chain-rule decomposition of $I(X^m; Y^m)$ (`mutualInfoRV_seqPrefix_eq_sum_infoMat`), upper-triangular matrix characterizations (`directedInfo_eq_sum_upperTri_infoMat`, `delayedDirectedInfo_eq_sum_shiftedUpperTri_infoMat`), Massey's conservation law (`massey_conservation`), Amblard–Michel's conservation law (`amblard_michel_conservation`), Proposition 1 (`delayedDirectedInfo_one_eq_sum_transferEntropy`, `delayedDirectedInfo_eq_sum_shifted_cmi`, `counterexample_prop_di_via_te`), Proposition 2 (`te_conservation`), and Proposition 3 (`delayedDirectedInfo_chain_rule`, `directedInfo_eq_instantaneousInfo_add_delayedDirectedInfo_one`, `counterexample_prop_di_chain_rule`).
- [`Papers/arxiv_2405_16463/GaussianInfoMat.lean`](Papers/arxiv_2405_16463/GaussianInfoMat.lean): Lemma 1 (`condMutualInfoRVReal_infoMat_eq_shannonEntropy`, `gaussianCondMutualInfo_eq_diffEntropy_comb`, `gaussianInfoMatEntry_eq_diffEntropy_comb`, `gaussianInfoMatEntry_eq_gaussianCondMutualInfo`, `infoMat_eq_ofReal_gaussianInfoMat`) and Algorithm 1 (`sampleJointCovMatrix`, `blockPartitionX`, `blockPartitionY`, `gaussianInfoMatEstimator`, `gaussianInfoMatEstimatorFromSeq`, `tendsto_gaussianInfoMatEstimator_ae`).
- [`Papers/arxiv_2405_16463/EstimatorGuarantees.lean`](Papers/arxiv_2405_16463/EstimatorGuarantees.lean): Proposition 4 (`integral_log_chiSquaredMeasure`, `variance_log_chiSquaredMeasure`, `log_chiSquared_bias_and_variance_le`, `sampleCov_log_det_bias_and_variance_le`, `abs_expectation_gaussianInfoMatEstimator_sub_le`, `tendsto_expectation_gaussianInfoMatEstimator`, `variance_gaussianInfoMatEstimator_le`, `isBigO_variance_gaussianInfoMatEstimator`, `isBigO_variance_gaussianInfoMatEstimatorFromSeq`).
- [`Papers/arxiv_2405_16463/NeuralAndGap.lean`](Papers/arxiv_2405_16463/NeuralAndGap.lean): Proposition 5 (`condMutualInfoRV_pair_cond_eq`, `condMutualInfoRV_comp_fiberwiseEquiv`, `condMutualInfoRV_comp_fiberwiseHomeomorph`, `condMutualInfoRV_comp_homeomorph`), Sections 5.1–5.2 structural and nonlinear invariance (`infoMat_offDiag_eq_zero_of_iIndepFun`, `infoMat_eq_diagonal_of_iIndepFun`, `infoMat_comp_coordEquiv`, `infoMat_comp_cubic`, `infoMat_comp_logPos_cubic`), and Appendix E MI–Gaussian MI gap decomposition, conditional KL identity, sharp half-TV bounds, and counterexample (`mutualInfo_sub_gaussian_eq_klDiv_sub`, `condMutualInfo_gaussian_gap_integral_decomposition`, `condMutualInfo_sub_kernel_eq_condKL_sub`, `condMutualInfo_gaussian_gap_three_term_decomposition`, `condMutualInfo_gaussian_gap_tv_bound`, `condMutualInfo_gaussian_gap_half_tv_bound`, `condMutualInfo_gaussian_gap_density_half_tv_bound`, `abs_toReal_condMutualInfoRV_sub_le_tvDist`, `abs_toReal_condMutualInfoRV_sub_le_half_tvDist`, `abs_toReal_condMutualInfoRV_sub_le_condKL_add_half_tvDist`, `counterexample_klDiv_sub_ne_klDiv_add`).

## Source Correspondence

| Source Reference (`ISIT.tex`, `arXiv:2405.16463v1`) | Lean 4 Declaration(s) |
| :--- | :--- |
| Section 1, Eq. (1) (`ISIT.tex:125-127`) | `directedInfo` |
| Section 1, Eq. (2) (`ISIT.tex:133-135`) | `transferEntropy` |
| Section 2, Eq. (3) (`ISIT.tex:157-164`) | `infoMat`, `infoMatReal`, `infoMat_transpose`, `mutualInfoRV_seqPrefix_eq_sum_infoMat` |
| Section 2.1, Eq. (4) (`ISIT.tex:171-180`) | `directedInfo_eq_sum_upperTri_infoMat` |
| Section 2.1, Eqs. (5)–(6) (`ISIT.tex:182-196`) | `delayedDirectedInfo`, `delayedDirectedInfo_eq_sum_shiftedUpperTri_infoMat`, `massey_conservation` |
| Section 2.1, Eqs. (7)–(8) (`ISIT.tex:198-213`) | `instantaneousInfo`, `amblard_michel_conservation` |
| Proposition 1 (`ISIT.tex:220-247`) | `delayedDirectedInfo_one_eq_sum_transferEntropy`, `delayedDirectedInfo_eq_sum_shifted_cmi`, `counterexample_prop_di_via_te` |
| Proposition 2, Appendix A (`ISIT.tex:251-255`, `681-700`) | `te_conservation` |
| Proposition 3, Appendix B (`ISIT.tex:256-261`, `702-708`) | `delayedDirectedInfo_chain_rule`, `directedInfo_eq_instantaneousInfo_add_delayedDirectedInfo_one`, `counterexample_prop_di_chain_rule` |
| Lemma 1, Eqs. (9)–(10), Appendix D (`ISIT.tex:298-311`, `742-755`) | `condMutualInfoRVReal_infoMat_eq_shannonEntropy`, `gaussianCondMutualInfo_eq_diffEntropy_comb`, `gaussianInfoMatEntry_eq_diffEntropy_comb`, `gaussianInfoMat`, `gaussianInfoMatEntry_eq_gaussianCondMutualInfo`, `infoMat_eq_ofReal_gaussianInfoMat` |
| Algorithm 1 (`ISIT.tex:313-339`) | `sampleJointCovMatrix`, `blockPartitionX`, `blockPartitionY`, `gaussianInfoMatEstimator`, `gaussianInfoMatEstimatorFromSeq`, `tendsto_gaussianInfoMatEstimator_ae` |
| Proposition 4, Appendix C (`ISIT.tex:352-360`, `714-739`) | `abs_expectation_gaussianInfoMatEstimator_sub_le`, `tendsto_expectation_gaussianInfoMatEstimator`, `variance_gaussianInfoMatEstimator_le`, `isBigO_variance_gaussianInfoMatEstimator`, `isBigO_variance_gaussianInfoMatEstimatorFromSeq` |
| Proposition 5, Eq. (12) (`ISIT.tex:406-411`) | `condMutualInfoRV_pair_cond_eq`, `condMutualInfoRV_comp_fiberwiseEquiv`, `condMutualInfoRV_comp_fiberwiseHomeomorph`, `condMutualInfoRV_comp_homeomorph` |
| Sections 5.1–5.2 (`ISIT.tex:460-490`) | `infoMat_offDiag_eq_zero_of_iIndepFun`, `infoMat_eq_diagonal_of_iIndepFun`, `infoMat_comp_coordEquiv`, `infoMat_comp_cubic`, `infoMat_comp_logPos_cubic` |
| Appendix E (`ISIT.tex:757-809`) | `mutualInfo_sub_gaussian_eq_klDiv_sub`, `condMutualInfo_gaussian_gap_integral_decomposition`, `condMutualInfo_sub_kernel_eq_condKL_sub`, `condMutualInfo_gaussian_gap_three_term_decomposition`, `condMutualInfo_gaussian_gap_tv_bound`, `condMutualInfo_gaussian_gap_half_tv_bound`, `condMutualInfo_gaussian_gap_density_tv_bound`, `condMutualInfo_gaussian_gap_density_half_tv_bound`, `abs_toReal_condMutualInfoRV_sub_le_tvDist`, `abs_toReal_condMutualInfoRV_sub_le_half_tvDist`, `abs_toReal_condMutualInfoRV_sub_le_condKL_add_half_tvDist`, `counterexample_klDiv_sub_ne_klDiv_add` |

## Formalization Notes

Reference source: Dor Tsur and Haim Permuter, *"InfoMat: A Tool for the Analysis and Visualization Sequential Information Transfer"*, `arXiv:2405.16463v1` (`ISIT.tex`).

### 1. Proposition 1 (Section 2.2, `ISIT.tex:220-225`)

- **Statement in source**: For $(X^m, Y^m) \sim P_{X^m, Y^m}$ and $1 \le k \le m$,
  $$I(\mathsf{D}^k \circ X^m \to Y^m) = \sum_{i=1}^{m-k} T^{X \to Y}_{i+1}(i, i).$$
- **Discrepancy**: For $k = 1$, $T^{X \to Y}_{i+1}(i, i) = I(X^i; Y_{i+1} \mid Y^i)$ and the identity holds (`delayedDirectedInfo_one_eq_sum_transferEntropy`). For $k \ge 2$, however, the target index $i + 1$ and $Y$-conditioning horizon $Y^i$ are unshifted (so terms for $Y_2, \dots, Y_k$ appear despite $I(X^{r-k}; Y_r \mid Y^{r-1}) = 0$ for $r \le k$), and Schreiber's contiguous-window transfer entropy $T^{X \to Y}_{i+k}(i, i+k-1) = I(X^{i+k-1}_k; Y_{i+k} \mid Y^{i+k-1})$ conditions on recent $X$-symbols $(X_k, \dots, X_{i+k-1})$ rather than the delayed prefix $X^i = (X_0, \dots, X_{i-1})$.
- **Counterexample**: For $m = 3, k = 2$, taking $X_0 = Y_2 \sim \mathrm{Bernoulli}(1/2)$ and $X_1 = X_2 = Y_0 = Y_1 = 0$ gives $I(\mathsf{D}^2 \circ X^3 \to Y^3) = I(X_0; Y_2 \mid Y_0, Y_1) = \log 2$, whereas $\sum_{i=1}^{1} T^{X \to Y}_{i+1}(i, i) = T^{X \to Y}_2(1, 1) = I(X_0; Y_1 \mid Y_0) = 0$. Formalized in `Papers.arxiv_2405_16463.counterexample_prop_di_via_te` (`ConservationLaws.lean`).
- **Corrected identity**: For all $k \in \mathbb{N}$ (in particular $1 \le k \le m$),
  $$I(\mathsf{D}^k \circ X^m \to Y^m) = \sum_{i=0}^{m-k-1} I(X^{i+1}; Y_{i+k} \mid Y^{i+k}),$$
  proved in `Papers.arxiv_2405_16463.delayedDirectedInfo_eq_sum_shifted_cmi` (`ConservationLaws.lean`).

### 2. Proposition 3 (Section 2.2, `ISIT.tex:256-261`)

- **Statement in source**:
  $$I(\mathsf{D}^k \circ X^m \to Y^m) = I(\mathsf{D}^{k+1} \circ X^m \to Y^m) + \sum_{i=1}^m I(X_{i-k}; Y_i \mid Y^{i-1}).$$
- **Discrepancy**: The conditioning in the second sum omits $X^{i-k-1}$. The $k$-th superdiagonal entries of $\mathrm{I}^{X,Y}$ are $\mathrm{I}^{X,Y}_{i-k, i} = I(X_{i-k}; Y_i \mid X^{i-k-1}, Y^{i-1})$ (as shown in the $k = 0$ diagram Eq. (14) at `ISIT.tex:660-678`).
- **Counterexample**: For $m = 2, k = 0$, taking $X_0 = X_1 = Y_1 \sim \mathrm{Bernoulli}(1/2)$ and $Y_0 = 0$ gives $I(\mathsf{D}^0 \circ X^2 \to Y^2) = I(X^2 \to Y^2) = \log 2$, whereas $I(\mathsf{D}^1 \circ X^2 \to Y^2) + \sum_{i=1}^2 I(X_i; Y_i \mid Y^{i-1}) = \log 2 + (0 + \log 2) = 2 \log 2 \ne \log 2$. Formalized in `Papers.arxiv_2405_16463.counterexample_prop_di_chain_rule` (`ConservationLaws.lean`).
- **Corrected identity**: Including $X^{i-k-1}$ in the conditioning yields
  $$I(\mathsf{D}^k \circ X^m \to Y^m) = I(\mathsf{D}^{k+1} \circ X^m \to Y^m) + \sum_{i=k}^{m-1} I(X_{i-k}; Y_i \mid X^{i-k}, Y^i)$$
  (in 0-based indexing), proved in `Papers.arxiv_2405_16463.delayedDirectedInfo_chain_rule` (`ConservationLaws.lean`), with the $k = 0$ special case $I(X^m \to Y^m) = I_{\mathsf{inst}}(X^m, Y^m) + I(\mathsf{D}^1 \circ X^m \to Y^m)$ in `Papers.arxiv_2405_16463.directedInfo_eq_instantaneousInfo_add_delayedDirectedInfo_one`.

### 3. Appendix E (Analysis of the Gap Between MI and Gaussian MI, `ISIT.tex:757-809`)

- **Intermediate Gaussian law and KL-subtraction step (`ISIT.tex:771-799`)**: Applying the Goldfeld–Greenewald–Nuradha–Reeves identity (`ISIT.tex:764-767`) fiberwise to $I(X; Y \mid Z = z) - I(X_G; Y_G \mid Z = z)$ at `ISIT.tex:778-781` requires the fiber Gaussian law $P_{X_G, Y_G \mid Z = z}$ to match the conditional first and second moments of $(X, Y) \mid Z = z$ (which in general differs from the global joint Gaussian conditional law $P_{X_G, Y_G \mid Z_G = z}$). Moreover, `ISIT.tex:795-796` rewrites the difference of conditional KL divergences $\int (D_{\mathrm{KL}}(P_{X_G,Y_G|Z=z} \Vert P_{X_G|Z=z} \otimes P_{Y_G|Z=z}) - D_{\mathrm{KL}}(P_{X_G,Y_G|Z_G=z} \Vert P_{X_G|Z_G=z} \otimes P_{Y_G|Z_G=z}))\,\mathrm{d}P_Z(z)$ as a sum $D_{\mathrm{KL}}(P_{X_G,Y_G|Z} \Vert P_{X_G,Y_G|Z_G} \mid P_Z) + D_{\mathrm{KL}}(P_{X_G|Z}\otimes P_{Y_G|Z} \Vert P_{X_G|Z_G}\otimes P_{Y_G|Z_G} \mid P_Z)$ (invalid even for single measures, refuted in `counterexample_klDiv_sub_ne_klDiv_add`), and `ISIT.tex:797` omits that residual term.
- **Formalization**: `NeuralAndGap.lean` proves:
  1. the conditional KL decomposition `condMutualInfo_sub_kernel_eq_condKL_sub` for any fiberwise moment-matched Gaussian Markov kernel $\kappa_G$ (`ISIT.tex:778-781`),
  2. the exact two-term and three-term integral decompositions `condMutualInfo_gaussian_gap_integral_decomposition` and `condMutualInfo_gaussian_gap_three_term_decomposition` (retaining the explicit mismatch term $\Delta_{\mathrm{match}} = \int (I(\kappa_G(z)) - I(X_G; Y_G \mid Z_G = z))\,\mathrm{d}P_Z(z)$), and
  3. the sharp total-variation bounds `condMutualInfo_gaussian_gap_half_tv_bound`, `condMutualInfo_gaussian_gap_density_half_tv_bound`, `abs_toReal_condMutualInfoRV_sub_le_half_tvDist`, and `abs_toReal_condMutualInfoRV_sub_le_condKL_add_half_tvDist` using $d_{\mathrm{TV}} = \frac{1}{2}\,\mathrm{tvDist}$ (alongside the general finite-measure `tvDist` bounds `condMutualInfo_gaussian_gap_tv_bound` and `abs_toReal_condMutualInfoRV_sub_le_tvDist`).

### 4. Minor Typographic Notes (Silently Corrected in Formal Statements)

- **Appendix C (Proof of Proposition 4, `ISIT.tex:719-721`)**: The digamma bias formula omits a minus sign ($\psi(\frac{n-k+1}{2})\log\frac{n}{2}$ for $\psi(\frac{n-k+1}{2}) - \log\frac{n}{2}$) and writes $\psi(z) \approx \log(z) - \frac{z}{2}$ for $\psi(z) \approx \log(z) - \frac{1}{2z}$.
- **Section 5.1 (`ISIT.tex:463, 466`)**: Writes $Y_{i-k}$ for $Y_{t-k}$ in the AR recursion and $N^Y_t, N^Y_t$ for $N^X_t, N^Y_t$.
- **Appendix E (`ISIT.tex:785, 790, 797, 802`)**: Writes $P_{Z_G|Z_G}$ for $P_{X_G|Z_G}$ and $Z_g$ for $Z_G$.
