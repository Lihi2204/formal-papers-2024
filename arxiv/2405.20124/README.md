# Distributionally Robust Covariance Shrinkage Estimators (`arXiv:2405.20124v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of Man-Chung Yue, Yves Rychener, Daniel Kuhn, and Viet Anh Nguyen, *A Geometric Unification of Distributionally Robust Covariance Estimators: Shrinking the Spectrum by Inflating the Ambiguity Set* (`arXiv:2405.20124v3`), formalized inside `namespace Papers.arxiv_2405_20124` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source & Attribution

- **Title**: *A Geometric Unification of Distributionally Robust Covariance Estimators: Shrinking the Spectrum by Inflating the Ambiguity Set*
- **Author(s)**: Man-Chung Yue, Yves Rychener, Daniel Kuhn, Viet Anh Nguyen
- **Copyright**: Copyright © 2025 Man-Chung Yue, Yves Rychener, Daniel Kuhn, Viet Anh Nguyen (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2405.20124 (`arXiv:2405.20124v3`); arXiv stat.ML (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) section are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Verification Summary

- All theoretical definitions, structural assumptions, intermediate lemmas, propositions, theorems, corollaries, and counterexamples across Sections 1–4 and Appendices A–E of `arXiv:2405.20124v3` (including the problem-equivalence diagram in Figure 1) are formalized and proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- Six typographical and statement discrepancies identified in `arXiv:2405.20124v3` are verified with explicit counterexamples under standard Lean axioms and cleanly repaired to preserve all downstream results; see [Formalization Notes](#formalization-notes).
- Section 5 (*Numerical Experiments*, `main.tex:606-757`, Figures 2–7 and Table 4) reports empirical sensitivity plots, synthetic Frobenius risk plots, Fama–French portfolio backtests, and UCI LDA/QDA accuracy benchmarks accompanied by external simulation code, carrying no mathematical theorem obligations.

## Module Map

### Umbrella Module

- `Papers/arxiv_2405_20124.lean` (`Papers.arxiv_2405_20124`): imports and re-exports all 15 paper modules below.

### `Papers/arxiv_2405_20124/` Modules

- **`Core.lean`**: matrix norms (`frobNormSq`), ordered spectrum (`eigAsc`), condition number (`condNumber`), ambiguity sets (`UncertaintySet`), primal/dual minimax and minimum-Frobenius matrix/vector formulations (`IsPrimalOpt`, `IsDualOpt`, `IsMatOpt`, `IsVecOpt`), minimax equivalence (`prop_exist_i`, `prop_exist_ii`, `prop_exist`), assumptions (`MinimaxProp`, `SpectralDivergence`, `InputRegularity`, `GeneratorConvexSmooth`, `GeneratorDiffIneq`), and non-degenerate $2 \times 2$ witnesses (`exists_core_witness_fin_two`).
- **`Divergences.lean`**: the seven covariance divergences of Table 1 and scalar generators of Table 2 (`DivergenceKind`, `matrixDiv`, `genDiv`), diagonal spectrality (`matrixDiv_diagonal`), orthogonal equivariance (`matrixDiv_conj_orthogonal`), continuity (`continuousOn_genDiv`), non-negativity, and identity of indiscernibles (`matrixDiv_nonneg`, `matrixDiv_eq_zero_iff`).
- **`Rearrangement.lean`**: orthogonal trace rearrangement and jump-alignment equality (`trace_orthogonal_diag_rearrangement`, `IsRearrangementAligned`, `rearrange_eq_imp_comm`, `isRearrangementAligned_iff_eq_of_strictMono_right`), Table 3 generator decompositions (`genDiv_eq_rearrange_table`), the Appendix E rearrangement proposition (`prop_rearrange`), `spectralDivergence_matrixDiv`, and dimension-2/3 counterexamples (`counterexample_literal_rearrangement_fin_two`, `counterexample_pairwise_rearrangement_fin_three`).
- **`MasterTheorem.lean`**: matrix-to-vector equivalence (`prop_vec_equivalence`), upper bound and subgradient lemmas (`lem_opt_vector_sol_upper_bound`, `lem_negative_subgradient`), eigenvalue shrinkage map `eigenvalueMap` (Section 3.2 and Lemma 7, `lem_a`), dual root existence (`lem_F_root`), vector/matrix reconstruction (`prop_opt_sol_existence`, `prop_opt_vec_solution`, `prop_gamma_reconstruction`), and Theorem 1 (formal) (`thm_general_CSE`, `existsUnique_general_CSE`).
- **`EstimatorProperties.lean`**: regularity and boundary limits of the dual equation (`prop_nonlinear_equation_gamma_opt`), monotonicity of $\gamma^\star(\varepsilon)$ (`lem_gamma_star`), eigenvalue shrinkage and Loewner order $0 \preceq X^\star \preceq \widehat{\Sigma}$ (`prop_eigen_decreasing`), generalized monotonicity of `eigenvalueMap` (`lem_cond_decrease`), condition number reduction (`prop_condition`), and strong consistency (`prop_consistency`).
- **`MinimaxQuasiconvexity.lean`**: Euclidean quasiconvexity on $\mathbb{S}_+^p$ (`IsQuasiconvexPSD`) and $3 \times 3$ non-quasiconvexity counterexamples for the Fisher–Rao (`example_not_quasiconvex_fisherRao`) and inverse Stein (`example_not_quasiconvex_inverseStein`) uncertainty sets.
- **`MinimaxGeometry.lean`**: Hadamard space identifications (`exam_Euclidean_Hadamard`, `exam_PD_Hadamard`, `rmk_manifold_topology`), geodesic convexity of sublevel sets and matrix functionals (`prop_level_set_geodesic_convex`, `lem_FR_compact_g_convex`, `lem_convex_inner`), geodesic Sion minimax (`thm_Sion_manifold`), and compactness/convexity bridges for Table 1 ambiguity sets.
- **`MinimaxVerification.lean`**: verification of `MinimaxProp` (`prop_minimax_assumption`), `GeneratorConvexSmooth` (`generatorConvexSmooth_genDiv`), `GeneratorDiffIneq` (`generatorDiffIneq_genDiv`), and Theorem 2 (`thm_verification`) for all seven divergences.
- **`FiniteSampleConcentration.lean`**: zero-mean and tail-vector properties of sub-Gaussian random vectors and operator-norm concentration (`lem_operator_norm_tail`, `lem_operator_norm_tail_secondMoment`).
- **`FiniteSampleBounds.lean`**: Weyl eigenvalue bounds, inverse stability, deterministic perturbation bounds for all seven divergences (`divBoundCoeff`, `matrixDiv_le_divBoundCoeff_mul_spectralNorm`), repaired Bures–Wasserstein bound (`bures_wasserstein_le`), and Appendix C counterexample (`erratum_wasserstein_bures_step_counterexample`).
- **`FiniteSample.lean`**: sample-size threshold `nMin`, minimal ambiguity radius `epsMin`, asymptotic scaling rates (`nMin_le`, `epsMin_le`), and finite-sample coverage guarantees (`prop_finite_sample_guarantees`, `prop_finite_sample_guarantees_secondMoment`).
- **`GaussianKLWasserstein.lean`**: measure-theoretic DRO equivalence (`droObj_eq_primalObj`, `isDroOpt_iff_isPrimalOpt`, `nominal_cse_unique_opt`), Gaussian KL identity (`lem_KL_Gauss`), KL asymmetry witness (`kl_asymmetry_example`), Definition 1 erratum counterexample (`erratum_def_KL_integral_measure_counterexample`), and Gaussian 2-Wasserstein identity (`lem_WS_Gauss`).
- **`GaussianFisherRao.lean`**: Gaussian Fisher information Riemannian metric (`fisherInfoGaussian`), identification with half the affine-invariant trace metric (`fisherInfoGaussian_eq_half_traceMetric`), geodesic curve length distance (`fisherRaoDist`, `fisherRaoDist_eq_inv_sqrt_two_mul_dist`), and Atkinson–Mitchell identity (`lem_FR_Gauss`).
- **`EstimatorZooTable.lean`**: closed-form Table 2 eigenvalue shrinkage maps (`klEigMap`, `wassEigMap`, `frEigMap`, `invSteinEigMap`, `symmSteinEigMap`, `quadEigMap`, `weightedQuadEigMap`, `tableAEigMap`), identification with `eigenvalueMap`, and Table 2 counterexamples (`erratum_table_a_quadratic_counterexample`, `erratum_table_a_symmStein_counterexample`).
- **`EstimatorZoo.lean`**: unconditional Table 2 and Theorem 1 (informal and structured) instantiations (`thm_general_CSE_structured`, `thm_general_CSE_informal`), explicit KL, Wasserstein, and Fisher–Rao estimator corollaries (`thm_KL`, `thm_Wass`, `thm_FR`), Wasserstein zero-estimator boundary case (`wasserstein_trivial_zero_of_ge_trace`), and proof-line typo witness (`erratum_fr_gamma_bound_proof_counterexample`).

### Reusable Library Foundations (`PaperLib/`)

- `PaperLib/Geometry/Riemannian/PositiveDefiniteGeometry.lean`: Exponential Metric Increasing (EMI) inequality, Bruhat–Tits midpoint semiparallelogram inequality, `CAT(0)` bicombing identification (`catZeroGeodesic_eq_geodesic`) on `Matrix.PosDefMatrix n`, and geodesic convexity/linearity of $\mathrm{Tr}(XQ)$, $\mathrm{Tr}(XQ^{-1})$, and $\log \det Q$.
- `PaperLib/Optimization/Minimax/GeodesicSion.lean`: geodesic convexity and quasiconvexity on pseudometric spaces, `CAT(0)` bicombing characterizations, equivalence with Euclidean convexity on real inner product spaces, and Sion's minimax theorem on geodesic spaces (`Optimization.minimax_sInf_sSup_of_geodesicQuasiconvexOn_compact_right`).

## Formalization Notes

Formal record of typographical and statement discrepancies identified in Man-Chung Yue, Yves Rychener, Daniel Kuhn, and Viet Anh Nguyen, *A Geometric Unification of Distributionally Robust Covariance Estimators: Shrinking the Spectrum by Inflating the Ambiguity Set* (`arXiv:2405.20124v3`), together with their Lean 4 counterexamples (proved under standard Lean axioms) and repairs inside `namespace Papers.arxiv_2405_20124`.

---

### 1. Rearrangement Equality Characterization (Assumption 2(c) and Appendix E Rearrangement Proposition)

- **Location**: `main.tex:218`, `main.tex:1544`, `main.tex:1600` (`arXiv:2405.20124v3`).
- **Printed claim**: The equality case of the rearrangement inequality $D(V \mathrm{Diag}(x^\uparrow) V^\top, \mathrm{Diag}(y^\uparrow)) \ge D(\mathrm{Diag}(x^\uparrow), \mathrm{Diag}(y^\uparrow))$ (when the left-hand side is finite) is stated to hold if and only if $\mathrm{Diag}(x^\uparrow) = V \mathrm{Diag}(x^\uparrow) V^\top$.
- **Discrepancy**: When $y^\uparrow$ has repeated eigenvalues, any orthogonal matrix $V$ acting non-trivially within a constant eigenspace block of $\mathrm{Diag}(y^\uparrow)$ commutes with $\mathrm{Diag}(y^\uparrow)$, so $D(V \mathrm{Diag}(x^\uparrow) V^\top, \mathrm{Diag}(y^\uparrow)) = D(\mathrm{Diag}(x^\uparrow), \mathrm{Diag}(y^\uparrow))$ holds by orthogonal equivariance even when $V \mathrm{Diag}(x^\uparrow) V^\top \neq \mathrm{Diag}(x^\uparrow)$.
- **Formal counterexample**: `Papers.arxiv_2405_20124.counterexample_literal_rearrangement_fin_two` in `Rearrangement.lean` refutes `LiteralRearrangementEquality` for all seven divergences of Table 1 on $p = 2$, $x = (1, 2)$, $y = (1, 1)$, and the coordinate-swap orthogonal matrix $V$. In dimension $p = 3$, `counterexample_pairwise_rearrangement_fin_three` further shows that a blockwise condition requiring $x_i = x_j \lor y_i = y_j$ whenever $V_{ij} \neq 0$ is strictly stronger than equality.
- **Repair**: `SpectralDivergence` uses `IsRearrangementAligned x y V` (vanishing off-diagonal weights across matching jump intervals of $x$ and $y$), which is necessary and sufficient for equality across all seven divergences (`prop_rearrange`), implies commutativity `Commute (V * Matrix.diagonal x * Vᵀ) (Matrix.diagonal y)` (`rearrange_eq_imp_comm`), and reduces to $\mathrm{Diag}(x) = V \mathrm{Diag}(x) V^\top$ whenever $y$ is strictly increasing (`isRearrangementAligned_iff_eq_of_strictMono_right`).
- **Minor proof typo (`main.tex:1591`)**: In the display of Appendix E, the left factor inside $\lambda_i(\cdots)$ writes $\mathrm{Diag}(\sqrt{y}^\uparrow)$ without applying $g_2$, whereas the rearrangement-form display in Appendix E (`main.tex:1555`) and Table 3 (`main.tex:1561-1579`) apply $g_2$ symmetrically on both sides; `genDiv_eq_rearrange_table` and `prop_rearrange` establish the exact Table 3 identity.

---

### 2. KL Divergence Integrating Measure (Definition 1) and Asymmetry Values

- **Location**: `main.tex:452` (Definition 1) and `main.tex:461` (`arXiv:2405.20124v3`).
- **Printed statements**:
  1. Definition 1 writes $\mathrm{KL}(\mathbb{P}_1 \| \mathbb{P}_2) = \int_{\mathbb{R}^p} \log\left(\frac{\mathrm{d}\mathbb{P}_1}{\mathrm{d}\mathbb{P}_2}(x)\right) \mathrm{d}\mathbb{P}_2(x)$ (integrating against $\mathbb{P}_2$ instead of $\mathbb{P}_1$).
  2. `main.tex:461` states $D_{\mathrm{KL}}(\Sigma, 2\Sigma) = \frac{p}{2}(1 - \log 2) \approx 0.15 p$ and $D_{\mathrm{KL}}(2\Sigma, \Sigma) = \frac{p}{2}(\log 2 - \frac{1}{2}) \approx 0.1 p$ (exchanging the two directions).
- **Discrepancy**: Integrating $\log(\mathrm{d}\mathbb{P}_1/\mathrm{d}\mathbb{P}_2)$ against $\mathbb{P}_2$ equals $-\mathrm{KL}(\mathbb{P}_2 \| \mathbb{P}_1) < 0$ for distinct distributions, and the directional evaluations at $(\Sigma, 2\Sigma)$ and $(2\Sigma, \Sigma)$ in `main.tex:461` are swapped relative to Table 1 (`main.tex:160`) and Lemma 2.
- **Formal counterexample & repair**: `Papers.arxiv_2405_20124.erratum_def_KL_integral_measure_counterexample` and `Papers.arxiv_2405_20124.kl_asymmetry_example` in `GaussianKLWasserstein.lean` witness both points on $p = 1$, $\Sigma_1 = I_1$, $\Sigma_2 = 2 I_1$ (and for arbitrary $p > 0$, $\Sigma \in \mathbb{S}_{++}^p$), while `lem_KL_Gauss` establishes the identity with Mathlib's `InformationTheory.klDiv` integrating against $\mathbb{P}_1$.

---

### 3. Table 2 Closed-Form Eigenvalue Maps

- **Location**: `main.tex:592` (Symmetrized Stein) and `main.tex:596` (Quadratic), `arXiv:2405.20124v3`.
- **Printed formulas**:
  1. For Quadratic / Squared Frobenius (`main.tex:596`), Table 2 prints $s(\gamma, b) = \frac{b}{\gamma + b}$.
  2. For Symmetrized Stein / Jeffreys (`main.tex:592`), Table 2 prints a Cardano expression omitting the cube-root exponents $(\cdot)^{1/3}$ on the two radical terms, writing radicand $3(108(\gamma^2 b^8 - 3(\gamma b)^4))$ instead of $3(108 \gamma^2 b^8 - \gamma^4 b^4)$, and omitting the trigonometric branch when $\gamma^2 > 108 b^4$.
- **Formal counterexamples**:
  - `Papers.arxiv_2405_20124.erratum_table_a_quadratic_counterexample` in `EstimatorZooTable.lean` shows that at $\gamma = 1, b = 2$, the unique solution of $2a + \gamma \partial_a d(a, b) = 0$ in $(0, 2)$ is $a = 1$, whereas $b / (\gamma + b) = 2 / 3$ violates both equality and the first-order condition.
  - `Papers.arxiv_2405_20124.erratum_table_a_symmStein_counterexample` in `EstimatorZooTable.lean` shows that at $\gamma = 1, b = 1$, the printed radicand evaluates to $-648 < 0$, and the formula without cube-root exponents exceeds $b = 1$ under both radicand readings.
- **Repair**: `quadEigMap γ b = γ * b / (γ + 1)` and `symmSteinEigMap` (with exact depressed-cubic Cardano and trigonometric branches) in `EstimatorZooTable.lean` match `eigenvalueMap (genDiv k)` unconditionally (`eigenvalueMap_genDiv_eq_tableAEigMap`).

---

### 4. Appendix C Wasserstein–Bures Perturbation Bound (Proposition 8)

- **Location**: `main.tex:1254` and `main.tex:1272-1274` (`arXiv:2405.20124v3`).
- **Printed inequality**: In the proof of Proposition 8, `main.tex:1254` writes
  $$D_{\mathrm{W}}(\Sigma_0, \widehat{\Sigma}_n) \le \frac{1}{(\widehat{x}_{1,n} + x_1)^2} \|\Sigma_0 - \widehat{\Sigma}_n\|_{\mathrm{F}}^2 \le \frac{4p}{9 x_1^2} \|\Sigma_0 - \widehat{\Sigma}_n\|^2$$
  and propagates prefactor $c = 4p / (9 x_1^2)$ to `main.tex:1272-1274`.
- **Discrepancy**: Comparing matrix square roots gives denominator $(\sqrt{\widehat{x}_{1,n}} + \sqrt{x_1})^2$ rather than $(\widehat{x}_{1,n} + x_1)^2$, which yields prefactor $4p / (9 x_1)$ rather than $4p / (9 x_1^2)$ under $\widehat{x}_{1,n} \ge x_1 / 2$.
- **Formal counterexample & repair**: `Papers.arxiv_2405_20124.erratum_wasserstein_bures_step_counterexample` in `FiniteSampleBounds.lean` refutes the printed $(\widehat{x}_{1,n} + x_1)^2$ inequality on $p = 1$, $A = 100 I_1$, $B = 81 I_1$ (where $81 \ge 50$ and $D_{\mathrm{W}}(A, B) = 1 > 361 / 181^2$). The repaired inequality `bures_wasserstein_le` and prefactor `4p / (9 \lambda_1)` (`matrixDiv_wasserstein_le_spectralNorm`) preserve `prop_finite_sample_guarantees` and its $O(p n^{-1/2}(p + \log \eta^{-1})^{1/2})$ scaling in `FiniteSample.lean`.

---

### 5. Proof of Corollary 3 Upper Bound on $\gamma^\star$

- **Location**: `main.tex:1689` (`arXiv:2405.20124v3`).
- **Printed inequality**: At the end of Appendix E, `main.tex:1689` writes $\gamma^\star \le \sqrt{\sum_{i=1}^p \widehat{x}_i^4 / \varepsilon} \le \|\widehat{\Sigma}\|_{\mathrm{F}}^2 \sqrt{\varepsilon} = \gamma_{\mathrm{FR}}$, multiplying by $\sqrt{\varepsilon}$ instead of dividing by $\sqrt{\varepsilon}$ as stated correctly in Corollary 3 (`main.tex:568`, $\gamma_{\mathrm{FR}} = \|\widehat{\Sigma}\|_{\mathrm{F}}^2 / \sqrt{\varepsilon}$).
- **Formal counterexample & repair**: `Papers.arxiv_2405_20124.erratum_fr_gamma_bound_proof_counterexample` in `EstimatorZoo.lean` exhibits $p = 1$, $\widehat{\Sigma} = I_1$, $\varepsilon = 1/4$, where $\gamma^\star = 2/e > 1/2 = \|\widehat{\Sigma}\|_{\mathrm{F}}^2 \sqrt{\varepsilon}$ while $\gamma^\star \le 2 = \|\widehat{\Sigma}\|_{\mathrm{F}}^2 / \sqrt{\varepsilon}$, and `thm_FR` proves the correct statement bound from `main.tex:568`.

---

### 6. Numerical Values in Example 2 (Appendix D.1)

- **Location**: `main.tex:1403-1406` (`arXiv:2405.20124v3`).
- **Printed values**: Example 2 (Appendix D.1) reports $D_{\mathrm{IS}}(\Sigma_1, I_3) = 4.0427$, $D_{\mathrm{IS}}(\Sigma_2, I_3) = 4.3020$, and $D_{\mathrm{IS}}(\frac{1}{2}\Sigma_1 + \frac{1}{2}\Sigma_2, I_3) = 4.3262$.
- **Discrepancy**: Those numbers omit the leading factor $\frac{1}{2}$ in Table 1 (`main.tex:163`), evaluating $2 D_{\mathrm{IS}}$ instead of $D_{\mathrm{IS}}$ ($\approx 2.0213, 2.1510, 2.1631$). The strict violation of quasiconvexity holds equally with the true factor $\frac{1}{2}$.
- **Formal verification**: `Papers.arxiv_2405_20124.example_not_quasiconvex_inverseStein` in `MinimaxQuasiconvexity.lean` proves that `matrixDiv .inverseStein · Shat` strictly fails quasiconvexity on the same matrices $\Sigma_1, \Sigma_2$ for every $\widehat{\Sigma} \in \mathbb{S}_{++}^3$.
