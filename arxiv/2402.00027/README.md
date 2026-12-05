# Perspectives on locally weighted ensemble Kalman methods (`arXiv:2402.00027v3`)

Lean 4 formalization of Philipp Wacker, *"Perspectives on locally weighted ensemble Kalman methods"* (`arXiv:2402.00027v3`, compiled from `article_v4.tex`), isolated inside `namespace Papers.arxiv_2402_00027` and verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All sound definitions, lemmas, theorems, and benchmark examples from the paper are formalized faithfully; four claims in `article_v4.tex` (Lemma 4, the missing $\frac{1}{2}$ factor in Lemma 5(3), the unqualified $A_x^{(2)} = 0$ statement in Lemma 6(2), and the missing density-boundedness hypothesis in Definition 1(3) for $d \ge 3$) are refuted by explicit standard-Lean-axiom counterexamples and accompanied by sharp repaired theorems (see [`## Formalization Notes`](#formalization-notes) and [`## Refuted Key Results`](#refuted-key-results)).

## Formalization Notes

This section records mathematical discrepancies, sharp regularity hypotheses, and revision checks between the compiled `v3` LaTeX source (`article_v4.tex`, `arXiv:2402.00027v3`) and the formal theorems and counterexamples verified in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Non-symmetry and non-iterated identity for $D_\kappa^2 A(x)[f, g]$ (Lemma 4)

- **Source location**: `article_v4.tex`, Section 3.1, Lemma 4 (lines 347–415).
- **Source claim**: The lemma states both $D_\kappa^2 A(x)[f, g] = D_\kappa(x \mapsto D_\kappa A(x)[f])[g]$ and equality of the three bilinear forms
  $$M_0(f, g) = \tfrac{1}{2}(D_\kappa^2 A(x)[f, g] + D_\kappa^2 A(x)[g, f]), \quad M_1(f, g) = D_\kappa^2 A(x)[f, g], \quad M_2(f, g) = D_\kappa(z \mapsto D_\kappa A(z)[f])(x)[g]$$
  ($M_1 = M_0 = M_2$), via a proof step that swaps summation indices $(i, j)$ in the inner products without swapping them in $(D_\kappa A(u^{(i)}) - D_\kappa A(\mu^\kappa(x)))[u^{(j)} - \mu^\kappa(x)]$.
- **Mathematical discrepancy**: Expanding $D_\kappa(z \mapsto D_\kappa A(z)[f])(x)[g]$ yields the index-swapped operator $M_2(f, g) = D_\kappa^2 A(x)[g, f]$ rather than $M_1(f, g) = D_\kappa^2 A(x)[f, g]$. For a nonlinear forward map $A$ and spatially varying weights $\kappa$, both $D_\kappa^2 A(x)[f, g] \ne D_\kappa(z \mapsto D_\kappa A(z)[f])(x)[g]$ and $M_1(f, g) \ne M_2(f, g)$, $M_1(f, g) \ne M_0(f, g)$ hold in general.
- **Formalization & counterexample**:
  - `Papers.arxiv_2402_00027.weightedSecondApproxDerivSwap_eq_iterated` proves $M_2(f, g) = D_\kappa(z \mapsto D_\kappa A(z)[f])(x)[g]$ and `Papers.arxiv_2402_00027.weightedSecondApproxDeriv_eq_iterated_comm` proves $D_\kappa^2 A(x)[f, g] = D_\kappa(z \mapsto D_\kappa A(z)[g])(x)[f]$.
  - `Papers.arxiv_2402_00027.weightedSecondApproxDeriv_eq_two_mul_symm_sub_swap` proves $M_1 = 2 M_0 - M_2$.
  - `Papers.arxiv_2402_00027.weightedSecondApproxDeriv_eq_symm_of_eq_swap`, `Papers.arxiv_2402_00027.weightedSecondApproxDeriv_comm_of_eq_swap`, and `Papers.arxiv_2402_00027.weightedSecondApproxDeriv_linear_eq_zero` prove $M_1 = M_0 = M_2$ and symmetry whenever $M_1 = M_2$ (witnessed non-vacuously on continuous linear maps).
  - `Papers.arxiv_2402_00027.exists_weightedSecondApproxDeriv_ne_swap` constructs an explicit four-particle ensemble in $\mathbb{R}^2$ ($u^{(0)} = (1, 1)$, $u^{(1)} = (-1, 1)$, $u^{(2)} = (1, -1)$, $u^{(3)} = (-1, -1)$) with indicator forward map $A(z) = \mathbf{1}_{\{u^{(0)}\}}(z)$ and everywhere-normalized, strictly positive, finite-frame weights $\kappa$ where at $x = (0, 0)$, $f = (1, 1)$, $g = (1, -1)$, we have $M_1(f, g) = \frac{1}{22} \ne 0 = M_2(f, g) = D_\kappa(z \mapsto D_\kappa A(z)[f])(x)[g]$ and $M_0(f, g) = \frac{1}{44}$.

### 2. Factor of $\frac{1}{2}$ in the bias-variance trade-off for $V(\widetilde{A}_x)$ (Lemma 5(3))

- **Source location**: `article_v4.tex`, Section 3.3, Lemma 5 (Properties of the ensemble approximation, item 3, line 472; $V(L)$ at line 465).
- **Source claim**: With $V(L) = \frac{1}{2}\sum_i \kappa^{(i)}(x)\|A(u^{(i)}) - L(u^{(i)})\|^2$, item 3 writes
  $$V(\widetilde{A}_x) = V(A_x) + \|A(\mu^\kappa(x)) - \mu_A^\kappa(x)\|^2.$$
- **Mathematical discrepancy**: Because $V(L)$ carries the leading factor $\frac{1}{2}$ and $\sum_i \kappa^{(i)}(x) = 1$, expanding $\|A(u^{(i)}) - \widetilde{A}_x(u^{(i)})\|^2$ gives a factor of $\frac{1}{2}$ on the squared bias $\|A(\mu^\kappa(x)) - \mu_A^\kappa(x)\|^2$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2402_00027.ensembleLeastSquaresLoss_centeredLinApprox` proves $V(\widetilde{A}_x) = V(A_x) + \frac{1}{2}\|A(\mu^\kappa(x)) - \mu_A^\kappa(x)\|^2$, and `Papers.arxiv_2402_00027.meanFieldLeastSquaresLoss_flat_centeredLinApprox` proves the corresponding mean-field $L^2(\nu)$ identity alongside global optimality and uniqueness (`Papers.arxiv_2402_00027.meanFieldLinApprox_flat_minimizes_leastSquares`, `Papers.arxiv_2402_00027.meanFieldLinApprox_flat_unique_minimizer`).
  - `Papers.arxiv_2402_00027.exists_bias_variance_factor_half_counterexample` exhibits a two-particle ensemble in $\mathbb{R}$ with normalized Gaussian kernel weights (`r = 1`), $A(t) = t^2$, and finite-frame validity at $x = 0$, where $V(\widetilde{A}_0) = \frac{1}{2} \ne 1 = V(A_0) + \|A(\mu^\kappa(0)) - \mu_A^\kappa(0)\|^2$.

### 3. Gaussian bandwidth prefactor $(2\pi)^{-d/2} r^{-d}$ versus $(2\pi r)^{-d/2}$

- **Source location**: `article_v4.tex`, Section 3.3, Lemma 5 (line 460) and Lemma 6 (line 497); Section 2.2, Definition 1(2) (line 142).
- **Source claim**: Lines 460 and 497 write $k_r(x, z) = (2\pi)^{-d/2} r^{-d}\exp(-\|x - z\|^2/(2r))$ while Definition 1(2) requires $\int k_r(x, z)\,dz = C$ independent of $r$ and $x$.
- **Mathematical discrepancy**: Because the exponent uses variance $r$ rather than standard deviation $r$, the unit-mass Gaussian density on $\mathbb{R}^d$ has prefactor $(2\pi r)^{-d/2}$, whereas $(2\pi)^{-d/2} r^{-d}$ integrates to $r^{-d/2}$ (which varies with $r$ for every $d \ge 1$). Normalized weights $\kappa_r(x, z) = k_r(x, z) / \int k_r(x, w)\,d\nu(w)$ cancel any positive $r$-dependent prefactor.
- **Formalization & counterexample**:
  - `Papers.arxiv_2402_00027.normalizedGaussianKernel` uses $(2\pi r)^{-d/2}\exp(-\|x - z\|^2/(2r))$, with `Papers.arxiv_2402_00027.integral_standardGaussian_eq_one` verifying unit mass.
  - `Papers.arxiv_2402_00027.integral_printedGaussianPrefactor_euclidean` proves $\int_{\mathbb{R}^d} (2\pi)^{-d/2} r^{-d}\exp(-\|x - z\|^2/(2r))\,dz = r^{-d/2}$ for $r > 0$, and `Papers.arxiv_2402_00027.not_exists_const_integral_printedGaussianPrefactor` shows no constant independent of $r > 0$ equals this integral when $d \ge 1$.

### 4. Bounded-density hypothesis in Definition 1(3) for dimension $d \ge 3$

- **Source location**: `article_v4.tex`, Section 2.2, Definition 1(3) (line 143).
- **Source claim**: Definition 1(3) requires $\lim_{r \searrow 0} \int \|x - z\|^2 k_r(x, z)\,d\nu(z) = 0$ `"for any fixed absolutely continuous probability measure \nu"`.
- **Mathematical discrepancy**: For $k_r(x, z) = (2\pi r)^{-d/2}\exp(-\|x - z\|^2/(2r))$, $\|x - z\|^2 k_r(x, z)$ scales near $z = x$ like $r^{1 - d/2}$. In dimensions $d \le 2$, this converges to $0$ unconditionally for every finite Borel measure $\nu$. In dimension $d = 3$, however, an unbounded integrable probability density with a singularity at $x$ can balance the $r^{-1/2}$ peak so that the integral does not tend to $0$.
- **Formalization & counterexample**:
  - `Papers.arxiv_2402_00027.tendsto_integral_norm_sq_normalizedGaussianKernel_of_le_two` proves Definition 1(3) for $d \le 2$ and every finite Borel measure $\nu$.
  - `Papers.arxiv_2402_00027.isKernelBandwidthFamily_normalizedGaussianKernel` proves Definition 1(1)–(3) for all $d \ge 1$ over measures with bounded Lebesgue density ($\nu = \rho\,\mathrm{dLeb}$, $0 \le \rho \le M$).
  - `Papers.arxiv_2402_00027.exists_absCont_probMeasure_not_tendsto_secondMoment_dim_three` constructs the absolutely continuous probability measure $\nu = \rho\,\mathrm{dLeb}$ with $\rho(z) = (4\pi)^{-1}\|z\|^{-2}\mathbf{1}_{\{\|z\| \le 1\}}$ on $\mathbb{R}^3$ whose second moment integral converges to $(4\pi)^{-1} \ne 0$ as $r \searrow 0$.

### 5. Pointwise support, continuity, and integrability conditions in Lemma 6(1) ($r \searrow 0$)

- **Source location**: `article_v4.tex`, Section 3.3, Lemma 6 (Properties of the mean field approximation, item 1, lines 496–525; item 1 at line 499).
- **Source claim**: Item 1 states that when $\nu$ is absolutely continuous with respect to Lebesgue measure and $k_r$ is the Gaussian kernel, as $r \searrow 0$, $\underline{\mu}^{\kappa_r}(x) \to x$, $\underline{\mu}_A^{\kappa_r}(x) \to A(x)$, $\underline{D}_{\kappa_r} A(x) \to DA(x)$, and $\underline{\widetilde{A}}_x(\xi) \to A(x) + DA(x)(\xi - x)$, without stating $\rho(x) > 0$, continuity of $\rho$ at $x$, or $A \in L^1(\nu)$.
- **Formalization & counterexamples**:
  - `Papers.arxiv_2402_00027.tendsto_meanFieldFeatureMean_nhdsGT`, `Papers.arxiv_2402_00027.tendsto_meanFieldCenteredLinApprox_nhdsGT`, `Papers.arxiv_2402_00027.tendsto_meanFieldLinApprox_nhdsGT`, and `Papers.arxiv_2402_00027.tendsto_meanFieldCenteredLinApprox_nhdsGT_of_polyGrowth` establish all small-bandwidth limits for $A \in L^1(\nu)$ Fréchet differentiable at $x$ whenever $\rho \ge 0$ is measurable, Lebesgue-integrable, continuous at $x$, and satisfies $\rho(x) > 0$.
  - Sharpness counterexamples: `Papers.arxiv_2402_00027.exists_outside_support_not_tendsto_meanFieldCenteredLinApprox_nhdsGT` ($\rho(x) = 0$), `Papers.arxiv_2402_00027.exists_discontinuous_density_not_tendsto_meanFieldCenteredLinApprox` (discontinuous $\rho$ at $x$), and `Papers.arxiv_2402_00027.not_integrable_gaussianKernel_exp_quartic` ($A \notin L^1(\nu)$, $\nu = \mathcal{N}(0, 1)$, $A(z) = \exp(z_0^4)$).

### 6. Vanishing of $\underline{D}_{\kappa_r}^2 A(x)$ (rather than $\underline{A}_x^{(2)} = 0$) and necessity of $A \in L^2(\nu)$ as $r \to \infty$ (Lemma 6(2))

- **Source location**: `article_v4.tex`, Section 3.3, Lemma 6 (Properties of the mean field approximation, item 2, third bullet at line 504; lines 496–525).
- **Source claim**: Under `When the bandwidth r \to \infty`, the third bullet writes `$A_x^{(2)} = 0$` without specifying moment conditions on $A$.
- **Mathematical discrepancy**:
  1. By definition (`article_v4.tex:452`), $\underline{A}_x^{(2)}(\xi) = \underline{\mu}_A^\kappa(x) + \underline{D}_\kappa A(x)(\xi - \underline{\mu}^\kappa(x)) + \frac{1}{2}\underline{D}_\kappa^2 A(x)[\xi - \underline{\mu}^\kappa(x), \xi - \underline{\mu}^\kappa(x)]$. As $r \to \infty$, $\underline{D}_{\kappa_r}^2 A(x) \to 0$ so $\underline{A}_x^{(2)}(\xi)$ converges to the unweighted OLS affine regression map $\underline{A}_0(\xi)$, rather than $0$.
  2. Finite second moment $A \in L^2(\nu)$ is necessary for $\underline{D}_{\kappa_r}^2 A(x)[f, g] \to 0$.
- **Formalization & counterexamples**:
  - `Papers.arxiv_2402_00027.tendsto_meanFieldSecondApproxDeriv_atTop` and `Papers.arxiv_2402_00027.tendsto_meanFieldQuadApprox_atTop` prove $\underline{D}_{\kappa_r}^2 A(x)[f, g] \to 0$ and $\underline{A}_x^{(2)}(\xi) \to \underline{A}_0(\xi)$ whenever $\operatorname{id}, A \in L^2(\nu)$ and $\underline{C}_{u,u}$ is invertible.
  - `Papers.arxiv_2402_00027.exists_absCont_probMeasure_not_tendsto_meanFieldQuadApprox_atTop_zero` proves $\underline{A}_x^{(2)}(\xi) \to 1 \ne 0$ for $\nu = \mathcal{N}(0, 1)$ and $A(z) = \|z\|^2$ on $\mathbb{R}$.
  - `Papers.arxiv_2402_00027.exists_absCont_probMeasure_not_tendsto_meanFieldSecondApproxDeriv` constructs $\rho(z) = \frac{3}{2}(1 + |z_0|)^{-4}$ and $A(z) = z_0^4$ ($A \notin L^2(\nu)$) with $\underline{D}_{\kappa_r}^2 A(0)[e_0, e_0] \ge \frac{1}{98304} e^{-5} > 0$ for all $r \ge 4$.

### 7. Incomplete display formula in Section 4.4

- **Source location**: `article_v4.tex`, Section 4.4 (Discontinuous optimisation, line 706).
- **Note**: Line 706 truncates the display formula as `$\Phi(x) = \frac{1}{2}\|` after stating $y = \texttt{round}(x)^2 + \varepsilon$ and $y = 4$. Matching Section 1 (line 61) and `discontinuous_0.png`, the quadratic misfit is $\Phi(x) = \frac{1}{2}\|4 - \operatorname{round}(x)^2\|^2$, which vanishes on $(-2.5, -1.5) \cup (1.5, 2.5)$ under every half-integer rounding convention and is strictly positive outside $[-2.5, -1.5] \cup [1.5, 2.5]$ (`discontinuousRoundMisfit_eq_zero_of_mem_Ioo_neg`, `discontinuousRoundMisfit_eq_zero_of_mem_Ioo_pos`, `discontinuousRoundMisfit_pos_of_notMem_Icc`).

## Refuted Key Results

- **Lemma 4 (`article_v4.tex:347-415`, `arXiv:2402.00027v3`)**: refuted by `Papers.arxiv_2402_00027.exists_weightedSecondApproxDeriv_ne_swap` (`M₁ ≠ M₂`, `M₁ ≠ M₀`, and $D_\kappa^2 A(x)[f, g] \ne D_\kappa(z \mapsto D_\kappa A(z)[f])(x)[g]$; conditional implication recorded in `Papers.arxiv_2402_00027.weightedSecondApproxDeriv_eq_symm_of_eq_swap` and `Papers.arxiv_2402_00027.weightedSecondApproxDeriv_comm_of_eq_swap`). Downstream results not formalized (depend on refuted Lemma 4): None.
- **Lemma 5 (Properties of the ensemble approximation), item 3 (`article_v4.tex:472`, `arXiv:2402.00027v3`)**: refuted by `Papers.arxiv_2402_00027.exists_bias_variance_factor_half_counterexample` (sharp repaired identity: `Papers.arxiv_2402_00027.ensembleLeastSquaresLoss_centeredLinApprox`). Downstream results not formalized: None.
- **Lemma 6 (Properties of the mean field approximation), item 2, third bullet (`article_v4.tex:504`, `arXiv:2402.00027v3`)**: refuted by `Papers.arxiv_2402_00027.exists_absCont_probMeasure_not_tendsto_meanFieldQuadApprox_atTop_zero` (literal $A_x^{(2)} = 0$) and `Papers.arxiv_2402_00027.exists_absCont_probMeasure_not_tendsto_meanFieldSecondApproxDeriv` (necessity of $A \in L^2(\nu)$ for $D_{\kappa_r}^2 A(x) \to 0$; sharp repaired theorems: `Papers.arxiv_2402_00027.tendsto_meanFieldSecondApproxDeriv_atTop`, `Papers.arxiv_2402_00027.tendsto_meanFieldQuadApprox_atTop`). Downstream results not formalized: None.
- **Definition 1, item 3 for dimension $d \ge 3$ (`article_v4.tex:143`, `arXiv:2402.00027v3`)**: refuted by `Papers.arxiv_2402_00027.exists_absCont_probMeasure_not_tendsto_secondMoment_dim_three` (and `Papers.arxiv_2402_00027.not_exists_const_integral_printedGaussianPrefactor` for the prefactor at lines 460 and 497; sharp repaired theorems: `Papers.arxiv_2402_00027.tendsto_integral_norm_sq_normalizedGaussianKernel_of_le_two`, `Papers.arxiv_2402_00027.isKernelBandwidthFamily_normalizedGaussianKernel`). Downstream results not formalized: None.

## Source & Attribution

- **Title**: Perspectives on locally weighted ensemble Kalman methods
- **Author**: Philipp Wacker
- **arXiv Identifier**: `arXiv:2402.00027v3` (<https://arxiv.org/abs/2402.00027>)
- **Original Copyright**: Copyright © 2025 Philipp Wacker
- **Source License**: Creative Commons Attribution 4.0 International (CC BY 4.0) — <https://creativecommons.org/licenses/by/4.0/> (legal code: <https://creativecommons.org/licenses/by/4.0/legalcode>), provided without warranties (Section 5 of CC BY 4.0)
- **Adaptation Notice**: Adapted (AI-generated Lean 4 formalization) from the LaTeX source `article_v4.tex`; mathematical definitions, statements, and proofs have been translated and formalized in Lean 4 on canonical Mathlib and PaperLib carriers. No endorsement by the original author is implied.

## Architecture & Module Map

All declarations are exported by [`Papers/arxiv_2402_00027.lean`](Papers/arxiv_2402_00027/) inside `namespace Papers.arxiv_2402_00027` on top of `Mathlib` inner-product/measure-theoretic carriers and `PaperLib.Analysis.InnerProductSpace.FiniteFrame`:

1. **[`KernelAndMoments.lean`](Papers/arxiv_2402_00027/KernelAndMoments.lean)** (Sections 1 & 2.1–2.2):
   - Radial kernels (`IsRadialKernel`, `radialKernel`), Gaussian kernels (`gaussianKernel`, `normalizedGaussianKernel`), bandwidth families (`IsKernelBandwidthFamily`, `isKernelBandwidthFamily_normalizedGaussianKernel`), prefactor scaling (`integral_printedGaussianPrefactor_euclidean`, `not_exists_const_integral_printedGaussianPrefactor`), unconditional $d \le 2$ vs. $d = 3$ unbounded-density sharpness for Definition 1(3) (`tendsto_integral_norm_sq_normalizedGaussianKernel_of_le_two`, `exists_absCont_probMeasure_not_tendsto_secondMoment_dim_three`), and normalized ensemble weights (`ensembleWeights`, `ensembleWeights_nonneg`, `sum_ensembleWeights_eq_one`, `ensembleWeights_flat`).
   - Unweighted and locally weighted empirical means and covariance operators (`empiricalMean`, `empiricalFeatureMean`, `empiricalCovOp`, `empiricalCrossCovOp`, `empiricalFeatureParamCovOp`, `weightedMean`, `weightedFeatureMean`, `weightedCovOp`, `weightedCrossCovOp`, `weightedFeatureParamCovOp`), centering identities, self-adjointness and positive semi-definiteness of $C_{u,u}^\kappa(x)$, and the Hilbert-space adjoint identity $C_{A,u}^\kappa(x)^* = C_{u,A}^\kappa(x)$ (`adjoint_weightedFeatureParamCovOp_eq_weightedCrossCovOp`).
   - Linear forward map gradient-flow identities (`linear_eki_rhs_eq_preconditioned_grad`, `weighted_linear_eki_rhs_eq_preconditioned_grad`) and the two-particle symmetric quadratic misfit counterexample (`empiricalCrossCovOp_sq_symmetric_two_eq_zero`).

2. **[`FramesAndRiemannian.lean`](Papers/arxiv_2402_00027/FramesAndRiemannian.lean)** (Sections 2.3, 2.4 & 2.6):
   - Finite frame vectors `ensembleFrameVec`, analysis operator $T$, synthesis operator $T^*$, Gram matrix $G = T T^*$, frame operator $S = T^* T = C_{u,u}$, all four canonical finite-frame reconstruction formulas (`finiteFrame_reconstruct_one`–`four`, `finiteFrame_four_reconstructions`) proved via `FiniteFrame.IsFrame` from `PaperLib.Analysis.InnerProductSpace.FiniteFrame`, and the unweighted non-degenerate frame witness (`nonempty_ensembleFrame_witness`).
   - Locally weighted frame vector fields `weightedFrameVec` and frame operator fields $S^\kappa(x) = C_{u,u}^\kappa(x)$ (`weightedFrameOpField_eq_weightedCovOp`, `weightedFrame_reconstruct`, `weightedFrame_reconstruct_left`, `nonempty_weightedFrame_witness`).
   - Covariance-induced Riemannian inner products and gradients (`riemannianInner`, `riemannianGradient`, `hasDerivAt_misfit_along_riemannianFlow`) and the space-time lifted gradient flow on $\mathcal{X} \times \mathbb{R}$ (`spaceTimePotential`, `spaceTimeInvMetric`, `spaceTimeMetric`, `hasDerivAt_spaceTimeCurve_eq_neg_spaceTimeGrad`).

3. **[`EnsembleDerivatives.lean`](Papers/arxiv_2402_00027/EnsembleDerivatives.lean)** (Section 3.1):
   - First- and second-order ensemble approximate derivatives $D_\kappa A(x) = C_{A,u}^\kappa(x) C_{u,u}^\kappa(x)^{-1}$ (`weightedApproxDeriv`) and $D_\kappa^2 A(x)[f, g]$ (`weightedSecondApproxDeriv`).
   - Symmetrized and swapped-argument operators $M_0, M_1, M_2$ (`weightedSecondApproxDerivSymm`, `weightedSecondApproxDerivSwap`), exact algebraic decomposition $M_1 = 2 M_0 - M_2$ (`weightedSecondApproxDeriv_eq_two_mul_symm_sub_swap`), exact iterated-derivative identity $M_2(f, g) = D_\kappa^2 A(x)[g, f]$ (`weightedSecondApproxDerivSwap_eq_iterated`), conditional symmetry when $M_1 = M_2$ (`weightedSecondApproxDeriv_eq_symm_of_eq_swap`, `weightedSecondApproxDeriv_comm_of_eq_swap`, witnessed non-vacuously by `weightedSecondApproxDeriv_linear_eq_zero`), and an explicit four-particle counterexample in $\mathbb{R}^2$ refuting both $M_1 = M_2$ and $D_\kappa^2 A(x)[f, g] = D_\kappa(z \mapsto D_\kappa A(z)[f])(x)[g]$ (`exists_weightedSecondApproxDeriv_ne_swap`; see [`## Formalization Notes`](#formalization-notes)).

4. **[`FunctionApproximation.lean`](Papers/arxiv_2402_00027/FunctionApproximation.lean)** (Section 3.3, ensemble case):
   - Ensemble-based linear and quadratic function approximations $A_x, \widetilde{A}_x, A_x^{(2)}, \widetilde{A}_x^{(2)}$ (`ensembleLinApprox`, `ensembleCenteredLinApprox`, `ensembleQuadApprox`, `ensembleCenteredQuadApprox`), interpolation identity $\widetilde{A}_x(\mu^\kappa(x)) = A(\mu^\kappa(x))$, exact Pythagorean orthogonal decomposition (`ensembleLeastSquaresLoss_affineRegressionMap_eq`), global optimality and uniqueness of $A_x$ for the weighted least-squares functional $V$ (`ensembleLinApprox_minimizes_leastSquares`, `ensembleLinApprox_unique_minimizer`), and the exact bias-variance identity $V(\widetilde{A}_x) = V(A_x) + \frac{1}{2}\|A(\mu^\kappa(x)) - \mu_A^\kappa(x)\|^2$ (`ensembleLeastSquaresLoss_centeredLinApprox`, witnessed by `exists_bias_variance_factor_half_counterexample`).

5. **[`LocallyWeightedMethods.lean`](Papers/arxiv_2402_00027/LocallyWeightedMethods.lean)** (Section 4):
   - Locally weighted EKI (`lwEKIVelocity`, `IsLwEKISolution`) and locally weighted EnSRF (`lwEnSRFVelocity`, `IsLwEnSRFSolution`), exact covariance-adjoint identity $\dot{u}^{(i)} = -C_{u,u}^\kappa(u^{(i)}) (D_\kappa A(u^{(i)}))^*(A(u^{(i)}) - y)$ (`lwEKIVelocity_eq_cov_adjoint_approxDeriv`), counterexample showing non-equivalence with $-C_{u,u}^\kappa(u^{(i)}) (D_\kappa \Phi(u^{(i)}))^*(1)$ (`exists_lwEKIVelocity_ne_neg_cov_approxDeriv_misfit`), and local covariance collapse bound (`inner_weightedCovOp_self_le_bound`).
   - Exact formalizations of the paper's benchmark examples: Himmelblau function (`himmelblauForward`, `himmelblauMisfit`, `himmelblauMisfit_eq_zero_iff`), bimodal 1D quadratic posterior (`quadraticBimodalForward`, `quadraticBimodalPosteriorDensity`, `integrable_quadraticBimodalPosteriorDensity`), the 2D/10D radial ring posterior (`normSqForward`, `radialShellPosteriorUnnorm`, `radialShellPushforwardDensity`, `integral_radial_test_ringExperiment_ten`, `empiricalCrossCovOp_normSq_antipodal_eq_zero`), and the 1D discontinuous rounding inverse problem (`discontinuousRoundForward`, `discontinuousRoundMisfit`, `discontinuousRoundMisfit_eq_zero_of_mem_Ioo_neg`, `discontinuousRoundMisfit_eq_zero_of_mem_Ioo_pos`, `discontinuousRoundMisfit_pos_of_notMem_Icc`).

6. **[`MeanFieldLimit.lean`](Papers/arxiv_2402_00027/MeanFieldLimit.lean)** (Sections 3.2 & 3.3, large-bandwidth first-order regime & $L^2(\nu)$ OLS optimality):
   - Mean-field weights, local mean fields, covariance operator fields, approximate derivatives $\underline{D}_\kappa A(x)$ and $\underline{D}_\kappa^2 A(x)$, and mean-field function approximations $\underline{A}_x, \underline{\widetilde{A}}_x, \underline{A}_x^{(2)}, \underline{\widetilde{A}}_x^{(2)}$, together with the shift and interpolation identities (`meanFieldCenteredLinApprox_sub_meanFieldLinApprox`, `meanFieldCenteredLinApprox_at_meanFieldMean`).
   - Flat-kernel identities (`meanFieldWeight_flat`, `meanFieldApproxDeriv_flat_const`, `meanFieldSecondApproxDeriv_flat_eq_zero`, `meanFieldQuadApprox_flat_eq_meanFieldLinApprox`), rigorous $r \to \infty$ asymptotics for the first-order approximate derivative and affine regression map (`tendsto_meanFieldApproxDeriv_atTop`), and unweighted $L^2(\nu)$ ordinary least-squares Pythagorean decomposition, global optimality, uniqueness, and bias-variance identity (`meanFieldLeastSquaresLoss_flat_affineRegressionMap_eq`, `meanFieldLinApprox_flat_minimizes_leastSquares`, `meanFieldLinApprox_flat_unique_minimizer`, `meanFieldLeastSquaresLoss_flat_centeredLinApprox`).

7. **[`MeanFieldSecondOrderLimit.lean`](Papers/arxiv_2402_00027/MeanFieldSecondOrderLimit.lean)** (Section 3.3, large-bandwidth second-order regime):
   - Unconditional $L^2(\nu)$ large-bandwidth ($r \to \infty$) vanishing of the second-order mean-field approximate derivative $\underline{D}_{\kappa_r}^2 A(x)[f, g] \to 0$ (`tendsto_meanFieldSecondApproxDeriv_atTop`) and convergence $\underline{A}_x^{(2)}(\xi) \to \underline{A}_0(\xi)$ (`tendsto_meanFieldQuadApprox_atTop`), with no compact-support restriction on $\nu$.

8. **[`GaussianMoments.lean`](Papers/arxiv_2402_00027/GaussianMoments.lean)** (Section 3.3, Gaussian rescaling, tail bounds & Laplace concentration):
   - Change-of-variables rescaling `integral_rescaled_gaussian_euclidean` ($z = x + \sqrt{r}\,w$), integrability and unit-mass normalization (`integrable_standardGaussian`, `integral_standardGaussian_eq_one`, `integrable_norm_pow_mul_standardGaussian`), vanishing first moment (`integral_standardGaussian_smul_id`), isotropic second-moment covariance identity (`integral_standardGaussian_smul_inner_smulRight`), exponential tail domination (`kernel_tail_bound`, `integrable_kernel_smul_of_poly_dom`), and rescaled Laplace concentration (`tendsto_rescaled_gaussian_laplace`) on `EuclideanSpace ℝ (Fin d)`.

9. **[`SmallBandwidthLimit.lean`](Papers/arxiv_2402_00027/SmallBandwidthLimit.lean)** (Section 3.3, small-bandwidth regime):
   - Rigorous $r \searrow 0$ Laplace concentration asymptotics (`tendsto_meanFieldFeatureMean_nhdsGT`, `tendsto_meanFieldCenteredLinApprox_nhdsGT`, `tendsto_meanFieldLinApprox_nhdsGT`) proving $\underline{\mu}^{\kappa_r}(x) \to x$, $\underline{\mu}_A^{\kappa_r}(x) \to A(x)$, $\underline{D}_{\kappa_r} A(x) \to DA(x)$, $\underline{A}_x(\xi) \to A(x) + DA(x)(\xi - x)$, and $\underline{\widetilde{A}}_x(\xi) \to A(x) + DA(x)(\xi - x)$ under $A \in L^1(\nu)$ and pointwise Fréchet differentiability at $x$ (requiring no global Lipschitz, compact-support, or global density-boundedness hypothesis), plus polynomial-growth specialization (`tendsto_meanFieldCenteredLinApprox_nhdsGT_of_polyGrowth`).

10. **[`LimitCounterexamples.lean`](Papers/arxiv_2402_00027/LimitCounterexamples.lean)** & **[`AsymptoticCounterexamples.lean`](Papers/arxiv_2402_00027/AsymptoticCounterexamples.lean)** (Sections 2.2 & 3.3, sharpness counterexamples):
    - Constructive 1D counterexamples proving the necessity of $\rho(x) > 0$ (`exists_outside_support_not_tendsto_meanFieldCenteredLinApprox_nhdsGT`), continuity of $\rho$ at $x$ (`exists_discontinuous_density_not_tendsto_meanFieldCenteredLinApprox`), and $A \in L^1(\nu)$ (`not_integrable_gaussianKernel_exp_quartic`) in Lemma 6(1), refuting $A_x^{(2)} = 0$ (`exists_absCont_probMeasure_not_tendsto_meanFieldQuadApprox_atTop_zero`), and proving the necessity of $A \in L^2(\nu)$ in `tendsto_meanFieldSecondApproxDeriv_atTop` (`exists_absCont_probMeasure_not_tendsto_meanFieldSecondApproxDeriv`; see [`## Formalization Notes`](#formalization-notes)).
