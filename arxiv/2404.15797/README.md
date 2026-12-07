# Optimal Experimental Design for Large-Scale Inverse Problems via Multi-PDE-constrained Optimization (`arXiv:2404.15797`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

**Authors**: Andrea Petrocchi, Matthias K. Scharrer, Franz Pichler, and Stefan Volkwein
**Source**: [`arXiv:2404.15797v1`](https://arxiv.org/abs/2404.15797) (`main.tex`, 2024-04-24)
**Entry point**: `Papers.arxiv_2404_15797` ([`Papers/arxiv-2404.15797.lean`](Papers/arxiv_2404_15797/))
**Dependencies**: `Mathlib`, `TauCeti`, `PaperLib` (`PaperLib.Analysis.Matrix.{LogDet,LoewnerOrder,RayleighBound}`, `PaperLib.NumericalAnalysis.Approximation.Trapezoidal`, `PaperLib.Optimization.Conic.SymmFrobenius`, `PaperLib.Statistics.OptimalDesign.Basic`)

## Formalization Notes

**Title:** *Optimal Experimental Design for Large-Scale Inverse Problems via Multi-PDE-constrained Optimization*
**Authors:** Andrea Petrocchi, Matthias K. Scharrer, Franz Pichler, and Stefan Volkwein
**Source:** [`arXiv:2404.15797`](https://arxiv.org/abs/2404.15797) (`main.tex`, 2024-04-24)

The notes below record three formula discrepancies identified while formalizing `arXiv:2404.15797`, together with compiling Lean counterexamples on genuine physical parameter types and the corresponding amended statements.

---

### 1. Redlich–Kister Denominator Exponent in Eq. (4)

- **Location**: `main.tex` (`arXiv:2404.15797`), Section 2.1, Eq. (4) (lines 202–208) and Eq. (5) (lines 212–216).
- **Note**: Eq. (4) writes the $k$-th Redlich–Kister open-circuit potential term as
  $$A_{i,k}\left((2\xi_i - 1)^{k+1} - \frac{2\xi_i k (1 - \xi_i)}{(2\xi_i - 1)^{k-1}}\right),$$
  placing $(2\xi_i - 1)^{k-1}$ in the denominator rather than in the numerator (equivalently, $(2\xi_i - 1)^{1-k}$ in the denominator, matching the Karthikeyan–Sikha–White excess Gibbs derivative $-\frac{d}{d\xi}[\xi(1-\xi)(2\xi-1)^k] = (2\xi - 1)^{k+1} - 2\xi k (1 - \xi)(2\xi - 1)^{k-1}$). For $k \in \{0, 1\}$, both expressions agree away from $\xi = 1/2$, whereas for $n_i \ge 2$ and $A_{i,2} \ne 0$, the literal denominator $(2\xi - 1)^{k-1}$ produces a non-integrable simple pole at $\xi = 1/2 \in (0, 1)$, so the integral $\int_0^{\xi_i} O_i(x)\,dx$ in Eq. (5) fails to exist as a Lebesgue/interval integral for $\xi_i > 1/2$.
- **Lean counterexamples** (`Papers/arxiv-2404.15797/SingleParticleModel.lean`):
  - `Papers.arxiv_2404_15797.not_intervalIntegrable_redlichKisterOCPLiteral_of_rkOrder_eq_two`: for any `SPMParams` with `rkOrder i = 2` and `rkCoeff i ⟨2, _⟩ ≠ 0`, `redlichKisterOCPLiteral p i` fails to be interval integrable on any nontrivial interval `[a, b]` containing `1 / 2`.
  - `Papers.arxiv_2404_15797.not_intervalIntegrable_redlichKisterOCPLiteral` and `Papers.arxiv_2404_15797.not_intervalIntegrable_redlichKisterOCPLiteral_benchmark`: concrete physical `SPMParams` instances (`rkPoleSPMParams` and `benchmarkSPMParams`) whose literal Redlich–Kister potentials are not interval integrable on `[0, 3 / 4]`.
- **Formalized statement**:
  - `Papers.arxiv_2404_15797.redlichKisterTerm` and `Papers.arxiv_2404_15797.redlichKisterOCP` use the Karthikeyan–Sikha–White polynomial derivative $(2\xi - 1)^{k+1} - 2\xi k(1-\xi)(2\xi-1)^{k-1}$ (with zero subtracted at $k = 0$), which agrees identically with `redlichKisterOCPLiteral` for $n_i \le 1$ (`Papers.arxiv_2404_15797.redlichKisterOCP_eq_literal_of_rkOrder_le_one`), is interval integrable on `[0, ξ]` for every $\xi \in (0, 1)$ (`Papers.arxiv_2404_15797.intervalIntegrable_redlichKisterOCP`), and admits the closed-form antiderivative `Papers.arxiv_2404_15797.integral_redlichKisterTerm` in `Experiments.lean`.

---

### 2. Centering Superscript Typo in Parameter Scaling $\mu_7$

- **Location**: `main.tex` (`arXiv:2404.15797`), Section 2.1, scaling display (line 262) vs. Table 1 (lines 243–244) and Table 2 (line 281).
- **Note**: Line 262 prints $\mu_7 := \tilde{k}_C - (\tilde{k}_C^L + \tilde{k}_A^U)/2$. Under Table 1's unscaled bounds $\tilde{k}_C \in [-20, -1]$ and $\tilde{k}_A \in [-23, 10]$, the offset $(\tilde{k}_C^L + \tilde{k}_A^U)/2 = (-20 + 10)/2 = -5$ maps $[-20, -1]$ onto $[-15, 4]$ rather than Table 2's $[-9.5, 9.5]$, which instead comes from centering $\tilde{k}_C$ around its own midpoint $(\tilde{k}_C^L + \tilde{k}_C^U)/2 = (-20 + (-1))/2 = -10.5$.
- **Lean counterexamples** (`Papers/arxiv-2404.15797/ParameterScaling.lean`):
  - `Papers.arxiv_2404_15797.not_mem_table2_mu7_literal`: exhibits the admissible `InUnscaledBox` vector `erratum2Params` ($\tilde{k}_C = -20$, $\tilde{k}_A = -23$) for which `scaleParamsLiteral erratum2Params 6 = -15 ∉ [-9.5, 9.5]`.
  - `Papers.arxiv_2404_15797.image_mu7_literal_eq_Icc_neg15_4`: proves that the exact image of `InUnscaledBox` under `scaleParamsLiteral · 6` is `[-15, 4]`.
- **Formalized statement**:
  - `Papers.arxiv_2404_15797.scaleParams` uses $(\tilde{k}_C^L + \tilde{k}_C^U)/2 = -10.5$ in coordinate `6`, mapping `InUnscaledBox` onto `[-9.5, 9.5]` (`Papers.arxiv_2404_15797.image_scaleParams_eq_Icc_of_ne_seven`, `Papers.arxiv_2404_15797.scaleParams_erratum2Params_mem_table2_mu7`).

---

### 3. Independent Box Bounds vs. Coupled Difference Bounds for $\mu_8$

- **Location**: `main.tex` (`arXiv:2404.15797`), Section 2.1, scaling display (line 263) vs. Table 1 (lines 243–244) and Table 2 (line 282).
- **Note**: Line 263 defines $\mu_8 := \tilde{k}_A - \tilde{k}_C$, while Table 2 (line 282) records scaled bounds $[-3, 11] = [\tilde{k}_A^L - \tilde{k}_C^L, \tilde{k}_A^U - \tilde{k}_C^U]$. Over the independent unscaled box $\tilde{k}_C \in [-20, -1]$, $\tilde{k}_A \in [-23, 10]$, the difference $\tilde{k}_A - \tilde{k}_C$ ranges over $[-22, 30]$ rather than $[-3, 11]$; the Table 2 interval $[-3, 11]$ is therefore an additional coupled linear constraint on $(\tilde{k}_C, \tilde{k}_A)$ rather than the image of the independent Table 1 box.
- **Lean counterexamples** (`Papers/arxiv-2404.15797/ParameterScaling.lean`):
  - `Papers.arxiv_2404_15797.not_mem_table2_mu8_neg`: exhibits `erratum3NegParams` ($\tilde{k}_C = -1, \tilde{k}_A = -23 \in \text{Table 1 box}$) attaining $\mu_8 = -22 \notin [-3, 11]$.
  - `Papers.arxiv_2404_15797.not_mem_table2_mu8_pos`: exhibits `erratum3PosParams` ($\tilde{k}_C = -20, \tilde{k}_A = 10 \in \text{Table 1 box}$) attaining $\mu_8 = 30 \notin [-3, 11]$.
- **Formalized statement**:
  - `Papers.arxiv_2404_15797.image_mu8_eq_Icc_neg22_30` establishes the exact unconstrained box image `[-22, 30]`, while `Papers.arxiv_2404_15797.mem_table2_mu8_iff` and `Papers.arxiv_2404_15797.forall_scaleParams_mem_Icc_of_inUnscaledBox` formalize Table 2's $[-3, 11]$ as the coupled linear constraint $-3 \le \tilde{k}_A - \tilde{k}_C \le 11$.

---

### 4. Formalization Conventions (Not Differences from the source text)

- **Electrode label convention (`Section 2.1`, line 177 vs. line 210 & Table 1)**: Line 177 introduces $A$ and $C$ as "cathode and anode, respectively", while line 210 ($U_{0,A} = 0$, $U_0 = U_{0,C}$) and Table 1 ($D_A, \xi_A, m_A, \tilde{k}_A$ for anode; $D_C, m_C, \tilde{k}_C, U_0$ for cathode) use $A$ for anode and $C$ for cathode. The formalization follows Table 1 (`Electrode.anode`, `Electrode.cathode`).
- **Bounded penalty in Eq. (11) (`Section 2.3`, line 404, vs. `Section 3.1`, line 505)**: The penalty $\sum (1 + 100 \|u - u^{[m]}\|_\infty)^{-1}$ takes values in $[0, m]$ (at most $1$ per previously selected input), so while it discourages exact repetition in local descent, it does not globally exclude repeated global minimizers (`Papers.arxiv_2404_15797.penalizedDesignObj_le_add_card` and `Papers.arxiv_2404_15797.exists_repeated_global_minimizer_of_penalizedDesignObj` in `InformationCriterion.lean`).
- **Domain and non-vanishing guards**: Explicit positivity and open-domain guards (surface state of charge $\xi_i(t, R_i) \in (0, 1)$ for the Nernst logarithm and Butler–Volmer potential recovery, $D_C, D_A > 0$ for $\log_{10}$ scaling, $w_k \ne 0$ for relative residuals, $H_n$ positive definite for finite condition numbers $\beta_n$, $\nu \ne 0$ in finite differences, and $0 < K$ in $O(K^{-2})$ trapezoidal error bounds) are included where division or real logarithms are formed.

## Source & Attribution

- **Title**: *Optimal Experimental Design for Large-Scale Inverse Problems via Multi-PDE-constrained Optimization*
- **Author(s)**: Andrea Petrocchi, Matthias K. Scharrer, Franz Pichler, and Stefan Volkwein
- **Source**: [https://arxiv.org/abs/2404.15797](https://arxiv.org/abs/2404.15797) ([`arXiv:2404.15797`](https://arxiv.org/abs/2404.15797), 2024-04-24)
- **Copyright**: Copyright © 2024 Andrea Petrocchi, Matthias K. Scharrer, Franz Pichler, and Stefan Volkwein (retained by the original authors / copyright holders under CC BY 4.0).
- **Source Paper License**: [Creative Commons Attribution 4.0 International (CC BY 4.0)](https://creativecommons.org/licenses/by/4.0/) ([legal code](https://creativecommons.org/licenses/by/4.0/legalcode))
- **Disclaimer of Warranties**: The original preprint is provided under CC BY 4.0 subject to its disclaimer of warranties and limitation of liability (Section 5 of [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/legalcode)).
- **Modifications / Adaptation Notice**: The Lean 4 modules (`Papers/arxiv-2404.15797.lean` and `Papers/arxiv-2404.15797/*.lean`) and accompanying `README.md` is an AI-generated formalization adapted from the source preprint: the PDE/optimization definitions, mathematical properties, and concrete experimental specifications were translated and proved in Lean 4, with formula discrepancies documented in `## Formalization Notes`. Nothing in this formalization implies endorsement by, or affiliation with, the original authors or copyright holders.

## Overview and Mathematical Scope

This formalization is verified in Lean 4 (`v4.36.0`, `module` system) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), with zero `sorry`s and zero custom axioms, across five leaf modules (`5,145` lines) plus the umbrella export.

**Scope boundaries**:
- **Formalized mathematical content (Sections 2.1–2.5 and 3.1–3.3)**:
  - The coupled Single Particle Model (SPM) PDE/algebraic system (`IsSPMSolution` using Mathlib derivatives and integrals with surface state-of-charge open-domain guard $\xi_i(t, R_i) \in (0, 1)$), exact Butler–Volmer potential recovery (`Real.arsinh`), Karthikeyan–Sikha–White Redlich–Kister integrability and closed-form Nernst integral elimination, equilibrium and constant-current spatially/temporally varying classical parabolic PDE solutions, and spherical radial lithium conservation via Leibniz differentiation under the integral sign.
  - All nine parameter bounds and logarithmic/linear/affine scalings (Tables 1–2), exact rational/decimal bounds (`< 10⁻¹⁴`), inverse mappings, and embedding into physical `SPMParams`.
  - Piecewise-constant step currents `stepCurrent`, exact $L^2(0, t_{\mathsf{f}})$ stopping criterion equivalence via `MeasureTheory.eLpNorm`, equivalence of $-\log\det(M)$ and $\log(\prod \lambda_j^{-1})$ on positive-definite matrices, Loewner antitonicity, forward finite-difference sensitivity limits, positive semidefiniteness and $O(K^{-2})$ trapezoidal quadrature convergence of `trapInfoMatrix` to the $L^2$ sensitivity Gram matrix, compact-box global minimizer existence for $\Phi$ and $\hat{\Phi}$, and exact characterization of the bounded $\ell^\infty$ penalty.
  - Multi-experiment relative least-squares estimation, exact Gauss–Newton Hessian identity at noiseless virtual data via `TauCeti.hessianOperator`, Loewner eigenvalue monotonicity (`Matrix.IsHermitian.eigenvalues₀_mono_of_sub_posSemidef` in `PaperLib.Analysis.Matrix.LoewnerOrder`), and strict growth of $\lambda_{\min}(H_n)$ when the Hessian condition number $\beta_n = \lambda_{\max}(H_n)/\lambda_{\min}(H_n)$ decreases.
  - Concrete Section 3.1 initial alternating input `u^[1] ∈ ℝ²⁵`, Section 2.5 / 3.2 concatenated jump-and-rest schedule (`6480` s / `108` min) and voltage chaining, relative parameter/voltage error metrics, Table 4 test-run parameters, and an end-to-end SPM–OED witness connecting `benchmarkSPMParams`, `initialAlternatingInput`, `trapInfoMatrix`, `dCriterion`, `multiLeastSquaresObj`, and `gaussNewtonMatrix`.
- **Empirical and algorithmic boundaries present in the source manuscript**:
  - The source manuscript uses the time-dependent SPM solver as a black-box input–output map without stating or proving a general PDE well-posedness theorem for arbitrary nonzero currents.
  - As noted in Section 2.2 of the manuscript, the outer adaptive input-design loop has no general convergence guarantee.
  - Numerical runs (`scipy` `fmin_l_bfgs_b` / `scipy.optimize`), bar-plot statistics, and physical battery cycling experiments on Molicel INR21700-P45B cells (Sections 2.6 and 3.1–3.3) are empirical computational and laboratory results rather than formal mathematical theorems.

To build this formalization:

```bash
lake build
```

## Module Structure & Source Correspondence

| Source Section (`main.tex`) | Module | Lines | Key Declarations & Results |
|:--- |:--- | ---: |:--- |
| Section 2.1 (Eqs. (1)–(7)) | [`SingleParticleModel`](Papers/arxiv_2404_15797/SingleParticleModel.lean) | 1007 | `Electrode`, `SPMParams`, `benchmarkSPMParams`, `redlichKisterOCPLiteral`, `redlichKisterOCP`, `not_intervalIntegrable_redlichKisterOCPLiteral`, `intervalIntegrable_redlichKisterOCP`, `exchangeCurrent`, `butlerVolmerCurrent`, `electrodeOverpotential`, `butlerVolmer_current_eq_iff`, `IsSPMSolution`, `cellVoltage_eq_of_isSPMSolution`, `isSPMSolution_equilibrium`, `constantCurrentProfile`, `isSPMSolution_constantCurrent`, `benchmarkSPMParams_constantCurrent_isSPMSolution`, `hasDerivAt_sphericalMass_of_isSPMSolution` |
| Section 2.1 (Tables 1–2, scalings $\mu_1,\dots,\mu_9$) | [`ParameterScaling`](Papers/arxiv_2404_15797/ParameterScaling.lean) | 1003 | `UnscaledParams`, `unscaledLower`, `unscaledUpper`, `InUnscaledBox`, `scaleParamsLiteral`, `scaleParams`, `unscaleParams`, `scaledLowerExact`, `scaledUpperExact`, `table2Lower`, `table2Upper`, `abs_scaledLowerExact_sub_table2Lower_lt`, `image_scaleParams_eq_Icc_of_ne_seven`, `not_mem_table2_mu7_literal`, `not_mem_table2_mu8_neg`, `not_mem_table2_mu8_pos`, `image_mu8_eq_Icc_neg22_30`, `spmParamsOfUnscaled`, `isSPMSolution_equilibrium_of_unscaled` |
| Sections 2.2–2.3 (Eqs. (8)–(11)) | [`InformationCriterion`](Papers/arxiv_2404_15797/InformationCriterion.lean) | 982 | `stepDuration`, `stepCurrent`, `l2StoppingCriterion`, `sq_integral_stepCurrent_sub`, `eLpNorm_stepCurrent_sub_eq`, `l2StoppingCriterion_stepCurrent_iff`, `dCriterion`, `dCriterionEig`, `dCriterion_eq_dCriterionEig`, `dCriterion_antitone_loewner`, `fdSensitivity`, `tendsto_fdSensitivity`, `trapInfoMatrix`, `trapInfoMatrix_posSemidef`, `trapInfoMatrix_uniformGrid_eq_compositeTrapezoidal`, `abs_trapInfoMatrix_sub_integral_le`, `tendsto_trapInfoMatrix_uniformGrid`, `admissibleInputBox`, `designObj`, `penalizedDesignObj`, `exists_isMinOn_designObj`, `exists_isMinOn_penalizedDesignObj`, `exists_repeated_global_minimizer_of_penalizedDesignObj`, `witness_trapInfoMatrix_posDef` |
| Section 2.4 (Eqs. (12)–(13)) | [`ParameterEstimation`](Papers/arxiv_2404_15797/ParameterEstimation.lean) | 1005 | `relResidual`, `leastSquaresObj`, `multiLeastSquaresObj`, `admissibleParamBox`, `residualJacobian`, `gaussNewtonMatrix`, `toMatrix_hessianOperator_multiLeastSquaresObj_eq_gaussNewton`, `maxEigenvalue`, `minEigenvalue`, `condNumber`, `maxEigenvalue_mono_of_gaussNewton`, `minEigenvalue_mono_of_gaussNewton`, `minEigenvalue_lt_of_condNumber_lt`, `minEigenvalue_gaussNewton_lt_of_condNumber_lt`, `parameterEstimation_nonlinear_fin_two_witness` |
| Sections 2.5 & 3.1–3.3 (Eq. (14), Tables 3–4) | [`Experiments`](Papers/arxiv_2404_15797/Experiments.lean) | 1148 | `initialAlternatingInput`, `initialAlternatingInput_mem_admissibleInputBox`, `sqNorm_initialAlternatingInput`, `eLpNorm_stepCurrent_initialAlternatingInput`, `concatIntervalDuration`, `concatTotalTime`, `concatTotalTime_paper`, `concatInitialVoltages`, `paramRelError`, `voltageRelError`, `ExperimentalRunMetrics`, `realDataTestTable`, `realDataTestTable_four_mul_three_lt_one`, `exchangeCurrent_eq_closedForm`, `spm_oed_initialAlternatingInput_witness` |
