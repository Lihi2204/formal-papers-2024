# Formalization of *Parallel Backpropagation for Inverse of a Convolution with Application to Normalizing Flows* (`arXiv:2410.14634v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

All items below concern the compiled LaTeX source of `arXiv:2410.14634v3` (`sections/3_inv_bpp.tex`, `sections/4_inverse_flow.tex`, and `supplement.tex`). Compiling Lean counterexamples on non-degenerate `2 × 2` and `3 × 3` grids and unit-diagonal causal kernels (`sampleKernel` and `unitDiagKernel`) are proved in `Papers/arxiv_2410_14634/Errata.lean`.

### 1. Theorem 1: Index-Order Typo and Causal Neighborhood in the Recursion

- **Source location (`arXiv:2410.14634v3`)**: `sections/3_inv_bpp.tex`, lines 63–72 (Theorem 1, unnumbered display) and lines 84–88; `supplement.tex`, lines 146–155 (compiled Eq. (9)) and line 162 (Supplementary Section 5, Theorem 1).
- **Note**:
  1. Case 2 (`sections/3_inv_bpp.tex` line 68; `supplement.tex` line 151, Eq. (9)) states that $\partial x_q / \partial y_p = 0$ when $q \not\leq p$. Because $y = M x$ with lower-triangular causal matrix $M$ (where $y_p$ depends on $x_r$ for $r \leq p$), the inverse relation $x = M^{-1} y$ is also lower-triangular: $x_q$ depends on $y_p$ for $p \leq q$, and vanishes when $p \not\leq q$ (the reverse inequality). Likewise, `supplement.tex` line 162 writes $\partial x_q / \partial y_{(1,1)} = 0$ for $q \neq (1,1)$, whereas it is $\partial x_{(1,1)} / \partial y_p = 0$ for $p \neq (1,1)$ that vanishes.
  2. Case 3 (`sections/3_inv_bpp.tex` line 69; `supplement.tex` line 152, Eq. (9)) sums over $r \in \Delta(p)$ with weights $W_{(k,k)-r}$ and terms $\partial x_{p - r'} / \partial y_p$, rather than summing over $r \in \Delta(q)$ with weights $W_{(k,k) - q + r}$ and terms $\partial x_r / \partial y_p$ (as derived in the supplementary proof at `supplement.tex` line 196, compiled Eq. (12)).
- **Counterexamples (`Papers.arxiv_2410_14634.Errata`)**:
  - `theorem1_case2_counterexample` exhibits `sampleKernel` (`rawConv2D = conv2D`, $W_{2,2} = 1$) on a `2 × 2` grid with `p = (0, 0)` and `q = (0, 1)`, where `¬ pixelLE q p` and `q ≠ (0, 0)` hold, yet `dxDy sampleKernel y (0, 0) (0, 1) = -1/2 ≠ 0`.
  - `theorem1_case3_counterexample` notes that `causalWindow 2 2 (0, 0) = ∅`, so any sum over `r ∈ Δ(p)` vanishes at `p = (0, 0)`, contradicting `dxDy sampleKernel y (0, 0) (0, 1) = -1/2 ≠ 0`.
- **Amended formalization**: `dxDy_of_not_pixelLE`, `dxDy_self`, `dxDy_of_pixelLt`, and `dxDy_eq_cases` in `Papers/arxiv_2410_14634/InputGradient.lean`.

### 2. Theorem 2: Offset Condition and Kernel-Index Shift

- **Source location (`arXiv:2410.14634v3`)**: `sections/3_inv_bpp.tex`, lines 122–130 (Theorem 2, unnumbered display); `supplement.tex`, lines 231–240 and line 289 (Supplementary Section 5, Theorem 2).
- **Note**:
  1. Case 1 (`sections/3_inv_bpp.tex` line 126; `supplement.tex` line 236) states $\partial x_q / \partial W_a = 0$ when $q \leq a$. In top-left zero-padded convolution Eq. (1), pixel $q$ receives kernel weight $W_a$ via $W_{(k,k) - q + r} x_r$ whenever $r = q - ((k, k) - a)$ lies inside the causal window $\Delta(q)$ (i.e. $a \neq (k,k)$ and both coordinates of $q$ are at least those of $(k,k) - a$). Comparing pixel coordinates $q$ directly against kernel coordinates $a$ omits the kernel size offset $(k,k)$ (for example, on a $3 \times 3$ image with a $3 \times 3$ kernel, 1-based $a = (2, 2)$ and $q = (2, 2)$ satisfy $q \leq a$ while $(k,k) - a = (1, 1)$ gives a nonzero derivative $-x_{(1,1)}$).
  2. Case 2 (`sections/3_inv_bpp.tex` line 127; `supplement.tex` line 237 and line 289) simplifies $q - (k,k) + a$ to $q - a$ in the direct term $-x_{q-a}$ and writes the recursive sum over $q' \in \Delta q(a)$ with weights $W_{q'-a}$ rather than over all $r \in \Delta(q)$ with weights $W_{(k,k) - q + r}$ as obtained in `supplement.tex` Eqs. (19)–(20).
- **Counterexamples (`Papers.arxiv_2410_14634.Errata`)**:
  - `theorem2_case1_counterexample` exhibits a `3 × 3` image (`m = 3`) and `3 × 3` unit-diagonal kernel `unitDiagKernel 3` (`m ≥ k`, `unitDiagKernel 3 (lastFin 3) (lastFin 3) = 1`, `rawConv2D = conv2D`) with unit input `y = fun _ ↦ 1`, at 0-based `a = (1, 1)` and `q = (1, 1)` (1-based $(2, 2)$ and $(2, 2)$), where `pixelLE q a` holds yet `dxDW (unitDiagKernel 3) y (1, 1) (1, 1) = -1 ≠ 0`.
  - `theorem2_case2_counterexample` exhibits the same `3 × 3` image and `unitDiagKernel 3` (`rawConv2D = conv2D`, all off-diagonal recursive kernel weights equal to `0`) with unit input `y = fun _ ↦ 1` (`x = invConv2D (unitDiagKernel 3) y = fun _ ↦ 1`), at 0-based `a = (0, 0)` (1-based $(1, 1)$) and `q = (1, 1)` (1-based $(2, 2)$): strict inequality holds in both coordinates ($a_1 < q_1$ and $a_2 < q_2$), and **both** the 1-based shift $(2, 2) - (1, 1) = (1, 1)$ (0-based `(0, 0)`) and the 0-based shift $(1, 1) - (0, 0) = (1, 1)$ lie strictly inside the image grid and evaluate to $-x = -1$, whereas the true derivative is `dxDW (unitDiagKernel 3) y (0, 0) (1, 1) = 0`.
- **Amended formalization**: `dxDW_of_last`, `dxDW_of_lt_offset`, `dxDW_of_ge_offset`, and `dxDW_eq_cases` in `Papers/arxiv_2410_14634/WeightGradient.lean`.

### 3. Algorithm 1: Diagonal Sweep Order, Signs, and Adjoint Recursion

- **Source location (`arXiv:2410.14634v3`)**: `sections/3_inv_bpp.tex`, lines 148–182 (Algorithm 1).
- **Note**:
  1. Line 158 sweeps anti-diagonals forward (`d = 0` to `H + W - 1`), and line 168 updates $\partial L / \partial Y[c,h,w]$ directly from $\partial L / \partial X[c,h,w]$ with a `+` sign rather than propagating $\partial L / \partial Y$ backward from `d = H + W - 2` down to `0` by subtracting adjoint contributions from future anti-diagonals (solving the transposed linear system $M^\top (\partial L / \partial Y) = \partial L / \partial X$).
  2. Line 172 accumulates $+\partial L / \partial X[c,h,w] \cdot X[k_c, h - k_h, w - k_w]$ into $\partial L / \partial K[c, k_c, k_h, k_w]$ instead of accumulating $-\partial L / \partial Y[c,h,w] \cdot X[k_c, h - (k_H - 1 - k_h), w - (k_W - 1 - k_w)]$ for active kernel offsets (and `0` at the fixed `(0,0)`-offset identity slice).
- **Counterexamples (`Papers.arxiv_2410_14634.Errata`)**:
  - `algo1_inputGrad_counterexample` provides a counterexample to the literal input-gradient update (`5/2` vs true `1`) on a `2 × 2` grid with `sampleKernel` (`sampleKernel (lastFin 2) (lastFin 2) = 1`).
  - `algo1_weightGrad_counterexample_last` and `algo1_weightGrad_counterexample_active` refute the literal weight-gradient update on a `2 × 2` grid with `unitDiagKernel 2` (`unitDiagKernel 2 (lastFin 2) (lastFin 2) = 1`, `rawConv2D = conv2D`, `x = invConv2D (unitDiagKernel 2) (fun _ ↦ 1)`) at both the fixed bottom-right entry (`1` vs `0`) and the active corner entry `a = (0, 0)` (`4` vs `-1`).
- **Amended formalization**: `backpropInputGrad`, `backpropWeightGrad`, `backpropInputGradMC`, `backpropWeightGradMC`, `backpropInputGradMC_eq_inputLossGradMC`, and `backpropWeightGradMC_eq_weightLossGradMC` in `Papers/arxiv_2410_14634/ParallelBackprop.lean`.

### 4. Section 4: Conditional `Split` Layer and Smooth `SplineActivation`

- **Source location (`arXiv:2410.14634v3`)**: `sections/4_inverse_flow.tex`, lines 17, 36, 38–40, and 50.
- **Note**:
  1. Line 17 prints `y = f_θ(z)` while Eq. (6) and Section 4.2 use the forward inference convention `z = f_θ(y)` (with sampling via `y = f_θ^{-1}(z)`); lines 38–40 and Fig. 3 place `SplineActivation` directly after `Inv_Conv`.
  2. Line 40 cites Bohra et al. (2020) for `SplineActivation`. To guarantee global Fréchet differentiability (`HasFDerivAt` everywhere) and invertibility for the change-of-variables pushforward theorem, `splineScalar` in `Papers/arxiv_2410_14634/InverseFlow.lean` uses a $C^\infty$ strictly monotone $\varepsilon$-smoothed ReLU spline ($\alpha > 0$, $w_j \ge 0$, $\varepsilon > 0$).
  3. Line 50 (`Split`) specifies retaining the first half of the channels and transforming the second half via a function parameterized by the first half, modeling the transformed second half as Gaussian latent variables. `InverseFlowModel.scale` in `Papers/arxiv_2410_14634/MultiScaleFlow.lean` formalizes this via `SplitLayer` (including `SplitLayer.affine` for conditional affine coupling and `SplitLayer.id` for the direct split of line 36) composed with `liftHeadHomeomorph` on the retained first half.

## Source & Attribution

- **Title**: *Parallel Backpropagation for Inverse of a Convolution with Application to Normalizing Flows*
- **Author(s)**: Sandeep Nagar, Girish Varma
- **Copyright**: Copyright © 2025 Sandeep Nagar, Girish Varma (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.14634 (`arXiv:2410.14634v3`); arXiv cs.CV (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all mathematical definitions, theorems, backpropagation identities, and normalizing-flow architecture constructions in `arXiv:2410.14634v3` (Sections 3 and 4, plus Supplementary Sections 1 and 5), proved under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) inside `namespace Papers.arxiv_2410_14634`.

- Empirical benchmarks, GPU/CUDA runtime measurements, and dataset evaluations (Section 5, Tables 2–6, and Supplementary Sections 2–4, Tables 7–10) are outside the scope of mathematical theorem proving.
- Theorems 1–2 (`sections/3_inv_bpp.tex` Sections 3.1–3.2, `supplement.tex` Section 5) and Algorithm 1 (`sections/3_inv_bpp.tex` Section 3.3) contain index-reversal and loop-order discrepancies in the preprint; their amended versions are proved under standard Lean axioms, and compiling counterexamples for the literal un-amended formulas are documented in `## Formalization Notes` and proved in `Papers.arxiv_2410_14634.Errata`.
- The normalizing-flow likelihood theory reuses the canonical shared normalizing-flow, Gaussian pushforward, affine-coupling, and permutation-layer framework from `PaperLib.Analysis.Calculus.InvertibleMap.NormalizingFlow`.

## Section-to-Module Mapping

| Paper Section / Reference | Module | Main Declarations |
|:--- |:--- |:--- |
| Section 3 (Eq. (1), Fig. 2), Supp. Section 1 | `Papers/arxiv_2410_14634/ConvOperator.lean` | `pixelLE`, `causalWindow`, `rawConv2D`, `conv2D`, `convMatrix`, `convMatrix_isUnitLowerTriangular`, `det_convMatrix_eq_one`, `invConv2D`, `convCLE`, `convFlatCLE` |
| Section 3.1 (Theorem 1, Eq. (2)), Supp. Section 5.1 | `Papers/arxiv_2410_14634/InputGradient.lean` | `hasFDerivAt_invConv2D_input`, `dxDy`, `dxDy_of_not_pixelLE`, `dxDy_self`, `dxDy_of_pixelLt`, `dxDy_eq_cases`, `dxDy_eq_convMatrix_inv`, `inputLossGrad_eq_sum_dxDy` |
| Section 3.2 (Theorem 2, Eqs. (3)–(4)), Supp. Section 5.2 | `Papers/arxiv_2410_14634/WeightGradient.lean` | `invConv2DKernelFDeriv`, `hasFDerivAt_invConv2D_kernel`, `dxDW`, `dxDW_of_last`, `dxDW_of_lt_offset`, `dxDW_of_ge_offset`, `dxDW_eq_cases`, `weightLossGrad_eq_sum_dxDW` |
| Section 3.3 (Algorithm 1, Table 1) | `Papers/arxiv_2410_14634/ParallelBackprop.lean` | `adjointCausalWindow`, `backpropInputGrad`, `backpropWeightGrad`, `dotProduct_conv2D_backpropInputGrad`, `backpropInputGrad_eq_inputLossGrad`, `backpropWeightGrad_eq_weightLossGrad`, `conv2DMC`, `invConv2DMC`, `backpropInputGradMC`, `backpropWeightGradMC`, `antiDiagSlice`, `antiDiag_independence`, `antiDiag_criticalPath_ops_le` |
| Section 4 (Eqs. (5)–(6), Sections 4.1–4.3 layer building blocks) | `Papers/arxiv_2410_14634/InverseFlow.lean` | `inverseFlow_pushforward_density`, `inverseFlow_logLikelihood`, `invConvHomeomorph`, `invConvHomeomorph_logLikelihood`, `convMCFlatCLE`, `invConvMCFlatCLE`, `invConvMCHomeomorph`, `invConvMCHomeomorph_logLikelihood`, `splineHomeomorph`, `actNormHomeomorph`, `conv1x1Homeomorph`, `squeezePermHomeomorph`, `splitPermHomeomorph` |
| Section 4.1–4.3 (`Inv_Flow` step & multi-scale `Inverse-Flow`, Fig. 3) | `Papers/arxiv_2410_14634/MultiScaleFlow.lean` | `InvFlowStep`, `InvFlowStep.symm_apply_eq_conv2DMC`, `map_stdGaussianPiMeasure_invFlowStep`, `invFlowStep_logLikelihood`, `SplitLayer`, `SplitLayer.affine`, `SplitLayer.id`, `InverseFlowModel`, `map_stdGaussianPiMeasure_invFlowModel`, `invFlowModel_logLikelihood`, `exampleInvFlowStep`, `exampleSplitLayer`, `exampleInverseFlowModel` |
| Discrepancy Counterexamples & Joint Witness | `Papers/arxiv_2410_14634/Errata.lean` | `sampleKernel`, `unitDiagKernel`, `theorem1_case2_counterexample`, `theorem1_case3_counterexample`, `theorem2_case1_counterexample`, `theorem2_case2_counterexample`, `algo1_inputGrad_counterexample`, `algo1_weightGrad_counterexample_last`, `algo1_weightGrad_counterexample_active`, `intended_domain_joint_witness` |
