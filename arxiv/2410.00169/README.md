# (Almost) Smooth Sailing: Towards Numerical Stability of Neural Networks Through Differentiable Regularization of the Condition Number

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

This document records mathematical discrepancies identified during formalization of Rossen Nenov, Daniel Haider, and Peter Balazs, *"(Almost) Smooth Sailing: Towards Numerical Stability of Neural Networks Through Differentiable Regularization of the Condition Number"* (`arXiv:2410.00169v1`). Every discrepancy below is repairable, proved via an explicit counterexample and a sharp amended theorem under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), and all downstream results remain valid and proved.

### 1. Theorem 3.1 (non-unique top singular value subdifferential)

- **Compiled statement**: Given a fixed SVD $S = U\,\mathrm{Diag}(\sigma(S))\,V^T$ whose largest singular value is not unique, the paper writes
  $$\partial r(S) = \mathrm{conv}\{\sigma_i(S) u_i v_i^T \mid i : \sigma_i(S) = \sigma_{\max}(S)\} - \frac{1}{\nu} S.$$
- **Note**: For a fixed orthogonal SVD $(U, V)$, the right-hand side is strictly smaller than $\partial_M r(S)$ whenever the top singular value has multiplicity $\ge 2$, because Lewis's subdifferential characterization (Theorem B.14) quantifies over *all* orthogonal SVDs $S = U\,\mathrm{Diag}(\sigma(S))\,V^T$.
- **Counterexample**: For $S = I_2$ with the identity SVD $(U_0, V_0) = (I_2, I_2)$, every matrix in the fixed-SVD convex hull is diagonal, whereas $G = \begin{pmatrix} 0 & 1/2 \\ 1/2 & 0 \end{pmatrix}$ belongs to $\partial_M r(I_2)$ via the Hadamard SVD $U = V = \frac{1}{\sqrt{2}}\begin{pmatrix} 1 & 1 \\ 1 & -1 \end{pmatrix}$. Proved in `Papers.arxiv_2410_00169.exists_mem_matrixLimitingSubdiff_not_mem_fixed_svd_subdiff` (`RegularizerDerivative.lean`).
- **Formalization**: Taking the union over all orthogonal SVDs $S = U\,\mathrm{Diag}(\sigma(S))\,V^T$ yields the exact Mordukhovich subdifferential; proved in `Papers.arxiv_2410_00169.mem_matrixLimitingSubdiff_condRegularizer_iff` and `Papers.arxiv_2410_00169.matrixLimitingSubdiff_condRegularizer_eq_iUnion_convexHull`.
- **Minor proof slips**: In Appendix C (Proof of Theorem 3.1), the proof writes $r(S) = f(\sigma(S)) + g(\sigma(S))$ with positive $g$ instead of $-g$ (with the minus sign restored when computing $\nabla(g \circ \sigma)(S)$) and writes $\frac{1}{N} S$ instead of $\frac{1}{\nu} S$ in the final display.

### 2. Theorem 3.2 (strict descent of the condition number)

- **Compiled statement**: Assuming only that $\sigma_1(S) > \sigma_i(S)$ for $i \in \{2, \dots, \nu\}$, the theorem asserts that there exists $L \in (0, 1]$ such that $\kappa(S - \lambda \nabla r(S)) < \kappa(S)$ for all $\lambda \in (0, L]$.
- **Note**: When $\mathrm{rank}(S) = 1$ (with $\nu \ge 2$), the top singular value $\sigma_1(S) > 0 = \sigma_i(S)$ is unique, yet $\kappa(S) = 1$ already attains the global minimum of $\kappa$ on nonzero matrices. Moreover, the proof's step $\sigma_1(S) = \alpha \sigma_2(S)$ in Appendix C implicitly assumes $\sigma_2(S) > 0$, i.e., $\mathrm{rank}(S) \ge 2$ (and similarly excludes $S = 0$ when $\nu = 1$).
- **Counterexample**: For the rank-1 matrix $A = \mathrm{diag}(1, 0) \in \mathbb{R}^{2 \times 2}$, $A \ne 0$, $r$ is differentiable at $A$, and $\sigma_1(A) = 1 > 0 = \sigma_2(A)$, yet for every $\lambda \in (0, 1]$, $A - \lambda \nabla r(A) = (1 - \lambda/2) A$ has $\kappa(A - \lambda \nabla r(A)) = 1 = \kappa(A)$. Proved in `Papers.arxiv_2410_00169.not_descent_on_exMatA` (`DescentStep.lean`).
- **Formalization**: Adding the sharp hypothesis $\mathrm{rank}(S) \ge 2$ (equivalently $\kappa(S) > 1$ under uniqueness of $\sigma_1(S)$, proved in `one_lt_matCondNumber_iff_two_le_rank_of_unique_max`) restores the theorem and both Case 1 and Case 2 formulas. Proved in `Papers.arxiv_2410_00169.exists_step_matCondNumber_lt_of_unique_max` and `Papers.arxiv_2410_00169.exists_step_matCondNumber_lt_of_one_lt_cond`.

### 3. Appendix B, Theorem B.7 (differentiability vs. subdifferentials)

- **Compiled statement**: For any function $f : \mathbb{R}^n \to \mathbb{R}$ differentiable at $x \in \mathbb{R}^n$, the theorem claims $\partial f(x) = \partial_M f(x) = \{\nabla f(x)\}$.
- **Note**: Mere Fréchet differentiability at $x$ implies neither $\partial f(x) = \{\nabla f(x)\}$ (which requires convexity) nor $\partial_M f(x) = \{\nabla f(x)\}$ (which requires continuous differentiability / strict differentiability at $x$, or convexity).
- **Counterexamples**:
  - For $f(x) = -\|x\|^2$ on $\mathbb{R}^1$ ($C^\infty$ at $0$ with $\nabla f(0) = 0$), the convex subdifferential is empty: $\partial f(0) = \emptyset \ne \{0\}$. Proved in `Papers.arxiv_2410_00169.subdifferential_negNormSq1D_ne_singleton_gradient` (`SubdifferentialCalculus.lean`).
  - For $f(x) = x_0^2 \sin(1/x_0)$ ($f(0) = 0$) on $\mathbb{R}^1$, $f$ is differentiable everywhere with $\nabla f(0) = 0$, yet $-e_0 \in \partial_M f(0)$ along $x_k = (2\pi(k+1))^{-1} e_0$, so $\partial_M f(0) \ne \{\nabla f(0)\}$. Proved in `Papers.arxiv_2410_00169.innerLimitingSubdiff_oscSqSin1D_ne_singleton_gradient`.
- **Formalization**: Both equalities hold when $f$ is convex and differentiable at $x$ (`subdifferential_eq_singleton_gradient_of_convex`, `innerLimitingSubdiff_eq_singleton_gradient_of_convex`), and $\partial_M f(x) = \{\nabla f(x)\}$ holds for arbitrary $f$ that is $C^1$ at $x$ (`innerLimitingSubdiff_eq_singleton_gradient_of_contDiffAt`).

### 4. Appendix B, Theorem B.9 (Mordukhovich subdifferential sum rule)

- **Compiled statement**: For proper, lsc, convex $f : \mathbb{R}^n \to \mathbb{R} \cup \{+\infty\}$ and differentiable $g : \mathbb{R}^n \to \mathbb{R}$, the theorem claims $\partial_M(f + g)(x) = \partial f(x) + \nabla g(x)$.
- **Note**: Mere differentiability of $g$ (even globally on $\mathbb{R}^n$) is insufficient; Mordukhovich's sum rule requires $g$ to be strictly differentiable (e.g., $C^1$) at $x$.
- **Counterexample**: Taking $f \equiv 0$ (proper, lsc, convex) and $g(x) = x_0^2 \sin(1/x_0)$ (differentiable everywhere on $\mathbb{R}^1$), $\partial f(0) + \{\nabla g(0)\} = \{0\}$, whereas $-e_0 \in \partial_M(f + g)(0)$. Proved in `Papers.arxiv_2410_00169.innerLimitingSubdiff_zero_add_oscSqSin1D_ne` (`SubdifferentialCalculus.lean`).
- **Formalization**: Assuming $g$ is $C^1$ at $x$ (`ContDiffAt ℝ 1 g x`), the sum rule holds; proved in `Papers.arxiv_2410_00169.innerLimitingSubdiff_add_coe_eq_subdifferential_add_gradient` and `Papers.arxiv_2410_00169.innerLimitingSubdiff_add_coe_eq_subdifferential_vadd_gradient` (and applies to the smooth quadratic term $-\frac{1}{2\nu}\|S\|_F^2$ in Theorem 3.1).

### 5. Appendix B, Definition B.12 (absolutely symmetric functions)

- **Compiled statement**: The first sentence defines $f : \mathbb{R}^q \to \mathbb{R}$ as *absolutely symmetric* if $f(\gamma) = f(\gamma^s)$ for every permutation $s$ of the components of $\gamma$, and then states "Equivalently, $f(Q\gamma) = f(\gamma)$ for all $Q \in \Lambda_q$" where $\Lambda_q$ is the group of signed (generalized) permutation matrices.
- **Note**: Permutation invariance alone does not imply invariance under sign flips, so the two sentences are not equivalent, and Lewis's convexity transfer (Theorem B.13) fails without sign-flip invariance.
- **Counterexample**: On $\mathbb{R}^1$, $f(x) = -x_0$ is permutation-invariant and convex, yet fails generalized-permutation invariance and $f \circ \sigma : \mathbb{R}^{1 \times 1} \to \mathbb{R}$ ($X \mapsto -|X_{0,0}|$) is not convex. Proved in `Papers.arxiv_2410_00169.negIdCoord1D_perm_invariant`, `convexOn_negIdCoord1D`, `not_isAbsolutelySymmetric_negIdCoord1D`, and `not_convexOn_negIdCoord1D_comp_singularValuesVec` (`SubdifferentialCalculus.lean`).
- **Formalization**: Defining absolute symmetry via invariance under both coordinate permutations and sign flips (equivalently all $Q \in \Lambda_q$) restores the equivalence and all Lewis theorems; proved in `Papers.arxiv_2410_00169.isAbsolutelySymmetric_iff_genPermMatrix` and `isAbsolutelySymmetric_iff_perm_and_neg`.

### Minor Typographical Notes (Non-Theorem Displays)

- In Section 4.3, Equation (4.3), the second regularization term is printed as $\lambda_2 \cdot (r(E_2) + r(E_2))$ rather than $\lambda_2 \cdot (r(E_2) + r(D_2))$ (contrast Table 2 and the surrounding prose in Section 4.3); the difference is recorded in `Papers.arxiv_2410_00169.autoencoderRegLoss_literal_typo_diff`.

## Source & Attribution

- **Title**: *(Almost) Smooth Sailing: Towards Numerical Stability of Neural Networks Through Differentiable Regularization of the Condition Number*
- **Author(s)**: Rossen Nenov, Daniel Haider, Peter Balazs
- **Copyright**: Copyright © 2024 Rossen Nenov, Daniel Haider, Peter Balazs (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.00169 (`arXiv:2410.00169v1`); arXiv cs.LG (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview & Scope

This directory contains a Lean 4 formalization of the mathematical theory in Nenov, Haider, and Balazs (`arXiv:2410.00169v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero external axiom pillars and zero open-conjecture axioms.

All theoretical definitions, theorems, examples, remarks, and proofs in Sections 1–3 and Appendices A–D are formalized in `namespace Papers.arxiv_2410_00169` on canonical `Matrix`, `Matrix.pinv`, `Matrix.singularValuesVec`, `TauCeti.subdifferential`, and `VariationalAnalysis.limitingSubdiff` carriers. Section 4 and Appendix D numerical experiments (MNIST classification/denoising accuracy tables and empirical least-squares plots) are empirical evaluations outside theorem-proving scope; their underlying regularized optimization objectives (Equations (4.1) and (4.3), and Tikhonov least squares) and exact gradient/minimizer characterizations are formalized in `DescentStep.lean`.

Appendix B unitarily invariant results cover the full paper generality without narrowing:
- Theorem B.13 is proved over $\mathbb{C}^{m \times n}$ (`convex_and_lowerSemicontinuous_comp_singularValuesVec_iff_paper`) and generally over any `[RCLike 𝕜]` (`convex_and_lowerSemicontinuous_comp_singularValuesVecK_iff`), alongside the real specialization (`convex_and_lowerSemicontinuous_comp_singularValuesVec_real_iff_paper`) and the explicit complex unitary witness `complex_unitary_singularValuesVecK_witness` on $\begin{pmatrix} i & 0 \\ 0 & 1 \end{pmatrix}$.
- Theorem B.15 is proved for extended-real convex absolutely symmetric functions $f : \mathbb{R}^q \to (-\infty, +\infty]$ (`differentiableAt_comp_singularValuesVec_iff_paper`, `hasFDerivAt_comp_singularValuesVec_paper`, `hasGradientAt_and_gradient_comp_singularValuesVec_paper` via `DifferentiableAtEReal`), together with globally finite real-valued specializations (`..._real_iff_paper`, `..._real_paper`) and extended-real convex-barrier witnesses on `barrierNormSq`.

Five statements in `arXiv:2410.00169v1` require mild hypothesis or statement repairs (fixed-SVD subdifferential in Theorem 3.1, rank-1 exclusion in Theorem 3.2, convexity/`C¹` hypotheses in Theorems B.7 and B.9, and sign-flip invariance in Definition B.12). For each, we prove both an explicit counterexample and the sharp amended theorem; see [Formalization Notes](#formalization-notes).

## Module Map

### Paper Modules (`Papers/arxiv_2410_00169/`)

- `Papers/arxiv_2410_00169/ConditionNumber.lean`: Generalized condition number `matCondNumber` (Equation (1.1)), regularizer `condRegularizer` (Equation (2.1)), pseudoinverse operator norm identity, Theorem 2.1, Theorem 2.2, and Appendix A discontinuity Example A.1.
- `Papers/arxiv_2410_00169/SubdifferentialCalculus.lean`: Appendix B extended-real definitions (Definitions B.1, B.2, B.4, B.10; Remarks B.3, B.5), Theorems B.6, B.7, B.8, B.9, B.11, and Definition B.12, with counterexamples and repairs.
- `Papers/arxiv_2410_00169/UnitarilyInvariantConvexity.lean`: Appendix B Theorem B.13 over `ℂ`, `[RCLike 𝕜]`, and `ℝ` (`singularValuesVecK`, `[RCLike 𝕜]` SVD and von Neumann / Fenchel-conjugate transfer), plus a concrete `2 × 2` complex unitary witness.
- `Papers/arxiv_2410_00169/UnitarilyInvariantGradient.lean`: Appendix B Theorems B.14 and extended-real B.15 (plus real-valued specializations and extended-real convex-barrier witnesses on `barrierNormSq`).
- `Papers/arxiv_2410_00169/RegularizerDerivative.lean`: Theorem 3.1 (smooth gradient for unique top singular value, union-over-all-SVDs limiting subdifferential, and fixed-SVD counterexample), codimension-2 nullity of symmetric matrices with repeated eigenvalues, and Section 3 Remark 3.1 on Lebesgue-a.e. and probability-1 differentiability under independent continuous (PDF) entries.
- `Papers/arxiv_2410_00169/DescentStep.lean`: Theorem 3.2 (Case 1 and Case 2 exact formulas, rank-1 counterexample, and adjusted formulation under `2 ≤ S.rank` / `1 < matCondNumber S`), Section 4 regularized objectives (Equations (4.1) and (4.3)), Appendix D Tikhonov contrast and normal equations, and concrete `2 × 3` joint non-vacuity witnesses.

### Reusable Supporting Modules (`PaperLib/Analysis/Matrix/`)

- `PaperLib/Analysis/Matrix/UnitarilyInvariantConvex.lean`: Generalized permutation matrices, absolutely symmetric functions, rectangular diagonal embedding `Matrix.diagRect`, singular value vector `Matrix.singularValuesVec`, Hoffman–Wielandt Lipschitz continuity, and orthogonal invariance representation.
- `PaperLib/Analysis/Matrix/SimultaneousSVD.lean`: Von Neumann trace inequality in Frobenius form and Lewis (1995) Theorem 2.2 characterizing simultaneous orthogonal SVD at trace equality.
- `PaperLib/Analysis/Matrix/UnitarilyInvariantCalculus.lean`: Frobenius dual pairing, Legendre–Fenchel conjugate commute $(f \circ \sigma)^\star = f^\star \circ \sigma$, convexity/lsc transfer, Lewis (1995) Theorem 3.1 subdifferential characterization, and Corollary 3.2 gradient formula.

## Correspondence with `arXiv:2410.00169v1`

| Paper Item | Lean Declaration (`Papers.arxiv_2410_00169.*`) | Notes |
| --- | --- | --- |
| Equation (1.1), $\|S^\dagger\|_2 = \sigma_{\min>0}^{-1}$ (Section 2) | `matCondNumber`, `opNorm_pinv_eq_inv_minPosSingularValue`, `matCondNumber_eq_div`, `one_le_matCondNumber` | Exact match |
| Equation (2.1), Equation (2.2) | `condRegularizer`, `two_mul_condRegularizer_eq` | Exact match |
| Theorem 2.1 | `condRegularizer_nonneg`, `condRegularizer_eq_zero_iff` | Exact match |
| Theorem 2.2 (proof in Appendix C) | `matCondNumber_le_exp_condRegularizer` | Exact match |
| Theorem 3.1 (proof in Appendix C) | `hasFDerivAt_condRegularizer_of_unique_max`, `differentiableAt_condRegularizer_of_unique_max`, `gradient_condRegularizer_of_unique_max`, `mem_matrixLimitingSubdiff_condRegularizer_iff`, `matrixLimitingSubdiff_condRegularizer_eq_iUnion_convexHull`, `exists_mem_matrixLimitingSubdiff_not_mem_fixed_svd_subdiff` | Smooth branch exact; subdifferential repaired to union over all SVDs (see `## Formalization Notes`) |
| Theorem 3.2 (proof in Appendix C) | `condRegDescentStep_rank_and_matCondNumber_case1`, `condRegDescentStep_rank_and_matCondNumber_case2`, `exists_step_matCondNumber_lt_of_unique_max`, `exists_step_matCondNumber_lt_of_one_lt_cond`, `not_descent_on_exMatA` | Repaired with `2 ≤ S.rank` / `1 < matCondNumber S` (see `## Formalization Notes`) |
| Section 3, Remark 3.1 | `repeatedEigenvalueSet_subset_rank_sub_two_add_span_one`, `volume_repeatedEigenvalueSet_eq_zero`, `ae_distinct_singularValues_of_ac`, `ae_differentiableAt_condRegularizer`, `ae_distinct_eigenvalues_transpose_mul_of_ac`, `prob_differentiableAt_condRegularizer_of_iIndepFun_hasPDF` | Exact a.e. and random-initialization smoothness |
| Section 4 objectives (Equations (4.1), (4.3)) & Appendix D | `regLeastSquaresLoss`, `gradient_regLeastSquaresLoss`, `multiLayerRegLoss`, `autoencoderRegLoss`, `tikhonovLeastSquaresLoss`, `matCondNumber_tikhonovDescentStep`, `isMinOn_tikhonovLeastSquaresLoss_iff_normalEq`, `strict_min_tikhonovLeastSquaresLoss_of_normalEq` | Objectives, gradients, Tikhonov scale invariance & normal equations |
| Appendix A, Example A.1 | `exMatA`, `exMatE`, `pinv_exMatA_add_smul_exMatE`, `matCondNumber_exMatA`, `matCondNumber_exMatA_add_smul_exMatE`, `tendsto_matCondNumber_exMatA_atTop`, `not_continuousAt_matCondNumber_exMatA` | Exact match |
| Appendix B, Definitions B.1, B.2, B.4, B.10 & Remarks B.3, B.5 | `IsProperERealFun`, `effDomEReal`, `IsConvexERealFun`, `DifferentiableAtEReal`, `subdifferential_eq_empty_of_notMem_effDom`, `mem_innerFrechetSubdiff_iff_liminf`, `mem_innerLimitingSubdiff_iff_tendsto` | Exact match |
| Appendix B, Theorem B.6 | `innerLimitingSubdiff_eq_subdifferential_of_convex` | Exact match |
| Appendix B, Theorem B.7 | `subdifferential_negNormSq1D_ne_singleton_gradient`, `innerLimitingSubdiff_oscSqSin1D_ne_singleton_gradient`, `subdifferential_eq_singleton_gradient_of_convex`, `innerLimitingSubdiff_eq_singleton_gradient_of_convex`, `innerLimitingSubdiff_eq_singleton_gradient_of_contDiffAt` | Counterexamples + sharp convex and `C¹` repairs (see `## Formalization Notes`) |
| Appendix B, Theorem B.8 | `hasGradientAt_toReal_of_subdifferential_eq_singleton`, `differentiableAt_and_gradient_toReal_of_subdifferential_eq_singleton`, `differentiableAt_and_gradient_of_subdifferential_eq_singleton` | Exact match |
| Appendix B, Theorem B.9 | `innerLimitingSubdiff_zero_add_oscSqSin1D_ne`, `innerLimitingSubdiff_add_coe_eq_subdifferential_add_gradient`, `innerLimitingSubdiff_add_coe_eq_subdifferential_vadd_gradient` | Counterexample + sharp `C¹` repair (see `## Formalization Notes`) |
| Appendix B, Theorem B.11 | `pointwiseMaxFun`, `activeMaxIndices`, `subdifferential_pointwiseMaxFun_eq`, `innerLimitingSubdiff_pointwiseMaxFun_eq` | Exact match |
| Appendix B, Definition B.12 | `isAbsolutelySymmetric_iff_genPermMatrix`, `isAbsolutelySymmetric_iff_perm_and_neg`, `not_isAbsolutelySymmetric_negIdCoord1D`, `not_convexOn_negIdCoord1D_comp_singularValuesVec` | Sign-flip discrepancy documented in `## Formalization Notes` |
| Appendix B, Theorem B.13 | `convex_and_lowerSemicontinuous_comp_singularValuesVecK_iff`, `convex_and_lowerSemicontinuous_comp_singularValuesVec_iff_paper`, `convex_and_lowerSemicontinuous_comp_singularValuesVec_real_iff_paper`, `convexOn_comp_singularValuesVec_iff_paper`, `complex_unitary_singularValuesVecK_witness` | Exact match over `ℂ`, `[RCLike 𝕜]`, and `ℝ`, plus `2 × 2` complex witness |
| Appendix B, Theorem B.14 | `subdifferential_comp_singularValuesVec_eq`, `limitingSubdiff_comp_singularValuesVec_eq` | Exact match |
| Appendix B, Theorem B.15 | `differentiableAt_comp_singularValuesVec_iff_paper`, `hasFDerivAt_comp_singularValuesVec_paper`, `hasGradientAt_and_gradient_comp_singularValuesVec_paper`, `differentiableAt_comp_singularValuesVec_real_iff_paper`, `hasFDerivAt_comp_singularValuesVec_real_paper`, `hasGradientAt_and_gradient_comp_singularValuesVec_real_paper`, `differentiableAtEReal_barrierNormSq_comp_zero`, `not_differentiableAtEReal_barrierNormSq_comp_diag`, `hasGradientAt_and_gradient_barrierNormSq_comp_zero` | Exact match for extended-real `f : ℝ^q → (-∞, +∞]` and finite `ℝ`-valued specializations |
| Non-vacuity joint witnesses | `witnessRectMat_joint_properties`, `witnessOptRectMat_joint_properties` | Concrete `2 × 3` matrices satisfying all hypotheses jointly |
