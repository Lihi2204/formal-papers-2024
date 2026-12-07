# Formalization of *A Constrained Least-Squares Ghost Sample Points (CLS-GSP) Method for Differential Operators on Point Clouds*

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

## Formalization Notes

Source verified against `yinchuleu24_NoFormat.tex` (`arXiv:2407.06467`, submitted July 8, 2024).

### 1. Lemma 2 (, lines 653–664): Missing Full-Column-Rank Hypothesis on $[\boldsymbol{\Psi}\ \mathbf{P}]$

- **Compiled source statement** (`yinchuleu24_NoFormat.tex`, lines 653–664):
  > *Assume the RBF function has the form $\phi(r)=f(cr^2)$ with $f \in C^2[0,\infty)$ where $c$ is the shape parameter. If both matrices $\boldsymbol{\Psi}$ and $\begin{pmatrix} \boldsymbol{\Psi} & \mathbf{P}\\ \hat{\mathbf{P}}^T & \mathbf{0} \end{pmatrix}$ are full rank, we have $\left\|\begin{pmatrix} \mathbf{w}_{A}\\ \mathbf{w}_{B} \end{pmatrix}\right\|=O\left(h^{-2}\right)$ as $h$ approaches to $0$ for any vector norm while keeping $ch^2$ as constant.*

- **Note**:
  Even when **both** $\boldsymbol{\Psi} \in \mathbb{R}^{n \times d}$ and the full saddle-point matrix $M(h) = \begin{pmatrix} \boldsymbol{\Psi} & \mathbf{P}(h) \\ \hat{\mathbf{P}}(h)^T & \mathbf{0} \end{pmatrix} \in \mathbb{R}^{(n+l) \times (d+l)}$ have full rank (and in fact are square and invertible for every $h \neq 0$), the $n \times (d+l)$ sample evaluation block $[\boldsymbol{\Psi}\ \mathbf{P}]$ can fail to have full column rank $d + l$ (for example when $n = d < d + l$). In that regime, the Lagrange multiplier block $\mathbf{w}_B(h)$ can grow strictly faster than $O(h^{-2})$ (such as $\Theta(h^{-3})$ for $k = 1$, or $\Theta(h^{-4})$ for $k = 2$).

- **Lean counterexample**:
  In `Papers/arxiv_2407_06467/Errata.lean`, take $D = 1$, $k = 1$ ($l = 1$), $n = d = 1$ with $x_1 = 1$ (`erratumSample1D`), $\hat{x}_1 = 1$ (`erratumGhost1D`), Inverse Quadratic profile $f(r) = (1 + r)^{-1}$ (`iqProfile`, $C^2$ on $[0, \infty)$), and $c_0 = 1 \ge 0$. For every $h \neq 0$, $\boldsymbol{\Psi} = (1/2)$ is $1 \times 1$ invertible (`erratum_lemma2_psi_injective`) and $M(h) = \begin{pmatrix} 1/2 & h \\ h & 0 \end{pmatrix}$ is $2 \times 2$ invertible (`erratum_lemma2_saddle_injective`), yet $\mathbf{w}_B(h) = \frac{1}{2} h^{-3}$, disproving the $O(h^{-2})$ weight bound (`erratum_lemma2_unconditioned_false`).

- **Amended formalization**:
  In `Papers/arxiv_2407_06467/WeightScaling.lean`, `clsLaplacianWeightsA_scaled_bound` and `clsLaplacianWeights_scaled_isBigO` assume full column rank (`Function.Injective (...).mulVec`) of the unscaled $n \times (d + l)$ sample block `Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)` (which implies $n \ge d + l$ and full column rank of $M(h)$ for all $h \neq 0$ via `injective_mulVec_scaledSaddle`).

---

### 2. Proof of Lemma 2 (, lines 685–720): Discontinuity of $M(h)^\dagger$ at $h = 0$

- **Compiled source argument** (`yinchuleu24_NoFormat.tex`, lines 691–692 and 697–720):
  The proof claims $\left\|\begin{pmatrix} \boldsymbol{\Psi} & \mathbf{P} \\ \hat{\mathbf{P}}^T & \mathbf{0} \end{pmatrix}^\dagger\right\| = O(1)$ by applying the perturbation expansion $(A + B)^\dagger = A^\dagger - A^\dagger B A^\dagger + O(B^2)$ with $A = \begin{pmatrix} \boldsymbol{\Psi} & \mathbf{0} \\ \mathbf{0} & \mathbf{0} \end{pmatrix}$ and $B = \begin{pmatrix} \mathbf{0} & \mathbf{P} \\ \hat{\mathbf{P}}^T & \mathbf{0} \end{pmatrix}$ to conclude $\left\|M(h)^\dagger\right\| = \left\|A^\dagger\right\| + O(h)$.

- **Note**:
  For every polynomial degree $k \ge 1$ ($l \ge 1$), $\operatorname{rank}(M(h)) = d + l > d = \operatorname{rank}(A)$ for $h \neq 0$. Because the rank changes at $h = 0$, the Moore–Penrose pseudoinverse is discontinuous at $A$, and $\|M(h)^\dagger\|$ diverges as $\Omega(h^{-k})$ as $h \to 0^+$ even when $[\boldsymbol{\Psi}\ \mathbf{P}]$ has full column rank $d + l$. The conclusion $\|\mathbf{w}(h)\| = O(h^{-2})$ nevertheless holds under full column rank of $[\boldsymbol{\Psi}\ \mathbf{P}]$ because the right-hand side $\begin{pmatrix} \Delta \boldsymbol{\psi}(0) \\ \Delta \mathbf{P}(0) \end{pmatrix}$ vanishes on all monomials of degree $\neq 2$, matching the $h^{-2}$ diagonal preconditioning of the quadratic block.

- **Lean counterexamples**:
  In `Papers/arxiv_2407_06467/Errata.lean`, `erratum_lemma2_pinv_not_isBigO_one_1d` exhibits an entry of $M(h)^\dagger$ equal to $-\frac{1}{2} h^{-2}$ on the 1D system, and `erratum_lemma2_pinv_not_isBigO_one_witness2d` proves that even on the full-column-rank 2D witness (`witnessSamples2D`, `witnessGhosts2D`, $k = 2$), the entries of $M(h)^\dagger$ cannot remain $O(1)$ as $h \to 0^+$.

---

### 3. Theorem 1 (, lines 594–597): Missing Full-Column-Rank Hypothesis on $[\boldsymbol{\Psi}\ \mathbf{P}]$

- **Compiled source statement** (`yinchuleu24_NoFormat.tex`, lines 594–597):
  > *Assume $u\in C^{k+1}$. Additionally, we assume that the RBF function $\phi$ has the form $\phi(r;c)=f(cr^2)$ with the shape parameter $c$, where $f\in C^2[0,\infty)$. If the sample points $h\mathbf{x}_i$ are taken with $h\to 0$, keeping $ch^2$ constant, and the polynomial basis contains elements up to order $k$, then the approximation (\ref{eqn-laplacian}) is consistent of order $k-1$, i.e., $\left\vert \mathbf{w}_A^T \bu - \Delta u(\mathbf{0}) \right\vert=O\left(h^{k-1}\right)$ as $h$ approaches to $0$.*

- **Note**:
  The theorem statement omits the rank assumption on $[\boldsymbol{\Psi}\ \mathbf{P}]$ (used in its proof via Lemma 1 and Lemma 2). When $[\boldsymbol{\Psi}\ \mathbf{P}]$ lacks full column rank, the polynomial-moment identity $\mathbf{P}^T \mathbf{w}_A = \Delta \mathbf{P}(0)$ fails, and $|\mathbf{w}_A(h)^T \mathbf{u}(h) - \Delta u(0)|$ need not converge to $0$ as $h \to 0^+$.

- **Lean counterexample**:
  In `Papers/arxiv_2407_06467/Errata.lean`, `erratum_thm1_unconditioned_false` takes $D = 1$, $k = 2$, $n = d = 1$ with $x_1 = 1$, $\hat{x}_1 = 1$, $f = \mathrm{iqProfile} \in C^2[0, \infty)$, $c_0 = 1$, and $u(z) = z_1^2 \in C^\infty$. Here $\Delta u(0) = 2$ while $\Delta_{\mathrm{CLS}}^{(h)} u(0) = \frac{2h^2}{1 + h^2}$, so $|\Delta_{\mathrm{CLS}}^{(h)} u(0) - \Delta u(0)| = \frac{2}{1 + h^2}$ is not $O(h^{2-1}) = O(h)$ as $h \to 0^+$.

- **Amended formalization**:
  In `Papers/arxiv_2407_06467/Consistency.lean`, `clsLaplacianApprox_scaled_consistency` and `isConsistentOfOrder_clsLaplacianApprox_scaled` include `hk : 1 ≤ k` and the full-column-rank hypothesis on `Matrix.fromCols (clsPsiMatrix f c₀ x xHat) (clsPolyMatrix D k x)`.

## Source & Attribution

- **Title**: *A Constrained Least-Squares Ghost Sample Points (CLS-GSP) Method for Differential Operators on Point Clouds*
- **Author(s)**: Ningchen Ying, Kwunlun Chu, Shingyu Leung
- **Copyright**: Copyright © 2024 Ningchen Ying, Kwunlun Chu, Shingyu Leung (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2407.06467 (`arXiv:2407.06467v1`, submitted July 8, 2024); arXiv math.NA (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers all analytical definitions, matrix formulations, algebraic reproduction properties, and asymptotic consistency theorems from Ying, Chu, and Leung (`arXiv:2407.06467`, Sections 2–3), together with the mathematical definitions and structural properties underlying the Poisson collocation and Laplace–Beltrami eigenvalue examples (Sections 4.2, 4.4, and 4.5).

- **Repaired Section 3.2 statements**: Lemma 3.2 and Theorem 3.1 are proved in amended form under the full-column-rank hypothesis on the sample block $[\boldsymbol{\Psi}\ \mathbf{P}]$, via diagonal preconditioning of the normal system rather than the unscaled pseudoinverse perturbation expansion in the preprint. Explicit counterexamples to the unconditioned statements and intermediate pseudoinverse bound are formalized on genuine Euclidean carriers and documented in `## Formalization Notes`.
- **Numerical experiments boundary**: Empirical MATLAB simulations, convergence plots, and numerical tables in Section 4 are not executed as numerical runs; the exact test-function Laplacians, superconvergence under vanishing derivatives, Poisson collocation matrices, tangent-plane projection, Geršgorin eigenvalue non-negativity, and spherical harmonic error metrics are formalized.

## Module & Section Mapping

| Paper Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2.1: Monomial counts | [`Defs.lean`](Papers/arxiv_2407_06467/Defs.lean) | `NonconstMonomial`, `card_nonconstMonomial`, `card_nonconstMonomial_two`, `card_nonconstMonomial_three` |
| Section 3.2 (line 666): RBF profiles & $C^2[0, \infty)$ regularity | [`Defs.lean`](Papers/arxiv_2407_06467/Defs.lean) | `iqProfile`, `mqProfile`, `gaProfile`, `imqProfile`, `contDiffOn_iqProfile`, `contDiffOn_mqProfile`, `contDiffOn_gaProfile`, `contDiffOn_imqProfile` |
| Section 2.2 & Section 3.2 (lines 722–733): Modified basis & origin Laplacian | [`Defs.lean`](Papers/arxiv_2407_06467/Defs.lean) | `radialSqKernel`, `clsGspBasis`, `clsGspBasis_zero`, `clsGspBasisAt`, `contDiff_clsGspBasis`, `laplacian_clsGspBasis_zero`, `laplacian_clsGspBasis_zero_radial_deriv` |
| Section 2.1: LS-GSP system & primal-dual weights | [`OperatorSystem.lean`](Papers/arxiv_2407_06467/OperatorSystem.lean) | `lsRbfMatrix`, `fullPolyMatrix`, `lsSaddleMatrix`, `lsCoeffs`, `lsReconstruct`, `lsOperatorWeights`, `lsOperatorApprox`, `lsOperatorApprox_eq_sum_weights` |
| Section 2.2 & Section 3.1: CLS-GSP system, center interpolation, general center | [`OperatorSystem.lean`](Papers/arxiv_2407_06467/OperatorSystem.lean) | `clsPsiMatrix`, `clsPolyMatrix`, `clsSaddleMatrix`, `clsCoeffs`, `clsReconstruct`, `clsReconstruct_zero`, `clsReconstruct_eq_eliminated_lsReconstruct`, `clsLaplacianWeights`, `clsLaplacianApprox`, `clsLaplacianApprox_eq_clsReconstruct_laplacian`, `clsReconstructAt`, `clsLaplacianApproxAt_eq_shift` |
| Sections 2, 4.2, 4.4, 4.5: Ghost geometries, test functions, Poisson collocation, surface LB, eigenvalue errors | [`Applications.lean`](Papers/arxiv_2407_06467/Applications.lean) | `meanSampleRadius`, `halfMaxSampleRadius`, `circleGhostPoints2D`, `laplacian_exp_neg_norm_sq_zero`, `isConsistentOfOrder_u1_exp_neg_norm_sq`, `laplacian_cos_sub_sin_zero`, `clsPoissonInteriorMatrix`, `clsPoissonBoundaryMatrix`, `clsPoissonRHS`, `clsPoissonInteriorMatrix_mulVec_eq_clsPoissonRHS_iff`, `clsPoissonInteriorMatrix_mulVec_eq_clsPoissonRHS_of_mem_euclideanPolySubspace`, `tangentPlaneProject`, `clsTangentLaplacianApprox`, `clsTangentLaplacianApprox_eq_of_mem_euclideanPolySubspace`, `re_eigenvalue_nonneg_of_diag_dominant`, `sphericalHarmonicExactEig`, `sphericalHarmonicRelL2Error`, `sphericalHarmonicRelLInfError`, `sphericalHarmonicRelL2Error_le_relLInfError` |
| Section 2.1: Reduction of LS-GSP to RBF-FD when $d = n$ and $\hat{\mathbf{x}} = \mathbf{x}$ | [`Reproduction.lean`](Papers/arxiv_2407_06467/Reproduction.lean) | `lsSaddleMatrix_self_isSymm`, `lsSaddleMatrix_polyharmonic_self_eq`, `lsCoeffs_polyharmonic_self_eq` |
| Section 3.2 (, Lemma 3.1), monomial Laplacians, polynomial reproduction | [`Reproduction.lean`](Papers/arxiv_2407_06467/Reproduction.lean) | `clsLaplacianWeightsA_poly_moment`, `laplacian_euclideanMonomial_zero_eq`, `clsLaplacianWeightsA_two_one_moment`, `laplacian_euclideanMonomial_two_two_basis`, `clsReconstruct_eq_of_mem_euclideanPolySubspace`, `clsLaplacianApprox_eq_of_mem_euclideanPolySubspace`, `clsLaplacianApproxAt_eq_of_mem_euclideanPolySubspace` |
| Section 3.2 (, amended Lemma 3.2): $h$-scaling & $O(h^{-2})$ weight bound in componentwise and arbitrary seminorm / vector-norm forms | [`WeightScaling.lean`](Papers/arxiv_2407_06467/WeightScaling.lean) | `radialSqKernel_scaled`, `clsPsiMatrix_scaled`, `clsPolyMatrix_scaled`, `laplacian_clsGspBasis_zero_scaled`, `scaledGramMatrix`, `isUnit_scaledGramMatrix_zero`, `clsLaplacianWeights_scaled_eq`, `clsLaplacianWeightsA_scaled_bound`, `clsLaplacianWeights_scaled_isBigO`, `clsLaplacianWeights_scaled_seminorm_isBigO` |
| Section 3.2 (, , amended Theorem 3.1) & Section 4.2: Consistency of order $k - 1$ and even-function superconvergence | [`Consistency.lean`](Papers/arxiv_2407_06467/Consistency.lean) | `IsConsistentOfOrder`, `isConsistentOfOrder_iff_isBigO`, `taylorPolySubspace`, `laplacian_taylorPolySubspace_zero`, `norm_sub_taylorPolySubspace_le`, `clsLaplacianApprox_scaled_sub_laplacian_eq`, `clsLaplacianApprox_scaled_consistency`, `isConsistentOfOrder_clsLaplacianApprox_scaled`, `isConsistentOfOrder_clsLaplacianApproxAt_scaled`, `iteratedFDeriv_eq_zero_of_even`, `isConsistentOfOrder_succ_of_iteratedFDeriv_eq_zero`, `isConsistentOfOrder_succ_of_even` |
| Section 3.2: Concrete 2D intended-domain inhabitation witnesses | [`Witnesses.lean`](Papers/arxiv_2407_06467/Witnesses.lean) | `witnessSamples2D`, `witnessGhosts2D`, `injective_mulVec_witnessB`, `injective_mulVec_witnessSaddle`, `clsLaplacianApprox_witness_sq`, `witness_scaled_weights_isBigO`, `witness_scaled_consistency` |
| Section 3.2: Counterexamples to unconditioned Lemma 3.2, pseudoinverse bound, and Theorem 3.1 | [`Errata.lean`](Papers/arxiv_2407_06467/Errata.lean) | `erratum_lemma2_psi_injective`, `erratum_lemma2_saddle_injective`, `erratum_lemma2_unconditioned_false`, `erratum_lemma2_pinv_not_isBigO_one_1d`, `erratum_lemma2_pinv_not_isBigO_one_witness2d`, `erratum_thm1_unconditioned_false` |
| Root export module | [`../arxiv-2407.06467.lean`](Papers/arxiv_2407_06467/) | Re-exports all modules of `Papers.arxiv_2407_06467` |
