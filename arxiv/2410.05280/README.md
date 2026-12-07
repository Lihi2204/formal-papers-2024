# Formalization of *Sampling Spiked Wishart Eigenvalues* (`arXiv:2410.05280v1`)

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of the mathematical definitions, inductive
Householder $(k+1)$-diagonal reduction, main eigenvalue sampling equivalence (Theorem 3.1),
pseudo-Wishart rank bounds, and reparametrization gradient formulas of:

- **Author**: Thomas G. Brooks
- **Title**: *Sampling Spiked Wishart Eigenvalues*
- **Version**: `arXiv:2410.05280v1` (`sampling_spiked_wishart_eigenvalues.tex`)

All declarations live in `namespace Papers.arxiv_2410_05280` and are proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) on canonical `Mathlib` and `TauCeti` carriers
(`Matrix (Fin m) (Fin n) ℝ`, `Matrix.orthogonalGroup`, `Matrix.IsHermitian.eigenvalues₀`,
`LinearMap.singularValues`, `MeasureTheory.Measure.pi`, `ProbabilityTheory.gaussianReal`,
`TauCeti.Probability.chiMeasure`, and `TauCeti.Probability.wishartGram`).

## Scope & Mathematical Overview

1. **Preliminaries and Isotropic Gaussian Invariance (Sections 1–2 & Section 3 prelude)**:
   - `Householder.lean` formalizes the Euclidean 2-norm `euclidNorm`, the Householder reflection
     $\mathbf{R} = \mathbf{I} - 2 v v^T$ (`householderMatrix`) for unit vectors $v$, and the
     canonical Borel-measurable alignment reflection `householderAlign` mapping any vector
     $w \in \mathbb{R}^{d+1}$ to $\lVert w \rVert_2 e_1$ under both left and right multiplication
     (`householderAlign_mulVec`, `vecMul_householderAlign`,
     `exists_householderMatrix_mulVec_eq_euclidNorm_single`).
   - For i.i.d. $N(0, \sigma^2)$ coordinates, $\lVert w \rVert_2$ has law $\sigma \chi_d$
     (`map_euclidNorm_pi_gaussianReal`, `hasLaw_euclidNorm_gaussian`).
   - For any $m \times n$ data matrix $\mathbf{G}$, `wishartMatrix G = G * Gᵀ` is symmetric and
     positive semidefinite, its decreasingly ordered eigenvalues `wishartEigenvalues G` and singular
     values `(Matrix.toEuclideanLin G).singularValues` are invariant under two-sided orthogonal
     transformations $\mathbf{U}\mathbf{G}\mathbf{V}$, and the singular values of $\mathbf{G}$
     equal the square roots of the eigenvalues of $\mathbf{W} = \mathbf{G}\mathbf{G}^T$
     (`singularValues_eq_sqrt_wishartEigenvalues`).
   - If an isotropic Gaussian row $\mathbf{G}_{i,\cdot} \sim N(0, \sigma_i^2 \mathbf{I}_n)$ is
     independent of a random orthogonal matrix $\mathbf{R} \in O(n)$, then
     $(\mathbf{G}\mathbf{R})_{i,\cdot}$ is independent of $\mathbf{R}$ and has the same
     $N(0, \sigma_i^2 \mathbf{I}_n)$ distribution (`hasLaw_vecMul_random_orthogonal_of_indepFun`).
2. **Block-Embedded Householder Transformations and Inductive $(k+1)$-Diagonal Reduction
   (Section 3)**:
   - `BlockHouseholder.lean` formalizes product measures on matrices `matrixPiMeasure`, the
     entrywise independence characterization `hasLaw_matrixPiMeasure_iff`, matrix transposition on
     product measures `map_transpose_matrixPiMeasure`, block-embedded tail orthogonal matrices
     $\mathrm{diag}(\mathbf{I}_t, \mathbf{Q}) \in O(N)$ (`blockDiagOneTail`), and the unified
     pivot-tail Householder product-measure pushforward theorem `map_pivot_tail_householder_pi`.
   - `Bidiagonalization.lean` formalizes the inductive two-sided Householder reduction sequence
     $\mathbf{G}_0 = \mathbf{G}$ and
     $\mathbf{G}_i = \mathrm{diag}(\mathbf{I}, \mathbf{L}_i) \mathbf{G}_{i-1}
     \mathrm{diag}(\mathbf{I}, \mathbf{R}_i)$ (`rightStepOrthogonal`, `rightStepMatrix`,
     `leftStepOrthogonal`, `leftStepMatrix`, `reductionStep`, `reductionSeq`), proves that
     $\mathbf{G}_s = \mathbf{U}_s \mathbf{G} \mathbf{V}_s$ preserves singular values and Wishart
     eigenvalues at every step, and proves the inductive distributional theorem
     `hasLaw_reductionSeq` together with all six inductive properties (Properties 1–6,
     lines 354–373).
3. **Theorem 3.1, Pseudo-Wishart Rank Bound, and $(k+1)$-Diagonal Sparsity (Sections 1, 3 & 6)**:
   - `SpikedWishartTheorem.lean` defines `IsSpikedGaussianMatrix` and `IsSpikedBandedMatrix`,
     proves that the terminal matrix $\mathbf{H} := \mathbf{G}_n$ satisfies `IsSpikedBandedMatrix`
     (`isSpikedBandedMatrix_reductionSeq_last`), and proves Theorem 3.1 for
     both Wishart eigenvalues (`map_wishartEigenvalues_eq_of_isSpikedBandedMatrix`,
     `identDistrib_wishartEigenvalues_of_isSpikedBandedMatrix`) and singular values
     (`map_singularValues_eq_of_isSpikedBandedMatrix`,
     `identDistrib_singularValues_of_isSpikedBandedMatrix`).
   - Connects `wishartMatrix G` to `TauCeti.Probability.wishartGram`
     (`coe_wishartGram_cols_eq_wishartMatrix`), proves the pseudo-Wishart rank bound
     $\mathrm{rank}(\mathbf{W}) \le n$ (`rank_wishartMatrix_le`) and singularity
     $\det(\mathbf{W}) = 0$ when $n < m$ (`det_wishartMatrix_eq_zero_of_lt`), proves the
     $(k+1)$-diagonal band sparsity and active top-left $\min(m, n+k) \times \min(m, n)$ submatrix
     support (`ae_eq_zero_outside_band_of_isSpikedBandedMatrix`,
     `ae_support_bounds_of_isSpikedBandedMatrix`), and constructs concrete 3-spike non-vacuity
     witnesses (`threeSpikeStdDev`, `exists_threeSpike_pseudoWishart_witness`).
4. **Reparametrization Trick and Singular-Value Gradients (Section 5)**:
   - `ReparametrizationGradient.lean` formalizes $\mathbf{H} = \mathrm{diag}(\sigma)
     \mathbf{H}'$ (`reparametrizeH`) and
     $\mathbf{H}' = \mathrm{diag}(\sigma_1^{-1}, \dots, \sigma_m^{-1}) \mathbf{H}$
     (`unscaleH`), proves that $\mathbf{H}'$ has the $\sigma$-independent standard
     $(k+1)$-diagonal distribution (`map_unscaleH_spikedBandedEntryMeasure`,
     `hasLaw_unscaleH_eq_standard`), proves the entrywise partial derivatives
     $\partial \mathbf{H}_{i,j} / \partial \sigma_r$ (`hasDerivAt_reparametrizeH_entry`,
     `hasDerivAt_reparametrizeH_entry_eq_inv_mul`), proves the SVD singular-value sensitivity
     $\partial d_\ell / \partial \mathbf{H}_{i,j} = \mathbf{U}_{i,\ell}\mathbf{V}_{j,\ell}$ both for
     fixed orthogonal projections (`hasDerivAt_svdBilinear_entry`) and along differentiable SVD
     curves (`hasDerivAt_singularValue_of_svdCurve`), and derives the chain-rule formulas for
     $\partial d_\ell / \partial \sigma_r$ and its Monte Carlo sample mean
     (`hasDerivAt_singularValue_spike`, `singularValue_spike_deriv_eq_inv_mul_sum`,
     `hasDerivAt_sampleMean_singularValue_spike`).
5. **Empirical Simulations and R Supplementary Code (Sections 4, 5 & 6)**:
   - The empirical Kolmogorov–Smirnov histogram test and runtime scaling plots in Section 4
     (Figures 1–2), the empirical Levenberg–Marquardt fit plot in Section 5 (Figure 3), and the R
     software commentary in Section 6 are numerical benchmarks rather than theorem statements; the
     3-spike parameter profile $(\sigma_0, \sigma_1, \sigma_2) = (100, 30, 10)$ with bulk
     $\sigma_r = 1$ from Figures 1–3 is formalized in `threeSpikeStdDev` and
     `exists_threeSpike_pseudoWishart_witness`.

## Section-to-Module Mapping

| Paper Section (`arXiv:2410.05280v1`) | Lean Module | Main Declarations |
|:--- |:--- |:--- |
| Section 1 (`\label{introduction}`, lines 209–234) & Section 6 (`\label{discussion}`, lines 519–536) | `Papers/arxiv_2410_05280/Householder.lean`, `Papers/arxiv_2410_05280/SpikedWishartTheorem.lean` | `wishartMatrix`, `coe_wishartGram_cols_eq_wishartMatrix`, `rank_wishartMatrix_le`, `det_wishartMatrix_eq_zero_of_lt` |
| Section 2 (`\label{preliminaries}`, lines 242–272) | `Papers/arxiv_2410_05280/Householder.lean` | `euclidNorm`, `householderMatrix`, `householderMatrix_mem_orthogonalGroup`, `householderAlign`, `householderAlign_mulVec`, `vecMul_householderAlign`, `exists_householderMatrix_mulVec_eq_euclidNorm_single`, `map_euclidNorm_pi_gaussianReal`, `hasLaw_euclidNorm_gaussian`, `wishartEigenvalues`, `wishartEigenvalues_orthogonal_mul_mul_orthogonal`, `singularValues_orthogonal_mul_mul_orthogonal`, `singularValues_eq_sqrt_wishartEigenvalues` |
| Section 3 (`\label{sampling-eigenvalues-of-the-k-spiked-wishart}`, lines 276–388) | `Papers/arxiv_2410_05280/Householder.lean`, `Papers/arxiv_2410_05280/BlockHouseholder.lean`, `Papers/arxiv_2410_05280/Bidiagonalization.lean`, `Papers/arxiv_2410_05280/SpikedWishartTheorem.lean` | `map_vecMul_orthogonal_pi_gaussianReal`, `hasLaw_vecMul_random_orthogonal_of_indepFun`, `matrixPiMeasure`, `hasLaw_matrixPiMeasure_iff`, `blockDiagOneTail`, `map_pivot_tail_householder_pi`, `rightStepMatrix`, `leftStepMatrix`, `reductionStep`, `reductionSeq`, `wishartEigenvalues_reductionSeq`, `singularValues_reductionSeq`, `hasLaw_reductionSeq`, `iIndepFun_entries_reductionSeq`, `hasLaw_diag_reductionSeq`, `hasLaw_subdiag_gaussian_reductionSeq`, `hasLaw_kSubdiag_chi_reductionSeq`, `ae_eq_zero_below_kSubdiag_reductionSeq`, `ae_eq_zero_above_diag_reductionSeq`, `hasLaw_unreduced_gaussian_reductionSeq`, `IsSpikedGaussianMatrix`, `IsSpikedBandedMatrix`, `isSpikedBandedMatrix_reductionSeq_last`, `map_wishartEigenvalues_eq_of_isSpikedBandedMatrix`, `identDistrib_wishartEigenvalues_of_isSpikedBandedMatrix`, `map_singularValues_eq_of_isSpikedBandedMatrix`, `identDistrib_singularValues_of_isSpikedBandedMatrix`, `ae_eq_zero_outside_band_of_isSpikedBandedMatrix`, `ae_support_bounds_of_isSpikedBandedMatrix` |
| Section 5 (`\label{fitting-and-gradient-descent}`, lines 442–488) | `Papers/arxiv_2410_05280/ReparametrizationGradient.lean` | `reparametrizeH`, `unscaleH`, `map_unscaleH_spikedBandedEntryMeasure`, `hasLaw_unscaleH_eq_standard`, `hasDerivAt_reparametrizeH_entry`, `hasDerivAt_reparametrizeH_entry_eq_inv_mul`, `svdBilinear`, `svdBilinear_eq_of_svd`, `hasDerivAt_svdBilinear_entry`, `hasDerivAt_singularValue_of_svdCurve`, `hasDerivAt_singularValue_spike`, `singularValue_spike_deriv_eq_inv_mul_sum`, `hasDerivAt_sampleMean_singularValue_spike` |

## Fidelity Table

| Source label (file:line) | Lean declaration(s) | Hypotheses: source vs Lean | Conclusion: source vs Lean | Definitions used | Fidelity rules checked | Verdict |
|:--- |:--- |:--- |:--- |:--- |:--- |:--- |
| Wishart Gram definition and pseudo-Wishart rank bound (`sampling_spiked_wishart_eigenvalues.tex:209-234`, `519-536`) | `Papers.arxiv_2410_05280.wishartMatrix`, `Papers.arxiv_2410_05280.isHermitian_wishartMatrix`, `Papers.arxiv_2410_05280.posSemidef_wishartMatrix`, `Papers.arxiv_2410_05280.coe_wishartGram_cols_eq_wishartMatrix`, `Papers.arxiv_2410_05280.rank_wishartMatrix_le`, `Papers.arxiv_2410_05280.det_wishartMatrix_eq_zero_of_lt` | Source considers an $m \times n$ matrix $\mathbf{G}$ and $\mathbf{W} = \mathbf{G}\mathbf{G}^T$, noting that in the pseudo-Wishart case $n < m$ the matrix $\mathbf{W}$ is not full rank; Lean takes `(G : Matrix (Fin m) (Fin n) ℝ)` and `(hnm : n < m)` for determinant singularity, with no extra typeclass or rank assumptions. | Source states $\mathbf{W} = \mathbf{G}\mathbf{G}^T$ is symmetric positive semidefinite of rank at most $n$ and singular when $n < m$; Lean proves `(wishartMatrix G).IsHermitian`, `(wishartMatrix G).PosSemidef`, `(wishartGram ... : Matrix (Fin m) (Fin m) ℝ) = wishartMatrix G`, `(wishartMatrix G).rank ≤ n`, and `(wishartMatrix G).det = 0` when `n < m`. | Canonical `Matrix (Fin m) (Fin n) ℝ`, `Matrix.PosSemidef`, `Matrix.rank`, `Matrix.det`, and `TauCeti.Probability.wishartGram`. | Verified 1-to-1 binders on genuine matrix carriers and instantiated in the 3-spike $5 \times 3$ pseudo-Wishart witness `exists_threeSpike_pseudoWishart_witness`. | `FAITHFUL` |
| Householder reflection and vector alignment to $\lVert w \rVert_2 e_1$ (`sampling_spiked_wishart_eigenvalues.tex:264-269`) | `Papers.arxiv_2410_05280.householderMatrix`, `Papers.arxiv_2410_05280.householderMatrix_transpose`, `Papers.arxiv_2410_05280.householderMatrix_mul_self`, `Papers.arxiv_2410_05280.householderMatrix_mem_orthogonalGroup`, `Papers.arxiv_2410_05280.householderAlign`, `Papers.arxiv_2410_05280.householderAlign_mem_orthogonalGroup`, `Papers.arxiv_2410_05280.householderAlign_mulVec`, `Papers.arxiv_2410_05280.vecMul_householderAlign`, `Papers.arxiv_2410_05280.exists_householderMatrix_mulVec_eq_euclidNorm_single` | Source takes a unit vector $v \in \mathbb{R}^d$ for $\mathbf{R} = \mathbf{I} - 2 v v^T$ and an arbitrary vector $w \in \mathbb{R}^{d+1}$ for alignment; Lean takes `(hv : dotProduct v v = 1)` on `v : Fin d → ℝ` and an unconstrained `(w : Fin (d + 1) → ℝ)`. | Source states $\mathbf{R} = \mathbf{I} - 2 v v^T$ is orthogonal and for any $w$ there is a Householder reflection mapping $w \mapsto \lVert w \rVert_2 e_1$; Lean proves symmetry, involutivity, membership in `Matrix.orthogonalGroup`, Borel measurability of `householderAlign`, and `householderAlign w *ᵥ w = euclidNorm w • Pi.single 0 1` as well as `w ᵥ* householderAlign w = euclidNorm w • Pi.single 0 1`. | Canonical `Matrix (Fin d) (Fin d) ℝ`, `Matrix.vecMulVec`, `Matrix.orthogonalGroup`, `Pi.single 0 1`, and `Real.sqrt (dotProduct w w)`. | Checked both `w = colinear with e₁` and `w ≠ colinear with e₁` branches and guarded normalization division by zero when `householderDiff w = 0`. | `FAITHFUL` |
| Chi distribution of the 2-norm of an i.i.d. $N(0, \sigma^2)$ vector (`sampling_spiked_wishart_eigenvalues.tex:269-271`) | `Papers.arxiv_2410_05280.map_euclidNorm_pi_gaussianReal`, `Papers.arxiv_2410_05280.hasLaw_euclidNorm_gaussian` | Source assumes each entry of $w \in \mathbb{R}^d$ is i.i.d. $N(0, \sigma^2)$ with $\sigma > 0$; Lean takes `(hσ : 0 < σ)`, `(hw : ∀ i : Fin d, HasLaw (fun ω ↦ w ω i) (gaussianReal 0 (gaussianVar σ)) P)`, and `(hindep : iIndepFun (fun i ω ↦ w ω i) P)`. | Source concludes $\lVert w \rVert_2 \sim \sigma \chi_d$; Lean proves `(Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ)).map euclidNorm = chiMeasure d σ` and `HasLaw (fun ω ↦ euclidNorm (w ω)) (chiMeasure d σ) P`. | Canonical `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.HasLaw`, and `TauCeti.Probability.chiMeasure`. | Verified positive scale `0 < σ` and `gaussianVar σ = ⟨σ ^ 2, sq_nonneg σ⟩` matching `TauCeti.Probability.map_norm_pi_gaussianReal`. | `FAITHFUL` |
| Orthogonal invariance of Wishart eigenvalues and singular values, and singular-value/eigenvalue square-root relation (`sampling_spiked_wishart_eigenvalues.tex:259-260`, `377-381`, `450-451`) | `Papers.arxiv_2410_05280.wishartEigenvalues`, `Papers.arxiv_2410_05280.wishartEigenvalues_orthogonal_mul_mul_orthogonal`, `Papers.arxiv_2410_05280.singularValues_orthogonal_mul_mul_orthogonal`, `Papers.arxiv_2410_05280.singularValues_eq_sqrt_wishartEigenvalues`, `Papers.arxiv_2410_05280.wishartEigenvalues_eq_singularValues_sq` | Source takes any $m \times n$ matrix $\mathbf{G}$ and orthogonal matrices $\mathbf{U} \in O(m)$, $\mathbf{V} \in O(n)$; Lean takes `(G : Matrix (Fin m) (Fin n) ℝ)`, `(U : Matrix.orthogonalGroup (Fin m) ℝ)`, and `(V : Matrix.orthogonalGroup (Fin n) ℝ)`. | Source states two-sided orthogonal transformations preserve the singular values of $\mathbf{G}$ and eigenvalues of $\mathbf{W} = \mathbf{G}\mathbf{G}^T$, and singular values equal square roots of Wishart eigenvalues; Lean proves `wishartEigenvalues (U.1 * G * V.1) = wishartEigenvalues G`, `(Matrix.toEuclideanLin (U.1 * G * V.1)).singularValues = (Matrix.toEuclideanLin G).singularValues`, and `(Matrix.toEuclideanLin G).singularValues i = Real.sqrt (wishartEigenvalues G i)`. | Canonical `Matrix.IsHermitian.eigenvalues₀` and `LinearMap.singularValues` on `Matrix.toEuclideanLin G`. | Checked nonnegativity `0 ≤ wishartEigenvalues G i` guarding `Real.sqrt` and verified index alignment on `Fin (Fintype.card (Fin m))`. | `FAITHFUL` |
| Rotational invariance of isotropic Gaussian rows under an independent random orthogonal matrix (`sampling_spiked_wishart_eigenvalues.tex:311-317`) | `Papers.arxiv_2410_05280.map_mulVec_orthogonal_pi_gaussianReal`, `Papers.arxiv_2410_05280.map_vecMul_orthogonal_pi_gaussianReal`, `Papers.arxiv_2410_05280.map_prod_fiber_measurePreserving`, `Papers.arxiv_2410_05280.hasLaw_vecMul_random_orthogonal_of_indepFun` | Source takes a row $\mathbf{G}_{i,\cdot} \sim N(0, \sigma_i^2 \mathbf{I}_n)$ and an $n \times n$ orthogonal matrix $\mathbf{R}$ independent of $\mathbf{G}_{i,\cdot}$; Lean takes `(σ : ℝ)`, `(hR : AEMeasurable R P)` for `R : Ω → Matrix.orthogonalGroup (Fin d) ℝ`, `(hg : HasLaw g (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ)) P)`, and `(hindep : IndepFun R g P)`. | Source concludes $(\mathbf{G}\mathbf{R})_{i,\cdot}$ has the same distribution as $\mathbf{G}_{i,\cdot}$ (and remains independent of $\mathbf{R}$); Lean proves `HasLaw (fun ω ↦ g ω ᵥ* (R ω).1) (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ)) P ∧ IndepFun R (fun ω ↦ g ω ᵥ* (R ω).1) P`. | Canonical `Measure.pi`, `ProbabilityTheory.gaussianReal`, `ProbabilityTheory.IndepFun`, and `Matrix.orthogonalGroup`. | Proved fiberwise product-measure invariance `map_prod_fiber_measurePreserving` without requiring density positivity when `σ = 0`. | `FAITHFUL` |
| Inductive two-sided Householder reduction sequence $\mathbf{G}_0, \dots, \mathbf{G}_n$ and Properties 1–6 (`sampling_spiked_wishart_eigenvalues.tex:319-374`) | `Papers.arxiv_2410_05280.blockDiagOneTail`, `Papers.arxiv_2410_05280.map_pivot_tail_householder_pi`, `Papers.arxiv_2410_05280.rightStepOrthogonal`, `Papers.arxiv_2410_05280.rightStepMatrix`, `Papers.arxiv_2410_05280.leftStepOrthogonal`, `Papers.arxiv_2410_05280.leftStepMatrix`, `Papers.arxiv_2410_05280.reductionStep`, `Papers.arxiv_2410_05280.reductionSeq`, `Papers.arxiv_2410_05280.exists_orthogonal_mul_mul_orthogonal_reductionSeq`, `Papers.arxiv_2410_05280.singularValues_reductionSeq`, `Papers.arxiv_2410_05280.wishartEigenvalues_reductionSeq`, `Papers.arxiv_2410_05280.hasLaw_reductionSeq`, `Papers.arxiv_2410_05280.iIndepFun_entries_reductionSeq`, `Papers.arxiv_2410_05280.hasLaw_diag_reductionSeq`, `Papers.arxiv_2410_05280.hasLaw_subdiag_gaussian_reductionSeq`, `Papers.arxiv_2410_05280.hasLaw_kSubdiag_chi_reductionSeq`, `Papers.arxiv_2410_05280.ae_eq_zero_below_kSubdiag_reductionSeq`, `Papers.arxiv_2410_05280.ae_eq_zero_above_diag_reductionSeq`, `Papers.arxiv_2410_05280.hasLaw_unreduced_gaussian_reductionSeq` | Source assumes $\mathbf{G}$ has independent entries $(\mathbf{G})_{i,j} \sim N(0, \sigma_i^2)$ with $\sigma_i > 0$ and $\sigma_i = 1$ for $i > k$ ($k \ge 1$), setting $\mathbf{L}_i$ to identity when $i + k > m$; Lean takes `(hk : 1 ≤ k)`, `(hσ : ∀ r, 0 < σ r)`, `(hspike : ∀ r : Fin m, k ≤ r.val → σ r = 1)`, and `(hG : HasLaw G (matrixPiMeasure (fun r _ ↦ gaussianReal 0 (gaussianVar (σ r)))) P)`. | Source states $\mathbf{G}_s$ differs from $\mathbf{G}$ by two-sided orthogonal transformations and satisfies Properties 1–6 at every step $s$; Lean proves two-sided orthogonal equivalence, invariance of singular values and Wishart eigenvalues, joint product law `HasLaw (fun ω ↦ reductionSeq k (G ω) s) (matrixPiMeasure (stepEntryMeasure m n k s σ)) P`, and explicit theorems for all six properties (Properties 1–6). | Canonical `Matrix (Fin m) (Fin n) ℝ`, `Matrix.orthogonalGroup`, `Measure.pi`, `ProbabilityTheory.iIndepFun`, `ProbabilityTheory.gaussianReal`, and `TauCeti.Probability.chiMeasure`. | Checked exact 0-indexed translation of degrees of freedom `((n - c.val : ℕ) : ℝ)` ($n - j + 1$) and `((m - r.val : ℕ) : ℝ)` ($m - j - k + 1$) and boundary case $s + k \ge m$. | `FAITHFUL` |
| Theorem 3.1 and $(k+1)$-diagonal band sparsity (`sampling_spiked_wishart_eigenvalues.tex:276-302`, `375-388`, `417-419`) | `Papers.arxiv_2410_05280.IsSpikedGaussianMatrix`, `Papers.arxiv_2410_05280.IsSpikedBandedMatrix`, `Papers.arxiv_2410_05280.isSpikedBandedMatrix_reductionSeq_last`, `Papers.arxiv_2410_05280.map_wishartEigenvalues_eq_of_isSpikedBandedMatrix`, `Papers.arxiv_2410_05280.identDistrib_wishartEigenvalues_of_isSpikedBandedMatrix`, `Papers.arxiv_2410_05280.map_singularValues_eq_of_isSpikedBandedMatrix`, `Papers.arxiv_2410_05280.identDistrib_singularValues_of_isSpikedBandedMatrix`, `Papers.arxiv_2410_05280.ae_eq_zero_outside_band_of_isSpikedBandedMatrix`, `Papers.arxiv_2410_05280.ae_support_bounds_of_isSpikedBandedMatrix` | Source assumes $\mathbf{W} = \mathbf{G}\mathbf{G}^T$ with independent $(\mathbf{G})_{i,j} \sim N(0, \sigma_i^2)$ and $\sigma_i = 1$ for $i > k$, and $\mathbf{W}' = \mathbf{H}\mathbf{H}^T$ with independent entries satisfying Conditions 1–4; Lean bundles these exact hypotheses in `IsSpikedGaussianMatrix k σ G P` and `IsSpikedBandedMatrix k σ H P'`. | Source concludes the eigenvalues of $\mathbf{W}$ and $\mathbf{W}'$ (and singular values of $\mathbf{G}$ and $\mathbf{H}$) have the same distribution and $\mathbf{H}$ is supported on $k+1$ diagonals; Lean proves equality of pushforward laws and `IdentDistrib` for both `wishartEigenvalues` and `singularValues`, plus almost-sure $(k+1)$-diagonal band and $\min(m, n+k) \times \min(m, n)$ active-submatrix support. | Canonical `ProbabilityTheory.IdentDistrib`, `Measure.map`, `wishartEigenvalues`, `LinearMap.singularValues`, `IsSpikedGaussianMatrix`, and `IsSpikedBandedMatrix`. | Jointly instantiated on canonical product probability spaces for general $(m, n, k, \sigma)$ and on the concrete 3-spike $(100, 30, 10)$ pseudo-Wishart witness `exists_threeSpike_pseudoWishart_witness`. | `FAITHFUL` |
| Section 5 reparametrization $\mathbf{H}' = \mathrm{diag}(\sigma^{-1})\mathbf{H}$, $\sigma$-independence, and singular-value gradients $\partial d_\ell / \partial \sigma_r$ (`sampling_spiked_wishart_eigenvalues.tex:457-488`) | `Papers.arxiv_2410_05280.reparametrizeH`, `Papers.arxiv_2410_05280.unscaleH`, `Papers.arxiv_2410_05280.map_unscaleH_spikedBandedEntryMeasure`, `Papers.arxiv_2410_05280.hasLaw_unscaleH_eq_standard`, `Papers.arxiv_2410_05280.hasDerivAt_reparametrizeH_entry`, `Papers.arxiv_2410_05280.hasDerivAt_reparametrizeH_entry_eq_inv_mul`, `Papers.arxiv_2410_05280.svdBilinear`, `Papers.arxiv_2410_05280.svdBilinear_eq_of_svd`, `Papers.arxiv_2410_05280.hasDerivAt_svdBilinear_entry`, `Papers.arxiv_2410_05280.hasDerivAt_singularValue_of_svdCurve`, `Papers.arxiv_2410_05280.hasDerivAt_singularValue_spike`, `Papers.arxiv_2410_05280.singularValue_spike_deriv_eq_inv_mul_sum`, `Papers.arxiv_2410_05280.hasDerivAt_sampleMean_singularValue_spike` | Source defines $\mathbf{H}' = \mathrm{diag}(\sigma_1^{-1}, \dots, \sigma_m^{-1}) \mathbf{H}$ for $\sigma_r > 0$, takes an SVD $\mathbf{H} = \mathbf{U}\mathbf{D}\mathbf{V}^T$ with orthogonal $\mathbf{U}, \mathbf{V}$, and differentiates $d_\ell$ with respect to $\mathbf{H}_{i,j}$ and $\sigma_r$; Lean takes `(hσ : ∀ r, 0 < σ r)` for the distributional theorem and `(hσr : σ r ≠ 0)` plus differentiable unit-norm singular vector curves `(hu, hv, hu_unit, hv_unit, hHv, huH)` for the Hellmann–Feynman SVD derivative and chain rule. | Source states $\mathbf{H}'$ has a $\sigma$-independent distribution, $\partial \mathbf{H}_{i,j} / \partial \sigma_r = \mathbf{H}'_{r,j} \delta_{i,r} = \sigma_r^{-1} \mathbf{H}_{r,j} \delta_{i,r}$, $\partial d_\ell / \partial \mathbf{H}_{i,j} = \mathbf{U}_{i,\ell}\mathbf{V}_{j,\ell}$, and $\partial d_\ell / \partial \sigma_r = \sum_j \mathbf{U}_{r,\ell}\mathbf{V}_{j,\ell}\mathbf{H}'_{r,j} = \sigma_r^{-1} \mathbf{U}_{r,\ell} \sum_j \mathbf{H}_{r,j}\mathbf{V}_{j,\ell}$; Lean proves each identity and `HasDerivAt` statement plus the Monte Carlo sample-mean derivative. | Canonical `Matrix.diagonal`, `HasDerivAt`, `Function.update`, `Matrix.orthogonalGroup`, and `ProbabilityTheory.HasLaw`. | Guarded division/inversion by `σ r ≠ 0` and proved cancellation of singular-vector derivatives $u'$ and $v'$ from unit-norm orthogonality `sum_mul_deriv_eq_zero_of_sum_sq_eq_one`. | `FAITHFUL` |

## Source & Attribution

- **Title**: *Sampling Spiked Wishart Eigenvalues*
- **Author(s)**: Thomas G. Brooks
- **Copyright**: Copyright © 2024 Thomas G. Brooks (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2410.05280 (`arXiv:2410.05280v1`); arXiv stat.CO (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.
