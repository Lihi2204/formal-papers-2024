# Higher Order Multi-Dimension Reduction Methods via Einstein Product (`arXiv:2403.18171v3`)

> This formalization is of v3 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 (`v4.36.0`, `module` system) formalization of the mathematical definitions, Einstein-product tensor spectral and optimization theorems, and classical and higher-order dimension-reduction methods from `arXiv:2403.18171v3`.

## Formalization Notes

The notes below record verified mathematical discrepancies encountered while formalizing the compiled text of `Main.tex` (`arXiv:2403.18171v3`, publication date `2025-11-24`, strictly excluding commented `\iffalse...\fi` blocks). Each entry pairs the compiled source location with a machine-checked counterexample on genuine matrix or tensor carriers satisfying the paper's standing assumptions, together with the amended formulation proved in `Papers.arxiv_2403_18171`.

1. **Matrix projection orthonormality orientation (`Section 2`, `Table 1`, `Main.tex`, lines 83, 117, 121, 123)**
   - **Compiled statement**: For the linear projection `Y = Vᵀ X` with `V ∈ ℝ^{m × d}`, Table 1 writes the constraint `V Vᵀ = I` for PCA, OLPP, and ONPP.
   - **Note**: In dimension reduction (`d < m`), `rank(V Vᵀ) ≤ d < m`, so no `V ∈ ℝ^{m × d}` satisfies `V Vᵀ = I_m`.
   - **Counterexample (`MatrixReduction.lean`)**: `Papers.arxiv_2403_18171.not_exists_mul_transpose_eq_one_of_lt` proves impossibility for all `d < m`, and `Papers.arxiv_2403_18171.mul_transpose_ne_one_and_exists_transpose_mul_eq_one_fin_two_one` exhibits `m = 2, d = 1` where `V Vᵀ = I_2` has no solution while `Vᵀ V = I_1` holds.
   - **Amended formulation (`MatrixReduction.lean`)**: Using column orthonormality `Vᵀ V = I_d`, `pca_varianceLoss_le_sum_eigenvalues₀`, `pca_leftSingularVectors_optimal`, `pca_exists_leftSingularVectors_optimal` (for all `d ≤ m`), `olpp_localityLoss_ge_sum_eigenvaluesInc`, `olpp_exists_orthonormal_localityLoss_eq_sum_eigenvaluesInc`, `onpp_reconstructionLoss_ge_sum_eigenvaluesInc`, and `onpp_exists_orthonormal_reconstructionLoss_eq_sum_eigenvaluesInc` hold.

2. **Repeated first argument in displayed tensor inner product (`Section 3`, `Definition 3.4`, `Main.tex`, line 186)**
   - **Compiled statement**: Displays `⟨X, Y⟩ = ∑_{i₁,…,i_N} X_{i₁…i_N} X_{i₁…i_N}` (repeating `X` in both factors).
   - **Note**: Ignoring `Y` violates symmetry, linearity in the second argument, and the trace identity `⟨A, B⟩ = Tr(Aᵀ *_N B)`.
   - **Counterexample (`EinsteinProperties.lean`)**: `Papers.arxiv_2403_18171.literalDisplayedInnerProd_counterexample` refutes symmetry, homogeneity in `Y`, and trace conjugacy for the literal displayed formula `literalDisplayedInnerProd` on nonzero `2 × 2` and `2 × 2 × 2 × 2` tensors.
   - **Amended formulation (`EinsteinProperties.lean`, `PaperLib.LinearAlgebra.TensorProduct.Einstein.Basic`)**: Using the standard Frobenius inner product `Matrix.frobeniusInner X Y = ∑ i, X i * Y i`, all inner-product and trace-conjugacy laws (`frobeniusInner_eq_trace_conjugate`) hold.

3. **Coordinate-prefix E-SVD core for `N < M` (`Section 3`, `Theorem 3.12`, `Main.tex`, lines 274–277)**
   - **Compiled statement**: For `X ∈ ℝ^{I₁ × … × I_M × K₁ × … × K_N}` with `N < M`, defines the singular-value core `S` by placing `d_{k₁…k_N}` only at `(i₁,…,i_N) = (k₁,…,k_N)` and `(i_{N+1},…,i_M) = (1,…,1)` (in 1-based indexing).
   - **Note**: Zeroing all coordinates with any trailing index `i_s > 1` (`s > N`) bounds the unfolded rank of `S` by `∏_{r=1}^N min(I_r, K_r)` rather than `min(|I|, |K|)`; consequently, full-rank tensors with `|I| = |K| > ∏_{r=1}^N min(I_r, K_r)` admit no factorization `U *_M S *_N Vᵀ`.
   - **Counterexample (`EinsteinProperties.lean`)**: `Papers.arxiv_2403_18171.not_exists_literalPrefixEsvd_counterexample` exhibits `M = 2`, `N = 1`, `I = (1, 2)`, `K = (2)`, and `X` unfolding to `I_2` (`det = 1`), whereas `literalPrefixEsvdCore` has a zero second row (`det = 0`) and cannot factor `X` for any unitary `U, V`.
   - **Amended formulation (`PaperLib.LinearAlgebra.TensorProduct.Einstein.Spectral`, `EinsteinProperties.lean`)**: Defining `EinsteinTensor.rectDiagTensor` via the column-major unfolded rectangular diagonal yields `EinsteinTensor.exists_esvd` for arbitrary `(I, K)`, coinciding with `EinsteinTensor.diagonal` when `M = N` and `I = K` (`rectDiagTensor_eq_diagonal_of_same_shape`).

4. **One-sided `Ψ`-invertibility and `Ψ_j` vs. `Ψ_{N-j}` split in Gram positivity criteria (`Section 3`, `Proposition 3.15`, parts 2 and 6, `Main.tex`, lines 324 and 328)**
   - **Compiled statement**: States that `X *_j Xᵀ` and `X ×_{N+1} M *_1 Xᵀ` (with `M` positive definite) are positive definite when `X` is `Ψ_j`-invertible or `Ψ`-invertible, where the preceding remark (line 316) defines left or right `Ψ`-invertibility without distinguishing the two sides, and part 2 (`Main.tex:324`) contracts the last `j` modes (splitting after mode `N - j`, i.e. `Ψ_{N-j}`) while assuming literal `Ψ_j`-invertibility.
   - **Note**: For non-square tensors, left `Ψ`-invertibility (injective column space) does not make `Xᵀ` injective and therefore does not imply positive definiteness of the row-Gram tensor `X *_j Xᵀ` or `X ×_{N+1} M *_1 Xᵀ`. Moreover, when `j ≠ N - j`, right `Ψ_j`-invertibility of the prefix unfolding does not guarantee right `Ψ_{N-j}`-invertibility of the contracted splitting. Positive definiteness holds if and only if the contraction-aligned unfolding (`Ψ_{N-j}` or `Ψ`) is *right* `Ψ`-invertible.
   - **Counterexamples (`EinsteinProperties.lean`)**: `Papers.arxiv_2403_18171.not_isPosDef_mul_transpose_of_leftPsiInvertible_counterexample` and `Papers.arxiv_2403_18171.not_isPosDef_mul_lastModeProd_of_leftPsiInvertible_counterexample` construct a `2 × 1` tensor `leftPsiOnlyWitness` (with `M = I_1`) that is left `Ψ`-invertible yet fails both `IsRightPsiInvertible` and `IsPosDef`; `Papers.arxiv_2403_18171.not_isPosDef_split_of_prefix_rightPsiInvertible_counterexample` exhibits a `2 × 2 × 1` tensor at `j = 1 ≠ 3 - 1` whose prefix unfolding `Ψ₁` (`2 × 2`) is right `Ψ`-invertible while its contracted splitting `Ψ₂` (`4 × 1`) fails both `IsRightPsiInvertible` and `IsPosDef`.
   - **Amended formulation (`EinsteinProperties.lean`)**: `einstein_positivity_and_mode_congruence` establishes the exact biconditionals with `IsRightPsiInvertible` on the contraction-aligned split `N_ord - j`.

5. **Scalar multiplier vs. diagonal matrix modulo unitary rotation in variational trace optimization (`Section 3`, `Theorem 3.17`, , `Main.tex`, lines 358 and 427–436)**
   - **Compiled statement**: States that minimizing `Tr(Pᵀ *_M X *_M P)` subject to `Pᵀ *_M B *_M P = I_d` is equivalent to solving `X *_M P = λ B *_M P`, and in the Lagrangian proof sets `P̂ = P *_M Q` after diagonalizing `Λ + Λᵀ`.
   - **Note**: When `d ≥ 2` and the `d` smallest generalized eigenvalues are distinct, no single scalar `λ ∈ ℝ` satisfies `X *_M P = λ B *_M P` at a global minimizer; moreover, multiplying `P` on the right by any `d × d` orthogonal `Q` preserves feasibility and trace value, so KKT stationarity reduces to `X *_M (P *_1 Q) = (B *_M (P *_1 Q)) *_1 D` for a diagonal eigenvalue tensor `D = diag(λ₁,…,λ_d)` after a unitary `d × d` right-rotation `Q`.
   - **Counterexample (`TraceOptimization.lean`)**: `Papers.arxiv_2403_18171.not_exists_scalar_lambda_minimizer_counterexample` constructs an order-4 (`2 × 2 × 2 × 2`) symmetric `X` with distinct eigenvalues `{1, 2, 3, 4}`, `B = I`, and a `d = 2` global minimizer `P` attaining trace `3` for which no scalar `λ` satisfies `X *_2 P = λ • (B *_2 P)`.
   - **Amended formulation (`TraceOptimization.lean`)**: `tensorLagrangian_kkt_iff_exists_unitary_genEigen` proves exact equivalence between tensor KKT stationarity and unitary right-rotation to a diagonal generalized eigen-system `X *_m (P *_1 Q) = (B *_m (P *_1 Q)) *_1 D`.

6. **KKT stationarity vs. global minimization (`Section 3`, `Theorem 3.17`, , `Main.tex`, line 358)**
   - **Compiled statement**: States equivalence between minimizing `Tr(Pᵀ *_M X *_M P)` over `Pᵀ *_M B *_M P = I_d` and solving the generalized eigenvalue problem `X *_M P = λ B *_M P`.
   - **Note**: Even for `d = 1`, feasible generalized eigen-tensors associated with non-minimal eigenvalues are KKT stationary points yet fail to minimize `Tr(Pᵀ *_M X *_M P)`.
   - **Counterexample (`TraceOptimization.lean`)**: `Papers.arxiv_2403_18171.exists_kkt_stationary_not_minimizer_counterexample` exhibits a `2 × 2 × 2 × 2` symmetric tensor `X`, `B = I`, and `d = 1` feasible points `P_min` and `P_max` where `P_max` satisfies `X *_2 P_max = 4 • (B *_2 P_max)` and all KKT directional derivatives vanish, yet `traceQuadraticObj X P_min < traceQuadraticObj X P_max` (`1 < 4`).
   - **Amended formulation (`TraceOptimization.lean`)**: `sum_genTensorEigenvaluesInc_le_trace` and `exists_genOrthonormal_trace_eq_sum_genTensorEigenvaluesInc` prove the Ky Fan lower bound and attainment at the `d` *smallest* generalized eigenvalues.

7. **Multi-weight concatenated projector norm scaling (`Section 4`, `Multi-weight ONPP/OLPP`, `Main.tex`, lines 554–565 and 621–626)**
   - **Compiled statement**: Combines `I_M` independent channel subproblems `P_{:,…,r,:}^T *_M P_{:,…,r,:} = I` into a global problem written under `Pᵀ *_M P = I`.
   - **Note**: When `c` per-channel projection tensors `P_r ∈ ℝ^{I × d}` each satisfy `P_rᵀ *_m P_r = I_d`, their concatenated tensor `P = ofChannelProjectors P ∈ ℝ^{I × c × d}` satisfies `Pᵀ *_{m+1} P = c • I_d` rather than `I_d`, which differs from `I_d` whenever `c ≥ 2` and `d ≥ 1`.
   - **Counterexample (`LinearReduction.lean`)**: `Papers.arxiv_2403_18171.ofChannelProjectors_not_orthonormal_counterexample` constructs `c = 2`, `d = 1` orthonormal channel projectors whose concatenation does not satisfy `Pᵀ *_2 P = I_1`.
   - **Amended formulation (`LinearReduction.lean`)**: `transpose_mul_ofChannelProjectors` proves the exact scaling law `c • I_d`, while `multiWeightOnpp_exists_channel_minimizer`, `multiWeightOlpp_exists_channel_minimizer`, `multiWeightLpp_exists_channel_minimizer`, and `multiWeightNpp_exists_channel_minimizer` formalize channelwise projection (`channelProjectedEmbedding`) with independent per-channel constraints.

8. **NPP-Einstein matrix factor order for non-symmetric weights (`Section 4`, `NPP-Einstein`, `Main.tex`, lines 673, 678, 688, `Algorithm 5`)**
   - **Compiled statement**: Displays `(I_n - W)(I_n - W)ᵀ` in the objective trace and generalized eigenproblem of NPP-Einstein.
   - **Note**: Because the last-mode unfolding identity gives `Ψ(Y ×_{m+1} (I_n - W)) = Ψ(Y)(I_n - W)ᵀ`, the objective `‖Y ×_{m+1} (I_n - W)‖_F^2` equals `Tr(Pᵀ *_m (X ×_{m+1} M *_1 Xᵀ) *_m P)` with `M = (I_n - Wᵀ)(I_n - W)` (`lleMatrix W`), matching `(I_n - W)(I_n - W)ᵀ` only when `W` is symmetric (`npp_displayed_trace_eq_onppObjective_of_isSymm`).
   - **Counterexample (`LinearReduction.lean`)**: `Papers.arxiv_2403_18171.npp_displayed_transpose_order_counterexample` constructs a hollow, nonnegative, row-stochastic `3 × 3` weight matrix `W` (`W 𝟏 = 𝟏`), positive-definite `X *_1 Xᵀ`, and feasible `P` where the trace with `(I_3 - W)(I_3 - W)ᵀ` equals `2` while `onppObjective W (Pᵀ *_1 X)` equals `1`.
   - **Amended formulation (`LinearReduction.lean`)**: `onppObjective_mul_transpose_eq_trace` and `npp_exists_genOrthonormal_minimizer` use `lleMatrix W = (I_n - Wᵀ)(I_n - W)`.

9. **LLE-Einstein operator factor order (`Section 4`, `LLE-Einstein`, `Main.tex`, lines 793 and 803, `Algorithm 7`)**
   - **Compiled statement**: Solves for the smallest `d` eigenvectors of `(I_n - W)(I_n - Wᵀ)`.
   - **Note**: For non-symmetric row-stochastic LLE weights `W` (`W 𝟏 = 𝟏`), `‖Y ×_{M+1} (I_n - W)‖_F^2 = Tr(Ψ(Y)(I_n - Wᵀ)(I_n - W)Ψ(Y)ᵀ)`. Unlike `M = (I_n - Wᵀ)(I_n - W)` (which satisfies `M 𝟏 = 0`), the reversed product `(I_n - W)(I_n - Wᵀ)` generally fails to annihilate `𝟏` and disagrees with the reconstruction loss `onppObjective W Y`.
   - **Counterexample (`NonlinearReduction.lean`)**: `Papers.arxiv_2403_18171.lle_displayed_matrix_counterexample` exhibits a `3 × 3` zero-diagonal `{0, 1}`-valued row-stochastic matrix `lleErrataWeightMatrix` and a zero-mean unit-norm embedding tensor `Y` (`Y *_1 Yᵀ = I_1`, `∑_i Y^{(i)} = 0`) for which `((I_3 - W)(I_3 - Wᵀ)) 𝟏 ≠ 0` and `Tr(Ψ(Y)(I_3 - W)(I_3 - Wᵀ)Ψ(Y)ᵀ) = 1 ≠ 3/2 = onppObjective W Y`.
   - **Amended formulation (`NonlinearReduction.lean`)**: `onppObjective_eq_trace_lleMatrix_unfoldSlice`, `lleEinstein_deflated_onppObjective_ge_sum_eigenvaluesInc_succ`, and `lleEinstein_deflated_exists_onppObjective_eq_sum_eigenvaluesInc_succ` use `lleMatrix W = (I_n - Wᵀ)(I_n - W)`.

10. **Kernel PCA centered Gramian prose formula (`Section 5`, `Kernel PCA-Einstein`, `Main.tex`, line 854)**
    - **Compiled statement**: Writes `K̂ = K - H K - K H + H K H` after defining `H = I_n - n⁻¹ 𝟏 𝟏ᵀ` (`Main.tex`, line 96).
    - **Note**: The algebraic identity `K - H K - K H + H K H` simplifies to `(I_n - H) K (I_n - H)` (`sub_centeringProj_mul_eq_compl`), whereas the true centered Gramian derived entrywise in lines 860–861 is `H K H = K - (n⁻¹ 𝟏 𝟏ᵀ) K - K (n⁻¹ 𝟏 𝟏ᵀ) + (n⁻¹ 𝟏 𝟏ᵀ) K (n⁻¹ 𝟏 𝟏ᵀ)`.
    - **Counterexample (`KernelAndSupervised.lean`)**: `Papers.arxiv_2403_18171.centeredGramMatrix_ne_literal_formula_counterexample` proves `H * 1 * H ≠ 1 - H * 1 - 1 * H + H * 1 * H` for `n = 2` and `K = I_2` (using `Matrix.centeringProj (Fin 2)`).
    - **Amended formulation (`KernelAndSupervised.lean`)**: `centeredGramMatrix_apply_eq_four_terms`, `kernelGramMatrix_sub_meanTensor`, `kernelPca_dual_eigenvec_of_primal`, and `kernelPca_lift_eigenpair_and_projection` prove the exact `H K H` formula and primal/dual equivalence.

11. **Kernel ONPP-Einstein factor order (`Section 5`, `Kernel ONPP-Einstein`, `Main.tex`, lines 902, 907, 911, 923, `Algorithm 9`)**
    - **Compiled statement**: Displays `(I - W)(I - Wᵀ)` in both the primal Kernel ONPP operator and the dual eigenproblem `K(I - W)(I - Wᵀ) z = λ z`.
    - **Note**: As in LLE-Einstein and NPP-Einstein, for non-symmetric row-stochastic `W` the reconstruction objective induces `M = (I - Wᵀ)(I - W)` (`lleMatrix W`) and dual operator `K * lleMatrix W`, whereas `(I - W)(I - Wᵀ)` alters the operator and fails to annihilate `𝟏`.
    - **Counterexample (`KernelAndSupervised.lean`)**: `Papers.arxiv_2403_18171.kernelOnpp_literal_factor_order_counterexample` constructs an order-3 orthonormal `2 × 2 × 3` feature tensor (`K = I_3`) and the `3 × 3` hollow (`W i i = 0`), entrywise nonnegative (`0 ≤ W i j`), row-stochastic (`W 𝟏 = 𝟏`) weight matrix `lleErrataWeightMatrix` satisfying `(K * lleMatrix W) 𝟏 = 0` while `(K * (1 - W)(1 - Wᵀ)) 𝟏 ≠ 0`.
    - **Amended formulation (`KernelAndSupervised.lean`)**: `kernelOnpp_dual_eigenvec_of_primal` establishes the dual eigenproblem `(K * lleMatrix W) z = λ z`.

12. **Omitted graph Laplacian factor in Kernel OLPP-Einstein (`Section 5`, `Kernel OLPP-Einstein`, `Main.tex`, lines 940 and 951, `Algorithm 10`)**
    - **Compiled statement**: Rewrites the primal feature-space eigen-equation `Φ(X) ×_{M+1} L *_1 Φ(X)ᵀ *_M Z = λ Z` as `K z = λ z` (`z = Φ(X)ᵀ *_M Z`), omitting `L`.
    - **Note**: Left-multiplying the primal eigen-equation by `Φ(X)ᵀ *_M` yields `(K L) z = λ z`, not `K z = λ z` (except when `L = I_n`).
    - **Counterexample (`KernelAndSupervised.lean`)**: `Papers.arxiv_2403_18171.kernelOlpp_dropped_laplacian_counterexample` constructs an order-3 orthonormal feature tensor (`K = I_2`) and symmetric weight matrix `W` on 2 points where `𝟏` is an eigenvector of `K` with eigenvalue `1` (`K 𝟏 = 𝟏`) while `(K L) 𝟏 = 0 ≠ 1 • 𝟏`.
    - **Amended formulation (`KernelAndSupervised.lean`)**: `kernelOlpp_dual_eigenvec_of_primal` proves `(K * graphLaplacian W) z = λ z` (with `z ≠ 0` whenever `λ ≠ 0`).

## Source & Attribution

- **Title**: *Higher order multi-dimension reduction methods via Einstein product*
- **Author(s)**: Alaeddine Zahir, Khalide Jbilou, Ahmed Ratnani
- **Copyright**: Copyright © 2025 Alaeddine Zahir, Khalide Jbilou, Ahmed Ratnani (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2403.18171 (`arXiv:2403.18171v3`); arXiv math.NA (2025)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Coverage

All declarations in `Papers.arxiv_2403_18171` and its supporting `PaperLib` modules are proved strictly under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`), with zero custom axioms, `sorry`s, or unproved hypotheses.

- **Formalized mathematical scope (`Main.tex`, publication date `2025-11-24`)**: Covers all compiled definitions, matrix/tensor identities, spectral decompositions, variational trace-optimization proofs, linear/nonlinear/multi-weight higher-order reduction methods, out-of-sample extensions, kernelized variants, HSIC supervised PCA, and class-repulsion graph constructions across Sections 2–5 (excluding commented-out `\iffalse...\fi` draft blocks).
- **Prose remarks in Section 5.2**: The short prose descriptions of Supervised Laplacian Eigenmap and Supervised LLE simply substitute supervised/repulsion weight matrices or class-modified distances into the general graph-Laplacian, LLE, and supervised repulsion results formalized in `NonlinearReduction.lean` and `KernelAndSupervised.lean`.
- **Empirical Section 6 (`Experiments`)**: Numerical MNIST and GTDB face-recognition benchmarks, tables, and accuracy plots in Section 6 are empirical MATLAB evaluations rather than mathematical theorems and lie outside the scope of this formalization; a joint intended-domain non-vacuity witness on a non-diagonal `2 × 2 × 4` tensor dataset is verified in `intendedDataset_joint_nonvacuity` (`KernelAndSupervised.lean`).
- **Source statement discrepancies**: Verified formula and hypothesis discrepancies in the compiled preprint—together with concrete compiling counterexamples and amended formulations—are documented in `## Formalization Notes`.

## Module Map

### Supporting Shared `PaperLib` Modules

- `PaperLib.Analysis.Matrix.DeflatedKyFan`: Ascending (`eigenvaluesInc`), eigenvector-attained, and orthogonal-complement deflated Ky Fan trace bounds and attainment for real symmetric matrices over arbitrary finite index types, plus path-Laplacian sharpness witnesses (extending `PaperLib.Analysis.Matrix.Interlacing` and `PaperLib.Analysis.Matrix.KyFan`).
- `PaperLib.Optimization.VariationalAnalysis.TraceRayleighKKT`: Generalized symmetric–definite trace optimization (`Pᵀ B P = I`, reusing `PaperLib.LinearAlgebra.GeneralizedRayleigh.Basic`), orthogonal-rotation KKT stationarity equivalences, positive-definite affine-hyperplane quadratic minimization (`affineQuadMinimizer`), ridge regularization, and concrete `2 × 2` witnesses.
- `PaperLib.NumericalAnalysis.LinearAlgebra.RankReduction.UnitarySVD`: Rectangular diagonal matrices (`Matrix.rectDiagMatrix`) and full unitary SVD (`IsUnitaryFullSVD`, `exists_unitary_full_svd`).
- `PaperLib.Combinatorics.SpectralGraph.LaplacianRayleigh`: Orthogonal centering projection (`Matrix.centeringProj`) and its symmetry, kernel, and idempotence identities.
- `PaperLib.LinearAlgebra.TensorProduct.Einstein.Basic`: Multi-index column-major unfolding isomorphisms (`Ψ`, `Ψ_j`), Einstein product `*_N`, tensor–vector action, transpose, trace cyclicity, Frobenius–trace duality, unitary norm invariance, structural predicates (`IsDiagonal`, `IsSymmetric`, `IsInvertible`, `IsUnitary`, `IsPosSemidef`, `IsPosDef`, `IsLeftPsiInvertible`, `IsRightPsiInvertible`), and last-mode matrix–tensor product calculus.
- `PaperLib.LinearAlgebra.TensorProduct.Einstein.Spectral`: Column-block slices, standard and generalized tensor eigenpairs, Einstein spectral theorem, general rectangular E-SVD and Gram spectral coupling, continuous-functional-calculus tensor square roots, positivity and mode-weighted congruence criteria, complex eigenvalue reality, and generalized-to-standard eigenproblem reductions.

### Paper Modules (`namespace Papers.arxiv_2403_18171`)

- [`Papers/arxiv_2403_18171.lean`](Papers/arxiv_2403_18171/): Umbrella module re-exporting all seven paper modules.
- [`Defs.lean`](Papers/arxiv_2403_18171/Defs.lean): Graph degree, square-root/inverse-square-root degree, combinatorial and normalized graph Laplacian, LLE reconstruction, centering, centered Gram, Gaussian, thresholded Gaussian, and class-repulsion matrices, together with matrix and higher-order tensor reduction objectives and channel utilities.
- [`MatrixReduction.lean`](Papers/arxiv_2403_18171/MatrixReduction.lean): Section 2 whitened data/embedding identities, trace representations of `ϕ₁`, `ϕ₂`, `Φ₃`, tall-matrix impossibility counterexample for `V Vᵀ = I`, and global optimality / eigenvector theorems for all seven Table 1 matrix methods (PCA, LPP, OLPP, ONPP, NPP, LLE, and Laplacian Eigenmap, including deflated formulations).
- [`EinsteinProperties.lean`](Papers/arxiv_2403_18171/EinsteinProperties.lean): Section 3 1-based `ivec` bridge, `m`-mode product link, rectangular equal-order coordinate-diagonal tensors (`Definition 3.3`, `coordDiagonal`, `IsCoordDiagonal`, `definition_three_einstein_dictionary`), inner-product formula counterexample, unitary stability, unfolding dictionary, ordered Einstein spectral theorems, cyclic trace laws, E-SVD prefix-diagonal counterexample, `N = 1` matrix eigenproblem equivalence, E-SVD Gram relations, six-part positivity/congruence synthesis with left-vs-right `Ψ`-invertibility counterexamples, and generalized eigenproblem reduction.
- [`TraceOptimization.lean`](Papers/arxiv_2403_18171/TraceOptimization.lean): Section 3 Theorem 3.17 (Proof 1 via `Ψ` and Proof 2 via intrinsic tensor Lagrangian perturbations, `HasDerivAt`, and KKT orthogonal rotation) with scalar-multiplier and KKT non-minimizer counterexamples, plus Corollary 3.18 Frobenius-norm minimization and maximization via E-SVD left singular tensors.
- [`NonlinearReduction.lean`](Papers/arxiv_2403_18171/NonlinearReduction.lean): Section 4 Laplacian Eigenmap-Einstein (unconstrained and degree-deflated optimality, plus Nyström out-of-sample projection and training consistency) and LLE-Einstein (local Gramians, closed-form KKT weights, Tikhonov regularization, zero-mean deflated optimization, `(I_n - W)(I_n - Wᵀ)` counterexample, and out-of-sample affine reproduction).
- [`LinearReduction.lean`](Papers/arxiv_2403_18171/LinearReduction.lean): Section 4 dense and thresholded Gaussian graph properties, PCA-Einstein (`n × n` sample-space Gram reduction), ONPP-Einstein, Multi-weight ONPP (with concatenated-projector scaling counterexample), OLPP-Einstein, Multi-weight OLPP, LPP-Einstein (with small-sample rank obstruction `n < ∏ I_r`), Multi-weight LPP, NPP-Einstein (with transposed-factor counterexample), and Multi-weight NPP.
- [`KernelAndSupervised.lean`](Papers/arxiv_2403_18171/KernelAndSupervised.lean): Section 5 feature-space tensor lift, Kernel PCA-Einstein (`H K H` and four-term formalization notes counterexample, plus primal/dual lifting), Kernel LPP-Einstein (`K⁻¹ Z` lifting), Kernel ONPP-Einstein and Kernel OLPP-Einstein (with operator-order and omitted-Laplacian counterexamples), HSIC Supervised PCA-Einstein, repulsion weight matrix properties, and the concrete `2 × 2 × 4` joint non-vacuity verification.
