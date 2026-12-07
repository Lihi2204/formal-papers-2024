# Polynomial Selection in Spectral Graph Neural Networks: An Error-Sum of Function Slices Approach

> This formalization is of v2 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

Lean 4 formalization of the mathematical definitions, error bounds, trigonometric graph filter analysis, and Taylor-based parameter decomposition in `arXiv:2404.15354v2`.

## Formalization Notes

All citations below refer to the compiled source of Guoming Li, Jian Yang, Shangsong Liang, and Dongsheng Luo, *Polynomial Selection in Spectral Graph Neural Networks: An Error-Sum of Function Slices Approach*, `arXiv:2404.15354v2` (`TFGNN.tex` and `appendix.tex`). Every counterexample referenced here satisfies all standing graph, smoothness, and matrix hypotheses on canonical `SimpleGraph`, `Matrix`, and `MeasureTheory.Lp` carriers and compiles under standard Lean axioms in [`ErrataCounterexamples.lean`](Papers/arxiv_2404_15354/ErrataCounterexamples.lean).

### 1. Closed-Interval Overlap and Uncovered Spectral Tail in Function Slices

- **Source location**: Section 3, Definition 3.1 (`TFGNN.tex:343-366`, `def:function-slices`, Eqs. (4)–(5)).
- **Note**: Equation (4) defines each slice `f_s` on the closed interval `[λ_{s-1}, λ_s]` for `s = 1, …, n` (`0 = λ₁ ≤ λ₂ ≤ … ≤ λ_n ≤ 2`, leaving `λ₀` implicit while `figure/Slices.pdf` depicts endpoints running from `0 = λ₁` to `2.0`). Because adjacent closed intervals intersect at every interior breakpoint `λ_s`, the literal closed-interval slices overlap there (`∑_{s=1}^n f_s(λ_s) = 2 f(λ_s) ≠ f(λ_s)` whenever `f(λ_s) ≠ 0`). In addition, when `λ_n < 2`, intervals ending at `λ_n` leave `(λ_n, 2]` uncovered.
- **Counterexamples**:
  - `closedFunctionSlice_sum_ne_counterexample` (`ErrataCounterexamples.lean`): on the connected 3-vertex path graph `pathGraph3` (`λ = [0, 1, 2]`, breakpoints `[0, 0, 1, 2]`) and the constant smooth filter `f(x) = 1`, the closed-interval slice sum at `x = 1 ∈ [0, 2]` equals `2 ≠ 1`.
  - `tail_slice_uncovered_top_fin_three_counterexample` (`ErrataCounterexamples.lean`): on `K₃ = (⊤ : SimpleGraph (Fin 3))` (`λ = [0, 3/2, 3/2]`, breakpoints `[0, 0, 3/2, 3/2]`) and `f(x) = 1`, both closed-interval and half-open eigenvalue-only slice sums evaluate to `0 ≠ 1` at `x = 2 ∈ [0, 2]`.
- **Formalized statement**: [`Defs.lean`](Papers/arxiv_2404_15354/Defs.lean) defines both the literal `closedFunctionSlice` and the pairwise-disjoint half-open partition `functionSlice` (`[t₀, t₁]` for `s = 0` and `(t_s, t_{s+1}]` for `s > 0`) on monotone breakpoints `0 = t₀ ≤ … ≤ t_n = 2`. Under this partition, `sum_functionSlice_eq_of_mem` proves `∑_s f_s(x) = f(x)` pointwise on `[0, 2]`, and `functionSlice_ae_eq_closedFunctionSlice` proves that each half-open slice agrees with `closedFunctionSlice` Lebesgue-almost everywhere.

### 2. Lower Bound in Polynomial Slice Approximation Inequality

- **Source location**: Section 3.1, Lemma 3.4 (`TFGNN.tex:426-438`, `lemma:inequality-polynomial-error`, Eq. (9)) and Appendix A (`appendix.tex:6-62`).
- **Note**: The upper bound `ε ≤ (∑_{s=1}^n √ε_s)²` holds unconditionally in both the continuous `L²([0, 2])` form (`polyApproxErrorCont_le_sq_sum_sqrt`) and the discrete Frobenius form (`polyApproxErrorDisc_le_sq_sum_sqrt`, strengthening `polyApproxErrorDisc_le_sum`). However, the stated lower bound `∑_{s=1}^n ε_s ≤ ε` does not hold in general in either form. Each `f_s` is zero outside its slice `I_s`, so its global least-squares polynomial `T_{0:D}(·; f_s)` incurs nonzero approximation error `ε_s > 0` even when `f` itself is globally a degree-`≤ D` polynomial with `ε = 0`. In `appendix.tex:41-50`, expanding `‖∑_s (f_s - T_{0:D}(f_s))‖₂²` omits the signed cross terms `-2 ∑_{p < q} ⟨T_{0:D}(f_p), T_{0:D}(f_q)⟩`, which can be negative when distinct slice approximants have positive inner product.
- **Counterexamples**:
  - `not_sum_polyApproxErrorCont_le_counterexample` (`ErrataCounterexamples.lean`): on `pathGraph3` (`t = [0, 0, 1, 2]`) with `D = 0` and smooth nonnegative filter `f(x) = 1`, the global error is `ε = 0`, whereas the slice errors sum to `0 + 1/2 + 1/2 = 1 > 0` for both half-open and closed slices.
  - `not_sum_polyApproxErrorDisc_le_counterexample` (`ErrataCounterexamples.lean`): in the discrete Frobenius setting on `pathGraph3` (`λ = [0, 1, 2]`) with `D = 0` and `f(x) = 1`, the slices sum to `f` at every eigenvalue while `ε = 0 < ∑_s ε_s`.
- **Formalized statement**: [`SliceErrorBounds.lean`](Papers/arxiv_2404_15354/SliceErrorBounds.lean) establishes the exact Hilbert-space slice identities (`polyApproxErrorCont_eq_sum_sub_two_inner` and `polyApproxErrorDisc_sq_eq_sum_sq_sub_two_inner`), exact necessary-and-sufficient cross-term conditions for the global-slice lower bound (`sum_polyApproxErrorCont_le_iff`, `sum_polyApproxErrorDisc_sq_le_sq_iff`, and `sum_polyApproxErrorDisc_le_iff`), and the unconditional local-slice least-squares lower bounds (`sum_localSliceApproxErrorCont_le_polyApproxErrorCont` and `sum_localSliceApproxErrorDisc_sq_le_sq`), where the error on slice `I_s` is measured by the best degree-`≤ D` polynomial restricted to `I_s`.

### 3. Lower Bound in Graph Convolution Layer Construction Error Inequality

- **Source location**: Section 3.1, Theorem 3.5 (`TFGNN.tex:446-457`, `theorem:inequality-gnn-layer-error`, Eq. (10)) and Appendix B (`appendix.tex:66-107`).
- **Note**: The `L₂`-regularized upper bound `ξ ≤ r ‖X‖_F (∑_{s=1}^n √ε_s)²` holds unconditionally (`gnnConstructionError_le_reg_mul_sq_sum_sqrt`). The stated lower bound `δ_X δ_W ∑_{s=1}^n ε_s ≤ ξ` fails for two reasons:
  1. Even for square nonsingular matrices `X = W = I₃` (`δ_X = δ_W = 1`), `δ_X δ_W ∑_{s=1}^n ε_s ≤ ξ` fails whenever `∑_{s=1}^n ε_s > ε`.
  2. In `appendix.tex:100`, the intermediate step `‖U diag(T_{0:D}(λ; f) - f(λ)) Uᵀ X W‖_F ≥ δ_X δ_W ‖U diag(T_{0:D}(λ; f) - f(λ)) Uᵀ‖_F` uses right multiplication by `X ∈ ℝ^{n × m}` and `W ∈ ℝ^{m × c}`. A Frobenius lower bound `σ_{n-1}(X) ‖E‖_F ≤ ‖E X‖_F` requires `X` to have `n` right-singular values (so `σ_{n-1}(X) = 0` whenever `n > m`). If `δ_X` is read as the smallest nonzero singular value `σ_{min(n,m)-1}(X)` in the tall rectangular regime `n > m`, the column space of `X` can lie in the kernel of `E`, yielding `ξ = 0` while `δ_X δ_W ε > 0`.
- **Counterexamples**:
  - `not_gnnConstructionError_square_lower_bound_counterexample` (`ErrataCounterexamples.lean`): on `pathGraph3` with `X = W = I₃`, `r = √3`, `D = 0`, and `f(x) = 1`, we have `δ_X = δ_W = 1` and `ξ = 0 < δ_X δ_W ∑_s ε_s`.
  - `not_gnnConstructionError_rect_step_one_counterexample` (`ErrataCounterexamples.lean`): on `pathGraph3` (`n = 3 > m = c = 1`) with `X` equal to the unit `λ₁ = 1` normalized Laplacian eigenvector (`σ₀(X) = 1`), `W = I₁` (`σ₀(W) = 1`), `D = 0`, and smooth `f(x) = x`, we have `ε = √2 > 0` while `ξ = 0`.
- **Formalized statement**: [`SliceErrorBounds.lean`](Papers/arxiv_2404_15354/SliceErrorBounds.lean) proves the unconditional singular-value lower bound `X.singularValue (n - 1) * W.singularValue (m - 1) * ε ≤ ξ` (`gnnConstructionError_ge_singularValues_mul_polyApproxErrorDisc`), the sharp conditional two-sided bound (`gnnConstructionError_repaired_bounds`, verified jointly non-vacuous with strictly positive lower bound on `K₂` in `gnnConstructionError_top_fin_two_nonvacuous`), and the unconditional local-slice two-sided bound (`gnnConstructionError_localSlice_bounds`).

## Source & Attribution

- **Title**: *Polynomial Selection in Spectral Graph Neural Networks: An Error-Sum of Function Slices Approach*
- **Author(s)**: Guoming Li, Jian Yang, Shangsong Liang, Dongsheng Luo
- **Copyright**: © 2025
- **Source**: https://arxiv.org/abs/2404.15354 (`arXiv:2404.15354v2`); DOI: https://doi.org/10.1145/3696410.3714760; arXiv eess.SP (2024)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Formalized scope**: Covers the normalized graph Laplacian spectral setup, graph filtering, and spectral GNN updates (Section 2); function slices, continuous and discrete least-squares polynomial approximation errors, and one-layer linear GNN construction error (Section 3, Definitions 3.1–3.3, Lemma 3.4, Theorem 3.5, and Appendices A–B, together with sharp repaired lower bounds and compiling counterexamples for three statement discrepancies documented in `## Formalization Notes`); trigonometric graph filters, the angular Riemann–Lebesgue lemma on `ℝ^d`, and Fourier parameter-efficiency decay (Section 4.1, Theorem 4.1, Appendix C, and the double-Gaussian benchmark filter `f₁` from Appendix E.1); and Taylor-based parameter decomposition (TPD), asymptotic convergence to the exact trigonometric spectral convolution, decoupled medium/large TFGNN architectures, and parameter-space dimension (Sections 4.2–4.4).
- **Outside formal scope**: Empirical dataset experiments, neural-network training curves, and GPU runtime benchmarks (Sections 3.4, 5, and Appendices E–F, aside from the analytical formula for `f₁`) are empirical rather than theorem-proving claims and are not included.

## Module Map

All Lean declarations reside inside `namespace Papers.arxiv_2404_15354`, built over canonical `SimpleGraph.normLapMatrix`, `Matrix.Norms.Frobenius`, `Matrix.orthogonalGroup`, `Matrix.singularValue`, `Polynomial.degreeLE`, `MeasureTheory.Lp`, `Submodule.starProjection`, and Mathlib's Riemann–Lebesgue and trigonometric series libraries.

| Module | Source Coverage | Key Declarations |
|:--- |:--- |:--- |
| [`Papers/arxiv-2404.15354.lean`](Papers/arxiv_2404_15354/) | Umbrella export | Imports all six modules below |
| [`Defs.lean`](Papers/arxiv_2404_15354/Defs.lean) | Section 2, Definition 3.1 | `normLapEigenvaluesAsc`, `normLapEigenvectors`, `normLapMatrix_eq_spectral`, `spectralFilterVec`, `polyGraphFilterVec`, `spectralFilterVec_poly_eq_polyGraphFilterVec`, `spectralGNNLayer`, `closedFunctionSlice`, `functionSlice`, `sum_functionSlice_eq_of_mem` |
| [`LeastSquares.lean`](Papers/arxiv_2404_15354/LeastSquares.lean) | Definitions 3.2–3.3 | `lsePolyCont`, `polyApproxErrorCont`, `polyApproxErrorCont_le_of_mem_degreeLE`, `lsePolyDisc`, `polyApproxErrorDisc`, `polyApproxErrorDisc_le_of_mem_degreeLE`, `targetLayerOutput`, `gnnConstructionError` |
| [`SliceErrorBounds.lean`](Papers/arxiv_2404_15354/SliceErrorBounds.lean) | Lemma 3.4, Theorem 3.5, Appendices A–B | `polyApproxErrorCont_le_sq_sum_sqrt`, `polyApproxErrorCont_eq_sum_sub_two_inner`, `sum_localSliceApproxErrorCont_le_polyApproxErrorCont`, `polyApproxErrorDisc_le_sum`, `polyApproxErrorDisc_le_sq_sum_sqrt`, `sum_localSliceApproxErrorDisc_sq_le_sq`, `gnnConstructionError_le_reg_mul_sq_sum_sqrt`, `gnnConstructionError_ge_singularValues_mul_polyApproxErrorDisc`, `gnnConstructionError_repaired_bounds`, `gnnConstructionError_localSlice_bounds`, `gnnConstructionError_top_fin_two_nonvacuous` |
| [`ErrataCounterexamples.lean`](Papers/arxiv_2404_15354/ErrataCounterexamples.lean) | Section 3 statement discrepancies | `pathGraph3`, `normLapEigenvaluesAsc_pathGraph3`, `closedFunctionSlice_sum_ne_counterexample`, `tail_slice_uncovered_top_fin_three_counterexample`, `not_sum_polyApproxErrorCont_le_counterexample`, `not_sum_polyApproxErrorDisc_le_counterexample`, `not_gnnConstructionError_square_lower_bound_counterexample`, `not_gnnConstructionError_rect_step_one_counterexample` |
| [`TrigonometricFilter.lean`](Papers/arxiv_2404_15354/TrigonometricFilter.lean) | Section 4.1, Theorem 4.1, Appendix C, `f₁` | `trigoFilter`, `trigoSpectralConv`, `trigoAlpha`, `trigoBeta`, `trigoAlpha_trigoFilter_of_mem`, `trigoBeta_trigoFilter_of_mem`, `riemann_lebesgue_angular`, `tendsto_trigoAlpha_trigoBeta_atTop_zero`, `targetFilterF1`, `tendsto_trigoAlpha_trigoBeta_targetFilterF1` |
| [`TaylorDecomposition.lean`](Papers/arxiv_2404_15354/TaylorDecomposition.lean) | Sections 4.2–4.4 | `taylorSinCoeff`, `taylorCosCoeff`, `taylorSinMatrix`, `taylorCosMatrix`, `tendsto_sum_taylorSinCoeff`, `tendsto_sum_taylorCosCoeff`, `tpdSpectralConv`, `tpdLaplacianConv`, `tpdSpectralConv_eq_tpdLaplacianConv`, `tendsto_frobenius_tpdLaplacianConv_normLapMatrix`, `tfgnnMedium`, `tfgnnLarge`, `tfgnnMedium_linear_eq_tfgnnLarge_linear`, `tfgnnParamFinrank` |
