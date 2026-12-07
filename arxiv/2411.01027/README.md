# Formalization of `arXiv:2411.01027v1`: On the Strong Convexity of PnP Regularization Using Linear Denoisers

> This formalization is of v1 of the paper on arXiv — see [`formalization.yaml`](formalization.yaml) for details. The author(s) may have revised or updated the work since then on arXiv or elsewhere, e.g. a journal publication. Any remarks here refer only to our attempt to formalize this specific version.

This directory contains a Lean 4 formalization of Arghya Sinha and Kunal N. Chaudhury, *"On the Strong Convexity of PnP Regularization Using Linear Denoisers"* (`arXiv:2411.01027v1`, IEEE Signal Processing Letters, vol. 31, 2024, pp. 2790–2794).

## Formalization Notes

The notes below record mathematical discrepancies identified during the formalization of Arghya Sinha and Kunal N. Chaudhury, *"On the Strong Convexity of PnP Regularization Using Linear Denoisers"* (`arXiv:2411.01027v1`, compiled source `mansucript.tex`, lines 1–554).

### 1. Corollary 3.2 (and downstream Theorem 4.1 kernel specializations): omitted irreducibility hypothesis

- **Compiled source location (`arXiv:2411.01027v1`)**: `mansucript.tex`, Section 3.2, Corollary 3.2 (lines 420–423), and downstream Section 4, Theorem 4.1 (lines 430–433) when specialized to Corollary 3.2.
- **Note**: Corollary 3.2 states that for a kernel denoiser `W = D⁻¹ K` (with kernel matrix `K ∈ 𝕊ⁿ₊` entrywise nonnegative with positive diagonal entries and `D = diag(K e)`) and a forward operator `A` corresponding to inpainting, deblurring, or superresolution, the objective `ℓ_A(x) + λ φ_W(x)` is strongly convex on `(ℝⁿ, ⟨·, ·⟩_D)`. Unlike Corollary 3.1 (which assumes `W` is irreducible), the statement of Corollary 3.2 does not assume that `K` (equivalently `W`) is irreducible. Without irreducibility, the fixed-point subspace `fix(W)` need not equal `span {e}`, so `N(A) ∩ fix(W)` can be nontrivial even when `A e ≠ 0`. Because `K` is symmetric and nonnegative with positive diagonal, `K.IsIrreducible` is both necessary and sufficient for `fix(D⁻¹ K) = span {e}`.
- **Compiling Lean counterexample**: `Papers.arxiv_2411_01027.kernel_cor_missing_irreducible_counterexample` in `Papers/arxiv_2411_01027/KernelDenoiser.lean` constructs `n = 2`, `m = 1`, `K = I₂`, and `A = [1, 0]`, proving that:
  1. `K` satisfies `IsKernelMatrix K` (symmetric positive definite, entrywise nonnegative, strictly positive diagonal),
  2. `A` satisfies `IsInpaintingMatrix A` (binary sampling matrix with one sampled pixel, hence `A e = [1] ≠ 0`), and
  3. `¬ ∃ μ : ℝ, 0 < μ ∧ TauCeti.IsStronglyConvexWrt {x | kernelPnPObj A b K 1 x ≠ ⊤} (Matrix.weightedNorm (kernelNormDiag K)) μ (fun x ↦ (kernelPnPObj A b K 1 x).toReal)`, because `W = D⁻¹ K = I₂` fixes `(0, 1)ᵀ ∈ N(A) ∩ fix(W)`.
- **Amended statements**: Adding `K.IsIrreducible` ensures `(kernelDenoiser K).IsIrreducible` (`IsKernelMatrix.isIrreducible_kernelDenoiser`) and `fix(D⁻¹ K) = span {e}` via Perron–Frobenius (`ker_one_sub_eq_span_allOnes_of_isIrreducible`). The amended Corollary 3.2 theorems in `Papers/arxiv_2411_01027/KernelDenoiser.lean` are:
  - `exists_isStronglyConvexWrt_kernelPnPObj_of_isIrreducible_of_allOnes_ne_zero`
  - `exists_isStronglyConvexWrt_kernelPnPObj_inpainting`
  - `exists_isStronglyConvexWrt_kernelPnPObj_deblurring`
  - `exists_isStronglyConvexWrt_kernelPnPObj_of_nonneg_nonzero`
  - `exists_isStronglyConvexWrt_kernelPnPObj_superresolution`
  and the corresponding downstream Theorem 4.1 / Scaled PnP results in `Papers/arxiv_2411_01027/Convergence.lean` and `Papers/arxiv_2411_01027/ScaledAlgorithmConvergence.lean` (`thm_convg_kernel_of_isIrreducible`, `thm_convg_kernel_inpainting`, `thm_convg_kernel_deblurring`, `thm_convg_kernel_superresolution`, `scaledPnpIsta_tendsto_*`, `scaledPnpFista_tendsto_*`) carry the same repaired `K.IsIrreducible` hypothesis.

## Source & Attribution

- **Title**: *On the Strong Convexity of PnP Regularization Using Linear Denoisers*
- **Author(s)**: Arghya Sinha, Kunal N Chaudhury
- **Copyright**: Copyright © 2024 Arghya Sinha, Kunal N Chaudhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2411.01027 (`arXiv:2411.01027v1`); DOI: https://doi.org/10.1109/LSP.2024.3475913; IEEE Signal Processing Letters, vol. 31, 2024, pg. 2790-2794
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

- **Compiled source coverage**: All formalizable mathematical definitions, propositions, lemmas, theorems, corollaries, and proofs from the compiled source `mansucript.tex` (Sections 2–4 and Appendix 6.1–6.3, lines 1–554) are formalized faithfully on `EuclideanSpace ℝ (Fin n)` and canonical variational/linear-algebra carriers (`Optimization.leastSquaresObj`, `TauCeti.IsStrongConvexEReal`, `VariationalAnalysis.IsStronglyConvexWith`, `VariationalAnalysis.InGamma0`, `TauCeti.IsStronglyConvexWrt`, `Matrix.weightedNorm`, `TauCeti.variableMetricProx`, `TauCeti.proxGradIter`, `TauCeti.fistaX`, and `EuclideanSpace.allOnes`).
  - **Amended Corollary 3.2**: As documented in `## Formalization Notes`, Corollary 3.2 omits the irreducibility hypothesis `K.IsIrreducible` on the kernel matrix `K`; a compiling `Fin 2` counterexample (`kernel_cor_missing_irreducible_counterexample`) is provided, and the formalized Corollary 3.2 and downstream kernel Theorem 4.1 theorems include `K.IsIrreducible`.
  - **Domain and dimension guards (`V ≠ ⊥`, `hker`, `[NeZero n]`)**: For `strongConvexIndex` (Definition 3.1), Lemma 3.1 (`strongConvexIndex_subspaceQuadObj`) and Theorem 3.2 (`strongConvexIndex_symmPnPObj`) explicitly include `V ≠ ⊥` (respectively `LinearMap.range W.toEuclideanLin ≠ ⊥`) and `N(Q) ∩ V = {0}` (respectively `N(A) ∩ fix(W) = {0}`), excluding the singleton-domain case `dom f = {0}` (`W = 0`), where every `μ ≥ 0` is admissible and `ℝ`-valued `sSup` defaults to `0` (`sInf ∅ = 0`). Deblurring and Appendix 6.3 eigenvalue theorems carry `[NeZero n]` so `Fin n` is nonempty (`e ≠ 0` and `λ_min(Q)` is well-defined).
  - **Forward blur model (`IsDeblurringMatrix`)**: `IsDeblurringMatrix` models entrywise nonnegative blurs with constant positive row sum (`A e = c e`, `c > 0`, e.g., periodic or normalized convolution blurs); general nonnegative nonzero blurs (such as zero-padded Toeplitz matrices) are covered by the companion `exists_*_of_nonneg_nonzero` and `*_of_isIrreducible` (`A e ≠ 0`) theorems.
  - **Theorem 4.1**: Formalized both as the general coercivity/Bolzano–Weierstrass objective-to-iterate convergence principle (`thm_convg_symm*`, `thm_convg_kernel*`, covering any proximal scheme whose objective values converge) and unconditionally instantiated with explicit $O(1/k)$ and $O(1/k^2)$ rates for PnP-ISTA, PnP-FISTA, Scaled PnP-ISTA, and Scaled PnP-FISTA (`λ = γ⁻¹`, `γ ‖A‖² ≤ 1` or `γ ‖A D^{-1/2}‖² ≤ 1`). Schemes mentioned only in passing without explicit update equations in the paper (ADMM, HQS) are covered via the general objective-to-iterate principle.
  - **Empirical experiments (Section 5)**: Numerical image-reconstruction experiments and PSNR plots (`plots/`) are outside the mathematical theorem scope; compiling `Fin 2` non-vacuity and convergence witnesses (`symmPnPObj_strongConvex_fin_two_witness`, `kernelDenoiser_fin_two_nonsym_witness`, `pnpIsta_pnpFista_fin_two_witness`, `scaledPnp_fin_two_nonsym_witness`) verify joint satisfiability on concrete symmetric and nonsymmetric linear denoisers. Un-`\input`ed draft files (`previous.tex`) are excluded.

## Module & Section Mapping

| Module | Source Sections | Key Declarations |
|:--- |:--- |:--- |
| [`ProximalDenoiser.lean`](Papers/arxiv_2411_01027/ProximalDenoiser.lean) | Sec. 2 (Def. 2.1, Prop. 2.1, Thm. 2.1), App. 6.1 | `IsSymmContractionMatrix`, `symmDenoiserReg`, `proximalOp_symmDenoiserReg`, `IsLinearProximalMatrix`, `isProximalOp_iff_isSymmContractionMatrix` |
| [`SymmetricStrongConvexity.lean`](Papers/arxiv_2411_01027/SymmetricStrongConvexity.lean) | Sec. 2 (Eq. (2)), Sec. 3.1 (Def. 3.1, Thm. 3.1, Lem. 3.1, Thm. 3.2, Cor. 3.1), App. 6.3 | `leastSquaresObj_matrix_eq_quad`, `hasGradientAt_leastSquaresObj_matrix`, `isStrongConvexEReal_iff_isStronglyConvexWith`, `strongConvexIndex`, `existsUnique_isMinOn_of_isStrongConvexEReal`, `exists_isStrongConvexEReal_subspaceQuadObj_iff`, `strongConvexIndex_subspaceQuadObj`, `exists_isStrongConvexEReal_symmPnPObj_iff`, `strongConvexIndex_symmPnPObj`, `IsInpaintingMatrix`, `IsDeblurringMatrix`, `IsSuperresolutionMatrix`, `minEigenvalue_le_strongConvexIndex`, `symmPnPObj_strongConvex_fin_two_witness` |
| [`KernelDenoiser.lean`](Papers/arxiv_2411_01027/KernelDenoiser.lean) | Sec. 2 (Eqs. (6)–(7)), Sec. 3.2 (Prop. 3.1, Thm. 3.3, repaired Cor. 3.2) | `IsKernelMatrix`, `kernelNormDiag`, `kernelDenoiser`, `symmKernelMatrix`, `kernelInner`, `kernelGrad`, `kernelDenoiserReg`, `variableMetricProx_kernelDenoiserReg`, `isStronglyConvexWrt_weightedNorm_iff_isStrongConvexEReal_comp_inv`, `existsUnique_isMinOn_of_isStronglyConvexWrt`, `kernelPnPObj`, `exists_isStronglyConvexWrt_kernelPnPObj_iff`, repaired `exists_isStronglyConvexWrt_kernelPnPObj_*`, `kernel_cor_missing_irreducible_counterexample`, `kernelDenoiser_fin_two_nonsym_witness` |
| [`Convergence.lean`](Papers/arxiv_2411_01027/Convergence.lean) | App. 6.2, Sec. 4 (Thm. 4.1 general form) | `isNormCoercive_of_isStrongConvexEReal`, `tendsto_of_tendsto_obj`, `tendsto_of_tendsto_obj_of_isStronglyConvexWrt`, `thm_convg_symm*`, `thm_convg_kernel*` |
| [`AlgorithmConvergence.lean`](Papers/arxiv_2411_01027/AlgorithmConvergence.lean) | Sec. 2 (Eq. (3)), Sec. 4–5 (PnP-ISTA & PnP-FISTA) | `inGamma0_inv_smul_symmDenoiserReg`, `proximalMap_inv_smul_symmDenoiserReg`, `pnpIstaStep`, `pnpIstaIter`, `pnpIsta_suboptimality_le`, `pnpIsta_tendsto_obj`, `pnpIsta_tendsto*`, `pnpFistaState`, `pnpFistaX`, `pnpFista_suboptimality_le`, `pnpFista_tendsto*` |
| [`ScaledAlgorithmConvergence.lean`](Papers/arxiv_2411_01027/ScaledAlgorithmConvergence.lean) | Sec. 2 (Eq. (7)), Sec. 4–5 (Scaled PnP-ISTA, Scaled PnP-FISTA & witnesses) | `scaledPnpIstaStep`, `scaledPnpIstaIter`, `IsKernelMatrix.weightedNorm_kernelGrad_leastSquaresObj_sub_le`, `scaledPnpIsta_suboptimality_le`, `scaledPnpIsta_tendsto*`, `scaledPnpFistaState`, `scaledPnpFistaX`, `scaledPnpFista_suboptimality_le`, `scaledPnpFista_tendsto*`, `pnpIsta_pnpFista_fin_two_witness`, `scaledPnp_fin_two_nonsym_witness` |
