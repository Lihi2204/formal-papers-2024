module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias S Feinler, Bernadette N Hahn,
   "Learned RESESOP for solving inverse problems with inexact forward operator",
   arXiv:2410.23061, https://arxiv.org/abs/2410.23061, DOI:
   https://doi.org/10.1088/1361-6420/adef73. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Analysis.InnerProductSpace.SingularValues
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.Analysis.Matrix.SingularValues

/-!
# ReSeSOp Redundancy Analysis and SVD Pseudoinverse Error Bounds

Formalization of Sections 3.4.2 and 3.4.3 (`lines 579–690`, Lemma 3.3, Corollary 3.1, and
Remark 3.1) of Mathias S. Feinler and Bernadette N. Hahn, *Learned RESESOP for solving inverse
problems with inexact forward operator* (`templateArxiv.tex`),
under standard Lean axioms.

## Main declarations

- **Discrete stacked block matrix setup (`lines 581–602`)**:
  - `ReSeSOp.stackedBlockMatrix`, `ReSeSOp.stackedVec`, `ReSeSOp.unstackVec`,
    `ReSeSOp.matSubResidual`, `ReSeSOp.matSubGrad`, `ReSeSOp.matFullGrad`,
    `ReSeSOp.matFullGrad_eq_sum_matSubGrad`.
- **Linearly independent rows and exact extraction (Lemma 3.3)**:
  - `ReSeSOp.linIndepRows_conjTranspose_mulVec_injective`, `ReSeSOp.linIndepRows_gram_posDef`,
    `ReSeSOp.linIndepRows_gram_det_isUnit`,
    `ReSeSOp.lem_linIndepRows_recover_stackedResidual`,
    `ReSeSOp.lem_linIndepRows_extract_matSubGrad`.
- **Suboperator row-space independence and intrinsic redundancy (Corollary 3.1,
  `lines 607–610`)**:
  - `ReSeSOp.rowSpace`, `ReSeSOp.matSubGrad_mem_rowSpace`,
    `ReSeSOp.cor_rowSpace_indep_unique_extraction`,
    `ReSeSOp.cor_rowSpace_indep_existsUnique_extraction`,
    `ReSeSOp.cor_rowSpace_indep_unique_residual_images`,
    `ReSeSOp.cor_intrinsic_redundancy_ker_invariance`.
- **Unitary SVD pseudoinverse approximation error and relative redundancy indicator (Remark 3.1,
  `lines 581, 623–690`)**:
  - `ReSeSOp.svdSigmaMatrix`, `ReSeSOp.IsUnitaryFullSVD`, `ReSeSOp.exists_unitaryFullSVD`,
    `ReSeSOp.svdSigmaPinv`, `ReSeSOp.svdNullSingProj`, `ReSeSOp.svdNullSingProj_apply`,
    `ReSeSOp.svdNullSingProj_diag_ordered`, `ReSeSOp.stackedBlockMatrixOfEquiv`,
    `ReSeSOp.stackedVecOfEquiv`, `ReSeSOp.subU`, `ReSeSOp.svdApproxSubGrad`,
    `ReSeSOp.svdApproxSubGrad_eq_leftSingCoords`,
    `ReSeSOp.subGrad_sub_svdApproxSubGrad_eq`, `ReSeSOp.redundancyErrorFactor`,
    `ReSeSOp.norm_subGrad_sub_svdApproxSubGrad_le`, `ReSeSOp.redundancyErrorFactor_smul`,
    `ReSeSOp.relativeRedundancy_smul`.
- **Non-vacuity witnesses & source discrepancy counterexample**:
  - `ReSeSOp.exists_dependent_subproblems_unrecoverable`,
    `ReSeSOp.exists_linIndepRows_extraction_witness`,
    `ReSeSOp.exists_svdRedundancy_witness`,
    `ReSeSOp.counterexample_line635_missing_transpose_dim_mismatch`.

## Source correspondence & errata

- Lemma 3.3 (`\label{lem:lin_indep_rows}`, `lines 583–603`):
  `ReSeSOp.lem_linIndepRows_recover_stackedResidual` and
  `ReSeSOp.lem_linIndepRows_extract_matSubGrad`.
- Corollary 3.1 (`lines 607–610`):
  `ReSeSOp.cor_rowSpace_indep_unique_extraction`,
  `ReSeSOp.cor_rowSpace_indep_existsUnique_extraction`, and
  `ReSeSOp.cor_intrinsic_redundancy_ker_invariance`.
- Remark 3.1 (`lines 581, 623–690`):
  `ReSeSOp.svdSigmaPinv`, `ReSeSOp.svdNullSingProj`, `ReSeSOp.svdApproxSubGrad`,
  `ReSeSOp.svdApproxSubGrad_eq_leftSingCoords`,
  `ReSeSOp.subGrad_sub_svdApproxSubGrad_eq`, `ReSeSOp.redundancyErrorFactor`,
  `ReSeSOp.norm_subGrad_sub_svdApproxSubGrad_le`, and `ReSeSOp.relativeRedundancy_smul`.
- **Erratum (`templateArxiv.tex`, line 635)**:
  Line 635 prints `\bar{u}_i = \mathcal{A}_i^* U_i \Sigma^+ V^* u^\Sigma` without the transpose on
  `\Sigma^+ \in \mathbb{R}^{N \times M}` (whereas line 640 correctly writes `(\Sigma^+)^\intercal`).
  For `M \ne N`, `\Sigma^+` has shape `N \times M` while `V^* u^\Sigma` has length `N` and `U_i`
  has `M` columns, so `(\Sigma^+)^\intercal \in \mathbb{R}^{M \times N}` is required; formalized in
  `ReSeSOp.svdApproxSubGrad` and `ReSeSOp.svdApproxSubGrad_eq_leftSingCoords`, and demonstrated in
  `ReSeSOp.counterexample_line635_missing_transpose_dim_mismatch`.
-/

@[expose] public section

noncomputable section

open scoped Matrix ComplexOrder

namespace Papers.arxiv_2410_23061

namespace ReSeSOp

/-! ### 1. Discrete stacked block matrix setup (`lines 581–602`) -/

section StackedBlockSetup

variable {𝕜 : Type*}

/-- Stack a family of subproblem matrices `A_sub i : Matrix (Fin (M i)) (Fin N) 𝕜` vertically
into a single block matrix of size `(Σ i : ι, Fin (M i)) × Fin N`. -/
def stackedBlockMatrix {ι : Type*} {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜) :
    Matrix (Σ i : ι, Fin (M i)) (Fin N) 𝕜 :=
  Matrix.of fun p c ↦ A_sub p.1 p.2 c

/-- Definitional expansion of `ReSeSOp.stackedBlockMatrix`. -/
theorem stackedBlockMatrix_def {ι : Type*} {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜) :
    stackedBlockMatrix A_sub = Matrix.of fun p c ↦ A_sub p.1 p.2 c :=
  rfl

@[simp, grind =]
theorem stackedBlockMatrix_apply {ι : Type*} {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (p : Σ i : ι, Fin (M i)) (c : Fin N) :
    stackedBlockMatrix A_sub p c = A_sub p.1 p.2 c :=
  rfl

/-- Stack subproblem data vectors `y_sub i : Fin (M i) → 𝕜` into a single vector indexed by
`Σ i : ι, Fin (M i)`. -/
def stackedVec {ι : Type*} {M : ι → ℕ} (y_sub : ∀ i : ι, Fin (M i) → 𝕜) :
    (Σ i : ι, Fin (M i)) → 𝕜 :=
  fun p ↦ y_sub p.1 p.2

/-- Definitional expansion of `ReSeSOp.stackedVec`. -/
theorem stackedVec_def {ι : Type*} {M : ι → ℕ} (y_sub : ∀ i : ι, Fin (M i) → 𝕜) :
    stackedVec y_sub = fun p ↦ y_sub p.1 p.2 :=
  rfl

@[simp, grind =]
theorem stackedVec_apply {ι : Type*} {M : ι → ℕ} (y_sub : ∀ i : ι, Fin (M i) → 𝕜)
    (p : Σ i : ι, Fin (M i)) :
    stackedVec y_sub p = y_sub p.1 p.2 :=
  rfl

/-- Extract the `i`-th subproblem slice from a stacked vector `v : (Σ i : ι, Fin (M i)) → 𝕜`. -/
def unstackVec {ι : Type*} {M : ι → ℕ} (v : (Σ i : ι, Fin (M i)) → 𝕜) (i : ι) :
    Fin (M i) → 𝕜 :=
  fun r ↦ v ⟨i, r⟩

/-- Definitional expansion of `ReSeSOp.unstackVec`. -/
theorem unstackVec_def {ι : Type*} {M : ι → ℕ} (v : (Σ i : ι, Fin (M i)) → 𝕜) (i : ι) :
    unstackVec v i = fun r ↦ v ⟨i, r⟩ :=
  rfl

@[simp, grind =]
theorem unstackVec_apply {ι : Type*} {M : ι → ℕ} (v : (Σ i : ι, Fin (M i)) → 𝕜)
    (i : ι) (r : Fin (M i)) :
    unstackVec v i r = v ⟨i, r⟩ :=
  rfl

@[simp]
theorem unstackVec_stackedVec {ι : Type*} {M : ι → ℕ} (y_sub : ∀ i : ι, Fin (M i) → 𝕜)
    (i : ι) :
    unstackVec (stackedVec y_sub) i = y_sub i :=
  rfl

@[simp]
theorem stackedVec_unstackVec {ι : Type*} {M : ι → ℕ} (v : (Σ i : ι, Fin (M i)) → 𝕜) :
    stackedVec (unstackVec v) = v := by
  ext ⟨i, r⟩
  rfl

variable [RCLike 𝕜]

/-- Subproblem residual `A_i *ᵥ s - y_i` for a discrete matrix suboperator `A_i`. -/
def matSubResidual {m N : ℕ} (A_i : Matrix (Fin m) (Fin N) 𝕜)
    (y_i : Fin m → 𝕜) (s : Fin N → 𝕜) : Fin m → 𝕜 :=
  A_i *ᵥ s - y_i

/-- Definitional expansion of `ReSeSOp.matSubResidual`. -/
theorem matSubResidual_def {m N : ℕ} (A_i : Matrix (Fin m) (Fin N) 𝕜)
    (y_i : Fin m → 𝕜) (s : Fin N → 𝕜) :
    matSubResidual A_i y_i s = A_i *ᵥ s - y_i :=
  rfl

@[simp, grind =]
theorem matSubResidual_apply {m N : ℕ} (A_i : Matrix (Fin m) (Fin N) 𝕜)
    (y_i : Fin m → 𝕜) (s : Fin N → 𝕜) (r : Fin m) :
    matSubResidual A_i y_i s r = (A_i *ᵥ s) r - y_i r :=
  rfl

/-- The `i`-th slice of the stacked residual `A *ᵥ s - stackedVec y_sub` is the subproblem
residual `matSubResidual (A_sub i) (y_sub i) s` (`line 596`). -/
theorem unstackVec_stackedResidual {ι : Type*} {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜) (i : ι) :
    unstackVec (stackedBlockMatrix A_sub *ᵥ s - stackedVec y_sub) i =
      matSubResidual (A_sub i) (y_sub i) s := by
  ext r
  simp [matSubResidual_apply, Matrix.mulVec, dotProduct]

/-- Subproblem search direction `u_i := A_iᴴ *ᵥ (A_i *ᵥ s - y_i)`. -/
def matSubGrad {m N : ℕ} (A_i : Matrix (Fin m) (Fin N) 𝕜)
    (y_i : Fin m → 𝕜) (s : Fin N → 𝕜) : Fin N → 𝕜 :=
  A_iᴴ *ᵥ matSubResidual A_i y_i s

/-- Definitional expansion of `ReSeSOp.matSubGrad`. -/
theorem matSubGrad_def {m N : ℕ} (A_i : Matrix (Fin m) (Fin N) 𝕜)
    (y_i : Fin m → 𝕜) (s : Fin N → 𝕜) :
    matSubGrad A_i y_i s = A_iᴴ *ᵥ matSubResidual A_i y_i s :=
  rfl

@[simp, grind =]
theorem matSubGrad_apply {m N : ℕ} (A_i : Matrix (Fin m) (Fin N) 𝕜)
    (y_i : Fin m → 𝕜) (s : Fin N → 𝕜) (c : Fin N) :
    matSubGrad A_i y_i s c = (A_iᴴ *ᵥ matSubResidual A_i y_i s) c := by
  rw [matSubGrad_def]

/-- Gradient of the full data-consistency objective
`u^Σ := Aᴴ *ᵥ (A *ᵥ s - stackedVec y_sub)` (`line 586`). -/
def matFullGrad {ι : Type*} [Fintype ι] {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜) : Fin N → 𝕜 :=
  (stackedBlockMatrix A_sub)ᴴ *ᵥ (stackedBlockMatrix A_sub *ᵥ s - stackedVec y_sub)

/-- Definitional expansion of `ReSeSOp.matFullGrad`. -/
theorem matFullGrad_def {ι : Type*} [Fintype ι] {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜) :
    matFullGrad A_sub y_sub s =
      (stackedBlockMatrix A_sub)ᴴ *ᵥ (stackedBlockMatrix A_sub *ᵥ s - stackedVec y_sub) :=
  rfl

@[simp, grind =]
theorem matFullGrad_apply {ι : Type*} [Fintype ι] {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜) (c : Fin N) :
    matFullGrad A_sub y_sub s c =
      ((stackedBlockMatrix A_sub)ᴴ *ᵥ
        (stackedBlockMatrix A_sub *ᵥ s - stackedVec y_sub)) c := by
  rw [matFullGrad_def]

/-- Applying the conjugate transpose of the stacked block matrix decomposes as the sum of
subproblem conjugate transposes applied to each slice. -/
theorem stackedBlockMatrix_conjTranspose_mulVec {ι : Type*} [Fintype ι] {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (v : (Σ i : ι, Fin (M i)) → 𝕜) :
    (stackedBlockMatrix A_sub)ᴴ *ᵥ v = ∑ i : ι, (A_sub i)ᴴ *ᵥ unstackVec v i := by
  ext c
  simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, stackedBlockMatrix_apply,
    Finset.sum_apply, unstackVec_apply]
  exact Fintype.sum_sigma fun p : Σ i : ι, Fin (M i) ↦ star (A_sub p.1 p.2 c) * v p

/-- Full data-consistency gradient decomposes as the sum of subproblem search directions
`u^Σ = ∑ i, u_i` (`line 586`). -/
theorem matFullGrad_eq_sum_matSubGrad {ι : Type*} [Fintype ι] {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜) :
    matFullGrad A_sub y_sub s = ∑ i : ι, matSubGrad (A_sub i) (y_sub i) s := by
  rw [matFullGrad_def, stackedBlockMatrix_conjTranspose_mulVec]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [unstackVec_stackedResidual, matSubGrad_def]

end StackedBlockSetup

/-! ### 2. Lemma 3.3: Extraction under linearly independent rows (`lines 583–603`) -/

section Lemma3_3

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Linear independence of the rows of a matrix `A` is equivalent to injectivity of left
row-combination multiplication `A.vecMul`. -/
theorem linearIndependent_rows_iff_vecMul_injective {m n : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) :
    LinearIndependent 𝕜 A.row ↔ Function.Injective A.vecMul :=
  (Matrix.vecMul_injective_iff (M := A)).symm

/-- If the rows of `A` are linearly independent, then `Aᴴ` has linearly independent columns,
so `Matrix.mulVecLin Aᴴ` is injective (`line 590`). -/
theorem linIndepRows_conjTranspose_mulVec_injective {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) 𝕜} (hlin : LinearIndependent 𝕜 A.row) :
    Function.Injective (Matrix.mulVecLin Aᴴ) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  have hvec : A.vecMul (star x) = 0 := by
    ext c
    have hxc := congrFun hx c
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
      Pi.zero_apply] at hxc
    have hconj := congrArg star hxc
    simp only [star_sum, star_mul, star_star, star_zero] at hconj
    simpa [Matrix.vecMul, dotProduct] using hconj
  have hstar : star x = 0 :=
    ((linearIndependent_rows_iff_vecMul_injective A).mp hlin) (hvec.trans (by simp))
  simpa using congrArg star hstar

/-- If the rows of `A` are linearly independent, the Gram matrix `A * Aᴴ` is positive
definite (`line 590`). -/
theorem linIndepRows_gram_posDef {m n : ℕ} {A : Matrix (Fin m) (Fin n) 𝕜}
    (hlin : LinearIndependent 𝕜 A.row) :
    (A * Aᴴ).PosDef :=
  Matrix.PosDef.mul_conjTranspose_self A
    ((linearIndependent_rows_iff_vecMul_injective A).mp hlin)

/-- If the rows of `A` are linearly independent, `det (A * Aᴴ)` is a unit (`line 590`). -/
theorem linIndepRows_gram_det_isUnit {m n : ℕ} {A : Matrix (Fin m) (Fin n) 𝕜}
    (hlin : LinearIndependent 𝕜 A.row) :
    IsUnit (A * Aᴴ).det :=
  (Matrix.isUnit_iff_isUnit_det _).mp (linIndepRows_gram_posDef hlin).isUnit

/-- Recovering the stacked residual from `u^Σ` under linear independence of all rows of
`A := stackedBlockMatrix A_sub` (`\label{lem:lin_indep_rows}`, `line 592`):
`((A * Aᴴ)⁻¹ * A) *ᵥ u^Σ = A *ᵥ s - stackedVec y_sub`. -/
theorem lem_linIndepRows_recover_stackedResidual
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    (hlin : LinearIndependent 𝕜 (stackedBlockMatrix A_sub).row) :
    let A := stackedBlockMatrix A_sub
    ((A * Aᴴ)⁻¹ * A) *ᵥ matFullGrad A_sub y_sub s = A *ᵥ s - stackedVec y_sub := by
  intro A
  have hgram : (A * Aᴴ).PosDef :=
    Matrix.PosDef.mul_conjTranspose_self A (Matrix.vecMul_injective_iff.mpr hlin)
  have hdet : IsUnit (A * Aᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hgram.isUnit
  have hinv : (A * Aᴴ)⁻¹ * (A * Aᴴ) = 1 := Matrix.nonsing_inv_mul _ hdet
  rw [matFullGrad_def]
  change ((A * Aᴴ)⁻¹ * A) *ᵥ (Aᴴ *ᵥ (A *ᵥ s - stackedVec y_sub)) = A *ᵥ s - stackedVec y_sub
  rw [Matrix.mulVec_mulVec (A *ᵥ s - stackedVec y_sub) ((A * Aᴴ)⁻¹ * A) Aᴴ,
    Matrix.mul_assoc, hinv, Matrix.one_mulVec]

/-- Explicit extraction of each subproblem search direction `u_i` from `u^Σ` under linear
independence of all rows of `A := stackedBlockMatrix A_sub` (`\label{lem:lin_indep_rows}`,
`lines 598–602`). -/
theorem lem_linIndepRows_extract_matSubGrad
    {ι : Type*} [Fintype ι] [DecidableEq ι] {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    (hlin : LinearIndependent 𝕜 (stackedBlockMatrix A_sub).row) (i : ι) :
    let A := stackedBlockMatrix A_sub
    (A_sub i)ᴴ *ᵥ unstackVec (((A * Aᴴ)⁻¹ * A) *ᵥ matFullGrad A_sub y_sub s) i =
      matSubGrad (A_sub i) (y_sub i) s := by
  intro A
  rw [lem_linIndepRows_recover_stackedResidual A_sub y_sub s hlin,
    unstackVec_stackedResidual, matSubGrad_def]

end Lemma3_3

/-! ### 3. Corollary 3.1: Row-space independence and intrinsic redundancy (`lines 607–610`) -/

section Corollary3_1

variable {𝕜 : Type*} [RCLike 𝕜]

/-- The row space of a discrete matrix suboperator `A_i : Matrix (Fin m) (Fin N) 𝕜`, realized as
`LinearMap.range (Matrix.mulVecLin A_iᴴ) ≤ (Fin N → 𝕜)`. -/
def rowSpace {m N : ℕ} (A_i : Matrix (Fin m) (Fin N) 𝕜) : Submodule 𝕜 (Fin N → 𝕜) :=
  LinearMap.range (Matrix.mulVecLin A_iᴴ)

/-- Definitional expansion of `ReSeSOp.rowSpace`. -/
theorem rowSpace_def {m N : ℕ} (A_i : Matrix (Fin m) (Fin N) 𝕜) :
    rowSpace A_i = LinearMap.range (Matrix.mulVecLin A_iᴴ) :=
  rfl

@[simp, grind =]
theorem mem_rowSpace_iff {m N : ℕ} (A_i : Matrix (Fin m) (Fin N) 𝕜) (u : Fin N → 𝕜) :
    u ∈ rowSpace A_i ↔ ∃ w : Fin m → 𝕜, A_iᴴ *ᵥ w = u := by
  rw [rowSpace_def]
  rfl

/-- Every subproblem search direction `matSubGrad A_i y_i s` lies in `rowSpace A_i`. -/
theorem matSubGrad_mem_rowSpace {m N : ℕ} (A_i : Matrix (Fin m) (Fin N) 𝕜)
    (y_i : Fin m → 𝕜) (s : Fin N → 𝕜) :
    matSubGrad A_i y_i s ∈ rowSpace A_i :=
  (mem_rowSpace_iff A_i _).mpr ⟨matSubResidual A_i y_i s, rfl⟩

/-- Uniqueness of subproblem decomposition under row-space independence (`lines 607–609`): if the
suboperator row spaces `rowSpace (A_sub i)` are linearly independent (`iSupIndep`), then any tuple
`v : ι → (Fin N → 𝕜)` with `v i ∈ rowSpace (A_sub i)` summing to `u^Σ` equals
`matSubGrad (A_sub i) (y_sub i) s` for every `i`. -/
theorem cor_rowSpace_indep_unique_extraction
    {ι : Type*} [Fintype ι] {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    (hindep : iSupIndep (fun i : ι ↦ rowSpace (A_sub i)))
    (v : ι → (Fin N → 𝕜))
    (hv : ∀ i : ι, v i ∈ rowSpace (A_sub i))
    (hsum : ∑ i : ι, v i = matFullGrad A_sub y_sub s) :
    ∀ i : ι, v i = matSubGrad (A_sub i) (y_sub i) s := by
  classical
  let d : ι → (Fin N → 𝕜) := fun i ↦ v i - matSubGrad (A_sub i) (y_sub i) s
  have hd_mem : ∀ i : ι, d i ∈ rowSpace (A_sub i) := fun i ↦
    Submodule.sub_mem _ (hv i) (matSubGrad_mem_rowSpace (A_sub i) (y_sub i) s)
  have hd_sum : ∑ i : ι, d i = 0 := by
    simp only [d, Finset.sum_sub_distrib, hsum, matFullGrad_eq_sum_matSubGrad, sub_self]
  intro i
  have hdisj : Disjoint (rowSpace (A_sub i)) (⨆ (j) (_ : j ≠ i), rowSpace (A_sub j)) :=
    iSupIndep_def.mp hindep i
  have hrest_mem : (∑ j ∈ Finset.univ.erase i, d j) ∈ ⨆ (j) (_ : j ≠ i), rowSpace (A_sub j) := by
    refine Submodule.sum_mem _ fun j hj ↦ ?_
    have hji : j ≠ i := (Finset.mem_erase.mp hj).1
    exact Submodule.mem_iSup_of_mem j (Submodule.mem_iSup_of_mem hji (hd_mem j))
  have hdi_eq : d i = -(∑ j ∈ Finset.univ.erase i, d j) := by
    have hsplit := Finset.add_sum_erase Finset.univ d (Finset.mem_univ i)
    rw [hd_sum] at hsplit
    exact eq_neg_of_add_eq_zero_left hsplit
  have hdi_mem_sup : d i ∈ ⨆ (j) (_ : j ≠ i), rowSpace (A_sub j) := by
    rw [hdi_eq]
    exact Submodule.neg_mem _ hrest_mem
  have hdi_bot : d i ∈ (⊥ : Submodule 𝕜 (Fin N → 𝕜)) :=
    Submodule.disjoint_def.mp hdisj (d i) (hd_mem i) hdi_mem_sup
  have hdi_zero : d i = 0 := (Submodule.mem_bot 𝕜).mp hdi_bot
  exact sub_eq_zero.mp hdi_zero

/-- Existence and uniqueness of the subproblem search-direction tuple `(u_i)_i` in
`∏ i, rowSpace (A_sub i)` summing to `u^Σ` under `iSupIndep` (`lines 607–609`). -/
theorem cor_rowSpace_indep_existsUnique_extraction
    {ι : Type*} [Fintype ι] {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    (hindep : iSupIndep (fun i : ι ↦ rowSpace (A_sub i))) :
    ∃! v : ι → (Fin N → 𝕜),
      (∀ i : ι, v i ∈ rowSpace (A_sub i)) ∧ ∑ i : ι, v i = matFullGrad A_sub y_sub s :=
  ⟨fun i ↦ matSubGrad (A_sub i) (y_sub i) s,
    ⟨fun i ↦ matSubGrad_mem_rowSpace (A_sub i) (y_sub i) s,
      (matFullGrad_eq_sum_matSubGrad A_sub y_sub s).symm⟩,
    fun v ⟨hv, hsum⟩ ↦ funext (cor_rowSpace_indep_unique_extraction A_sub y_sub s hindep v hv hsum)⟩

/-- Image-component extraction under row-space independence (`lines 607–610`): for any tuple
`w : ∀ i, Fin (M i) → 𝕜` satisfying `∑ i, (A_sub i)ᴴ *ᵥ w i = u^Σ`, each component
`(A_sub i)ᴴ *ᵥ w i` equals `u_i`. -/
theorem cor_rowSpace_indep_unique_residual_images
    {ι : Type*} [Fintype ι] {M : ι → ℕ} {N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    (hindep : iSupIndep (fun i : ι ↦ rowSpace (A_sub i)))
    (w : ∀ i : ι, Fin (M i) → 𝕜)
    (hsum : ∑ i : ι, (A_sub i)ᴴ *ᵥ w i = matFullGrad A_sub y_sub s) :
    ∀ i : ι, (A_sub i)ᴴ *ᵥ w i = matSubGrad (A_sub i) (y_sub i) s :=
  cor_rowSpace_indep_unique_extraction A_sub y_sub s hindep
    (fun i ↦ (A_sub i)ᴴ *ᵥ w i) (fun i ↦ (mem_rowSpace_iff (A_sub i) _).mpr ⟨w i, rfl⟩) hsum

/-- Intrinsic redundancy invariance (`line 610`): decomposing `w_i = w_ker + w_im` with
`w_ker ∈ ker(A_iᴴ)` leaves `A_iᴴ *ᵥ w_i = A_iᴴ *ᵥ w_im` invariant. -/
theorem cor_intrinsic_redundancy_ker_invariance {m N : ℕ}
    (A_i : Matrix (Fin m) (Fin N) 𝕜) (w_i w_ker w_im : Fin m → 𝕜)
    (hdecomp : w_i = w_ker + w_im) (hker : A_iᴴ *ᵥ w_ker = 0) :
    A_iᴴ *ᵥ w_i = A_iᴴ *ᵥ w_im := by
  rw [hdecomp, Matrix.mulVec_add, hker, zero_add]

end Corollary3_1

/-! ### 4. Remark 3.1: Unitary SVD pseudoinverse error and `B_i` bound (`lines 581, 623–690`) -/

section Remark3_1

section ReindexBlocks

variable {𝕜 : Type*}

/-- Reindex the stacked block matrix `stackedBlockMatrix A_sub` to `Fin M_tot × Fin N` along a
row-ordering equivalence `e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot`. -/
def stackedBlockMatrixOfEquiv {ι : Type*} {M : ι → ℕ} {M_tot N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot) : Matrix (Fin M_tot) (Fin N) 𝕜 :=
  (stackedBlockMatrix A_sub).submatrix e.symm id

/-- Definitional expansion of `ReSeSOp.stackedBlockMatrixOfEquiv`. -/
theorem stackedBlockMatrixOfEquiv_def {ι : Type*} {M : ι → ℕ} {M_tot N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot) :
    stackedBlockMatrixOfEquiv A_sub e = (stackedBlockMatrix A_sub).submatrix e.symm id :=
  rfl

/-- Reindex the stacked data vector `stackedVec y_sub` to `Fin M_tot → 𝕜` along `e`. -/
def stackedVecOfEquiv {ι : Type*} {M : ι → ℕ} {M_tot : ℕ}
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot) : Fin M_tot → 𝕜 :=
  stackedVec y_sub ∘ e.symm

/-- Definitional expansion of `ReSeSOp.stackedVecOfEquiv`. -/
theorem stackedVecOfEquiv_def {ι : Type*} {M : ι → ℕ} {M_tot : ℕ}
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot) :
    stackedVecOfEquiv y_sub e = stackedVec y_sub ∘ e.symm :=
  rfl

/-- Submatrix `U_i ∈ 𝕜^{m_i × M}` consisting of the rows of `U` corresponding to subproblem `i`
under the row ordering `e`. -/
def subU {ι : Type*} {M : ι → ℕ} {M_tot : ℕ}
    (U : Matrix (Fin M_tot) (Fin M_tot) 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot) (i : ι) :
    Matrix (Fin (M i)) (Fin M_tot) 𝕜 :=
  U.submatrix (fun r ↦ e ⟨i, r⟩) id

/-- Definitional expansion of `ReSeSOp.subU`. -/
theorem subU_def {ι : Type*} {M : ι → ℕ} {M_tot : ℕ}
    (U : Matrix (Fin M_tot) (Fin M_tot) 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot) (i : ι) :
    subU U e i = U.submatrix (fun r ↦ e ⟨i, r⟩) id :=
  rfl

@[simp, grind =]
theorem subU_apply {ι : Type*} {M : ι → ℕ} {M_tot : ℕ}
    (U : Matrix (Fin M_tot) (Fin M_tot) 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot) (i : ι) (r : Fin (M i)) (c : Fin M_tot) :
    subU U e i r c = U (e ⟨i, r⟩) c :=
  rfl

end ReindexBlocks

/-- Rectangular singular-value matrix `Σ ∈ 𝕜^{M × N}` having real entries `σ k` on the main
diagonal (`i.1 = j.1`) and `0` elsewhere. -/
def svdSigmaMatrix (𝕜 : Type*) [RCLike 𝕜] {M N : ℕ} (σ : Fin (min M N) → ℝ) :
    Matrix (Fin M) (Fin N) 𝕜 :=
  Matrix.of fun i j ↦ if h : i.1 = j.1 then (σ ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ : 𝕜) else 0

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Definitional expansion of `ReSeSOp.svdSigmaMatrix`. -/
theorem svdSigmaMatrix_def {M N : ℕ} (σ : Fin (min M N) → ℝ) :
    svdSigmaMatrix 𝕜 σ =
      Matrix.of fun i j ↦
        if h : i.1 = j.1 then (σ ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ : 𝕜) else 0 :=
  rfl

@[simp, grind =]
theorem svdSigmaMatrix_apply {M N : ℕ} (σ : Fin (min M N) → ℝ) (i : Fin M) (j : Fin N) :
    svdSigmaMatrix 𝕜 σ i j =
      if h : i.1 = j.1 then (σ ⟨i.1, Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩⟩ : 𝕜) else 0 :=
  rfl

/-- Conjugate transpose of `svdSigmaMatrix 𝕜 σ` is `svdSigmaMatrix 𝕜` with reindexed singular
values (`σ` is real-valued). -/
theorem svdSigmaMatrix_conjTranspose {M N : ℕ} (σ : Fin (min M N) → ℝ) :
    (svdSigmaMatrix 𝕜 σ)ᴴ = svdSigmaMatrix 𝕜 (σ ∘ Fin.cast (min_comm N M)) := by
  ext j i
  simp only [Matrix.conjTranspose_apply, svdSigmaMatrix_apply, Function.comp_apply]
  split_ifs with h1 h2 h2
  · rw [RCLike.star_def, RCLike.conj_ofReal]
    exact congrArg (fun x : ℝ ↦ (x : 𝕜)) (congrArg σ (Fin.ext h1))
  · exact absurd h1.symm h2
  · exact absurd h2.symm h1
  · exact star_zero _

/-- Full ordered unitary singular value decomposition `A = U * Σ * Vᴴ` over `[RCLike 𝕜]`, with
`U ∈ unitaryGroup (Fin M) 𝕜`, `V ∈ unitaryGroup (Fin N) 𝕜`, and nonincreasing nonnegative
singular values `σ : Fin (min M N) → ℝ`. -/
def IsUnitaryFullSVD {M N : ℕ} (A : Matrix (Fin M) (Fin N) 𝕜)
    (U : Matrix (Fin M) (Fin M) 𝕜) (σ : Fin (min M N) → ℝ)
    (V : Matrix (Fin N) (Fin N) 𝕜) : Prop :=
  U ∈ Matrix.unitaryGroup (Fin M) 𝕜 ∧
  V ∈ Matrix.unitaryGroup (Fin N) 𝕜 ∧
  (∀ k, 0 ≤ σ k) ∧
  Antitone σ ∧
  A = U * svdSigmaMatrix 𝕜 σ * Vᴴ

/-- Definitional expansion of `ReSeSOp.IsUnitaryFullSVD`. -/
theorem isUnitaryFullSVD_def {M N : ℕ} (A : Matrix (Fin M) (Fin N) 𝕜)
    (U : Matrix (Fin M) (Fin M) 𝕜) (σ : Fin (min M N) → ℝ)
    (V : Matrix (Fin N) (Fin N) 𝕜) :
    IsUnitaryFullSVD A U σ V ↔
      U ∈ Matrix.unitaryGroup (Fin M) 𝕜 ∧
      V ∈ Matrix.unitaryGroup (Fin N) 𝕜 ∧
      (∀ k, 0 ≤ σ k) ∧
      Antitone σ ∧
      A = U * svdSigmaMatrix 𝕜 σ * Vᴴ :=
  Iff.rfl

/-- Every matrix `A : Matrix (Fin M) (Fin N) 𝕜` over `[RCLike 𝕜]` admits a full ordered unitary
singular value decomposition `A = U * svdSigmaMatrix 𝕜 σ * Vᴴ`. -/
theorem exists_unitaryFullSVD {M N : ℕ} (A : Matrix (Fin M) (Fin N) 𝕜) :
    ∃ (U : Matrix (Fin M) (Fin M) 𝕜) (σ : Fin (min M N) → ℝ) (V : Matrix (Fin N) (Fin N) 𝕜),
      IsUnitaryFullSVD A U σ V := by
  let e := EuclideanSpace.basisFun (Fin N) 𝕜
  let f := EuclideanSpace.basisFun (Fin M) 𝕜
  obtain ⟨U₀, V₀, hA⟩ := (Matrix.toEuclideanLin A).exists_linearIsometryEquiv_eq_comp_toLin_comp e f
  let σ : Fin (min M N) → ℝ := fun k ↦ (Matrix.toEuclideanLin A).singularValues k
  let U : Matrix (Fin M) (Fin M) 𝕜 := U₀.toMatrix f.toBasis f.toBasis
  let V₁ : Matrix (Fin N) (Fin N) 𝕜 := V₀.toMatrix e.toBasis e.toBasis
  let V : Matrix (Fin N) (Fin N) 𝕜 := V₁ᴴ
  have hU : U ∈ Matrix.unitaryGroup (Fin M) 𝕜 := U₀.toMatrix_mem_unitaryGroup f f
  have hV₁ : V₁ ∈ Matrix.unitaryGroup (Fin N) 𝕜 := V₀.toMatrix_mem_unitaryGroup e e
  have hV : V ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
    change star V₁ ∈ Matrix.unitaryGroup (Fin N) 𝕜
    exact Unitary.star_mem hV₁
  have hsigma :
      Matrix.of (fun (j : Fin M) (i : Fin N) ↦
        if (j : ℕ) = i then ((Matrix.toEuclideanLin A).singularValues i : 𝕜) else 0) =
      svdSigmaMatrix 𝕜 σ := by
    ext j i
    simp only [Matrix.of_apply, svdSigmaMatrix_apply, σ]
    split_ifs with h
    · exact congrArg (fun x : ℝ ↦ (x : 𝕜))
        (congrArg (Matrix.toEuclideanLin A).singularValues h.symm)
    · rfl
  have hcU : (U₀ : EuclideanSpace 𝕜 (Fin M) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin M)) =
      U₀.toLinearEquiv.toLinearMap := by ext x; rfl
  have hcV : (V₀ : EuclideanSpace 𝕜 (Fin N) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin N)) =
      V₀.toLinearEquiv.toLinearMap := by ext x; rfl
  rw [hsigma, hcU, hcV] at hA
  have hmat := congrArg (LinearMap.toMatrix e.toBasis f.toBasis) hA
  have hAe : A = U * svdSigmaMatrix 𝕜 σ * Vᴴ := by
    have hVtt : Vᴴ = V₁ := Matrix.conjTranspose_conjTranspose V₁
    rw [hVtt]
    simpa only [e, f, U, V₁, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      LinearMap.toMatrix_comp e.toBasis e.toBasis f.toBasis,
      LinearMap.toMatrix_comp e.toBasis f.toBasis f.toBasis,
      LinearMap.toMatrix_toLin, Matrix.mul_assoc] using hmat
  exact ⟨U, σ, V, hU, hV, fun k ↦ (Matrix.toEuclideanLin A).singularValues_nonneg k,
    fun i j hij ↦ (Matrix.toEuclideanLin A).singularValues_antitone hij, hAe⟩

private lemma singularValues_svdSigmaMatrix_of_le {M N : ℕ} (hNM : N ≤ M)
    {σ : Fin (min M N) → ℝ} (hσ : ∀ k, 0 ≤ σ k) (hanti : Antitone σ)
    (k : Fin (min M N)) :
    (Matrix.toEuclideanLin (svdSigmaMatrix 𝕜 σ)).singularValues k = σ k := by
  let _ : Nonempty (Fin (min M N)) := ⟨k⟩
  let S := svdSigmaMatrix 𝕜 σ
  let e := EuclideanSpace.basisFun (Fin N) 𝕜
  let μ : Fin N → ℝ := fun j ↦ σ (Fin.cast (min_eq_right hNM).symm j) ^ 2
  have hμ_anti : Antitone μ := fun a b hab ↦
    pow_le_pow_left₀ (hσ _) (hanti (show Fin.cast (min_eq_right hNM).symm a ≤
      Fin.cast (min_eq_right hNM).symm b from hab)) 2
  have hgram : Sᴴ * S = Matrix.diagonal (fun j : Fin N ↦ (μ j : 𝕜)) := by
    ext a b
    rw [Matrix.mul_apply, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab
      have haM : a.1 < M := lt_of_lt_of_le a.2 hNM
      have hidx : (⟨a.1, Nat.lt_min.2 ⟨haM, a.2⟩⟩ : Fin (min M N)) =
          Fin.cast (min_eq_right hNM).symm a := Fin.ext rfl
      rw [Finset.sum_eq_single ⟨a.1, haM⟩]
      · simp only [S, μ, Matrix.conjTranspose_apply, svdSigmaMatrix_apply, ↓reduceDIte,
          RCLike.star_def, RCLike.conj_ofReal, hidx, ↓reduceIte, sq, RCLike.ofReal_mul]
      · intro i _ hne
        have hne' : i.1 ≠ a.1 := fun h ↦ hne (Fin.ext h)
        simp [S, svdSigmaMatrix_apply, hne']
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [hab, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      by_cases hia : i.1 = a.1
      · have hib : i.1 ≠ b.1 := fun h ↦ hab (Fin.ext (hia.symm.trans h))
        simp [S, svdSigmaMatrix_apply, hib]
      · simp [S, svdSigmaMatrix_apply, hia]
  have heig : ∀ j : Fin N,
      (LinearMap.adjoint (Matrix.toEuclideanLin S) ∘ₗ Matrix.toEuclideanLin S) (e j) =
        (μ j : 𝕜) • e j := by
    intro j
    rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    have hcomp : Matrix.toEuclideanLin Sᴴ (Matrix.toEuclideanLin S (e j)) =
        Matrix.toEuclideanLin (Sᴴ * S) (e j) := by
      ext c
      simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]
    rw [hcomp, hgram, Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_diagonal_apply_self]
  let k' : Fin N := Fin.cast (min_eq_right hNM) k
  have hsq : (Matrix.toEuclideanLin S).singularValues k' ^ 2 = μ k' :=
    (Matrix.toEuclideanLin S).sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti heig k'
  have hcast : Fin.cast (min_eq_right hNM).symm k' = k := Fin.ext rfl
  simp only [k', Fin.val_cast, μ, hcast] at hsq
  exact (sq_eq_sq₀ ((Matrix.toEuclideanLin S).singularValues_nonneg _) (hσ k)).mp hsq

/-- The singular values in any ordered unitary full SVD of `A` coincide with
`(Matrix.toEuclideanLin A).singularValues`. -/
theorem IsUnitaryFullSVD.singularValues_eq {M N : ℕ} {A : Matrix (Fin M) (Fin N) 𝕜}
    {U : Matrix (Fin M) (Fin M) 𝕜} {σ : Fin (min M N) → ℝ}
    {V : Matrix (Fin N) (Fin N) 𝕜} (hSVD : IsUnitaryFullSVD A U σ V)
    (k : Fin (min M N)) :
    σ k = (Matrix.toEuclideanLin A).singularValues k := by
  rcases hSVD with ⟨hU, hV, hσ, hanti, hA⟩
  have hVstar : Vᴴ ∈ Matrix.unitaryGroup (Fin N) 𝕜 := by
    change star V ∈ Matrix.unitaryGroup (Fin N) 𝕜
    exact Unitary.star_mem hV
  have hsv : (Matrix.toEuclideanLin A).singularValues =
      (Matrix.toEuclideanLin (svdSigmaMatrix 𝕜 σ)).singularValues := by
    rw [hA, Matrix.singularValues_toEuclideanLin_mul_unitary _ ⟨Vᴴ, hVstar⟩,
      Matrix.singularValues_toEuclideanLin_unitary_mul _ ⟨U, hU⟩]
  rw [hsv]
  rcases le_total N M with hNM | hMN
  · exact (singularValues_svdSigmaMatrix_of_le hNM hσ hanti k).symm
  · have hadj : (Matrix.toEuclideanLin (svdSigmaMatrix 𝕜 σ)ᴴ).singularValues =
        (Matrix.toEuclideanLin (svdSigmaMatrix 𝕜 σ)).singularValues := by
      rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.singularValues_adjoint]
    rw [← hadj, svdSigmaMatrix_conjTranspose]
    let σ' : Fin (min N M) → ℝ := σ ∘ Fin.cast (min_comm N M)
    have hanti' : Antitone σ' := fun a b hab ↦
      hanti (show Fin.cast (min_comm N M) a ≤ Fin.cast (min_comm N M) b from hab)
    have hcast : Fin.cast (min_comm N M) (Fin.cast (min_comm N M).symm k) = k := Fin.ext rfl
    have heq := (singularValues_svdSigmaMatrix_of_le (𝕜 := 𝕜) hMN (σ := σ')
      (fun j ↦ hσ _) hanti' (Fin.cast (min_comm N M).symm k)).symm
    simpa only [σ', Function.comp_apply, Fin.val_cast, hcast] using heq

/-- Strict positivity `0 < σ k` in an ordered unitary full SVD characterizes `k.1 < A.rank`. -/
theorem IsUnitaryFullSVD.singularValues_pos_iff_lt_rank {M N : ℕ}
    {A : Matrix (Fin M) (Fin N) 𝕜} {U : Matrix (Fin M) (Fin M) 𝕜}
    {σ : Fin (min M N) → ℝ} {V : Matrix (Fin N) (Fin N) 𝕜}
    (hSVD : IsUnitaryFullSVD A U σ V) (k : Fin (min M N)) :
    0 < σ k ↔ (k : ℕ) < A.rank := by
  rw [hSVD.singularValues_eq k, LinearMap.singularValues_pos_iff_lt_finrank_range,
    ← A.rank_eq_finrank_range_toEuclideanLin]

/-- Pseudoinverse `Σ^+ ∈ ℝ^{N × M}` of the rectangular singular-value matrix, inverting nonzero
singular values on the main diagonal and setting all other entries to `0`. -/
def svdSigmaPinv {M N : ℕ} (σ : Fin (min M N) → ℝ) : Matrix (Fin N) (Fin M) ℝ :=
  Matrix.of fun j i ↦
    if h : j.1 = i.1 then (σ ⟨j.1, Nat.lt_min.2 ⟨h ▸ i.2, j.2⟩⟩)⁻¹ else 0

/-- Definitional expansion of `ReSeSOp.svdSigmaPinv`. -/
theorem svdSigmaPinv_def {M N : ℕ} (σ : Fin (min M N) → ℝ) :
    svdSigmaPinv σ =
      Matrix.of fun j i ↦
        if h : j.1 = i.1 then (σ ⟨j.1, Nat.lt_min.2 ⟨h ▸ i.2, j.2⟩⟩)⁻¹ else 0 :=
  rfl

@[simp, grind =]
theorem svdSigmaPinv_apply {M N : ℕ} (σ : Fin (min M N) → ℝ) (j : Fin N) (i : Fin M) :
    svdSigmaPinv σ j i =
      if h : j.1 = i.1 then (σ ⟨j.1, Nat.lt_min.2 ⟨h ▸ i.2, j.2⟩⟩)⁻¹ else 0 :=
  rfl

/-- Entrywise formula for `svdSigmaMatrix 𝕜 σ * (svdSigmaPinv σ).map RCLike.ofReal`: diagonal with
entry `1` where `i.1 < min M N` and `σ ⟨i.1, _⟩ ≠ 0`, and `0` elsewhere. -/
theorem svdSigmaMatrix_mul_svdSigmaPinv_apply {M N : ℕ} (σ : Fin (min M N) → ℝ)
    (i i' : Fin M) :
    (svdSigmaMatrix 𝕜 σ * (svdSigmaPinv σ).map (RCLike.ofReal : ℝ → 𝕜)) i i' =
      if i = i' then
        if hi : i.1 < min M N then if σ ⟨i.1, hi⟩ = 0 then 0 else 1 else 0
      else 0 := by
  rw [Matrix.mul_apply]
  by_cases hii' : i = i'
  · subst hii'
    by_cases hi : i.1 < min M N
    · have hiN : i.1 < N := (Nat.lt_min.mp hi).2
      rw [Finset.sum_eq_single ⟨i.1, hiN⟩]
      · simp only [svdSigmaMatrix_apply, Matrix.map_apply, svdSigmaPinv_apply, hi, ↓reduceDIte,
          ↓reduceIte]
        by_cases hs : σ ⟨i.1, hi⟩ = 0
        · simp [hs]
        · simp only [hs, ↓reduceIte, ← RCLike.ofReal_mul, mul_inv_cancel₀ hs, RCLike.ofReal_one]
      · intro j _ hj
        have hne : i.1 ≠ j.1 := fun h ↦ hj (Fin.ext h.symm)
        simp [svdSigmaMatrix_apply, hne]
      · intro h
        exact absurd (Finset.mem_univ _) h
    · simp only [hi, ↓reduceDIte, ↓reduceIte]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : i.1 ≠ j.1 := fun h ↦ hi (Nat.lt_min.2 ⟨i.2, h ▸ j.2⟩)
      simp [svdSigmaMatrix_apply, hne]
  · simp only [hii', ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    by_cases hij : i.1 = j.1
    · have hji' : j.1 ≠ i'.1 := fun h ↦ hii' (Fin.ext (hij.trans h))
      simp [Matrix.map_apply, svdSigmaPinv_apply, hji']
    · simp [svdSigmaMatrix_apply, hij]

/-- Conjugate-transpose symmetry of `svdSigmaMatrix 𝕜 σ * (svdSigmaPinv σ).map RCLike.ofReal`. -/
theorem svdSigmaMatrix_mul_svdSigmaPinv_conjTranspose {M N : ℕ} (σ : Fin (min M N) → ℝ) :
    (svdSigmaMatrix 𝕜 σ * (svdSigmaPinv σ).map (RCLike.ofReal : ℝ → 𝕜))ᴴ =
      svdSigmaMatrix 𝕜 σ * (svdSigmaPinv σ).map (RCLike.ofReal : ℝ → 𝕜) := by
  ext i i'
  rw [Matrix.conjTranspose_apply, svdSigmaMatrix_mul_svdSigmaPinv_apply,
    svdSigmaMatrix_mul_svdSigmaPinv_apply]
  by_cases h : i = i'
  · subst h
    simp only [↓reduceIte]
    split_ifs <;> simp
  · simp [h, Ne.symm h]

/-- Orthogonal projector `I_M - Σ Σ^+ ∈ ℝ^{M × M}` onto the null/redundant left singular
coordinates `\begin{pmatrix} 0 & 0 \\ 0 & I_{M-K} \end{pmatrix}`. -/
def svdNullSingProj {M N : ℕ} (σ : Fin (min M N) → ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  1 - svdSigmaMatrix ℝ σ * svdSigmaPinv σ

/-- Definitional expansion of `ReSeSOp.svdNullSingProj`. -/
theorem svdNullSingProj_def {M N : ℕ} (σ : Fin (min M N) → ℝ) :
    svdNullSingProj σ = 1 - svdSigmaMatrix ℝ σ * svdSigmaPinv σ :=
  rfl

/-- Entrywise characterization of `svdNullSingProj σ`: off-diagonal entries vanish, and diagonal
entry `(i, i)` is `0` when `i.1 < min M N` and `σ ⟨i.1, _⟩ ≠ 0`, and `1` otherwise. -/
theorem svdNullSingProj_apply {M N : ℕ} (σ : Fin (min M N) → ℝ) (i i' : Fin M) :
    svdNullSingProj σ i i' =
      if i = i' then
        if hi : i.1 < min M N then if σ ⟨i.1, hi⟩ = 0 then 1 else 0 else 1
      else 0 := by
  have hmap : (svdSigmaPinv σ).map (RCLike.ofReal : ℝ → ℝ) = svdSigmaPinv σ := by
    ext a b; simp
  rw [svdNullSingProj_def, Matrix.sub_apply, Matrix.one_apply, ← hmap,
    svdSigmaMatrix_mul_svdSigmaPinv_apply]
  by_cases h : i = i'
  · subst h
    simp only [↓reduceIte]
    by_cases hi : i.1 < min M N
    · by_cases hs : σ ⟨i.1, hi⟩ = 0 <;> simp [hi, hs]
    · simp [hi]
  · simp [h]

/-- Coercing `svdNullSingProj σ` to `𝕜` coincides with
`1 - svdSigmaMatrix 𝕜 σ * (svdSigmaPinv σ).map RCLike.ofReal`. -/
theorem svdNullSingProj_map_ofReal {M N : ℕ} (σ : Fin (min M N) → ℝ) :
    (svdNullSingProj σ).map (RCLike.ofReal : ℝ → 𝕜) =
      1 - svdSigmaMatrix 𝕜 σ * (svdSigmaPinv σ).map (RCLike.ofReal : ℝ → 𝕜) := by
  ext i i'
  rw [Matrix.map_apply, svdNullSingProj_apply, Matrix.sub_apply, Matrix.one_apply,
    svdSigmaMatrix_mul_svdSigmaPinv_apply]
  by_cases h : i = i'
  · subst h
    simp only [↓reduceIte]
    by_cases hi : i.1 < min M N
    · by_cases hs : σ ⟨i.1, hi⟩ = 0 <;> simp [hi, hs]
    · simp [hi]
  · simp [h]

/-- For an ordered unitary full SVD `hSVD : IsUnitaryFullSVD A U σ V` of rank `K := A.rank`, the
diagonal entries of `svdNullSingProj σ` are `0` for `i < K` and `1` for `i ≥ K`. -/
theorem svdNullSingProj_diag_ordered {M N : ℕ} {A : Matrix (Fin M) (Fin N) 𝕜}
    {U : Matrix (Fin M) (Fin M) 𝕜} {σ : Fin (min M N) → ℝ}
    {V : Matrix (Fin N) (Fin N) 𝕜} (hSVD : IsUnitaryFullSVD A U σ V) (i : Fin M) :
    svdNullSingProj σ i i = if i.1 < A.rank then 0 else 1 := by
  rw [svdNullSingProj_apply]
  simp only [↓reduceIte]
  by_cases hi : i.1 < min M N
  · have hpos_iff : 0 < σ ⟨i.1, hi⟩ ↔ i.1 < A.rank :=
      hSVD.singularValues_pos_iff_lt_rank ⟨i.1, hi⟩
    have hnonneg : 0 ≤ σ ⟨i.1, hi⟩ := hSVD.2.2.1 ⟨i.1, hi⟩
    by_cases hr : i.1 < A.rank
    · have hne : σ ⟨i.1, hi⟩ ≠ 0 := ne_of_gt (hpos_iff.mpr hr)
      simp [hi, hr, hne]
    · have hnotpos : ¬ 0 < σ ⟨i.1, hi⟩ := fun hp ↦ hr (hpos_iff.mp hp)
      have heq : σ ⟨i.1, hi⟩ = 0 := le_antisymm (not_lt.mp hnotpos) hnonneg
      simp [hi, hr, heq]
  · have hrank_le : A.rank ≤ min M N := le_min A.rank_le_height A.rank_le_width
    have hnotlt : ¬ i.1 < A.rank := fun hlt ↦ hi (lt_of_lt_of_le hlt hrank_le)
    simp [hi, hnotlt]

/-- Reindexing the stacked system along `e` leaves `matFullGrad A_sub y_sub s` invariant. -/
theorem stackedBlockMatrixOfEquiv_conjTranspose_mulVec_sub {ι : Type*} [Fintype ι]
    {M : ι → ℕ} {M_tot N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot) :
    (stackedBlockMatrixOfEquiv A_sub e)ᴴ *ᵥ
        (stackedBlockMatrixOfEquiv A_sub e *ᵥ s - stackedVecOfEquiv y_sub e) =
      matFullGrad A_sub y_sub s := by
  have hres : (stackedBlockMatrixOfEquiv A_sub e *ᵥ s - stackedVecOfEquiv y_sub e) =
      fun m ↦ (stackedBlockMatrix A_sub *ᵥ s - stackedVec y_sub) (e.symm m) := by
    ext m
    simp [stackedBlockMatrixOfEquiv_def, stackedVecOfEquiv_def, Matrix.mulVec, dotProduct]
  rw [hres]
  ext c
  simp only [matFullGrad_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    stackedBlockMatrixOfEquiv_def, Matrix.submatrix_apply, id_eq]
  exact e.symm.sum_comp fun p ↦
    star (stackedBlockMatrix A_sub p c) * (stackedBlockMatrix A_sub *ᵥ s - stackedVec y_sub) p

/-- When `U ∈ unitaryGroup (Fin M_tot) 𝕜`, multiplying `subU U e i * Uᴴ` on the left extracts the
`i`-th subproblem slice (`U_i I_M U^*`). -/
theorem subU_mul_conjTranspose_mulVec_of_mem_unitaryGroup {ι : Type*} {M : ι → ℕ} {M_tot : ℕ}
    {U : Matrix (Fin M_tot) (Fin M_tot) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin M_tot) 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot) (i : ι) (v : Fin M_tot → 𝕜) :
    subU U e i *ᵥ (Uᴴ *ᵥ v) = unstackVec (v ∘ e) i := by
  have hUU : U * Uᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hU
  ext r
  have hentry : (U *ᵥ (Uᴴ *ᵥ v)) (e ⟨i, r⟩) = v (e ⟨i, r⟩) := by
    rw [Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]
  simpa only [Matrix.mulVec, dotProduct, subU_apply, unstackVec_apply, Function.comp_apply] using
    hentry

/-- For any unitary matrix `U`, the exact subproblem search direction `matSubGrad (A_sub i)
(y_sub i) s` equals `(A_sub i)ᴴ *ᵥ (subU U e i *ᵥ (Uᴴ *ᵥ (A *ᵥ s - y)))`. -/
theorem matSubGrad_eq_subU_mul_conjTranspose {ι : Type*} {M : ι → ℕ} {M_tot N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot)
    {U : Matrix (Fin M_tot) (Fin M_tot) 𝕜} (hU : U ∈ Matrix.unitaryGroup (Fin M_tot) 𝕜)
    (i : ι) :
    matSubGrad (A_sub i) (y_sub i) s =
      (A_sub i)ᴴ *ᵥ
        (subU U e i *ᵥ
          (Uᴴ *ᵥ (stackedBlockMatrixOfEquiv A_sub e *ᵥ s - stackedVecOfEquiv y_sub e))) := by
  rw [subU_mul_conjTranspose_mulVec_of_mem_unitaryGroup hU e i]
  have hslice : unstackVec
      ((stackedBlockMatrixOfEquiv A_sub e *ᵥ s - stackedVecOfEquiv y_sub e) ∘ e) i =
      matSubResidual (A_sub i) (y_sub i) s := by
    ext r
    simp [stackedBlockMatrixOfEquiv_def, stackedVecOfEquiv_def, matSubResidual_apply,
      Matrix.mulVec, dotProduct]
  rw [hslice, matSubGrad_def]

/-- SVD pseudoinverse approximation `\bar{u}_i = A_i^* U_i (Σ^+)^\intercal V^* u^\Sigma` to the
`i`-th subproblem search direction obtained by applying the truncated pseudoinverse to the full
gradient `u^\Sigma = matFullGrad A_sub y_sub s`. -/
def svdApproxSubGrad {ι : Type*} [Fintype ι] {M : ι → ℕ} {M_tot N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot)
    (U : Matrix (Fin M_tot) (Fin M_tot) 𝕜) (σ : Fin (min M_tot N) → ℝ)
    (V : Matrix (Fin N) (Fin N) 𝕜) (i : ι) : Fin N → 𝕜 :=
  (A_sub i)ᴴ *ᵥ
    (subU U e i *ᵥ
      (((svdSigmaPinv σ)ᵀ.map (RCLike.ofReal : ℝ → 𝕜)) *ᵥ
        (Vᴴ *ᵥ matFullGrad A_sub y_sub s)))

/-- Definitional expansion of `ReSeSOp.svdApproxSubGrad`. -/
theorem svdApproxSubGrad_def {ι : Type*} [Fintype ι] {M : ι → ℕ} {M_tot N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot)
    (U : Matrix (Fin M_tot) (Fin M_tot) 𝕜) (σ : Fin (min M_tot N) → ℝ)
    (V : Matrix (Fin N) (Fin N) 𝕜) (i : ι) :
    svdApproxSubGrad A_sub y_sub s e U σ V i =
      (A_sub i)ᴴ *ᵥ
        (subU U e i *ᵥ
          (((svdSigmaPinv σ)ᵀ.map (RCLike.ofReal : ℝ → 𝕜)) *ᵥ
            (Vᴴ *ᵥ matFullGrad A_sub y_sub s))) :=
  rfl

/-- Left-singular-coordinate representation: under an ordered unitary full SVD
`hSVD : IsUnitaryFullSVD (stackedBlockMatrixOfEquiv A_sub e) U σ V`, `svdApproxSubGrad` equals
`A_iᴴ * U_i * (Σ Σ^+) * Uᴴ * (A * s - y)`. -/
theorem svdApproxSubGrad_eq_leftSingCoords {ι : Type*} [Fintype ι] {M : ι → ℕ} {M_tot N : ℕ}
    {A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜}
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    {e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot}
    {U : Matrix (Fin M_tot) (Fin M_tot) 𝕜} {σ : Fin (min M_tot N) → ℝ}
    {V : Matrix (Fin N) (Fin N) 𝕜}
    (hSVD : IsUnitaryFullSVD (stackedBlockMatrixOfEquiv A_sub e) U σ V)
    (i : ι) :
    svdApproxSubGrad A_sub y_sub s e U σ V i =
      (A_sub i)ᴴ *ᵥ
        (subU U e i *ᵥ
          ((svdSigmaMatrix 𝕜 σ * (svdSigmaPinv σ).map (RCLike.ofReal : ℝ → 𝕜)) *ᵥ
            (Uᴴ *ᵥ (stackedBlockMatrixOfEquiv A_sub e *ᵥ s - stackedVecOfEquiv y_sub e)))) := by
  rcases hSVD with ⟨_, hV, _, _, hA⟩
  set A := stackedBlockMatrixOfEquiv A_sub e
  set r := A *ᵥ s - stackedVecOfEquiv y_sub e
  have hVV : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hV
  have hVH_AH : Vᴴ * Aᴴ = (svdSigmaMatrix 𝕜 σ)ᴴ * Uᴴ := by
    rw [hA, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hVV, Matrix.one_mul]
  have hpinv_conj : ((svdSigmaPinv σ)ᵀ.map (RCLike.ofReal : ℝ → 𝕜)) =
      ((svdSigmaPinv σ).map (RCLike.ofReal : ℝ → 𝕜))ᴴ := by
    ext a b
    simp [Matrix.conjTranspose_apply, Matrix.transpose_apply, RCLike.conj_ofReal]
  have hpinv : ((svdSigmaPinv σ)ᵀ.map (RCLike.ofReal : ℝ → 𝕜)) * (svdSigmaMatrix 𝕜 σ)ᴴ =
      svdSigmaMatrix 𝕜 σ * (svdSigmaPinv σ).map (RCLike.ofReal : ℝ → 𝕜) := by
    rw [hpinv_conj, ← Matrix.conjTranspose_mul, svdSigmaMatrix_mul_svdSigmaPinv_conjTranspose]
  have hfull : matFullGrad A_sub y_sub s = Aᴴ *ᵥ r :=
    (stackedBlockMatrixOfEquiv_conjTranspose_mulVec_sub A_sub y_sub s e).symm
  rw [svdApproxSubGrad_def, hfull, Matrix.mulVec_mulVec r Vᴴ Aᴴ, hVH_AH,
    ← Matrix.mulVec_mulVec r (svdSigmaMatrix 𝕜 σ)ᴴ Uᴴ,
    Matrix.mulVec_mulVec (Uᴴ *ᵥ r) ((svdSigmaPinv σ)ᵀ.map (RCLike.ofReal : ℝ → 𝕜))
      (svdSigmaMatrix 𝕜 σ)ᴴ,
    hpinv]

/-- Exact algebraic error identity: under a full unitary SVD of the stacked matrix
`A := stackedBlockMatrixOfEquiv A_sub e`,
`u_i - \bar{u}_i = (A_iᴴ * U_i * svdNullSingProj σ * Uᴴ) *ᵥ (A *ᵥ s - y)`. -/
theorem subGrad_sub_svdApproxSubGrad_eq {ι : Type*} [Fintype ι] {M : ι → ℕ} {M_tot N : ℕ}
    {A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜}
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    {e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot}
    {U : Matrix (Fin M_tot) (Fin M_tot) 𝕜} {σ : Fin (min M_tot N) → ℝ}
    {V : Matrix (Fin N) (Fin N) 𝕜}
    (hSVD : IsUnitaryFullSVD (stackedBlockMatrixOfEquiv A_sub e) U σ V)
    (i : ι) :
    matSubGrad (A_sub i) (y_sub i) s - svdApproxSubGrad A_sub y_sub s e U σ V i =
      ((A_sub i)ᴴ * subU U e i * (svdNullSingProj σ).map (RCLike.ofReal : ℝ → 𝕜) * Uᴴ) *ᵥ
        (stackedBlockMatrixOfEquiv A_sub e *ᵥ s - stackedVecOfEquiv y_sub e) := by
  set r := stackedBlockMatrixOfEquiv A_sub e *ᵥ s - stackedVecOfEquiv y_sub e
  set P := (svdNullSingProj σ).map (RCLike.ofReal : ℝ → 𝕜)
  rw [matSubGrad_eq_subU_mul_conjTranspose A_sub y_sub s e hSVD.1 i,
    svdApproxSubGrad_eq_leftSingCoords y_sub s hSVD i,
    ← Matrix.mulVec_sub, ← Matrix.mulVec_sub]
  have hproj : P *ᵥ (Uᴴ *ᵥ r) =
      Uᴴ *ᵥ r -
        (svdSigmaMatrix 𝕜 σ * (svdSigmaPinv σ).map (RCLike.ofReal : ℝ → 𝕜)) *ᵥ (Uᴴ *ᵥ r) := by
    rw [show P = 1 - svdSigmaMatrix 𝕜 σ * (svdSigmaPinv σ).map (RCLike.ofReal : ℝ → 𝕜) from
      svdNullSingProj_map_ofReal σ, Matrix.sub_mulVec, Matrix.one_mulVec]
  rw [← hproj, Matrix.mulVec_mulVec r P Uᴴ,
    Matrix.mulVec_mulVec r (subU U e i) (P * Uᴴ),
    Matrix.mulVec_mulVec r (A_sub i)ᴴ (subU U e i * (P * Uᴴ)),
    ← Matrix.mul_assoc (subU U e i) P Uᴴ,
    ← Matrix.mul_assoc (A_sub i)ᴴ (subU U e i * P) Uᴴ,
    ← Matrix.mul_assoc (A_sub i)ᴴ (subU U e i) P]

/-- The redundancy error factor `B_i := ‖A_iᴴ * U_i * svdNullSingProj σ * Uᴴ‖` measured in the
Euclidean operator norm. -/
def redundancyErrorFactor {ι : Type*} {M : ι → ℕ} {M_tot N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot)
    (U : Matrix (Fin M_tot) (Fin M_tot) 𝕜) (σ : Fin (min M_tot N) → ℝ) (i : ι) : ℝ :=
  ‖((A_sub i)ᴴ * subU U e i * (svdNullSingProj σ).map (RCLike.ofReal : ℝ → 𝕜) *
    Uᴴ).toEuclideanLin.toContinuousLinearMap‖

/-- Definitional expansion of `ReSeSOp.redundancyErrorFactor`. -/
theorem redundancyErrorFactor_def {ι : Type*} {M : ι → ℕ} {M_tot N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot)
    (U : Matrix (Fin M_tot) (Fin M_tot) 𝕜) (σ : Fin (min M_tot N) → ℝ) (i : ι) :
    redundancyErrorFactor A_sub e U σ i =
      ‖((A_sub i)ᴴ * subU U e i * (svdNullSingProj σ).map (RCLike.ofReal : ℝ → 𝕜) *
        Uᴴ).toEuclideanLin.toContinuousLinearMap‖ :=
  rfl

/-- Nonnegativity of `redundancyErrorFactor`. -/
theorem redundancyErrorFactor_nonneg {ι : Type*} {M : ι → ℕ} {M_tot N : ℕ}
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot)
    (U : Matrix (Fin M_tot) (Fin M_tot) 𝕜) (σ : Fin (min M_tot N) → ℝ) (i : ι) :
    0 ≤ redundancyErrorFactor A_sub e U σ i :=
  norm_nonneg _

/-- Euclidean operator-norm error bound `‖u_i - \bar{u}_i‖₂ ≤ B_i * ‖A *ᵥ s - y‖₂`. -/
theorem norm_subGrad_sub_svdApproxSubGrad_le {ι : Type*} [Fintype ι] {M : ι → ℕ} {M_tot N : ℕ}
    {A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜}
    (y_sub : ∀ i : ι, Fin (M i) → 𝕜) (s : Fin N → 𝕜)
    {e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot}
    {U : Matrix (Fin M_tot) (Fin M_tot) 𝕜} {σ : Fin (min M_tot N) → ℝ}
    {V : Matrix (Fin N) (Fin N) 𝕜}
    (hSVD : IsUnitaryFullSVD (stackedBlockMatrixOfEquiv A_sub e) U σ V)
    (i : ι) :
    ‖(EuclideanSpace.equiv (Fin N) 𝕜).symm
        (matSubGrad (A_sub i) (y_sub i) s - svdApproxSubGrad A_sub y_sub s e U σ V i)‖ ≤
      redundancyErrorFactor A_sub e U σ i *
        ‖(EuclideanSpace.equiv (Fin M_tot) 𝕜).symm
          (stackedBlockMatrixOfEquiv A_sub e *ᵥ s - stackedVecOfEquiv y_sub e)‖ := by
  let B := (A_sub i)ᴴ * subU U e i * (svdNullSingProj σ).map (RCLike.ofReal : ℝ → 𝕜) * Uᴴ
  set r := stackedBlockMatrixOfEquiv A_sub e *ᵥ s - stackedVecOfEquiv y_sub e
  have hvec :
      (EuclideanSpace.equiv (Fin N) 𝕜).symm
        (matSubGrad (A_sub i) (y_sub i) s - svdApproxSubGrad A_sub y_sub s e U σ V i) =
      B.toEuclideanLin.toContinuousLinearMap ((EuclideanSpace.equiv (Fin M_tot) 𝕜).symm r) := by
    rw [subGrad_sub_svdApproxSubGrad_eq y_sub s hSVD i]
    ext c
    rfl
  rw [hvec, redundancyErrorFactor_def]
  exact ContinuousLinearMap.le_opNorm B.toEuclideanLin.toContinuousLinearMap _

/-- Scaling behavior of `B_i` under scalar rescaling of subproblem `i`: replacing `A_sub i` by
`c • A_sub i` multiplies `redundancyErrorFactor` at `i` by `‖c‖`. -/
theorem redundancyErrorFactor_smul {ι : Type*} [DecidableEq ι] {M : ι → ℕ} {M_tot N : ℕ}
    (c : 𝕜) (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot)
    (U : Matrix (Fin M_tot) (Fin M_tot) 𝕜) (σ : Fin (min M_tot N) → ℝ) (i : ι) :
    redundancyErrorFactor (Function.update A_sub i (c • A_sub i)) e U σ i =
      ‖c‖ * redundancyErrorFactor A_sub e U σ i := by
  rw [redundancyErrorFactor_def, redundancyErrorFactor_def, Function.update_self,
    Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
    map_smul, map_smul, norm_smul, norm_star]

/-- Scale-invariance of the relative redundancy indicator `B_i / ‖A_i‖`: for `c ≠ 0`, rescaling
`A_sub i ↦ c • A_sub i` leaves the dimensionless ratio `B_i / ‖A_sub i‖` unchanged. -/
theorem relativeRedundancy_smul {ι : Type*} [DecidableEq ι] {M : ι → ℕ} {M_tot N : ℕ}
    {c : 𝕜} (hc : c ≠ 0)
    (A_sub : ∀ i : ι, Matrix (Fin (M i)) (Fin N) 𝕜)
    (e : (Σ i : ι, Fin (M i)) ≃ Fin M_tot)
    (U : Matrix (Fin M_tot) (Fin M_tot) 𝕜) (σ : Fin (min M_tot N) → ℝ) (i : ι) :
    redundancyErrorFactor (Function.update A_sub i (c • A_sub i)) e U σ i /
        ‖(Function.update A_sub i (c • A_sub i) i).toEuclideanLin.toContinuousLinearMap‖ =
      redundancyErrorFactor A_sub e U σ i /
        ‖(A_sub i).toEuclideanLin.toContinuousLinearMap‖ := by
  have hcnorm : ‖c‖ ≠ 0 := norm_ne_zero_iff.mpr hc
  rw [redundancyErrorFactor_smul, Function.update_self, map_smul, map_smul, norm_smul,
    mul_div_mul_left _ _ hcnorm]

end Remark3_1

/-! ### 5. Non-vacuity witnesses and source discrepancy counterexample -/

section Witnesses

/-- Strict non-recoverability witness for dependent subproblems (`lines 621, 635`): for two
identical `1 × 1` suboperators `A_sub 0 = A_sub 1 = Matrix.of (fun _ _ ↦ 1)`, conflicting data
`y_sub = (1, -1)` and zero data `y_sub' = (0, 0)` at `s = 0` both produce `u^Σ = 0`, whereas
`u_0` and `u_1` are nonzero in the first case and zero in the second. Thus `u_i` cannot be
recovered from `u^Σ` alone. -/
theorem exists_dependent_subproblems_unrecoverable :
    ∃ (M : Fin 2 → ℕ) (N : ℕ)
      (A_sub : ∀ i : Fin 2, Matrix (Fin (M i)) (Fin N) ℝ)
      (y_sub y_sub' : ∀ i : Fin 2, Fin (M i) → ℝ) (s : Fin N → ℝ),
      matFullGrad A_sub y_sub s = 0 ∧
      matFullGrad A_sub y_sub' s = 0 ∧
      matSubGrad (A_sub 0) (y_sub 0) s ≠ 0 ∧
      matSubGrad (A_sub 1) (y_sub 1) s ≠ 0 ∧
      matSubGrad (A_sub 0) (y_sub' 0) s = 0 ∧
      matSubGrad (A_sub 1) (y_sub' 1) s = 0 := by
  let M : Fin 2 → ℕ := fun _ ↦ 1
  let A_sub : ∀ i : Fin 2, Matrix (Fin (M i)) (Fin 1) ℝ := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let y_sub : ∀ i : Fin 2, Fin (M i) → ℝ := fun i _ ↦ if i = 0 then 1 else -1
  let y_sub' : ∀ i : Fin 2, Fin (M i) → ℝ := fun _ _ ↦ 0
  let s : Fin 1 → ℝ := fun _ ↦ 0
  have hu0 : matSubGrad (A_sub 0) (y_sub 0) s = fun _ ↦ -1 := by
    ext c
    fin_cases c
    simp [A_sub, y_sub, s, Matrix.mulVec, dotProduct]
  have hu1 : matSubGrad (A_sub 1) (y_sub 1) s = fun _ ↦ 1 := by
    ext c
    fin_cases c
    simp [A_sub, y_sub, s, Matrix.mulVec, dotProduct]
  have hu'0 : matSubGrad (A_sub 0) (y_sub' 0) s = 0 := by
    ext c
    fin_cases c
    simp [A_sub, y_sub', s, Matrix.mulVec, dotProduct]
  have hu'1 : matSubGrad (A_sub 1) (y_sub' 1) s = 0 := by
    ext c
    fin_cases c
    simp [A_sub, y_sub', s, Matrix.mulVec, dotProduct]
  have hfull : matFullGrad A_sub y_sub s = 0 := by
    rw [matFullGrad_eq_sum_matSubGrad, Fin.sum_univ_two, hu0, hu1]
    ext c
    fin_cases c
    simp
  have hfull' : matFullGrad A_sub y_sub' s = 0 := by
    rw [matFullGrad_eq_sum_matSubGrad, Fin.sum_univ_two]
    simp [hu'0, hu'1]
  refine ⟨M, 1, A_sub, y_sub, y_sub', s, hfull, hfull', ?_, ?_, hu'0, hu'1⟩
  · intro h
    have h0 := congrFun h 0
    rw [hu0] at h0
    norm_num at h0
  · intro h
    have h0 := congrFun h 0
    rw [hu1] at h0
    norm_num at h0

/-- Non-vacuity witness for linearly independent stacked rows: two
`1 × 2` coordinate-row suboperators `A_sub 0 = [1, 0]` and `A_sub 1 = [0, 1]` have linearly
independent stacked rows, and `(A * Aᴴ)⁻¹ * A` explicitly extracts `u_0` and `u_1` from `u^Σ`. -/
theorem exists_linIndepRows_extraction_witness :
    ∃ (M : Fin 2 → ℕ) (N : ℕ)
      (A_sub : ∀ i : Fin 2, Matrix (Fin (M i)) (Fin N) ℝ)
      (y_sub : ∀ i : Fin 2, Fin (M i) → ℝ) (s : Fin N → ℝ),
      LinearIndependent ℝ (stackedBlockMatrix A_sub).row ∧
      ∀ i : Fin 2,
        let A := stackedBlockMatrix A_sub
        (A_sub i)ᴴ *ᵥ unstackVec (((A * Aᴴ)⁻¹ * A) *ᵥ matFullGrad A_sub y_sub s) i =
          matSubGrad (A_sub i) (y_sub i) s := by
  let M : Fin 2 → ℕ := fun _ ↦ 1
  let A_sub : ∀ i : Fin 2, Matrix (Fin (M i)) (Fin 2) ℝ :=
    fun i ↦ Matrix.of fun _ j ↦ if i.1 = j.1 then 1 else 0
  let y_sub : ∀ i : Fin 2, Fin (M i) → ℝ := fun i _ ↦ if i = 0 then 2 else 5
  let s : Fin 2 → ℝ := fun j ↦ if j = 0 then 3 else 4
  have hlin : LinearIndependent ℝ (stackedBlockMatrix A_sub).row := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    rcases p with ⟨i, r⟩
    fin_cases i <;> fin_cases r
    · have h0 := congrFun hg 0
      simpa [A_sub, Fintype.sum_sigma] using h0
    · have h1 := congrFun hg 1
      simpa [A_sub, Fintype.sum_sigma] using h1
  exact ⟨M, 2, A_sub, y_sub, s, hlin,
    fun i ↦ lem_linIndepRows_extract_matSubGrad A_sub y_sub s hlin i⟩

private def twoByOneRowEquiv : (Σ _ : Fin 2, Fin 1) ≃ Fin 2 where
  toFun p := p.1
  invFun j := ⟨j, 0⟩
  left_inv p := by rcases p with ⟨i, r⟩; fin_cases r; rfl
  right_inv _ := rfl

/-- Nontrivial dependent-subproblem witness over any `[RCLike 𝕜]` (`ℝ` or `ℂ`) for the SVD
redundancy error factor: for two identical `1 × 1` blocks `A_sub 0 = A_sub 1 = [[1]]`,
`y_sub = (1, -1)`, and `s = [-1]`, the stacked `2 × 1` matrix has rank `1`,
`0 < redundancyErrorFactor A_sub e U σ 0`, and `u_0 ≠ \bar{u}_0`. -/
theorem exists_svdRedundancy_witness (𝕜 : Type*) [RCLike 𝕜] :
    ∃ (A_sub : Fin 2 → Matrix (Fin 1) (Fin 1) 𝕜)
      (y_sub : Fin 2 → Fin 1 → 𝕜) (s : Fin 1 → 𝕜)
      (e : (Σ _ : Fin 2, Fin 1) ≃ Fin 2)
      (U : Matrix (Fin 2) (Fin 2) 𝕜) (σ : Fin (min 2 1) → ℝ)
      (V : Matrix (Fin 1) (Fin 1) 𝕜),
      IsUnitaryFullSVD (stackedBlockMatrixOfEquiv A_sub e) U σ V ∧
      A_sub 0 ≠ 0 ∧
      svdNullSingProj σ 0 0 = 0 ∧
      svdNullSingProj σ 1 1 = 1 ∧
      0 < redundancyErrorFactor A_sub e U σ 0 ∧
      matSubGrad (A_sub 0) (y_sub 0) s ≠ svdApproxSubGrad A_sub y_sub s e U σ V 0 := by
  let A_sub : Fin 2 → Matrix (Fin 1) (Fin 1) 𝕜 := fun _ ↦ Matrix.of fun _ _ ↦ 1
  let y_sub : Fin 2 → Fin 1 → 𝕜 := fun i _ ↦ if i = 0 then 1 else -1
  let s : Fin 1 → 𝕜 := fun _ ↦ -1
  let e : (Σ _ : Fin 2, Fin 1) ≃ Fin 2 := twoByOneRowEquiv
  let c : 𝕜 := ((Real.sqrt 2)⁻¹ : ℝ)
  have hc_real : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  have hc_mul : c * c = (2 : 𝕜)⁻¹ := by
    dsimp only [c]
    rw [← RCLike.ofReal_mul, hc_real, RCLike.ofReal_inv, RCLike.ofReal_ofNat]
  let U : Matrix (Fin 2) (Fin 2) 𝕜 :=
    Matrix.of fun a b ↦ if a = 1 ∧ b = 1 then -c else c
  let σ : Fin (min 2 1) → ℝ := fun _ ↦ Real.sqrt 2
  let V : Matrix (Fin 1) (Fin 1) 𝕜 := 1
  have hc_add : c * c + c * c = 1 := by
    rw [hc_mul]
    norm_num
  have hc_star : star c = c := by simp [c]
  have hU_unitary : U ∈ Matrix.unitaryGroup (Fin 2) 𝕜 := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext a b
    rw [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
    fin_cases a <;> fin_cases b <;>
      simp [U, hc_star, hc_add]
  have hV_unitary : V ∈ Matrix.unitaryGroup (Fin 1) 𝕜 := OneMemClass.one_mem _
  have hσ_nonneg : ∀ k, 0 ≤ σ k := fun _ ↦ Real.sqrt_nonneg 2
  have hσ_anti : Antitone σ := antitone_const
  have hmul_sqrt : c * (Real.sqrt 2 : 𝕜) = 1 := by
    have h1 : (((Real.sqrt 2)⁻¹ * Real.sqrt 2 : ℝ) : 𝕜) = 1 := by
      rw [inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by norm_num)), RCLike.ofReal_one]
    rw [RCLike.ofReal_mul] at h1
    exact h1
  have hA_eq : stackedBlockMatrixOfEquiv A_sub e = U * svdSigmaMatrix 𝕜 σ * Vᴴ := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [stackedBlockMatrixOfEquiv_def, A_sub, V, U, σ, Matrix.mul_apply, hmul_sqrt]
  have hSVD : IsUnitaryFullSVD (stackedBlockMatrixOfEquiv A_sub e) U σ V :=
    ⟨hU_unitary, hV_unitary, hσ_nonneg, hσ_anti, hA_eq⟩
  have hA0_ne : A_sub 0 ≠ 0 := by
    intro h
    have h00 : A_sub 0 0 0 = (0 : Matrix (Fin 1) (Fin 1) 𝕜) 0 0 := congrFun (congrFun h 0) 0
    simp [A_sub] at h00
  have h00 : svdNullSingProj σ 0 0 = 0 := by
    have hne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    simp [svdNullSingProj_apply, σ, hne]
  have h11 : svdNullSingProj σ 1 1 = 1 := by
    simp [svdNullSingProj_apply]
  have hu0 : matSubGrad (A_sub 0) (y_sub 0) s = fun _ ↦ -2 := by
    ext j
    fin_cases j
    simp [matSubGrad_apply, matSubResidual_apply, A_sub, y_sub, s, Matrix.mulVec, dotProduct]
    norm_num
  have hu1 : matSubGrad (A_sub 1) (y_sub 1) s = fun _ ↦ 0 := by
    ext j
    fin_cases j
    simp [matSubGrad_apply, matSubResidual_apply, A_sub, y_sub, s, Matrix.mulVec, dotProduct]
  have hfull : matFullGrad A_sub y_sub s = fun _ ↦ -2 := by
    rw [matFullGrad_eq_sum_matSubGrad, Fin.sum_univ_two, hu0, hu1]
    ext j
    fin_cases j
    simp
  have hc_eval : c * (((algebraMap ℝ 𝕜) (Real.sqrt 2))⁻¹ * (2 : 𝕜)) = 1 := by
    calc c * (((algebraMap ℝ 𝕜) (Real.sqrt 2))⁻¹ * (2 : 𝕜))
        = c * (c * (2 : 𝕜)) := by
          rw [RCLike.algebraMap_eq_ofReal, ← RCLike.ofReal_inv]
      _ = (c * c) * (2 : 𝕜) := by ring
      _ = (2 : 𝕜)⁻¹ * (2 : 𝕜) := by rw [hc_mul]
      _ = 1 := by norm_num
  have hubar0 : svdApproxSubGrad A_sub y_sub s e U σ V 0 = fun _ ↦ -1 := by
    rw [svdApproxSubGrad_def, hfull]
    ext j
    fin_cases j
    simp [V, A_sub, U, σ, e, twoByOneRowEquiv, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      hc_eval]
  have hne_grad : matSubGrad (A_sub 0) (y_sub 0) s ≠ svdApproxSubGrad A_sub y_sub s e U σ V 0 := by
    intro h
    have h0 := congrFun h 0
    rw [hu0, hubar0] at h0
    norm_num at h0
  have hB0_pos : 0 < redundancyErrorFactor A_sub e U σ 0 := by
    have hle := norm_subGrad_sub_svdApproxSubGrad_le y_sub s hSVD 0
    have hdiff_ne :
        (EuclideanSpace.equiv (Fin 1) 𝕜).symm
          (matSubGrad (A_sub 0) (y_sub 0) s - svdApproxSubGrad A_sub y_sub s e U σ V 0) ≠ 0 := by
      intro h
      exact hne_grad (sub_eq_zero.mp ((EuclideanSpace.equiv (Fin 1) 𝕜).symm.injective h))
    have hdiff_pos :
        0 < ‖(EuclideanSpace.equiv (Fin 1) 𝕜).symm
          (matSubGrad (A_sub 0) (y_sub 0) s - svdApproxSubGrad A_sub y_sub s e U σ V 0)‖ :=
      norm_pos_iff.mpr hdiff_ne
    have hprod_pos :
        0 < redundancyErrorFactor A_sub e U σ 0 *
          ‖(EuclideanSpace.equiv (Fin 2) 𝕜).symm
            (stackedBlockMatrixOfEquiv A_sub e *ᵥ s - stackedVecOfEquiv y_sub e)‖ :=
      lt_of_lt_of_le hdiff_pos hle
    exact pos_of_mul_pos_left hprod_pos (norm_nonneg _)
  exact ⟨A_sub, y_sub, s, e, U, σ, V, hSVD, hA0_ne, h00, h11, hB0_pos, hne_grad⟩

/-- Counterexample demonstrating the missing transpose on `\Sigma^+ \in \mathbb{R}^{N \times M}`
in `\bar{u}_i = \mathcal{A}_i^* U_i \Sigma^+ V^* u^\Sigma`: for an overdetermined `2 × 1` stacked
system (`M_tot = 2`, `N = 1`), `Fin N ≠ Fin M_tot`, so
`svdSigmaPinv σ : Matrix (Fin N) (Fin M_tot) ℝ` expects a vector in `Fin M_tot → ℝ` rather than
`Vᴴ *ᵥ matFullGrad A_sub y_sub s : Fin N → ℝ`, whereas `(svdSigmaPinv σ)ᵀ` has type
`Matrix (Fin M_tot) (Fin N) ℝ` and yields `svdApproxSubGrad` (`\bar{u}_0 ≠ u_0`). -/
theorem counterexample_line635_missing_transpose_dim_mismatch :
    ∃ (M_tot N : ℕ)
      (A_sub : Fin 2 → Matrix (Fin 1) (Fin N) ℝ)
      (y_sub : Fin 2 → Fin 1 → ℝ) (s : Fin N → ℝ)
      (e : (Σ _ : Fin 2, Fin 1) ≃ Fin M_tot)
      (U : Matrix (Fin M_tot) (Fin M_tot) ℝ) (σ : Fin (min M_tot N) → ℝ)
      (V : Matrix (Fin N) (Fin N) ℝ),
      M_tot = 2 ∧
      N = 1 ∧
      Fin N ≠ Fin M_tot ∧
      IsUnitaryFullSVD (stackedBlockMatrixOfEquiv A_sub e) U σ V ∧
      (A_sub 0)ᴴ *ᵥ (subU U e 0 *ᵥ ((svdSigmaPinv σ)ᵀ *ᵥ (Vᴴ *ᵥ matFullGrad A_sub y_sub s))) =
        svdApproxSubGrad A_sub y_sub s e U σ V 0 ∧
      svdApproxSubGrad A_sub y_sub s e U σ V 0 ≠ matSubGrad (A_sub 0) (y_sub 0) s := by
  obtain ⟨A_sub, y_sub, s, e, U, σ, V, hSVD, _, _, _, _, hne⟩ :=
    exists_svdRedundancy_witness ℝ
  have hfin_ne : Fin 1 ≠ Fin 2 := by
    intro h
    have heq : Nat.card (Fin 1) = Nat.card (Fin 2) := congrArg Nat.card h
    simp at heq
  have hmap : ((svdSigmaPinv σ)ᵀ.map (RCLike.ofReal : ℝ → ℝ)) = (svdSigmaPinv σ)ᵀ := by
    ext a b; simp
  refine ⟨2, 1, A_sub, y_sub, s, e, U, σ, V, rfl, rfl, hfin_ne, hSVD, ?_, hne.symm⟩
  rw [svdApproxSubGrad_def, hmap]

end Witnesses

end ReSeSOp

end Papers.arxiv_2410_23061
