module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harbir Antil, Sergey Dolgov, Akwum Onwunta,
   "Tensor train solution to uncertain optimization problems with shared sparsity penalty",
   arXiv:2411.03989, https://arxiv.org/abs/2411.03989. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.SaddlePoint.BlockMatrix
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Discrete Shared-Sparsity Penalty, Block Weight Matrices, and Exact Derivatives

Formalization of the discrete algebraic and analytic foundations in Sections 2.1–2.4 of Harbir
Antil, Sergey Dolgov, and Akwum Onwunta, *Tensor train solution to uncertain optimization problems
with shared sparsity penalty* (`arXiv:2411.03989`, `2025-09-17` staged revision), proved under
standard Lean axioms.

## Main declarations

- **Block-diagonal and Kronecker weight matrices**: `blockDiagMatrix`, `weightKronecker`,
  `posSemidef_blockDiagMatrix_iff`, `one_kronecker_eq_blockDiagMatrix`,
  `isUnit_blockDiagMatrix_iff`, `weightKronecker_mul_blockDiagMatrix_comm`, and
  `isUnit_weightKronecker_of_ne_zero`.
- **3-block KKT projections and continuous linear maps**: `dotProductCLM`, `matrixCLM`, `blockY`,
  `blockU`, `blockLam`, `blockYCLM`, `blockUCLM`, `blockLamCLM`, `embYCLM`, `embUCLM`, `embLamCLM`.
- **Discrete shared-sparsity penalty, derivatives, MC, and nodal/Lagrange collocation**:
  `lqSpatialNormSq`, `lqPenalty`, `lqPenaltyGrad`, `hasFDerivAt_lqPenalty`, `lqExactPenaltyHess`,
  `posSemidef_lqExactPenaltyHess`, `hasFDerivAt_lqPenaltyGrad`, `mcWeight`, `lqPenalty_mc`,
  `basisExpansion`, `lagrange_quadrature_sq_eq`, and `nodalLagrange_quadrature_penalty_eq`.

## Source correspondence

- `sparsity2.tex` (`arXiv:2411.03989`, `2025-09-17` staged revision)
  lines 385–418, 477–490, 524–527 (`\eqref{eq:RepsGrad}`, `\eqref{eq:RepsHess}`): `lqPenalty`,
  `lqPenaltyGrad`, `lqExactPenaltyHess`, `hasFDerivAt_lqPenalty`, `posSemidef_lqExactPenaltyHess`,
  `hasFDerivAt_lqPenaltyGrad`, `lqPenalty_mc`, `basisExpansion`, `lagrange_quadrature_sq_eq`,
  `nodalLagrange_quadrature_penalty_eq`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03989

open Matrix
open scoped Kronecker

/-! ### 1. Block-Diagonal and Kronecker Weight Matrices (`sparsity2.tex`, lines 477–490) -/

section BlockDiag

variable {κ ι : Type*}

/-- Block-diagonal matrix on `κ × ι` built from sample blocks `M : κ → Matrix ι ι ℝ`. -/
def blockDiagMatrix [DecidableEq κ] (M : κ → Matrix ι ι ℝ) : Matrix (κ × ι) (κ × ι) ℝ :=
  Matrix.of fun ⟨j, i⟩ ⟨j', i'⟩ ↦ if j = j' then M j i i' else 0

theorem blockDiagMatrix_def [DecidableEq κ] (M : κ → Matrix ι ι ℝ) :
    blockDiagMatrix M = Matrix.of fun ⟨j, i⟩ ⟨j', i'⟩ ↦ if j = j' then M j i i' else 0 := by rfl

@[simp, grind =] theorem blockDiagMatrix_apply [DecidableEq κ] (M : κ → Matrix ι ι ℝ) (j j' : κ)
    (i i' : ι) : blockDiagMatrix M (j, i) (j', i') = if j = j' then M j i i' else 0 := by rfl

theorem blockDiagMatrix_apply_eq [DecidableEq κ] (M : κ → Matrix ι ι ℝ) (j : κ)
    (i i' : ι) : blockDiagMatrix M (j, i) (j, i') = M j i i' := by simp

@[simp] theorem blockDiagMatrix_transpose [DecidableEq κ] (M : κ → Matrix ι ι ℝ) :
    (blockDiagMatrix M)ᵀ = blockDiagMatrix fun j ↦ (M j)ᵀ := by
  ext ⟨j, i⟩ ⟨j', i'⟩; simp only [Matrix.transpose_apply, blockDiagMatrix_apply, eq_comm]
  split_ifs with h <;> [rw [h]; rfl]

/-- `blockDiagMatrix M` is symmetric if and only if every block `M j` is symmetric. -/
theorem isSymm_blockDiagMatrix_iff [DecidableEq κ] (M : κ → Matrix ι ι ℝ) :
    (blockDiagMatrix M).IsSymm ↔ ∀ j : κ, (M j).IsSymm := by
  constructor
  · intro h j; ext i i'
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun h (j, i)) (j, i')
  · intro h; ext ⟨j, i⟩ ⟨j', i'⟩
    simp only [Matrix.transpose_apply, blockDiagMatrix_apply, eq_comm]
    split_ifs with hjj <;> [exact hjj ▸ (h j).apply i' i; rfl]

@[simp] theorem blockDiagMatrix_add [DecidableEq κ] (M N : κ → Matrix ι ι ℝ) :
    blockDiagMatrix (M + N) = blockDiagMatrix M + blockDiagMatrix N := by
  ext ⟨j, i⟩ ⟨j', i'⟩; simp only [blockDiagMatrix_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs <;> simp

@[simp] theorem blockDiagMatrix_sub [DecidableEq κ] (M N : κ → Matrix ι ι ℝ) :
    blockDiagMatrix (M - N) = blockDiagMatrix M - blockDiagMatrix N := by
  ext ⟨j, i⟩ ⟨j', i'⟩; simp only [blockDiagMatrix_apply, Pi.sub_apply, Matrix.sub_apply]
  split_ifs <;> simp

@[simp] theorem blockDiagMatrix_neg [DecidableEq κ] (M : κ → Matrix ι ι ℝ) :
    blockDiagMatrix (-M) = -blockDiagMatrix M := by
  ext ⟨j, i⟩ ⟨j', i'⟩; simp only [blockDiagMatrix_apply, Pi.neg_apply, Matrix.neg_apply]
  split_ifs <;> simp

@[simp] theorem blockDiagMatrix_smul [DecidableEq κ] (c : ℝ) (M : κ → Matrix ι ι ℝ) :
    blockDiagMatrix (c • M) = c • blockDiagMatrix M := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  simp only [blockDiagMatrix_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

@[simp] theorem blockDiagMatrix_zero [DecidableEq κ] :
    blockDiagMatrix (fun _ : κ ↦ (0 : Matrix ι ι ℝ)) = 0 := by ext ⟨j, i⟩ ⟨j', i'⟩; simp

@[simp] theorem blockDiagMatrix_one [DecidableEq κ] [DecidableEq ι] :
    blockDiagMatrix (fun _ : κ ↦ (1 : Matrix ι ι ℝ)) = 1 := by
  ext ⟨j, i⟩ ⟨j', i'⟩; simp [Matrix.one_apply, Prod.ext_iff, ite_and]

@[simp] theorem blockDiagMatrix_mul [Fintype κ] [Fintype ι] [DecidableEq κ]
    (M N : κ → Matrix ι ι ℝ) :
    blockDiagMatrix M * blockDiagMatrix N = blockDiagMatrix fun j ↦ M j * N j := by
  ext ⟨j, i⟩ ⟨j', i'⟩; simp only [Matrix.mul_apply, Fintype.sum_prod_type, blockDiagMatrix_apply]
  by_cases h : j = j' <;> [subst h; skip] <;> simp [*]

/-- Action of `blockDiagMatrix M` on `v : κ × ι → ℝ` acts independently on each sample slice. -/
theorem blockDiagMatrix_mulVec [Fintype κ] [Fintype ι] [DecidableEq κ]
    (M : κ → Matrix ι ι ℝ) (v : κ × ι → ℝ) (j : κ) (i : ι) :
    (blockDiagMatrix M *ᵥ v) (j, i) = (M j *ᵥ fun i' ↦ v (j, i')) i := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

/-- Dot product against `blockDiagMatrix M *ᵥ v` decomposes as a sum over `j : κ`. -/
theorem dotProduct_blockDiagMatrix_mulVec [Fintype κ] [Fintype ι] [DecidableEq κ]
    (M : κ → Matrix ι ι ℝ) (u v : κ × ι → ℝ) :
    u ⬝ᵥ (blockDiagMatrix M *ᵥ v) =
      ∑ j : κ, (fun i ↦ u (j, i)) ⬝ᵥ (M j *ᵥ fun i ↦ v (j, i)) := by
  simp only [dotProduct, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by rw [blockDiagMatrix_mulVec]

/-- `blockDiagMatrix M` is positive semidefinite if and only if each block `M j` is PSD. -/
theorem posSemidef_blockDiagMatrix_iff [Finite κ] [Finite ι] [DecidableEq κ]
    (M : κ → Matrix ι ι ℝ) :
    (blockDiagMatrix M).PosSemidef ↔ ∀ j : κ, (M j).PosSemidef := by
  cases nonempty_fintype κ; cases nonempty_fintype ι
  simp only [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian,
    Matrix.conjTranspose_eq_transpose_of_trivial, star_trivial]
  constructor
  · rintro ⟨hsymm, hpos⟩ j
    refine ⟨(isSymm_blockDiagMatrix_iff M).mp hsymm j, fun x ↦ ?_⟩
    have hv := hpos (fun ⟨j', i⟩ ↦ if j' = j then x i else 0)
    rw [dotProduct_blockDiagMatrix_mulVec, Finset.sum_eq_single j] at hv
    · simpa using hv
    · intro j' _ hj'; simp [hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · intro h
    refine ⟨(isSymm_blockDiagMatrix_iff M).mpr fun j ↦ (h j).1, fun v ↦ ?_⟩
    rw [dotProduct_blockDiagMatrix_mulVec]
    exact Finset.sum_nonneg fun j _ ↦ (h j).2 (fun i ↦ v (j, i))

/-- `(1 : Matrix κ κ ℝ) ⊗ₖ M` equals the constant block-diagonal matrix. -/
theorem one_kronecker_eq_blockDiagMatrix [DecidableEq κ] (M : Matrix ι ι ℝ) :
    (1 : Matrix κ κ ℝ) ⊗ₖ M = blockDiagMatrix fun _ ↦ M := by
  ext ⟨j, i⟩ ⟨j', i'⟩; simp [Matrix.one_apply]

/-- `blockDiagMatrix M` is a unit if and only if each block `M j` is a unit. -/
theorem isUnit_blockDiagMatrix_iff [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (M : κ → Matrix ι ι ℝ) :
    IsUnit (blockDiagMatrix M) ↔ ∀ j : κ, IsUnit (M j) := by
  constructor
  · intro h j; obtain ⟨U, hU⟩ := h
    refine Matrix.mulVec_injective_iff_isUnit.mp fun x y hxy ↦ ?_
    have hsub : M j *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
    let v : κ × ι → ℝ := fun ⟨j', i⟩ ↦ if j' = j then (x - y) i else 0
    have hv : blockDiagMatrix M *ᵥ v = 0 := by
      ext ⟨j', i⟩; rw [blockDiagMatrix_mulVec]
      by_cases hj : j' = j
      · subst hj; have hfun : (fun i' ↦ v (j', i')) = x - y := by ext i'; simp [v]
        rw [hfun]; exact congrFun hsub i
      · simp [Matrix.mulVec, dotProduct, v, hj]
    have hv0 : v = 0 := by
      calc v = (1 : Matrix (κ × ι) (κ × ι) ℝ) *ᵥ v := by rw [Matrix.one_mulVec]
        _ = ((↑U⁻¹ : Matrix (κ × ι) (κ × ι) ℝ) * blockDiagMatrix M) *ᵥ v := by
          rw [← hU, Units.inv_mul]
        _ = (↑U⁻¹ : Matrix (κ × ι) (κ × ι) ℝ) *ᵥ (blockDiagMatrix M *ᵥ v) := by
          rw [Matrix.mulVec_mulVec]
        _ = 0 := by rw [hv, Matrix.mulVec_zero]
    ext i; simpa [v, sub_eq_zero] using congrFun hv0 (j, i)
  · intro h; choose u hu using h
    refine ⟨⟨blockDiagMatrix M, blockDiagMatrix fun j ↦ (↑(u j)⁻¹ : Matrix ι ι ℝ), ?_, ?_⟩, rfl⟩ <;>
      · rw [blockDiagMatrix_mul]; simp [← hu]

/-- The Kronecker quadrature-weight matrix `W = diag(w_ξ) ⊗ I_ι` on `κ × ι`. -/
def weightKronecker [DecidableEq κ] [DecidableEq ι] (w_ξ : κ → ℝ) : Matrix (κ × ι) (κ × ι) ℝ :=
  Matrix.diagonal w_ξ ⊗ₖ (1 : Matrix ι ι ℝ)

theorem weightKronecker_def [DecidableEq κ] [DecidableEq ι] (w_ξ : κ → ℝ) :
    weightKronecker w_ξ = Matrix.diagonal w_ξ ⊗ₖ (1 : Matrix ι ι ℝ) := by rfl

theorem weightKronecker_eq_blockDiagMatrix [DecidableEq κ] [DecidableEq ι] (w_ξ : κ → ℝ) :
    weightKronecker w_ξ = blockDiagMatrix fun j ↦ w_ξ j • (1 : Matrix ι ι ℝ) := by
  ext ⟨j, i⟩ ⟨j', i'⟩
  simp only [weightKronecker_def, Matrix.kronecker_apply, Matrix.diagonal_apply,
    Matrix.one_apply, blockDiagMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

@[simp, grind =] theorem weightKronecker_apply [DecidableEq κ] [DecidableEq ι] (w_ξ : κ → ℝ)
    (j j' : κ) (i i' : ι) :
    weightKronecker w_ξ (j, i) (j', i') = if j = j' ∧ i = i' then w_ξ j else 0 := by
  rw [weightKronecker_eq_blockDiagMatrix, blockDiagMatrix_apply]; simp [Matrix.one_apply, ite_and]

@[simp] theorem weightKronecker_transpose [DecidableEq κ] [DecidableEq ι] (w_ξ : κ → ℝ) :
    (weightKronecker (ι := ι) w_ξ)ᵀ = weightKronecker w_ξ := by
  rw [weightKronecker_eq_blockDiagMatrix, blockDiagMatrix_transpose]; simp [Matrix.transpose_smul]

theorem isSymm_weightKronecker [DecidableEq κ] [DecidableEq ι] (w_ξ : κ → ℝ) :
    (weightKronecker (ι := ι) w_ξ).IsSymm := weightKronecker_transpose w_ξ

@[simp] theorem weightKronecker_mulVec [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (w_ξ : κ → ℝ) (v : κ × ι → ℝ) (j : κ) (i : ι) :
    (weightKronecker w_ξ *ᵥ v) (j, i) = w_ξ j * v (j, i) := by
  rw [weightKronecker_eq_blockDiagMatrix, blockDiagMatrix_mulVec, Matrix.smul_mulVec,
    Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul]

theorem weightKronecker_mul_blockDiagMatrix [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (w_ξ : κ → ℝ) (M : κ → Matrix ι ι ℝ) :
    weightKronecker w_ξ * blockDiagMatrix M = blockDiagMatrix fun j ↦ w_ξ j • M j := by
  rw [weightKronecker_eq_blockDiagMatrix, blockDiagMatrix_mul]; simp

theorem blockDiagMatrix_mul_weightKronecker [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (M : κ → Matrix ι ι ℝ) (w_ξ : κ → ℝ) :
    blockDiagMatrix M * weightKronecker w_ξ = blockDiagMatrix fun j ↦ w_ξ j • M j := by
  rw [weightKronecker_eq_blockDiagMatrix, blockDiagMatrix_mul]; simp

/-- `weightKronecker w_ξ` commutes with every `blockDiagMatrix M`. -/
theorem weightKronecker_mul_blockDiagMatrix_comm [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (w_ξ : κ → ℝ) (M : κ → Matrix ι ι ℝ) :
    weightKronecker w_ξ * blockDiagMatrix M = blockDiagMatrix M * weightKronecker w_ξ := by
  rw [weightKronecker_mul_blockDiagMatrix, blockDiagMatrix_mul_weightKronecker]

theorem weightKronecker_mul_one_kronecker [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (w_ξ : κ → ℝ) (M : Matrix ι ι ℝ) :
    weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M) = blockDiagMatrix fun j ↦ w_ξ j • M := by
  rw [one_kronecker_eq_blockDiagMatrix, weightKronecker_mul_blockDiagMatrix]

/-- Positive semidefiniteness of `weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M)`. -/
theorem posSemidef_weightKronecker_mul_one_kronecker [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {w_ξ : κ → ℝ} {M : Matrix ι ι ℝ}
    (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j) (hM : M.PosSemidef) :
    (weightKronecker w_ξ * ((1 : Matrix κ κ ℝ) ⊗ₖ M)).PosSemidef := by
  rw [weightKronecker_mul_one_kronecker, posSemidef_blockDiagMatrix_iff]
  exact fun j ↦ hM.smul (hw_ξ j)

theorem weightKronecker_const [DecidableEq κ] [DecidableEq ι] (c : ℝ) :
    weightKronecker (fun _ : κ ↦ c) = c • (1 : Matrix (κ × ι) (κ × ι) ℝ) := by
  ext ⟨j, i⟩ ⟨j', i'⟩; simp [Matrix.one_apply, Prod.ext_iff, ite_and]

/-- `weightKronecker w_ξ` is a unit whenever all weights `w_ξ j` are nonzero. -/
theorem isUnit_weightKronecker_of_ne_zero [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    {w_ξ : κ → ℝ} (hw : ∀ j : κ, w_ξ j ≠ 0) :
    IsUnit (weightKronecker (ι := ι) w_ξ) := by
  rw [weightKronecker_eq_blockDiagMatrix, isUnit_blockDiagMatrix_iff]
  intro j
  refine ⟨⟨w_ξ j • (1 : Matrix ι ι ℝ), (w_ξ j)⁻¹ • (1 : Matrix ι ι ℝ), ?_, ?_⟩, rfl⟩ <;>
    simp [smul_smul, hw j]

end BlockDiag

/-! ### 2. Continuous Linear Operators and 3-Block KKT Projections -/

section LinearMaps

variable {κ ι : Type*}

/-- Continuous linear functional `x ↦ v ⬝ᵥ x` on `γ → ℝ`. -/
def dotProductCLM {γ : Type*} [Fintype γ] (v : γ → ℝ) : (γ → ℝ) →L[ℝ] ℝ :=
  ∑ k : γ, v k • ContinuousLinearMap.proj (R := ℝ) k

theorem dotProductCLM_def {γ : Type*} [Fintype γ] (v : γ → ℝ) :
    dotProductCLM v = ∑ k : γ, v k • ContinuousLinearMap.proj (R := ℝ) k := by rfl

@[simp, grind =] theorem dotProductCLM_apply {γ : Type*} [Fintype γ] (v x : γ → ℝ) :
    dotProductCLM v x = v ⬝ᵥ x := by simp [dotProductCLM_def, dotProduct]

/-- Continuous linear map `v ↦ M *ᵥ v` associated with a matrix `M : Matrix γ γ ℝ`. -/
def matrixCLM {γ : Type*} [Fintype γ] (M : Matrix γ γ ℝ) : (γ → ℝ) →L[ℝ] (γ → ℝ) :=
  ContinuousLinearMap.pi fun k ↦ dotProductCLM (M k)

theorem matrixCLM_def {γ : Type*} [Fintype γ] (M : Matrix γ γ ℝ) :
    matrixCLM M = ContinuousLinearMap.pi fun k ↦ dotProductCLM (M k) := by rfl

@[simp, grind =] theorem matrixCLM_apply {γ : Type*} [Fintype γ] (M : Matrix γ γ ℝ) (v : γ → ℝ) :
    matrixCLM M v = M *ᵥ v := by ext k; simp [matrixCLM_def, Matrix.mulVec]

/-- Extraction of the state block `y : κ × ι → ℝ` from `s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ`. -/
def blockY (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) : κ × ι → ℝ :=
  fun ji ↦ s (Sum.inl (Sum.inl ji))

/-- Extraction of the control block `u : κ × ι → ℝ` from `s`. -/
def blockU (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) : κ × ι → ℝ :=
  fun ji ↦ s (Sum.inl (Sum.inr ji))

/-- Extraction of the adjoint multiplier block `λ : κ × ι → ℝ` from `s`. -/
def blockLam (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) : κ × ι → ℝ :=
  fun ji ↦ s (Sum.inr ji)

theorem blockY_def (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    blockY s = fun ji ↦ s (Sum.inl (Sum.inl ji)) := by rfl
theorem blockU_def (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    blockU s = fun ji ↦ s (Sum.inl (Sum.inr ji)) := by rfl
theorem blockLam_def (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    blockLam s = fun ji ↦ s (Sum.inr ji) := by rfl

@[simp, grind =] theorem blockY_apply (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) (ji : κ × ι) :
    blockY s ji = s (Sum.inl (Sum.inl ji)) := by rfl
@[simp, grind =] theorem blockU_apply (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) (ji : κ × ι) :
    blockU s ji = s (Sum.inl (Sum.inr ji)) := by rfl
@[simp, grind =] theorem blockLam_apply (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) (ji : κ × ι) :
    blockLam s ji = s (Sum.inr ji) := by rfl

@[simp] theorem blockY_vec3 (y u lam : κ × ι → ℝ) : blockY (vec3 y u lam) = y := by
  ext ji; exact Matrix.vec3_inl_inl y u lam ji
@[simp] theorem blockU_vec3 (y u lam : κ × ι → ℝ) : blockU (vec3 y u lam) = u := by
  ext ji; exact Matrix.vec3_inl_inr y u lam ji
@[simp] theorem blockLam_vec3 (y u lam : κ × ι → ℝ) : blockLam (vec3 y u lam) = lam := by
  ext ji; exact Matrix.vec3_inr y u lam ji

theorem vec3_block_eq (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    vec3 (blockY s) (blockU s) (blockLam s) = s := vec3_surjective s

/-- Continuous linear projection onto the state block `blockY`. -/
def blockYCLM : (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) →L[ℝ] (κ × ι → ℝ) :=
  ContinuousLinearMap.pi fun ji ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inl ji))

/-- Continuous linear projection onto the control block `blockU`. -/
def blockUCLM : (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) →L[ℝ] (κ × ι → ℝ) :=
  ContinuousLinearMap.pi fun ji ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inr ji))

/-- Continuous linear projection onto the multiplier block `blockLam`. -/
def blockLamCLM : (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) →L[ℝ] (κ × ι → ℝ) :=
  ContinuousLinearMap.pi fun ji ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inr ji)

theorem blockYCLM_def :
    (blockYCLM : (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) →L[ℝ] (κ × ι → ℝ)) =
      ContinuousLinearMap.pi fun ji ↦
        ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inl ji)) := by rfl
theorem blockUCLM_def :
    (blockUCLM : (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) →L[ℝ] (κ × ι → ℝ)) =
      ContinuousLinearMap.pi fun ji ↦
        ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inr ji)) := by rfl
theorem blockLamCLM_def :
    (blockLamCLM : (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) →L[ℝ] (κ × ι → ℝ)) =
      ContinuousLinearMap.pi fun ji ↦ ContinuousLinearMap.proj (R := ℝ) (Sum.inr ji) := by rfl

@[simp, grind =] theorem blockYCLM_apply (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    blockYCLM s = blockY s := by rfl
@[simp, grind =] theorem blockUCLM_apply (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    blockUCLM s = blockU s := by rfl
@[simp, grind =] theorem blockLamCLM_apply (s : ((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :
    blockLamCLM s = blockLam s := by rfl

/-- Continuous linear embedding `y ↦ vec3 y 0 0` into the first KKT block. -/
def embYCLM : (κ × ι → ℝ) →L[ℝ] (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim (Sum.elim (ContinuousLinearMap.proj (R := ℝ)) 0) 0)

/-- Continuous linear embedding `u ↦ vec3 0 u 0` into the second KKT block. -/
def embUCLM : (κ × ι → ℝ) →L[ℝ] (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim (Sum.elim 0 (ContinuousLinearMap.proj (R := ℝ))) 0)

/-- Continuous linear embedding `lam ↦ vec3 0 0 lam` into the third KKT block. -/
def embLamCLM : (κ × ι → ℝ) →L[ℝ] (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ) :=
  ContinuousLinearMap.pi (Sum.elim (Sum.elim 0 0) (ContinuousLinearMap.proj (R := ℝ)))

theorem embYCLM_def :
    (embYCLM : (κ × ι → ℝ) →L[ℝ] (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ)) =
      ContinuousLinearMap.pi (Sum.elim (Sum.elim (ContinuousLinearMap.proj (R := ℝ)) 0) 0) := by rfl
theorem embUCLM_def :
    (embUCLM : (κ × ι → ℝ) →L[ℝ] (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ)) =
      ContinuousLinearMap.pi (Sum.elim (Sum.elim 0 (ContinuousLinearMap.proj (R := ℝ))) 0) := by rfl
theorem embLamCLM_def :
    (embLamCLM : (κ × ι → ℝ) →L[ℝ] (((κ × ι) ⊕ (κ × ι)) ⊕ (κ × ι) → ℝ)) =
      ContinuousLinearMap.pi (Sum.elim (Sum.elim 0 0) (ContinuousLinearMap.proj (R := ℝ))) := by rfl

@[simp, grind =] theorem embYCLM_apply (y : κ × ι → ℝ) : embYCLM y = vec3 y 0 0 := by
  ext x; rcases x with (ji | ji) | ji <;>
    simp [embYCLM_def, Matrix.vec3_inl_inl, Matrix.vec3_inl_inr, Matrix.vec3_inr]
@[simp, grind =] theorem embUCLM_apply (u : κ × ι → ℝ) : embUCLM u = vec3 0 u 0 := by
  ext x; rcases x with (ji | ji) | ji <;>
    simp [embUCLM_def, Matrix.vec3_inl_inl, Matrix.vec3_inl_inr, Matrix.vec3_inr]
@[simp, grind =] theorem embLamCLM_apply (lam : κ × ι → ℝ) : embLamCLM lam = vec3 0 0 lam := by
  ext x; rcases x with (ji | ji) | ji <;>
    simp [embLamCLM_def, Matrix.vec3_inl_inl, Matrix.vec3_inl_inr, Matrix.vec3_inr]

end LinearMaps

/-! ### 3. Smoothed Shared-Sparsity Penalty (`sparsity2.tex`, lines 413–417, 526) -/

section Penalty

variable {κ ι : Type*}

/-- Quadrature-weighted stochastic norm squared `∑_{j : κ} w_ξ j * u_{j,i}^2` at spatial node `i`.
-/
def lqSpatialNormSq [Fintype κ] (w_ξ : κ → ℝ) (u : κ × ι → ℝ) (i : ι) : ℝ :=
  ∑ j : κ, w_ξ j * (u (j, i)) ^ 2

theorem lqSpatialNormSq_def [Fintype κ] (w_ξ : κ → ℝ) (u : κ × ι → ℝ) :
    lqSpatialNormSq w_ξ u = fun i ↦ ∑ j : κ, w_ξ j * (u (j, i)) ^ 2 := by rfl
@[simp, grind =] theorem lqSpatialNormSq_apply [Fintype κ] (w_ξ : κ → ℝ) (u : κ × ι → ℝ) (i : ι) :
    lqSpatialNormSq w_ξ u i = ∑ j : κ, w_ξ j * (u (j, i)) ^ 2 := by rfl
theorem lqSpatialNormSq_nonneg [Fintype κ] {w_ξ : κ → ℝ} (hw_ξ : ∀ j : κ, 0 ≤ w_ξ j)
    (u : κ × ι → ℝ) (i : ι) : 0 ≤ lqSpatialNormSq w_ξ u i :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_ξ j) (sq_nonneg _)

/-- Spatial-stochastic smoothed shared-sparsity penalty
`R_{ε,h}(u) = β ∑_i w_x i √(∑_j w_ξ j u_{j,i}^2 + ε^2)`. -/
def lqPenalty [Fintype κ] [Fintype ι] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u : κ × ι → ℝ) : ℝ :=
  β * ∑ i : ι, w_x i * Real.sqrt ((∑ j : κ, w_ξ j * (u (j, i)) ^ 2) + ε ^ 2)

theorem lqPenalty_def [Fintype κ] [Fintype ι] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u : κ × ι → ℝ) : lqPenalty w_x w_ξ β ε u =
      β * ∑ i : ι, w_x i * Real.sqrt ((∑ j : κ, w_ξ j * (u (j, i)) ^ 2) + ε ^ 2) := by rfl

/-- Unweighted penalty gradient `β * w_x i * u_{j,i} / √(∑_{j'} w_ξ j' u_{j',i}^2 + ε^2)`
prior to multiplication by the stochastic quadrature weight `w_ξ j`. -/
def lqUnweightedPenaltyGrad [Fintype κ] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u : κ × ι → ℝ) : κ × ι → ℝ := fun ⟨j, i⟩ ↦
  β * w_x i * u (j, i) / Real.sqrt ((∑ j' : κ, w_ξ j' * (u (j', i)) ^ 2) + ε ^ 2)

theorem lqUnweightedPenaltyGrad_def [Fintype κ] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u : κ × ι → ℝ) : lqUnweightedPenaltyGrad w_x w_ξ β ε u = fun ⟨j, i⟩ ↦
      β * w_x i * u (j, i) / Real.sqrt ((∑ j' : κ, w_ξ j' * (u (j', i)) ^ 2) + ε ^ 2) := by rfl
@[simp, grind =] theorem lqUnweightedPenaltyGrad_apply [Fintype κ] (w_x : ι → ℝ) (w_ξ : κ → ℝ)
    (β ε : ℝ) (u : κ × ι → ℝ) (j : κ) (i : ι) : lqUnweightedPenaltyGrad w_x w_ξ β ε u (j, i) =
      β * w_x i * u (j, i) / Real.sqrt ((∑ j' : κ, w_ξ j' * (u (j', i)) ^ 2) + ε ^ 2) := by rfl

/-- Exact discrete penalty gradient `(∇_u R_{ε,h})_{j,i} = w_ξ j * (lqUnweightedPenaltyGrad)_{j,i}`.
-/
def lqPenaltyGrad [Fintype κ] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    κ × ι → ℝ := fun ⟨j, i⟩ ↦ w_ξ j * lqUnweightedPenaltyGrad w_x w_ξ β ε u (j, i)

theorem lqPenaltyGrad_def [Fintype κ] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    lqPenaltyGrad w_x w_ξ β ε u =
      fun ⟨j, i⟩ ↦ w_ξ j * lqUnweightedPenaltyGrad w_x w_ξ β ε u (j, i) := by rfl
@[simp, grind =] theorem lqPenaltyGrad_apply [Fintype κ] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (u : κ × ι → ℝ) (j : κ) (i : ι) : lqPenaltyGrad w_x w_ξ β ε u (j, i) =
      w_ξ j * lqUnweightedPenaltyGrad w_x w_ξ β ε u (j, i) := by rfl

/-- `lqPenaltyGrad` equals `weightKronecker w_ξ *ᵥ lqUnweightedPenaltyGrad ...`. -/
theorem lqPenaltyGrad_eq_weightKronecker_mulVec [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    lqPenaltyGrad w_x w_ξ β ε u =
      weightKronecker w_ξ *ᵥ lqUnweightedPenaltyGrad w_x w_ξ β ε u := by
  ext ⟨j, i⟩; rw [lqPenaltyGrad_apply, weightKronecker_mulVec]

/-- Exact first Fréchet derivative of `lqPenalty` agrees with `lqPenaltyGrad`. -/
theorem hasFDerivAt_lqPenalty [Fintype κ] [Fintype ι] (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0) (u : κ × ι → ℝ) :
    HasFDerivAt (lqPenalty w_x w_ξ β ε) (dotProductCLM (lqPenaltyGrad w_x w_ξ β ε u)) u := by
  have hsum_pos : ∀ i : ι, 0 < (∑ j : κ, w_ξ j * (u (j, i)) ^ 2) + ε ^ 2 := fun i ↦ by
    have hnonneg : 0 ≤ ∑ j : κ, w_ξ j * (u (j, i)) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_ξ j) (sq_nonneg _)
    linarith [sq_pos_of_ne_zero hε]
  have hterm : ∀ i : ι,
      HasFDerivAt
        (fun v : κ × ι → ℝ ↦ w_x i * Real.sqrt ((∑ j : κ, w_ξ j * (v (j, i)) ^ 2) + ε ^ 2))
        ((w_x i / Real.sqrt ((∑ j : κ, w_ξ j * (u (j, i)) ^ 2) + ε ^ 2)) •
          ∑ j : κ, (w_ξ j * u (j, i)) • ContinuousLinearMap.proj (R := ℝ) (j, i)) u := fun i ↦ by
    have hsq : ∀ j : κ, HasFDerivAt (fun v : κ × ι → ℝ ↦ w_ξ j * (v (j, i)) ^ 2)
        ((2 * w_ξ j * u (j, i)) • ContinuousLinearMap.proj (R := ℝ) (j, i)) u := fun j ↦ by
      simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using
        ((ContinuousLinearMap.proj (R := ℝ) (j, i)).hasFDerivAt (x := u).pow 2).const_mul (w_ξ j)
    have hinner := (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦ hsq j).add_const (ε ^ 2)
    refine ((hinner.sqrt (hsum_pos i).ne').const_mul (w_x i)).congr_fderiv ?_
    ext h; simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  refine ((HasFDerivAt.fun_sum fun i _ ↦ hterm i).const_mul β).congr_fderiv ?_
  ext h; simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, dotProductCLM_apply,
    dotProduct, Fintype.sum_prod_type, lqPenaltyGrad_apply, lqUnweightedPenaltyGrad_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma weighted_cauchy_schwarz [Fintype κ] {w_ξ : κ → ℝ} (hw_ξ : ∀ j, 0 ≤ w_ξ j)
    (a b : κ → ℝ) :
    (∑ j : κ, w_ξ j * a j * b j) ^ 2 ≤
      (∑ j : κ, w_ξ j * (a j) ^ 2) * (∑ j : κ, w_ξ j * (b j) ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset κ)
    (fun j ↦ Real.sqrt (w_ξ j) * a j) (fun j ↦ Real.sqrt (w_ξ j) * b j)
  have hfg : (∑ j : κ, (Real.sqrt (w_ξ j) * a j) * (Real.sqrt (w_ξ j) * b j)) =
      ∑ j : κ, w_ξ j * a j * b j := Finset.sum_congr rfl fun j _ ↦ by
    rw [show (Real.sqrt (w_ξ j) * a j) * (Real.sqrt (w_ξ j) * b j) =
      (Real.sqrt (w_ξ j) * Real.sqrt (w_ξ j)) * a j * b j by ring, Real.mul_self_sqrt (hw_ξ j)]
  have ha : (∑ j : κ, (Real.sqrt (w_ξ j) * a j) ^ 2) = ∑ j : κ, w_ξ j * (a j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_ξ j)]
  have hb : (∑ j : κ, (Real.sqrt (w_ξ j) * b j) ^ 2) = ∑ j : κ, w_ξ j * (b j) ^ 2 :=
    Finset.sum_congr rfl fun j _ ↦ by rw [mul_pow, Real.sq_sqrt (hw_ξ j)]
  rwa [hfg, ha, hb] at hcs

/-- First-order convexity inequality for `lqPenalty` under `β ≥ 0`, `w_x ≥ 0`, `w_ξ ≥ 0`, `ε ≠ 0`.
-/
theorem lqPenalty_add_dotProduct_grad_le [Fintype κ] [Fintype ι]
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ)
    (hβ : 0 ≤ β) (hw_x : ∀ i, 0 ≤ w_x i) (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0)
    (u v : κ × ι → ℝ) :
    lqPenalty w_x w_ξ β ε u + lqPenaltyGrad w_x w_ξ β ε u ⬝ᵥ (v - u) ≤
      lqPenalty w_x w_ξ β ε v := by
  have hgrad_dot : lqPenaltyGrad w_x w_ξ β ε u ⬝ᵥ (v - u) =
      β * ∑ i : ι, w_x i * ((∑ j : κ, w_ξ j * u (j, i) * (v (j, i) - u (j, i))) /
        Real.sqrt ((∑ j' : κ, w_ξ j' * (u (j', i)) ^ 2) + ε ^ 2)) := by
    simp only [dotProduct, Fintype.sum_prod_type, Pi.sub_apply, lqPenaltyGrad_apply,
      lqUnweightedPenaltyGrad_apply, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [lqPenalty_def, lqPenalty_def, hgrad_dot, ← mul_add, ← Finset.sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) hβ
  rw [← mul_add]; refine mul_le_mul_of_nonneg_left ?_ (hw_x i)
  let Su : ℝ := ∑ j : κ, w_ξ j * (u (j, i)) ^ 2; let Sv : ℝ := ∑ j : κ, w_ξ j * (v (j, i)) ^ 2
  let P : ℝ := ∑ j : κ, w_ξ j * u (j, i) * v (j, i)
  have hSu : 0 ≤ Su := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_ξ j) (sq_nonneg _)
  have hSv : 0 ≤ Sv := Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_ξ j) (sq_nonneg _)
  have hru2 : 0 < Su + ε ^ 2 := by linarith [sq_pos_of_ne_zero hε]
  have hrv2 : 0 < Sv + ε ^ 2 := by linarith [sq_pos_of_ne_zero hε]
  let ru : ℝ := Real.sqrt (Su + ε ^ 2); let rv : ℝ := Real.sqrt (Sv + ε ^ 2)
  have hru : 0 < ru := Real.sqrt_pos.mpr hru2; have hrv : 0 < rv := Real.sqrt_pos.mpr hrv2
  have hcs : P ^ 2 ≤ Su * Sv := weighted_cauchy_schwarz hw_ξ (fun j ↦ u (j, i)) (fun j ↦ v (j, i))
  have hP_le : P ≤ Real.sqrt Su * Real.sqrt Sv :=
    (abs_le_of_sq_le_sq' (by rw [mul_pow, Real.sq_sqrt hSu, Real.sq_sqrt hSv]; exact hcs)
      (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))).2
  have hab_le : Real.sqrt Su * Real.sqrt Sv + ε ^ 2 ≤ ru * rv :=
    (abs_le_of_sq_le_sq' (by
      rw [mul_pow, Real.sq_sqrt hru2.le, Real.sq_sqrt hrv2.le]
      nlinarith [Real.sq_sqrt hSu, Real.sq_sqrt hSv, sq_nonneg (ε * (Real.sqrt Su - Real.sqrt Sv))])
      (mul_nonneg hru.le hrv.le)).2
  have hdiff : (∑ j : κ, w_ξ j * u (j, i) * (v (j, i) - u (j, i))) = P - Su := by
    simp only [P, Su, mul_sub, Finset.sum_sub_distrib]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
  change ru + (∑ j : κ, w_ξ j * u (j, i) * (v (j, i) - u (j, i))) / ru ≤ rv
  rw [hdiff, ← sub_nonneg]
  have halg : rv - (ru + (P - Su) / ru) = (ru * rv - (P + ε ^ 2)) / ru := by
    have hru_ne : ru ≠ 0 := hru.ne'; field_simp [hru_ne]; nlinarith [Real.sq_sqrt hru2.le]
  rw [halg]; exact div_nonneg (by linarith [hP_le, hab_le]) hru.le

/-- Exact second derivative (Hessian) of the smoothed shared-sparsity penalty. -/
def lqExactPenaltyHess [Fintype κ] [DecidableEq κ] [DecidableEq ι] (w_x : ι → ℝ) (w_ξ : κ → ℝ)
    (β ε : ℝ) (u : κ × ι → ℝ) : Matrix (κ × ι) (κ × ι) ℝ :=
  Matrix.of fun ⟨j, i⟩ ⟨j', i'⟩ ↦
    if i = i' then
      let r := Real.sqrt ((∑ j'' : κ, w_ξ j'' * (u (j'', i)) ^ 2) + ε ^ 2)
      (if j = j' then β * w_x i * w_ξ j / r else 0) -
        β * w_x i * w_ξ j * w_ξ j' * u (j, i) * u (j', i) / r ^ 3
    else 0

theorem lqExactPenaltyHess_def [Fintype κ] [DecidableEq κ] [DecidableEq ι] (w_x : ι → ℝ)
    (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    lqExactPenaltyHess w_x w_ξ β ε u =
      Matrix.of fun ⟨j, i⟩ ⟨j', i'⟩ ↦
        if i = i' then
          let r := Real.sqrt ((∑ j'' : κ, w_ξ j'' * (u (j'', i)) ^ 2) + ε ^ 2)
          (if j = j' then β * w_x i * w_ξ j / r else 0) -
            β * w_x i * w_ξ j * w_ξ j' * u (j, i) * u (j', i) / r ^ 3
        else 0 := by rfl

@[simp, grind =] theorem lqExactPenaltyHess_apply [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) (j j' : κ) (i i' : ι) :
    lqExactPenaltyHess w_x w_ξ β ε u (j, i) (j', i') =
      if i = i' then
        let r := Real.sqrt ((∑ j'' : κ, w_ξ j'' * (u (j'', i)) ^ 2) + ε ^ 2)
        (if j = j' then β * w_x i * w_ξ j / r else 0) -
          β * w_x i * w_ξ j * w_ξ j' * u (j, i) * u (j', i) / r ^ 3
      else 0 := by rfl

@[simp] theorem lqExactPenaltyHess_transpose [Fintype κ] [DecidableEq κ] [DecidableEq ι]
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    (lqExactPenaltyHess w_x w_ξ β ε u)ᵀ = lqExactPenaltyHess w_x w_ξ β ε u := by
  ext ⟨j, i⟩ ⟨j', i'⟩; simp only [Matrix.transpose_apply, lqExactPenaltyHess_apply]
  by_cases hi : i = i'
  · subst hi; simp only [↓reduceIte, eq_comm]; split_ifs with hj <;> [subst hj; skip] <;> ring
  · simp [hi, Ne.symm hi]

theorem isSymm_lqExactPenaltyHess [Fintype κ] [DecidableEq κ] [DecidableEq ι] (w_x : ι → ℝ)
    (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ) :
    (lqExactPenaltyHess w_x w_ξ β ε u).IsSymm := lqExactPenaltyHess_transpose w_x w_ξ β ε u

/-- Positive semidefiniteness of `lqExactPenaltyHess` for `β ≥ 0`, `w_x ≥ 0`, `w_ξ ≥ 0`, `ε ≠ 0`. -/
theorem posSemidef_lqExactPenaltyHess [Fintype κ] [Finite ι] [DecidableEq κ] [DecidableEq ι]
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (u : κ × ι → ℝ)
    (hβ : 0 ≤ β) (hw_x : ∀ i, 0 ≤ w_x i) (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0) :
    (lqExactPenaltyHess w_x w_ξ β ε u).PosSemidef := by
  cases nonempty_fintype ι; rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨isSymm_lqExactPenaltyHess w_x w_ξ β ε u, fun v ↦ ?_⟩
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
  rw [Finset.sum_comm]; refine Finset.sum_nonneg fun i _ ↦ ?_
  let s : ℝ := (∑ j'' : κ, w_ξ j'' * (u (j'', i)) ^ 2) + ε ^ 2; let r : ℝ := Real.sqrt s
  have hs_pos : 0 < s := by
    have h0 : 0 ≤ ∑ j'' : κ, w_ξ j'' * (u (j'', i)) ^ 2 :=
      Finset.sum_nonneg fun j'' _ ↦ mul_nonneg (hw_ξ j'') (sq_nonneg _)
    linarith [sq_pos_of_ne_zero hε]
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hs_pos
  have hr_sq : r ^ 2 = s := Real.sq_sqrt hs_pos.le
  have hrow : ∀ j : κ,
      (∑ j' : κ, ∑ i' : ι, lqExactPenaltyHess w_x w_ξ β ε u (j, i) (j', i') * v (j', i')) =
        β * w_x i * w_ξ j / r * v (j, i) -
          (β * w_x i * w_ξ j * u (j, i) / r ^ 3) * (∑ j' : κ, w_ξ j' * u (j', i) * v (j', i)) := by
    intro j; rw [Finset.sum_comm, Finset.sum_eq_single i]
    · simp only [lqExactPenaltyHess_apply, ↓reduceIte, sub_mul, Finset.sum_sub_distrib,
        ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun j' _ ↦ by ring
    · intro i' _ hi'; simp [lqExactPenaltyHess_apply, Ne.symm hi']
    · intro h; exact absurd (Finset.mem_univ i) h
  have hinner :
      (∑ j : κ, v (j, i) * ∑ j' : κ, ∑ i' : ι,
          lqExactPenaltyHess w_x w_ξ β ε u (j, i) (j', i') * v (j', i')) =
        (β * w_x i / r ^ 3) * (r ^ 2 * (∑ j : κ, w_ξ j * (v (j, i)) ^ 2) -
          (∑ j : κ, w_ξ j * u (j, i) * v (j, i)) ^ 2) := by
    simp_rw [hrow, mul_sub, Finset.sum_sub_distrib]
    have h1 : (∑ j : κ, v (j, i) * (β * w_x i * w_ξ j / r * v (j, i))) =
        (β * w_x i / r ^ 3) * (r ^ 2 * ∑ j : κ, w_ξ j * (v (j, i)) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum]; have hr0 : r ≠ 0 := hr_pos.ne'
      exact Finset.sum_congr rfl fun j _ ↦ by field_simp [hr0]
    have h2 : (∑ j : κ, v (j, i) * ((β * w_x i * w_ξ j * u (j, i) / r ^ 3) *
        ∑ j' : κ, w_ξ j' * u (j', i) * v (j', i))) =
          (β * w_x i / r ^ 3) * (∑ j : κ, w_ξ j * u (j, i) * v (j, i)) ^ 2 := by
      calc (∑ j : κ, v (j, i) * ((β * w_x i * w_ξ j * u (j, i) / r ^ 3) *
              ∑ j' : κ, w_ξ j' * u (j', i) * v (j', i)))
          = ∑ j : κ, (β * w_x i / r ^ 3) * (w_ξ j * u (j, i) * v (j, i)) *
              (∑ j' : κ, w_ξ j' * u (j', i) * v (j', i)) := Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (β * w_x i / r ^ 3) * (∑ j : κ, w_ξ j * u (j, i) * v (j, i)) ^ 2 := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [h1, h2, ← mul_sub]
  rw [hinner]
  refine mul_nonneg (div_nonneg (mul_nonneg hβ (hw_x i)) (pow_nonneg hr_pos.le 3)) ?_
  have hcs := weighted_cauchy_schwarz hw_ξ (fun j ↦ u (j, i)) (fun j ↦ v (j, i))
  have hε2_v : 0 ≤ ε ^ 2 * ∑ j : κ, w_ξ j * (v (j, i)) ^ 2 :=
    mul_nonneg (sq_nonneg ε) (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hw_ξ j) (sq_nonneg _))
  rw [hr_sq]; dsimp only [s]; linarith

/-- Exact second Fréchet derivative of the smoothed shared-sparsity penalty: the Fréchet derivative
of `lqPenaltyGrad` at `u` is `matrixCLM (lqExactPenaltyHess ... u)`. -/
theorem hasFDerivAt_lqPenaltyGrad [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) (hw_ξ : ∀ j, 0 ≤ w_ξ j) (hε : ε ≠ 0)
    (u : κ × ι → ℝ) :
    HasFDerivAt (lqPenaltyGrad w_x w_ξ β ε)
      (matrixCLM (lqExactPenaltyHess w_x w_ξ β ε u)) u := by
  refine hasFDerivAt_pi.mpr fun ⟨j, i⟩ ↦ ?_
  let s : (κ × ι → ℝ) → ℝ := fun v ↦ (∑ j'' : κ, w_ξ j'' * (v (j'', i)) ^ 2) + ε ^ 2
  let r : (κ × ι → ℝ) → ℝ := fun v ↦ Real.sqrt (s v)
  have hs_pos : 0 < s u := by
    have h0 : 0 ≤ ∑ j'' : κ, w_ξ j'' * (u (j'', i)) ^ 2 :=
      Finset.sum_nonneg fun j'' _ ↦ mul_nonneg (hw_ξ j'') (sq_nonneg _)
    linarith [sq_pos_of_ne_zero hε]
  have hr_pos : 0 < r u := Real.sqrt_pos.mpr hs_pos
  let ds : (κ × ι → ℝ) →L[ℝ] ℝ :=
    ∑ j'' : κ, (2 * w_ξ j'' * u (j'', i)) • ContinuousLinearMap.proj (R := ℝ) (j'', i)
  have hs_deriv : HasFDerivAt s ds u := by
    have hterm : ∀ j'' : κ, HasFDerivAt (fun v : κ × ι → ℝ ↦ w_ξ j'' * (v (j'', i)) ^ 2)
        ((2 * w_ξ j'' * u (j'', i)) • ContinuousLinearMap.proj (R := ℝ) (j'', i)) u := fun j'' ↦ by
      simpa [smul_smul, mul_assoc, mul_left_comm, mul_comm] using
        ((ContinuousLinearMap.proj (R := ℝ) (j'', i)).hasFDerivAt (x := u).pow 2).const_mul
          (w_ξ j'')
    exact (HasFDerivAt.fun_sum fun j'' _ ↦ hterm j'').add_const (ε ^ 2)
  have hr_deriv : HasFDerivAt r ((1 / (2 * r u)) • ds) u := hs_deriv.sqrt hs_pos.ne'
  have hrinv_deriv :
      HasFDerivAt (fun v ↦ (r v)⁻¹) ((-(r u ^ 2)⁻¹) • ((1 / (2 * r u)) • ds)) u :=
    (hasDerivAt_inv hr_pos.ne').comp_hasFDerivAt u hr_deriv
  have hcoord : HasFDerivAt (fun v : κ × ι → ℝ ↦ v (j, i))
      (ContinuousLinearMap.proj (R := ℝ) (j, i)) u := hasFDerivAt_apply (j, i) u
  have hmul := (hcoord.fun_mul hrinv_deriv).const_mul (w_ξ j * β * w_x i)
  have hfn : (fun v : κ × ι → ℝ ↦ w_ξ j * β * w_x i * (v (j, i) * (r v)⁻¹)) =
      fun v ↦ lqPenaltyGrad w_x w_ξ β ε v (j, i) := by
    ext v; simp only [lqPenaltyGrad_apply, lqUnweightedPenaltyGrad_apply, r, s, div_eq_mul_inv]
    ring
  rw [hfn] at hmul; refine hmul.congr_fderiv ?_; ext h
  simp only [ContinuousLinearMap.proj_apply, dotProductCLM_apply, dotProduct,
    Fintype.sum_prod_type, smul_apply, add_apply, sum_apply, smul_eq_mul, ds]
  rw [Finset.sum_comm, Finset.sum_eq_single i]
  · simp only [lqExactPenaltyHess_apply, ↓reduceIte, sub_mul, Finset.sum_sub_distrib, ite_mul,
      zero_mul, Finset.sum_ite_eq, Finset.mem_univ]
    have hr0 : r u ≠ 0 := hr_pos.ne'
    have hsum_eq :
        w_ξ j * β * w_x i * (u (j, i) * (-((r u ^ 2)⁻¹) * (1 / (2 * r u) *
            ∑ j'' : κ, 2 * w_ξ j'' * u (j'', i) * h (j'', i)))) =
          -∑ j' : κ, β * w_x i * w_ξ j * w_ξ j' * u (j, i) * u (j', i) / r u ^ 3 * h (j', i) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j' _ ↦ by field_simp [hr0]
    rw [mul_add, hsum_eq]; dsimp only [r, s]; simp only [div_eq_mul_inv]; ring
  · intro i' _ hi'; simp [lqExactPenaltyHess_apply, Ne.symm hi']
  · intro hi; exact absurd (Finset.mem_univ i) hi

end Penalty

/-! ### 4. Monte Carlo (`1/N`) Penalty Specialization (`sparsity2.tex`, lines 371, 417) -/

section MonteCarloPenalty

variable {ι : Type*}

/-- Uniform Monte Carlo sample weight `j ↦ (N : ℝ)⁻¹` on `Fin N`. -/
def mcWeight (N : ℕ) : Fin N → ℝ := fun _ ↦ (N : ℝ)⁻¹
theorem mcWeight_def (N : ℕ) : mcWeight N = fun _ : Fin N ↦ (N : ℝ)⁻¹ := by rfl
@[simp, grind =] theorem mcWeight_apply (N : ℕ) (j : Fin N) : mcWeight N j = (N : ℝ)⁻¹ := by rfl
theorem mcWeight_nonneg (N : ℕ) (j : Fin N) : 0 ≤ mcWeight N j := by simp [mcWeight_apply]
theorem weightKronecker_mcWeight [DecidableEq ι] (N : ℕ) :
    weightKronecker (ι := ι) (mcWeight N) = (N : ℝ)⁻¹ • (1 : Matrix (Fin N × ι) (Fin N × ι) ℝ) :=
  weightKronecker_const (N : ℝ)⁻¹
/-- Monte Carlo (`1/N`) specialization of `lqPenalty`. -/
theorem lqPenalty_mc [Fintype ι] (N : ℕ) (w_x : ι → ℝ) (β ε : ℝ) (u : Fin N × ι → ℝ) :
    lqPenalty w_x (fun _ : Fin N ↦ (N : ℝ)⁻¹) β ε u =
      β * ∑ i : ι, w_x i * Real.sqrt (((N : ℝ)⁻¹ * ∑ j : Fin N, (u (j, i)) ^ 2) + ε ^ 2) := by
  rw [lqPenalty_def]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum]
/-- Monte Carlo (`1/N`) specialization of `lqPenaltyGrad`. -/
theorem lqPenaltyGrad_mc (N : ℕ) (w_x : ι → ℝ) (β ε : ℝ) (u : Fin N × ι → ℝ) (j : Fin N)
    (i : ι) :
    lqPenaltyGrad w_x (fun _ : Fin N ↦ (N : ℝ)⁻¹) β ε u (j, i) =
      (N : ℝ)⁻¹ * (β * w_x i * u (j, i) /
        Real.sqrt (((N : ℝ)⁻¹ * ∑ j' : Fin N, (u (j', i)) ^ 2) + ε ^ 2)) := by
  rw [lqPenaltyGrad_apply, lqUnweightedPenaltyGrad_apply, ← Finset.mul_sum]
/-- Monte Carlo (`1/N`) specialization of `lqExactPenaltyHess`. -/
theorem lqExactPenaltyHess_mc [DecidableEq ι] (N : ℕ) (w_x : ι → ℝ) (β ε : ℝ)
    (u : Fin N × ι → ℝ) (j j' : Fin N) (i i' : ι) :
    lqExactPenaltyHess w_x (fun _ : Fin N ↦ (N : ℝ)⁻¹) β ε u (j, i) (j', i') =
      if i = i' then
        let r := Real.sqrt (((N : ℝ)⁻¹ * ∑ j'' : Fin N, (u (j'', i)) ^ 2) + ε ^ 2)
        (if j = j' then β * w_x i * (N : ℝ)⁻¹ / r else 0) -
          β * w_x i * (N : ℝ)⁻¹ ^ 2 * u (j, i) * u (j', i) / r ^ 3
      else 0 := by
  rw [lqExactPenaltyHess_apply]
  by_cases hi : i = i'
  · subst hi; simp only [↓reduceIte, ← Finset.mul_sum]; by_cases hj : j = j' <;> simp [hj] <;> ring
  · simp [hi]
end MonteCarloPenalty

/-! ### 5. Nodal Spatial & Lagrange Quadrature Reduction -/

section NodalLagrangeCollocation
variable {κ ι X_x X_ξ : Type*} [Fintype κ] [Fintype ι]
/-- Tensor-product spatial-stochastic basis expansion
`u_h(x, ξ) = ∑_{i, j} u_{i,j} ψ_i(x) φ_j(ξ)`. -/
def basisExpansion (u : κ × ι → ℝ) (ψ : ι → X_x → ℝ) (φ : κ → X_ξ → ℝ) (x : X_x) (ξ : X_ξ) : ℝ :=
  ∑ i : ι, ∑ j : κ, u (j, i) * ψ i x * φ j ξ
theorem basisExpansion_def (u : κ × ι → ℝ) (ψ : ι → X_x → ℝ) (φ : κ → X_ξ → ℝ) (x : X_x)
    (ξ : X_ξ) : basisExpansion u ψ φ x ξ = ∑ i : ι, ∑ j : κ, u (j, i) * ψ i x * φ j ξ := by rfl
/-- Stochastic Lagrange-collocation identity: when `φ` is Lagrange nodal at `ξ_nodes`
(`φ j (ξ_nodes j') = δ_{j, j'}`), the `w_ξ`-quadrature of `(u_h(x, ·))²` equals
`∑_j w_ξ j * ∑_{i, i'} u (j, i) * u (j, i') * ψ i x * ψ i' x`. -/
theorem lagrange_quadrature_sq_eq [DecidableEq κ] (u : κ × ι → ℝ) (ψ : ι → X_x → ℝ)
    {φ : κ → X_ξ → ℝ} {ξ_nodes : κ → X_ξ}
    (hφ : ∀ j j' : κ, φ j (ξ_nodes j') = if j = j' then 1 else 0) (w_ξ : κ → ℝ) (x : X_x) :
    ∑ j : κ, w_ξ j * (basisExpansion u ψ φ x (ξ_nodes j)) ^ 2 =
      ∑ j : κ, w_ξ j * ∑ i : ι, ∑ i' : ι, u (j, i) * u (j, i') * ψ i x * ψ i' x := by
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hexp : basisExpansion u ψ φ x (ξ_nodes j) = ∑ i : ι, u (j, i) * ψ i x := by
    rw [basisExpansion_def]; simp [hφ]
  rw [hexp, sq, Finset.sum_mul]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i' _ ↦ by ring
/-- Joint nodal-spatial and Lagrange-stochastic quadrature reduction: when `ψ` is nodal at
`x_nodes` and `φ` is nodal at `ξ_nodes`, applying `(x_nodes, w_x)` and `(ξ_nodes, w_ξ)` quadrature
to `basisExpansion u ψ φ` yields `lqPenalty w_x w_ξ β ε u`. -/
theorem nodalLagrange_quadrature_penalty_eq [DecidableEq κ] [DecidableEq ι] (u : κ × ι → ℝ)
    {ψ : ι → X_x → ℝ} {x_nodes : ι → X_x}
    (hψ : ∀ i i' : ι, ψ i (x_nodes i') = if i = i' then 1 else 0) {φ : κ → X_ξ → ℝ}
    {ξ_nodes : κ → X_ξ} (hφ : ∀ j j' : κ, φ j (ξ_nodes j') = if j = j' then 1 else 0)
    (w_x : ι → ℝ) (w_ξ : κ → ℝ) (β ε : ℝ) :
    β * ∑ i : ι, w_x i *
        Real.sqrt ((∑ j : κ, w_ξ j * (basisExpansion u ψ φ (x_nodes i) (ξ_nodes j)) ^ 2) + ε ^ 2) =
      lqPenalty w_x w_ξ β ε u := by
  rw [lqPenalty_def]; congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lagrange_quadrature_sq_eq u ψ hφ w_ξ (x_nodes i)]
  have hnodal (j : κ) : ∑ i₁ : ι, ∑ i₂ : ι,
      u (j, i₁) * u (j, i₂) * ψ i₁ (x_nodes i) * ψ i₂ (x_nodes i) = (u (j, i)) ^ 2 := by
    simp [hψ, sq]
  simp_rw [hnodal]

end NodalLagrangeCollocation

end Papers.arxiv_2411_03989
