module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timoteo Carletti, Lorenzo Giambagli,
   Riccardo Muolo, Ginestra Bianconi, "Global Topological Dirac Synchronization",
   arXiv:2410.15338 (v2), https://arxiv.org/abs/2410.15338, DOI:
   https://doi.org/10.1088/2632-072X/add0fe. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.Hodge
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Block
public import TauCeti.AlgebraicTopology.SimplicialComplex.ChainComplex

import Mathlib.Analysis.Matrix.PosDef

/-!
# Topological Dirac Complex, Metric Boundary Operators, and Dirac Decomposition

This module formalizes the exterior calculus, metric-weighted boundary operators, Hodge Laplacians,
Topological Dirac operator, Moore–Penrose spectral projectors, three-way orthogonal Dirac
decomposition, and the bridge to `AbstractSimplicialComplex` (`K = 2` truncation) from Sections 2–5
of Carletti–Giambagli–Muolo–Bianconi, *Global Topological Dirac Synchronization*
(`arXiv:2410.15338v2`).

## Main declarations

- Metric matrices and weighted boundary operators: `metricMatrix`, `metricSqrt`, `metricInvSqrt`,
  `weightedBoundaryMatrix`, `weightedBoundaryMatrix_apply`, `weightedBoundary_comp_eq_zero`.
- Hodge Laplacians: `hodgeLaplacian₀`, `hodgeLaplacian₁Up`, `hodgeLaplacian₁Down`,
  `hodgeLaplacian₁`, `hodgeLaplacian₂`, `hodgeLaplacian₁_orthog`, and repaired nonzero spectral
  duality (`eigenvalue_hodgeLaplacian₀_iff_hodgeLaplacian₁Down`,
  `eigenvalue_hodgeLaplacian₂_iff_hodgeLaplacian₁Up`).
- Topological Dirac operator on `SpinorIdx V₀ V₁ V₂ := V₀ ⊕ V₁ ⊕ V₂`: `diracOne`, `diracTwo`,
  `diracOp`, `diracGrading`, `diracLaplacianOne`, `diracLaplacianTwo`, `diracLaplacian`,
  `diracOp_sq`, `diracGrading_mul_diracOp_mul_diracGrading`, `diracOp_mulVec_eq_zero_iff_laplacian`,
  and Dirac spectral squaring (`eigenvalue_diracOp_iff_neg`, `eigenvalue_diracOp_iff_laplacian_sq`).
- Symmetric pseudoinverse identities, spectral projectors, and orthogonal Dirac decomposition:
  `diracProjectorOne`, `diracProjectorTwo`, `harmonicProjector`,
  `diracProjectorOne_eq_laplacianProjector`, `diracProjectorTwo_eq_laplacianProjector`,
  `diracProjectorOne_eq_block`, `diracProjectorTwo_eq_block`,
  `diracProjectorOne_mul_diracOp`, `harmonicProjector_mul_diracOp`,
  `existsUnique_diracDecomposition`.
- Simplicial bridge: `simplicialUnweightedBoundary`, `simplicialUnweightedBoundary_comp_eq_zero`,
  `weightedBoundaryMatrix_simplicial_eq_inner_weightedBoundary`.

## Source correspondence

- Section 2 (`arXiv:2410.15338v2`): affinity weights and diagonal metric matrix `G_k`
  (`metricMatrix`, `metricSqrt`, `metricInvSqrt`).
- Section 3 (`arXiv:2410.15338v2`): topological spinor index `SpinorIdx V₀ V₁ V₂ := V₀ ⊕ V₁ ⊕ V₂`
  and `spinorVec`.
- Section 4 (`arXiv:2410.15338v2`): unweighted and weighted boundary matrices `B_k`, null boundary
  composition `B_k * B_{k+1} = 0`, Hodge Laplacians `L₀`, `L₁^up`, `L₁^down`, `L₁`, `L₂`,
  Hodge orthogonality, and repaired nonzero spectral duality.
- Section 5 (`arXiv:2410.15338v2`): Topological Dirac operator `D = D_[1] + D_[2]`, squaring
  identity `D^2 = L`, spectral squaring, symmetric pseudoinverse projectors `P_[1]`, `P_[2]`,
  `P_harm`, and unique three-way orthogonal Dirac decomposition.

## Formalization Notes

- Section 4.3 of `arXiv:2410.15338v2` states that `L_k^{\mathrm{down}}` and
  `L_k^{\mathrm{up}}` share the same nonzero spectrum (which fails in general since
  `L_k^{\mathrm{up}}` and `L_k^{\mathrm{down}}` are orthogonal operators), and Section 5
  contains typographical index mismatches (`L_{[0]}`/`L_{[1]}` and
  `L_{[1]}^{\mathrm{down}}`/`L_{[2]}^{\mathrm{down}}`). The valid nonzero spectral duality pairs
  `B * Bᵀ` with `Bᵀ * B`, namely `L₀` with `L₁^{\mathrm{down}}` and `L₂` with `L₁^{\mathrm{up}}`,
  proven here as `eigenvalue_hodgeLaplacian₀_iff_hodgeLaplacian₁Down` and
  `eigenvalue_hodgeLaplacian₂_iff_hodgeLaplacian₁Up`.
-/

@[expose] public section

noncomputable section

open Matrix

open scoped InnerProductSpace

namespace Papers.arxiv_2410_15338

/-! ### 1. Metric matrices and weighted boundary operators -/

section MetricMatrices

variable {V V₀ V₁ V₂ : Type*}

/-- Diagonal metric matrix `G = diag(w_i^{-1})` associated to weights `w : V → ℝ`. -/
def metricMatrix [DecidableEq V] (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ (w i)⁻¹)
/-- Definitional equation for `metricMatrix`. -/
theorem metricMatrix_def [DecidableEq V] (w : V → ℝ) :
    metricMatrix w = Matrix.diagonal (fun i ↦ (w i)⁻¹) := rfl
/-- Diagonal entry of `metricMatrix w`. -/
@[simp, grind =]
theorem metricMatrix_apply_eq [DecidableEq V] (w : V → ℝ) (i : V) :
    metricMatrix w i i = (w i)⁻¹ := by simp [metricMatrix_def]
/-- Off-diagonal entry of `metricMatrix w`. -/
@[simp, grind =]
theorem metricMatrix_apply_ne [DecidableEq V] (w : V → ℝ) {i j : V} (hij : i ≠ j) :
    metricMatrix w i j = 0 := by simp [metricMatrix_def, hij]
/-- Symmetry of `metricMatrix w`. -/
theorem isSymm_metricMatrix [DecidableEq V] (w : V → ℝ) : (metricMatrix w).IsSymm :=
  Matrix.isSymm_diagonal _
/-- Hermitian property of `metricMatrix w`. -/
theorem isHermitian_metricMatrix [DecidableEq V] (w : V → ℝ) : (metricMatrix w).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_metricMatrix w)
/-- Unit weights yield the identity metric matrix. -/
@[simp]
theorem metricMatrix_one [DecidableEq V] : metricMatrix (fun _ : V ↦ (1 : ℝ)) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
/-- Square root `G^{1/2} = diag(w_i^{-1/2})` of the diagonal metric matrix. -/
def metricSqrt [DecidableEq V] (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ (Real.sqrt (w i))⁻¹)
/-- Definitional equation for `metricSqrt`. -/
theorem metricSqrt_def [DecidableEq V] (w : V → ℝ) :
    metricSqrt w = Matrix.diagonal (fun i ↦ (Real.sqrt (w i))⁻¹) := rfl
/-- Diagonal entry of `metricSqrt w`. -/
@[simp, grind =]
theorem metricSqrt_apply_eq [DecidableEq V] (w : V → ℝ) (i : V) :
    metricSqrt w i i = (Real.sqrt (w i))⁻¹ := by simp [metricSqrt_def]
/-- Off-diagonal entry of `metricSqrt w`. -/
@[simp, grind =]
theorem metricSqrt_apply_ne [DecidableEq V] (w : V → ℝ) {i j : V} (hij : i ≠ j) :
    metricSqrt w i j = 0 := by simp [metricSqrt_def, hij]
/-- Symmetry of `metricSqrt w`. -/
theorem isSymm_metricSqrt [DecidableEq V] (w : V → ℝ) : (metricSqrt w).IsSymm :=
  Matrix.isSymm_diagonal _
/-- Unit weights yield `metricSqrt 1 = 1`. -/
@[simp]
theorem metricSqrt_one [DecidableEq V] : metricSqrt (fun _ : V ↦ (1 : ℝ)) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
/-- Inverse square root `G^{-1/2} = diag(w_i^{1/2})` of the diagonal metric matrix. -/
def metricInvSqrt [DecidableEq V] (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.diagonal (fun i ↦ Real.sqrt (w i))
/-- Definitional equation for `metricInvSqrt`. -/
theorem metricInvSqrt_def [DecidableEq V] (w : V → ℝ) :
    metricInvSqrt w = Matrix.diagonal (fun i ↦ Real.sqrt (w i)) := rfl
/-- Diagonal entry of `metricInvSqrt w`. -/
@[simp, grind =]
theorem metricInvSqrt_apply_eq [DecidableEq V] (w : V → ℝ) (i : V) :
    metricInvSqrt w i i = Real.sqrt (w i) := by simp [metricInvSqrt_def]
/-- Off-diagonal entry of `metricInvSqrt w`. -/
@[simp, grind =]
theorem metricInvSqrt_apply_ne [DecidableEq V] (w : V → ℝ) {i j : V} (hij : i ≠ j) :
    metricInvSqrt w i j = 0 := by simp [metricInvSqrt_def, hij]
/-- Symmetry of `metricInvSqrt w`. -/
theorem isSymm_metricInvSqrt [DecidableEq V] (w : V → ℝ) : (metricInvSqrt w).IsSymm :=
  Matrix.isSymm_diagonal _
/-- Unit weights yield `metricInvSqrt 1 = 1`. -/
@[simp]
theorem metricInvSqrt_one [DecidableEq V] : metricInvSqrt (fun _ : V ↦ (1 : ℝ)) = 1 := by
  ext i j; by_cases h : i = j <;> simp [h, Matrix.one_apply]
/-- For strictly positive weights, `G^{1/2} * G^{-1/2} = 1`. -/
theorem metricSqrt_mul_metricInvSqrt [Fintype V] [DecidableEq V] {w : V → ℝ}
    (hw : ∀ i, 0 < w i) : metricSqrt w * metricInvSqrt w = 1 := by
  rw [metricSqrt_def, metricInvSqrt_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp [inv_mul_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne']
  · simp [h]
/-- For strictly positive weights, `G^{-1/2} * G^{1/2} = 1`. -/
theorem metricInvSqrt_mul_metricSqrt [Fintype V] [DecidableEq V] {w : V → ℝ}
    (hw : ∀ i, 0 < w i) : metricInvSqrt w * metricSqrt w = 1 := by
  rw [metricInvSqrt_def, metricSqrt_def, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases h : i = j
  · subst h; simp [mul_inv_cancel₀ (Real.sqrt_pos.mpr (hw i)).ne']
  · simp [h]
/-- For strictly positive weights, `G^{1/2} * G^{1/2} = G`. -/
theorem metricSqrt_mul_metricSqrt [Fintype V] [DecidableEq V] {w : V → ℝ}
    (hw : ∀ i, 0 < w i) : metricSqrt w * metricSqrt w = metricMatrix w := by
  rw [metricSqrt_def, metricMatrix_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; rw [← mul_inv, Real.mul_self_sqrt (hw i).le]
/-- For nonnegative weights, `G^{-1/2} * G^{-1/2} = diag(w)`. -/
theorem metricInvSqrt_mul_metricInvSqrt [Fintype V] [DecidableEq V] {w : V → ℝ}
    (hw : ∀ i, 0 ≤ w i) : metricInvSqrt w * metricInvSqrt w = Matrix.diagonal w := by
  rw [metricInvSqrt_def, Matrix.diagonal_mul_diagonal]
  congr 1; ext i; exact Real.mul_self_sqrt (hw i)

/-- Metric-weighted boundary matrix `B = G_{k-1}^{1/2} * B^{(U)} * G_k^{-1/2}`. -/
def weightedBoundaryMatrix [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (w₀ : V₀ → ℝ) (w₁ : V₁ → ℝ) (BU : Matrix V₀ V₁ ℝ) : Matrix V₀ V₁ ℝ :=
  metricSqrt w₀ * BU * metricInvSqrt w₁

/-- Definitional equation for `weightedBoundaryMatrix`. -/
theorem weightedBoundaryMatrix_def [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (w₀ : V₀ → ℝ) (w₁ : V₁ → ℝ) (BU : Matrix V₀ V₁ ℝ) :
    weightedBoundaryMatrix w₀ w₁ BU = metricSqrt w₀ * BU * metricInvSqrt w₁ := rfl

/-- Raw entry formula for `weightedBoundaryMatrix`. -/
theorem weightedBoundaryMatrix_apply_raw [Fintype V₀] [Fintype V₁] [DecidableEq V₀]
    [DecidableEq V₁] (w₀ : V₀ → ℝ) (w₁ : V₁ → ℝ) (BU : Matrix V₀ V₁ ℝ) (i : V₀) (j : V₁) :
    weightedBoundaryMatrix w₀ w₁ BU i j = (Real.sqrt (w₀ i))⁻¹ * BU i j * Real.sqrt (w₁ j) := by
  rw [weightedBoundaryMatrix_def, metricSqrt_def, metricInvSqrt_def, Matrix.mul_diagonal,
    Matrix.diagonal_mul]

/-- Entry formula `B_{i j} = √(w₁ j / w₀ i) * B^{(U)}_{i j}` for strictly positive weights
`w₀, w₁`. -/
@[simp, grind =]
theorem weightedBoundaryMatrix_apply [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    {w₀ : V₀ → ℝ} {w₁ : V₁ → ℝ} (hw₀ : ∀ i, 0 < w₀ i) (hw₁ : ∀ j, 0 < w₁ j)
    (BU : Matrix V₀ V₁ ℝ) (i : V₀) (j : V₁) :
    weightedBoundaryMatrix w₀ w₁ BU i j = Real.sqrt (w₁ j / w₀ i) * BU i j := by
  rw [weightedBoundaryMatrix_apply_raw]
  have hsqrt : (Real.sqrt (w₀ i))⁻¹ * Real.sqrt (w₁ j) = Real.sqrt (w₁ j / w₀ i) := by
    have hsq : ((Real.sqrt (w₀ i))⁻¹ * Real.sqrt (w₁ j)) ^ 2 = w₁ j / w₀ i := by
      rw [mul_pow, inv_pow, Real.sq_sqrt (hw₀ i).le, Real.sq_sqrt (hw₁ j).le, inv_mul_eq_div]
    rw [← hsq, Real.sqrt_sq (by positivity)]
  linear_combination BU i j * hsqrt

/-- Unit weights recover the unweighted boundary matrix. -/
@[simp]
theorem weightedBoundaryMatrix_one [Fintype V₀] [Fintype V₁] [DecidableEq V₀] [DecidableEq V₁]
    (BU : Matrix V₀ V₁ ℝ) :
    weightedBoundaryMatrix (fun _ : V₀ ↦ (1 : ℝ)) (fun _ : V₁ ↦ (1 : ℝ)) BU = BU := by
  rw [weightedBoundaryMatrix_def, metricSqrt_one, metricInvSqrt_one, Matrix.one_mul,
    Matrix.mul_one]

/-- Weighted boundary composition vanishes whenever the unweighted composition vanishes, for
strictly positive weights `w₀, w₁, w₂`. -/
theorem weightedBoundary_comp_eq_zero [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    {w₀ : V₀ → ℝ} {w₁ : V₁ → ℝ} {w₂ : V₂ → ℝ}
    (hw₀ : ∀ i, 0 < w₀ i) (hw₁ : ∀ j, 0 < w₁ j) (hw₂ : ∀ k, 0 < w₂ k)
    {B₁U : Matrix V₀ V₁ ℝ} {B₂U : Matrix V₁ V₂ ℝ} (hcomp : B₁U * B₂U = 0) :
    weightedBoundaryMatrix w₀ w₁ B₁U * weightedBoundaryMatrix w₁ w₂ B₂U = 0 := by
  ext i k
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hsum : (∑ j : V₁, weightedBoundaryMatrix w₀ w₁ B₁U i j *
      weightedBoundaryMatrix w₁ w₂ B₂U j k) =
      Real.sqrt (w₂ k / w₀ i) * ∑ j : V₁, B₁U i j * B₂U j k := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [weightedBoundaryMatrix_apply hw₀ hw₁, weightedBoundaryMatrix_apply hw₁ hw₂]
    have hsqrt : Real.sqrt (w₁ j / w₀ i) * Real.sqrt (w₂ k / w₁ j) =
        Real.sqrt (w₂ k / w₀ i) := by
      rw [← Real.sqrt_mul (div_pos (hw₁ j) (hw₀ i)).le]
      exact congrArg Real.sqrt (by field_simp [(hw₀ i).ne', (hw₁ j).ne'])
    linear_combination (B₁U i j * B₂U j k) * hsqrt
  have hzero : (∑ j : V₁, B₁U i j * B₂U j k) = 0 := by
    simpa [Matrix.mul_apply] using congrFun (congrFun hcomp i) k
  rw [hsum, hzero, mul_zero]

end MetricMatrices

/-! ### 2. Hodge Laplacians, orthogonality, and repaired spectral duality -/

section HodgeLaplacians

variable {V₀ V₁ V₂ : Type*}

/-- Degree-`0` Hodge Laplacian `L₀ = B₁ * B₁ᵀ`. -/
def hodgeLaplacian₀ [Fintype V₁] (B₁ : Matrix V₀ V₁ ℝ) : Matrix V₀ V₀ ℝ := B₁ * B₁ᵀ
/-- Definitional equation for `hodgeLaplacian₀`. -/
theorem hodgeLaplacian₀_def [Fintype V₁] (B₁ : Matrix V₀ V₁ ℝ) :
    hodgeLaplacian₀ B₁ = B₁ * B₁ᵀ := rfl
/-- Upper degree-`1` Hodge Laplacian `L₁^{up} = B₂ * B₂ᵀ`. -/
def hodgeLaplacian₁Up [Fintype V₂] (B₂ : Matrix V₁ V₂ ℝ) : Matrix V₁ V₁ ℝ := B₂ * B₂ᵀ
/-- Definitional equation for `hodgeLaplacian₁Up`. -/
theorem hodgeLaplacian₁Up_def [Fintype V₂] (B₂ : Matrix V₁ V₂ ℝ) :
    hodgeLaplacian₁Up B₂ = B₂ * B₂ᵀ := rfl
/-- Lower degree-`1` Hodge Laplacian `L₁^{down} = B₁ᵀ * B₁`. -/
def hodgeLaplacian₁Down [Fintype V₀] (B₁ : Matrix V₀ V₁ ℝ) : Matrix V₁ V₁ ℝ := B₁ᵀ * B₁
/-- Definitional equation for `hodgeLaplacian₁Down`. -/
theorem hodgeLaplacian₁Down_def [Fintype V₀] (B₁ : Matrix V₀ V₁ ℝ) :
    hodgeLaplacian₁Down B₁ = B₁ᵀ * B₁ := rfl
/-- Full degree-`1` Hodge Laplacian `L₁ = L₁^{up} + L₁^{down}`. -/
def hodgeLaplacian₁ [Fintype V₀] [Fintype V₂] (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    Matrix V₁ V₁ ℝ :=
  hodgeLaplacian₁Up B₂ + hodgeLaplacian₁Down B₁
/-- Definitional equation for `hodgeLaplacian₁`. -/
theorem hodgeLaplacian₁_def [Fintype V₀] [Fintype V₂] (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    hodgeLaplacian₁ B₁ B₂ = hodgeLaplacian₁Up B₂ + hodgeLaplacian₁Down B₁ := rfl
/-- Degree-`2` Hodge Laplacian `L₂ = B₂ᵀ * B₂`. -/
def hodgeLaplacian₂ [Fintype V₁] (B₂ : Matrix V₁ V₂ ℝ) : Matrix V₂ V₂ ℝ := B₂ᵀ * B₂
/-- Definitional equation for `hodgeLaplacian₂`. -/
theorem hodgeLaplacian₂_def [Fintype V₁] (B₂ : Matrix V₁ V₂ ℝ) :
    hodgeLaplacian₂ B₂ = B₂ᵀ * B₂ := rfl

/-- Symmetry of `hodgeLaplacian₀`. -/
theorem isSymm_hodgeLaplacian₀ [Fintype V₁] (B₁ : Matrix V₀ V₁ ℝ) :
    (hodgeLaplacian₀ B₁).IsSymm := by
  rw [hodgeLaplacian₀_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Hermitian property of `hodgeLaplacian₀`. -/
theorem isHermitian_hodgeLaplacian₀ [Fintype V₁] (B₁ : Matrix V₀ V₁ ℝ) :
    (hodgeLaplacian₀ B₁).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hodgeLaplacian₀ B₁)
/-- Symmetry of `hodgeLaplacian₁Up`. -/
theorem isSymm_hodgeLaplacian₁Up [Fintype V₂] (B₂ : Matrix V₁ V₂ ℝ) :
    (hodgeLaplacian₁Up B₂).IsSymm := by
  rw [hodgeLaplacian₁Up_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Hermitian property of `hodgeLaplacian₁Up`. -/
theorem isHermitian_hodgeLaplacian₁Up [Fintype V₂] (B₂ : Matrix V₁ V₂ ℝ) :
    (hodgeLaplacian₁Up B₂).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hodgeLaplacian₁Up B₂)
/-- Symmetry of `hodgeLaplacian₁Down`. -/
theorem isSymm_hodgeLaplacian₁Down [Fintype V₀] (B₁ : Matrix V₀ V₁ ℝ) :
    (hodgeLaplacian₁Down B₁).IsSymm := by
  rw [hodgeLaplacian₁Down_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Hermitian property of `hodgeLaplacian₁Down`. -/
theorem isHermitian_hodgeLaplacian₁Down [Fintype V₀] (B₁ : Matrix V₀ V₁ ℝ) :
    (hodgeLaplacian₁Down B₁).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hodgeLaplacian₁Down B₁)
/-- Symmetry of `hodgeLaplacian₁`. -/
theorem isSymm_hodgeLaplacian₁ [Fintype V₀] [Fintype V₂] (B₁ : Matrix V₀ V₁ ℝ)
    (B₂ : Matrix V₁ V₂ ℝ) : (hodgeLaplacian₁ B₁ B₂).IsSymm :=
  (isSymm_hodgeLaplacian₁Up B₂).add (isSymm_hodgeLaplacian₁Down B₁)
/-- Hermitian property of `hodgeLaplacian₁`. -/
theorem isHermitian_hodgeLaplacian₁ [Fintype V₀] [Fintype V₂] (B₁ : Matrix V₀ V₁ ℝ)
    (B₂ : Matrix V₁ V₂ ℝ) : (hodgeLaplacian₁ B₁ B₂).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hodgeLaplacian₁ B₁ B₂)
/-- Symmetry of `hodgeLaplacian₂`. -/
theorem isSymm_hodgeLaplacian₂ [Fintype V₁] (B₂ : Matrix V₁ V₂ ℝ) :
    (hodgeLaplacian₂ B₂).IsSymm := by
  rw [hodgeLaplacian₂_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
/-- Hermitian property of `hodgeLaplacian₂`. -/
theorem isHermitian_hodgeLaplacian₂ [Fintype V₁] (B₂ : Matrix V₁ V₂ ℝ) :
    (hodgeLaplacian₂ B₂).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_hodgeLaplacian₂ B₂)

private theorem dotProduct_mul_transpose_self_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (v : m → ℝ) :
    dotProduct v ((B * Bᵀ) *ᵥ v) = dotProduct (Bᵀ *ᵥ v) (Bᵀ *ᵥ v) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
private theorem dotProduct_transpose_mul_self_mulVec {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) (v : n → ℝ) :
    dotProduct v ((Bᵀ * B) *ᵥ v) = dotProduct (B *ᵥ v) (B *ᵥ v) := by
  simpa using dotProduct_mul_transpose_self_mulVec Bᵀ v
private theorem dotProduct_self_nonneg {m : Type*} [Fintype m] (u : m → ℝ) : 0 ≤ dotProduct u u :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (u i)
/-- Positive semidefiniteness of `hodgeLaplacian₀` in quadratic-form notation. -/
theorem dotProduct_hodgeLaplacian₀_nonneg [Fintype V₀] [Fintype V₁] (B₁ : Matrix V₀ V₁ ℝ)
    (v : V₀ → ℝ) : 0 ≤ dotProduct v (hodgeLaplacian₀ B₁ *ᵥ v) := by
  rw [hodgeLaplacian₀_def, dotProduct_mul_transpose_self_mulVec]; exact dotProduct_self_nonneg _
/-- Positive semidefiniteness of `hodgeLaplacian₁Up` in quadratic-form notation. -/
theorem dotProduct_hodgeLaplacian₁Up_nonneg [Fintype V₁] [Fintype V₂] (B₂ : Matrix V₁ V₂ ℝ)
    (v : V₁ → ℝ) : 0 ≤ dotProduct v (hodgeLaplacian₁Up B₂ *ᵥ v) := by
  rw [hodgeLaplacian₁Up_def, dotProduct_mul_transpose_self_mulVec]; exact dotProduct_self_nonneg _
/-- Positive semidefiniteness of `hodgeLaplacian₁Down` in quadratic-form notation. -/
theorem dotProduct_hodgeLaplacian₁Down_nonneg [Fintype V₀] [Fintype V₁] (B₁ : Matrix V₀ V₁ ℝ)
    (v : V₁ → ℝ) : 0 ≤ dotProduct v (hodgeLaplacian₁Down B₁ *ᵥ v) := by
  rw [hodgeLaplacian₁Down_def, dotProduct_transpose_mul_self_mulVec]; exact dotProduct_self_nonneg _
/-- Positive semidefiniteness of `hodgeLaplacian₁` in quadratic-form notation. -/
theorem dotProduct_hodgeLaplacian₁_nonneg [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) (v : V₁ → ℝ) :
    0 ≤ dotProduct v (hodgeLaplacian₁ B₁ B₂ *ᵥ v) := by
  rw [hodgeLaplacian₁_def, Matrix.add_mulVec, dotProduct_add]
  exact add_nonneg (dotProduct_hodgeLaplacian₁Up_nonneg B₂ v)
    (dotProduct_hodgeLaplacian₁Down_nonneg B₁ v)
/-- Positive semidefiniteness of `hodgeLaplacian₂` in quadratic-form notation. -/
theorem dotProduct_hodgeLaplacian₂_nonneg [Fintype V₁] [Fintype V₂] (B₂ : Matrix V₁ V₂ ℝ)
    (v : V₂ → ℝ) : 0 ≤ dotProduct v (hodgeLaplacian₂ B₂ *ᵥ v) := by
  rw [hodgeLaplacian₂_def, dotProduct_transpose_mul_self_mulVec]; exact dotProduct_self_nonneg _

/-- Positive semidefiniteness (`Matrix.PosSemidef`) of `hodgeLaplacian₀`. -/
theorem posSemidef_hodgeLaplacian₀ [Finite V₀] [Fintype V₁] (B₁ : Matrix V₀ V₁ ℝ) :
    (hodgeLaplacian₀ B₁).PosSemidef := by
  simpa [hodgeLaplacian₀_def] using Matrix.posSemidef_self_mul_conjTranspose B₁
/-- Positive semidefiniteness (`Matrix.PosSemidef`) of `hodgeLaplacian₁Up`. -/
theorem posSemidef_hodgeLaplacian₁Up [Finite V₁] [Fintype V₂] (B₂ : Matrix V₁ V₂ ℝ) :
    (hodgeLaplacian₁Up B₂).PosSemidef := by
  simpa [hodgeLaplacian₁Up_def] using Matrix.posSemidef_self_mul_conjTranspose B₂
/-- Positive semidefiniteness (`Matrix.PosSemidef`) of `hodgeLaplacian₁Down`. -/
theorem posSemidef_hodgeLaplacian₁Down [Fintype V₀] [Finite V₁] (B₁ : Matrix V₀ V₁ ℝ) :
    (hodgeLaplacian₁Down B₁).PosSemidef := by
  simpa [hodgeLaplacian₁Down_def] using Matrix.posSemidef_conjTranspose_mul_self B₁
/-- Positive semidefiniteness (`Matrix.PosSemidef`) of `hodgeLaplacian₁`. -/
theorem posSemidef_hodgeLaplacian₁ [Fintype V₀] [Finite V₁] [Fintype V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) : (hodgeLaplacian₁ B₁ B₂).PosSemidef :=
  (posSemidef_hodgeLaplacian₁Up B₂).add (posSemidef_hodgeLaplacian₁Down B₁)
/-- Positive semidefiniteness (`Matrix.PosSemidef`) of `hodgeLaplacian₂`. -/
theorem posSemidef_hodgeLaplacian₂ [Fintype V₁] [Finite V₂] (B₂ : Matrix V₁ V₂ ℝ) :
    (hodgeLaplacian₂ B₂).PosSemidef := by
  simpa [hodgeLaplacian₂_def] using Matrix.posSemidef_conjTranspose_mul_self B₂
/-- All eigenvalues of `hodgeLaplacian₁ B₁ B₂` are nonnegative. -/
theorem eigenvalues_hodgeLaplacian₁_nonneg [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) (i : V₁) :
    0 ≤ (isHermitian_hodgeLaplacian₁ B₁ B₂).eigenvalues i :=
  (posSemidef_hodgeLaplacian₁ B₁ B₂).eigenvalues_nonneg i

/-- Hodge orthogonality `L₁^{up} * L₁^{down} = 0` when `B₁ * B₂ = 0`. -/
theorem hodgeLaplacian₁Up_mul_hodgeLaplacian₁Down [Fintype V₀] [Fintype V₁] [Fintype V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    hodgeLaplacian₁Up B₂ * hodgeLaplacian₁Down B₁ = 0 := by
  have hT : B₂ᵀ * B₁ᵀ = 0 := by rw [← Matrix.transpose_mul, hcomp, Matrix.transpose_zero]
  calc hodgeLaplacian₁Up B₂ * hodgeLaplacian₁Down B₁ = (B₂ * B₂ᵀ) * (B₁ᵀ * B₁) := rfl
    _ = B₂ * (B₂ᵀ * B₁ᵀ) * B₁ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hT, Matrix.mul_zero, Matrix.zero_mul]
/-- Hodge orthogonality `L₁^{down} * L₁^{up} = 0` when `B₁ * B₂ = 0`. -/
theorem hodgeLaplacian₁Down_mul_hodgeLaplacian₁Up [Fintype V₀] [Fintype V₁] [Fintype V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    hodgeLaplacian₁Down B₁ * hodgeLaplacian₁Up B₂ = 0 := by
  calc hodgeLaplacian₁Down B₁ * hodgeLaplacian₁Up B₂ = (B₁ᵀ * B₁) * (B₂ * B₂ᵀ) := rfl
    _ = B₁ᵀ * (B₁ * B₂) * B₂ᵀ := by simp only [Matrix.mul_assoc]
    _ = 0 := by rw [hcomp, Matrix.mul_zero, Matrix.zero_mul]
/-- Combined Hodge orthogonality `L₁^{up} * L₁^{down} = 0 ∧ L₁^{down} * L₁^{up} = 0`. -/
theorem hodgeLaplacian₁_orthog [Fintype V₀] [Fintype V₁] [Fintype V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    hodgeLaplacian₁Up B₂ * hodgeLaplacian₁Down B₁ = 0 ∧
      hodgeLaplacian₁Down B₁ * hodgeLaplacian₁Up B₂ = 0 :=
  ⟨hodgeLaplacian₁Up_mul_hodgeLaplacian₁Down hcomp,
    hodgeLaplacian₁Down_mul_hodgeLaplacian₁Up hcomp⟩

/-- Transfer of a nonzero eigenvector from `B * Bᵀ` to `Bᵀ * B` via `v ↦ Bᵀ *ᵥ v`. -/
theorem eigenvector_transpose_mul_self_of_mul_transpose_self {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) {v : m → ℝ} (hv0 : v ≠ 0)
    (hv : (B * Bᵀ) *ᵥ v = μ • v) :
    Bᵀ *ᵥ v ≠ 0 ∧ (Bᵀ * B) *ᵥ (Bᵀ *ᵥ v) = μ • (Bᵀ *ᵥ v) := by
  refine ⟨fun hzero ↦ hv0 ?_, ?_⟩
  · have h1 : B *ᵥ (Bᵀ *ᵥ v) = 0 := by rw [hzero, Matrix.mulVec_zero]
    rw [Matrix.mulVec_mulVec, hv] at h1
    exact (smul_eq_zero.mp h1).resolve_left hμ
  · rw [Matrix.mulVec_mulVec, Matrix.mul_assoc Bᵀ B Bᵀ, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_smul]
/-- Transfer of a nonzero eigenvector from `Bᵀ * B` to `B * Bᵀ` via `u ↦ B *ᵥ u`. -/
theorem eigenvector_mul_transpose_self_of_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) {u : n → ℝ} (hu0 : u ≠ 0)
    (hu : (Bᵀ * B) *ᵥ u = μ • u) :
    B *ᵥ u ≠ 0 ∧ (B * Bᵀ) *ᵥ (B *ᵥ u) = μ • (B *ᵥ u) := by
  simpa only [Matrix.transpose_transpose] using
    eigenvector_transpose_mul_self_of_mul_transpose_self Bᵀ hμ hu0
      (by simpa only [Matrix.transpose_transpose] using hu)
/-- Nonzero spectral duality: for `B : Matrix m n ℝ` and `μ ≠ 0`, `μ` is an eigenvalue of
`B * Bᵀ` if and only if `μ` is an eigenvalue of `Bᵀ * B`. -/
theorem eigenvalue_mul_transpose_self_iff_transpose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (B : Matrix m n ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ v ≠ 0, (B * Bᵀ) *ᵥ v = μ • v) ↔ ∃ u ≠ 0, (Bᵀ * B) *ᵥ u = μ • u := by
  refine ⟨fun ⟨v, hv0, hv⟩ ↦ ?_, fun ⟨u, hu0, hu⟩ ↦ ?_⟩
  · obtain ⟨h1, h2⟩ := eigenvector_transpose_mul_self_of_mul_transpose_self B hμ hv0 hv
    exact ⟨Bᵀ *ᵥ v, h1, h2⟩
  · obtain ⟨h1, h2⟩ := eigenvector_mul_transpose_self_of_transpose_mul_self B hμ hu0 hu
    exact ⟨B *ᵥ u, h1, h2⟩
/-- Repaired spectral duality (`L₀` vs `L₁^{down}`): for `μ ≠ 0`, `μ` is an eigenvalue of `L₀` if
and only if `μ` is an eigenvalue of `L₁^{down}`. -/
theorem eigenvalue_hodgeLaplacian₀_iff_hodgeLaplacian₁Down [Fintype V₀] [Fintype V₁]
    (B₁ : Matrix V₀ V₁ ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ v ≠ 0, hodgeLaplacian₀ B₁ *ᵥ v = μ • v) ↔
      ∃ u ≠ 0, hodgeLaplacian₁Down B₁ *ᵥ u = μ • u :=
  eigenvalue_mul_transpose_self_iff_transpose_mul_self B₁ hμ
/-- Repaired spectral duality (`L₂` vs `L₁^{up}`): for `μ ≠ 0`, `μ` is an eigenvalue of `L₂` if
and only if `μ` is an eigenvalue of `L₁^{up}`. -/
theorem eigenvalue_hodgeLaplacian₂_iff_hodgeLaplacian₁Up [Fintype V₁] [Fintype V₂]
    (B₂ : Matrix V₁ V₂ ℝ) {μ : ℝ} (hμ : μ ≠ 0) :
    (∃ v ≠ 0, hodgeLaplacian₂ B₂ *ᵥ v = μ • v) ↔
      ∃ u ≠ 0, hodgeLaplacian₁Up B₂ *ᵥ u = μ • u :=
  (eigenvalue_mul_transpose_self_iff_transpose_mul_self B₂ hμ).symm

end HodgeLaplacians

/-! ### 3. Topological spinor index, `3×3` block operators, and Topological Dirac operator -/

section DiracOperator

variable {V₀ V₁ V₂ : Type*}

/-- Index type `V₀ ⊕ V₁ ⊕ V₂` for topological spinors `X = (x^{(0)}, x^{(1)}, x^{(2)})ᵀ`. -/
abbrev SpinorIdx (V₀ V₁ V₂ : Type*) := V₀ ⊕ V₁ ⊕ V₂
/-- Packs three topological signals `(x₀, x₁, x₂)` into a spinor on `SpinorIdx V₀ V₁ V₂`. -/
def spinorVec (x₀ : V₀ → ℝ) (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) : SpinorIdx V₀ V₁ V₂ → ℝ :=
  Sum.elim x₀ (Sum.elim x₁ x₂)
/-- Definitional equation for `spinorVec`. -/
theorem spinorVec_def (x₀ : V₀ → ℝ) (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) :
    spinorVec x₀ x₁ x₂ = Sum.elim x₀ (Sum.elim x₁ x₂) := rfl
@[simp, grind =] theorem spinorVec_inl (x₀ : V₀ → ℝ) (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) (i : V₀) :
    spinorVec x₀ x₁ x₂ (Sum.inl i) = x₀ i := rfl
@[simp, grind =] theorem spinorVec_inr_inl (x₀ : V₀ → ℝ) (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) (i : V₁) :
    spinorVec x₀ x₁ x₂ (Sum.inr (Sum.inl i)) = x₁ i := rfl
@[simp, grind =] theorem spinorVec_inr_inr (x₀ : V₀ → ℝ) (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) (i : V₂) :
    spinorVec x₀ x₁ x₂ (Sum.inr (Sum.inr i)) = x₂ i := rfl
/-- Zero spinor decomposition. -/
@[simp] theorem spinorVec_zero : spinorVec (0 : V₀ → ℝ) (0 : V₁ → ℝ) (0 : V₂ → ℝ) = 0 := by
  ext (i | i | i) <;> rfl
/-- Addition of block spinors. -/
@[simp] theorem spinorVec_add (x₀ y₀ : V₀ → ℝ) (x₁ y₁ : V₁ → ℝ) (x₂ y₂ : V₂ → ℝ) :
    spinorVec x₀ x₁ x₂ + spinorVec y₀ y₁ y₂ = spinorVec (x₀ + y₀) (x₁ + y₁) (x₂ + y₂) := by
  ext (i | i | i) <;> rfl
/-- Scalar multiplication of block spinors. -/
@[simp] theorem spinorVec_smul (c : ℝ) (x₀ : V₀ → ℝ) (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) :
    c • spinorVec x₀ x₁ x₂ = spinorVec (c • x₀) (c • x₁) (c • x₂) := by
  ext (i | i | i) <;> rfl
/-- Every spinor decomposes into its `0`-, `1`-, and `2`-cell components. -/
theorem eq_spinorVec (x : SpinorIdx V₀ V₁ V₂ → ℝ) :
    x = spinorVec (fun i ↦ x (Sum.inl i)) (fun i ↦ x (Sum.inr (Sum.inl i)))
      (fun i ↦ x (Sum.inr (Sum.inr i))) := by
  ext (i | i | i) <;> rfl
/-- Dot product of block spinors splits as the sum of block dot products. -/
@[simp]
theorem spinorVec_dotProduct [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (x₀ y₀ : V₀ → ℝ) (x₁ y₁ : V₁ → ℝ) (x₂ y₂ : V₂ → ℝ) :
    dotProduct (spinorVec x₀ x₁ x₂) (spinorVec y₀ y₁ y₂) =
      dotProduct x₀ y₀ + dotProduct x₁ y₁ + dotProduct x₂ y₂ := by
  simp only [spinorVec_def, Matrix.dotProduct_block, Function.comp_def, Sum.elim_inl,
    Sum.elim_inr, add_assoc]
/-- Constructs a `3×3` block matrix on `SpinorIdx V₀ V₁ V₂` via `Matrix.fromBlocks`. -/
def spinorFromBlocks (A₀₀ : Matrix V₀ V₀ ℝ) (A₀₁ : Matrix V₀ V₁ ℝ) (A₀₂ : Matrix V₀ V₂ ℝ)
    (A₁₀ : Matrix V₁ V₀ ℝ) (A₁₁ : Matrix V₁ V₁ ℝ) (A₁₂ : Matrix V₁ V₂ ℝ)
    (A₂₀ : Matrix V₂ V₀ ℝ) (A₂₁ : Matrix V₂ V₁ ℝ) (A₂₂ : Matrix V₂ V₂ ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  Matrix.fromBlocks A₀₀
    (Matrix.of fun i j ↦ Sum.elim (A₀₁ i) (A₀₂ i) j)
    (Matrix.of fun i j ↦ Sum.elim (fun k ↦ A₁₀ k j) (fun k ↦ A₂₀ k j) i)
    (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂)
/-- Definitional equation for `spinorFromBlocks`. -/
theorem spinorFromBlocks_def (A₀₀ : Matrix V₀ V₀ ℝ) (A₀₁ : Matrix V₀ V₁ ℝ) (A₀₂ : Matrix V₀ V₂ ℝ)
    (A₁₀ : Matrix V₁ V₀ ℝ) (A₁₁ : Matrix V₁ V₁ ℝ) (A₁₂ : Matrix V₁ V₂ ℝ)
    (A₂₀ : Matrix V₂ V₀ ℝ) (A₂₁ : Matrix V₂ V₁ ℝ) (A₂₂ : Matrix V₂ V₂ ℝ) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ =
      Matrix.fromBlocks A₀₀
        (Matrix.of fun i j ↦ Sum.elim (A₀₁ i) (A₀₂ i) j)
        (Matrix.of fun i j ↦ Sum.elim (fun k ↦ A₁₀ k j) (fun k ↦ A₂₀ k j) i)
        (Matrix.fromBlocks A₁₁ A₁₂ A₂₁ A₂₂) := rfl

section SpinorBlocks

variable (A₀₀ : Matrix V₀ V₀ ℝ) (A₀₁ : Matrix V₀ V₁ ℝ) (A₀₂ : Matrix V₀ V₂ ℝ)
  (A₁₀ : Matrix V₁ V₀ ℝ) (A₁₁ : Matrix V₁ V₁ ℝ) (A₁₂ : Matrix V₁ V₂ ℝ)
  (A₂₀ : Matrix V₂ V₀ ℝ) (A₂₁ : Matrix V₂ V₁ ℝ) (A₂₂ : Matrix V₂ V₂ ℝ)

@[simp] theorem spinorFromBlocks_apply₀₀ (i j : V₀) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ (Sum.inl i) (Sum.inl j) =
      A₀₀ i j := rfl
@[simp] theorem spinorFromBlocks_apply₀₁ (i : V₀) (j : V₁) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ (Sum.inl i) (Sum.inr (Sum.inl j)) =
      A₀₁ i j := rfl
@[simp] theorem spinorFromBlocks_apply₀₂ (i : V₀) (j : V₂) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ (Sum.inl i) (Sum.inr (Sum.inr j)) =
      A₀₂ i j := rfl
@[simp] theorem spinorFromBlocks_apply₁₀ (i : V₁) (j : V₀) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ (Sum.inr (Sum.inl i)) (Sum.inl j) =
      A₁₀ i j := rfl
@[simp] theorem spinorFromBlocks_apply₁₁ (i j : V₁) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂
      (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inl j)) = A₁₁ i j := rfl
@[simp] theorem spinorFromBlocks_apply₁₂ (i : V₁) (j : V₂) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂
      (Sum.inr (Sum.inl i)) (Sum.inr (Sum.inr j)) = A₁₂ i j := rfl
@[simp] theorem spinorFromBlocks_apply₂₀ (i : V₂) (j : V₀) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ (Sum.inr (Sum.inr i)) (Sum.inl j) =
      A₂₀ i j := rfl
@[simp] theorem spinorFromBlocks_apply₂₁ (i : V₂) (j : V₁) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂
      (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inl j)) = A₂₁ i j := rfl
@[simp] theorem spinorFromBlocks_apply₂₂ (i j : V₂) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂
      (Sum.inr (Sum.inr i)) (Sum.inr (Sum.inr j)) = A₂₂ i j := rfl
/-- Negation of a `3×3` block matrix. -/
theorem spinorFromBlocks_neg :
    -(spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂) =
      spinorFromBlocks (-A₀₀) (-A₀₁) (-A₀₂) (-A₁₀) (-A₁₁) (-A₁₂) (-A₂₀) (-A₂₁) (-A₂₂) := by
  ext (i | i | i) (j | j | j) <;> rfl
/-- Transpose of a `3×3` block matrix. -/
theorem spinorFromBlocks_transpose :
    (spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂)ᵀ =
      spinorFromBlocks A₀₀ᵀ A₁₀ᵀ A₂₀ᵀ A₀₁ᵀ A₁₁ᵀ A₂₁ᵀ A₀₂ᵀ A₁₂ᵀ A₂₂ᵀ := by
  ext (i | i | i) (j | j | j) <;> rfl

/-- Action of a `3×3` block matrix on a block spinor vector. -/
theorem spinorFromBlocks_mulVec [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (x₀ : V₀ → ℝ) (x₁ : V₁ → ℝ) (x₂ : V₂ → ℝ) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ *ᵥ spinorVec x₀ x₁ x₂ =
      spinorVec (A₀₀ *ᵥ x₀ + A₀₁ *ᵥ x₁ + A₀₂ *ᵥ x₂)
        (A₁₀ *ᵥ x₀ + A₁₁ *ᵥ x₁ + A₁₂ *ᵥ x₂) (A₂₀ *ᵥ x₀ + A₂₁ *ᵥ x₁ + A₂₂ *ᵥ x₂) := by
  ext (i | i | i) <;> simp [Matrix.mulVec, dotProduct, add_assoc]

end SpinorBlocks

/-- Zero `3×3` block matrix. -/
@[simp]
theorem spinorFromBlocks_zero :
    spinorFromBlocks (0 : Matrix V₀ V₀ ℝ) 0 0 (0 : Matrix V₁ V₀ ℝ) 0 0
      (0 : Matrix V₂ V₀ ℝ) 0 0 = 0 := by
  ext (i | i | i) (j | j | j) <;> rfl

/-- Identity `3×3` block matrix. -/
@[simp]
theorem spinorFromBlocks_one [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] :
    spinorFromBlocks (1 : Matrix V₀ V₀ ℝ) 0 0 0 (1 : Matrix V₁ V₁ ℝ) 0 0 0
      (1 : Matrix V₂ V₂ ℝ) = 1 := by
  ext (i | i | i) (j | j | j) <;> simp [Matrix.one_apply]

/-- Sum of `3×3` block matrices. -/
theorem spinorFromBlocks_add (A₀₀ B₀₀ : Matrix V₀ V₀ ℝ) (A₀₁ B₀₁ : Matrix V₀ V₁ ℝ)
    (A₀₂ B₀₂ : Matrix V₀ V₂ ℝ) (A₁₀ B₁₀ : Matrix V₁ V₀ ℝ) (A₁₁ B₁₁ : Matrix V₁ V₁ ℝ)
    (A₁₂ B₁₂ : Matrix V₁ V₂ ℝ) (A₂₀ B₂₀ : Matrix V₂ V₀ ℝ) (A₂₁ B₂₁ : Matrix V₂ V₁ ℝ)
    (A₂₂ B₂₂ : Matrix V₂ V₂ ℝ) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ +
        spinorFromBlocks B₀₀ B₀₁ B₀₂ B₁₀ B₁₁ B₁₂ B₂₀ B₂₁ B₂₂ =
      spinorFromBlocks (A₀₀ + B₀₀) (A₀₁ + B₀₁) (A₀₂ + B₀₂) (A₁₀ + B₁₀) (A₁₁ + B₁₁)
        (A₁₂ + B₁₂) (A₂₀ + B₂₀) (A₂₁ + B₂₁) (A₂₂ + B₂₂) := by
  ext (i | i | i) (j | j | j) <;> rfl

/-- Product of `3×3` block matrices. -/
theorem spinorFromBlocks_mul [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (A₀₀ B₀₀ : Matrix V₀ V₀ ℝ) (A₀₁ B₀₁ : Matrix V₀ V₁ ℝ) (A₀₂ B₀₂ : Matrix V₀ V₂ ℝ)
    (A₁₀ B₁₀ : Matrix V₁ V₀ ℝ) (A₁₁ B₁₁ : Matrix V₁ V₁ ℝ) (A₁₂ B₁₂ : Matrix V₁ V₂ ℝ)
    (A₂₀ B₂₀ : Matrix V₂ V₀ ℝ) (A₂₁ B₂₁ : Matrix V₂ V₁ ℝ) (A₂₂ B₂₂ : Matrix V₂ V₂ ℝ) :
    spinorFromBlocks A₀₀ A₀₁ A₀₂ A₁₀ A₁₁ A₁₂ A₂₀ A₂₁ A₂₂ *
        spinorFromBlocks B₀₀ B₀₁ B₀₂ B₁₀ B₁₁ B₁₂ B₂₀ B₂₁ B₂₂ =
      spinorFromBlocks
        (A₀₀ * B₀₀ + A₀₁ * B₁₀ + A₀₂ * B₂₀) (A₀₀ * B₀₁ + A₀₁ * B₁₁ + A₀₂ * B₂₁)
        (A₀₀ * B₀₂ + A₀₁ * B₁₂ + A₀₂ * B₂₂) (A₁₀ * B₀₀ + A₁₁ * B₁₀ + A₁₂ * B₂₀)
        (A₁₀ * B₀₁ + A₁₁ * B₁₁ + A₁₂ * B₂₁) (A₁₀ * B₀₂ + A₁₁ * B₁₂ + A₁₂ * B₂₂)
        (A₂₀ * B₀₀ + A₂₁ * B₁₀ + A₂₂ * B₂₀) (A₂₀ * B₀₁ + A₂₁ * B₁₁ + A₂₂ * B₂₁)
        (A₂₀ * B₀₂ + A₂₁ * B₁₂ + A₂₂ * B₂₂) := by
  ext (i | i | i) (j | j | j) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, add_assoc]

/-- First Dirac component `D_{[1]}` acting between `0`-cells and `1`-cells. -/
def diracOne (B₁ : Matrix V₀ V₁ ℝ) : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  spinorFromBlocks 0 B₁ 0 B₁ᵀ 0 0 0 0 0
/-- Definitional equation for `diracOne`. -/
theorem diracOne_def (B₁ : Matrix V₀ V₁ ℝ) :
    diracOne (V₂ := V₂) B₁ = spinorFromBlocks 0 B₁ 0 B₁ᵀ 0 0 0 0 0 := rfl
/-- Second Dirac component `D_{[2]}` acting between `1`-cells and `2`-cells. -/
def diracTwo (B₂ : Matrix V₁ V₂ ℝ) : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  spinorFromBlocks 0 0 0 0 0 B₂ 0 B₂ᵀ 0
/-- Definitional equation for `diracTwo`. -/
theorem diracTwo_def (B₂ : Matrix V₁ V₂ ℝ) :
    diracTwo (V₀ := V₀) B₂ = spinorFromBlocks 0 0 0 0 0 B₂ 0 B₂ᵀ 0 := rfl
/-- Topological Dirac operator `D = D_{[1]} + D_{[2]}` on a `2`-dimensional complex. -/
def diracOp (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  diracOne B₁ + diracTwo B₂
/-- Definitional equation for `diracOp`. -/
theorem diracOp_def (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    diracOp B₁ B₂ = diracOne B₁ + diracTwo B₂ := rfl
/-- Block form of `diracOp B₁ B₂`. -/
theorem diracOp_eq_spinorFromBlocks (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    diracOp B₁ B₂ = spinorFromBlocks 0 B₁ 0 B₁ᵀ 0 B₂ 0 B₂ᵀ 0 := by
  rw [diracOp_def, diracOne_def, diracTwo_def, spinorFromBlocks_add]; simp
/-- Grading operator `diag(I₀, -I₁, I₂)` on topological spinors. -/
def diracGrading [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] :
    Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  spinorFromBlocks 1 0 0 0 (-1) 0 0 0 1
/-- Definitional equation for `diracGrading`. -/
theorem diracGrading_def [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] :
    (diracGrading : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) =
      spinorFromBlocks 1 0 0 0 (-1) 0 0 0 1 := rfl
/-- First block-diagonal Hodge Laplacian `ℒ_{[1]} = diag(L₀, L₁^{down}, 0)`. -/
def diracLaplacianOne [Fintype V₀] [Fintype V₁] (B₁ : Matrix V₀ V₁ ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  spinorFromBlocks (hodgeLaplacian₀ B₁) 0 0 0 (hodgeLaplacian₁Down B₁) 0 0 0 0
/-- Definitional equation for `diracLaplacianOne`. -/
theorem diracLaplacianOne_def [Fintype V₀] [Fintype V₁] (B₁ : Matrix V₀ V₁ ℝ) :
    diracLaplacianOne (V₂ := V₂) B₁ =
      spinorFromBlocks (hodgeLaplacian₀ B₁) 0 0 0 (hodgeLaplacian₁Down B₁) 0 0 0 0 := rfl
/-- Second block-diagonal Hodge Laplacian `ℒ_{[2]} = diag(0, L₁^{up}, L₂)`. -/
def diracLaplacianTwo [Fintype V₁] [Fintype V₂] (B₂ : Matrix V₁ V₂ ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  spinorFromBlocks 0 0 0 0 (hodgeLaplacian₁Up B₂) 0 0 0 (hodgeLaplacian₂ B₂)
/-- Definitional equation for `diracLaplacianTwo`. -/
theorem diracLaplacianTwo_def [Fintype V₁] [Fintype V₂] (B₂ : Matrix V₁ V₂ ℝ) :
    diracLaplacianTwo (V₀ := V₀) B₂ =
      spinorFromBlocks 0 0 0 0 (hodgeLaplacian₁Up B₂) 0 0 0 (hodgeLaplacian₂ B₂) := rfl
/-- Total block-diagonal Hodge Laplacian `ℒ = ℒ_{[1]} + ℒ_{[2]} = diag(L₀, L₁, L₂)`. -/
def diracLaplacian [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  diracLaplacianOne B₁ + diracLaplacianTwo B₂
/-- Definitional equation for `diracLaplacian`. -/
theorem diracLaplacian_def [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    diracLaplacian B₁ B₂ = diracLaplacianOne B₁ + diracLaplacianTwo B₂ := rfl
/-- Block form of `diracLaplacian B₁ B₂`. -/
theorem diracLaplacian_eq_spinorFromBlocks [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    diracLaplacian B₁ B₂ = spinorFromBlocks (hodgeLaplacian₀ B₁) 0 0 0
      (hodgeLaplacian₁ B₁ B₂) 0 0 0 (hodgeLaplacian₂ B₂) := by
  rw [diracLaplacian_def, diracLaplacianOne_def, diracLaplacianTwo_def, spinorFromBlocks_add]
  simp [hodgeLaplacian₁_def, add_comm]

/-- Symmetry of `diracOne`. -/
theorem isSymm_diracOne (B₁ : Matrix V₀ V₁ ℝ) : (diracOne (V₂ := V₂) B₁).IsSymm := by
  rw [Matrix.IsSymm, diracOne_def, spinorFromBlocks_transpose]; simp
/-- Symmetry of `diracTwo`. -/
theorem isSymm_diracTwo (B₂ : Matrix V₁ V₂ ℝ) : (diracTwo (V₀ := V₀) B₂).IsSymm := by
  rw [Matrix.IsSymm, diracTwo_def, spinorFromBlocks_transpose]; simp
/-- Symmetry of `diracOp`. -/
theorem isSymm_diracOp (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) : (diracOp B₁ B₂).IsSymm :=
  (isSymm_diracOne B₁).add (isSymm_diracTwo B₂)
/-- Hermitian property of `diracOp`. -/
theorem isHermitian_diracOp (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    (diracOp B₁ B₂).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (isSymm_diracOp B₁ B₂)
/-- Symmetry of `diracLaplacianOne`. -/
theorem isSymm_diracLaplacianOne [Fintype V₀] [Fintype V₁] (B₁ : Matrix V₀ V₁ ℝ) :
    (diracLaplacianOne (V₂ := V₂) B₁).IsSymm := by
  rw [Matrix.IsSymm, diracLaplacianOne_def, spinorFromBlocks_transpose]
  simp [(isSymm_hodgeLaplacian₀ B₁).eq, (isSymm_hodgeLaplacian₁Down B₁).eq]
/-- Symmetry of `diracLaplacianTwo`. -/
theorem isSymm_diracLaplacianTwo [Fintype V₁] [Fintype V₂] (B₂ : Matrix V₁ V₂ ℝ) :
    (diracLaplacianTwo (V₀ := V₀) B₂).IsSymm := by
  rw [Matrix.IsSymm, diracLaplacianTwo_def, spinorFromBlocks_transpose]
  simp [(isSymm_hodgeLaplacian₁Up B₂).eq, (isSymm_hodgeLaplacian₂ B₂).eq]
/-- Symmetry of `diracLaplacian`. -/
theorem isSymm_diracLaplacian [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) : (diracLaplacian B₁ B₂).IsSymm :=
  (isSymm_diracLaplacianOne B₁).add (isSymm_diracLaplacianTwo B₂)

/-- `D_{[1]} * D_{[1]} = ℒ_{[1]}`. -/
@[simp]
theorem diracOne_mul_diracOne [Fintype V₀] [Fintype V₁] [Fintype V₂] (B₁ : Matrix V₀ V₁ ℝ) :
    diracOne (V₂ := V₂) B₁ * diracOne (V₂ := V₂) B₁ = diracLaplacianOne (V₂ := V₂) B₁ := by
  rw [diracOne_def, diracLaplacianOne_def, spinorFromBlocks_mul]
  simp [hodgeLaplacian₀_def, hodgeLaplacian₁Down_def]
/-- `D_{[1]} ^ 2 = ℒ_{[1]}`. -/
@[simp]
theorem diracOne_sq [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] (B₁ : Matrix V₀ V₁ ℝ) :
    (diracOne (V₂ := V₂) B₁) ^ 2 = diracLaplacianOne (V₂ := V₂) B₁ := by
  rw [pow_two, diracOne_mul_diracOne]
/-- `D_{[2]} * D_{[2]} = ℒ_{[2]}`. -/
@[simp]
theorem diracTwo_mul_diracTwo [Fintype V₀] [Fintype V₁] [Fintype V₂] (B₂ : Matrix V₁ V₂ ℝ) :
    diracTwo (V₀ := V₀) B₂ * diracTwo (V₀ := V₀) B₂ = diracLaplacianTwo (V₀ := V₀) B₂ := by
  rw [diracTwo_def, diracLaplacianTwo_def, spinorFromBlocks_mul]
  simp [hodgeLaplacian₁Up_def, hodgeLaplacian₂_def]
/-- `D_{[2]} ^ 2 = ℒ_{[2]}`. -/
@[simp]
theorem diracTwo_sq [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] (B₂ : Matrix V₁ V₂ ℝ) :
    (diracTwo (V₀ := V₀) B₂) ^ 2 = diracLaplacianTwo (V₀ := V₀) B₂ := by
  rw [pow_two, diracTwo_mul_diracTwo]
/-- Cross product `D_{[1]} * D_{[2]} = 0` when `B₁ * B₂ = 0`. -/
theorem diracOne_mul_diracTwo [Fintype V₀] [Fintype V₁] [Fintype V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    diracOne B₁ * diracTwo B₂ = 0 := by
  rw [diracOne_def, diracTwo_def, spinorFromBlocks_mul]; simp [hcomp]
/-- Cross product `D_{[2]} * D_{[1]} = 0` when `B₁ * B₂ = 0`. -/
theorem diracTwo_mul_diracOne [Fintype V₀] [Fintype V₁] [Fintype V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    diracTwo B₂ * diracOne B₁ = 0 := by
  have hT : B₂ᵀ * B₁ᵀ = 0 := by rw [← Matrix.transpose_mul, hcomp, Matrix.transpose_zero]
  rw [diracTwo_def, diracOne_def, spinorFromBlocks_mul]; simp [hT]
/-- `diracOp * diracOp = diracLaplacian` when `B₁ * B₂ = 0`. -/
theorem diracOp_mul_diracOp [Fintype V₀] [Fintype V₁] [Fintype V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    diracOp B₁ B₂ * diracOp B₁ B₂ = diracLaplacian B₁ B₂ := by
  rw [diracOp_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    diracOne_mul_diracOne, diracTwo_mul_diracTwo, diracOne_mul_diracTwo hcomp,
    diracTwo_mul_diracOne hcomp, add_zero, zero_add, diracLaplacian_def]
/-- Dirac operator squares to the block Hodge Laplacian: `D ^ 2 = ℒ` when `B₁ * B₂ = 0`. -/
theorem diracOp_sq [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    (diracOp B₁ B₂) ^ 2 = diracLaplacian B₁ B₂ := by
  rw [pow_two, diracOp_mul_diracOp hcomp]

/-- Grading involution `Γ * Γ = 1`. -/
@[simp]
theorem diracGrading_mul_diracGrading [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] :
    (diracGrading : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) * diracGrading = 1 := by
  rw [diracGrading_def, spinorFromBlocks_mul]; simp

/-- Grading involution `Γ ^ 2 = 1`. -/
@[simp]
theorem diracGrading_sq [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] :
    (diracGrading : Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ) ^ 2 = 1 := by
  rw [pow_two, diracGrading_mul_diracGrading]

/-- Chiral conjugation of `D_{[1]}`: `Γ * D_{[1]} * Γ = -D_{[1]}`. -/
@[simp]
theorem diracGrading_mul_diracOne_mul_diracGrading [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] (B₁ : Matrix V₀ V₁ ℝ) :
    diracGrading * diracOne (V₂ := V₂) B₁ * diracGrading = -diracOne (V₂ := V₂) B₁ := by
  rw [diracGrading_def, diracOne_def, spinorFromBlocks_mul, spinorFromBlocks_mul,
    spinorFromBlocks_neg]
  simp

/-- Chiral conjugation of `D_{[2]}`: `Γ * D_{[2]} * Γ = -D_{[2]}`. -/
@[simp]
theorem diracGrading_mul_diracTwo_mul_diracGrading [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂] (B₂ : Matrix V₁ V₂ ℝ) :
    diracGrading * diracTwo (V₀ := V₀) B₂ * diracGrading = -diracTwo (V₀ := V₀) B₂ := by
  rw [diracGrading_def, diracTwo_def, spinorFromBlocks_mul, spinorFromBlocks_mul,
    spinorFromBlocks_neg]
  simp

/-- Chiral conjugation of the Topological Dirac operator: `Γ * D * Γ = -D`. -/
@[simp]
theorem diracGrading_mul_diracOp_mul_diracGrading [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    diracGrading * diracOp B₁ B₂ * diracGrading = -diracOp B₁ B₂ := by
  rw [diracOp_def, Matrix.mul_add, Matrix.add_mul, diracGrading_mul_diracOne_mul_diracGrading,
    diracGrading_mul_diracTwo_mul_diracGrading, neg_add]

/-- Anticommutation `D * Γ = -(Γ * D)`. -/
theorem diracOp_mul_diracGrading [Fintype V₀] [Fintype V₁] [Fintype V₂]
    [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    diracOp B₁ B₂ * diracGrading = -(diracGrading * diracOp B₁ B₂) := by
  calc diracOp B₁ B₂ * diracGrading
      = (diracGrading * diracGrading) * (diracOp B₁ B₂ * diracGrading) := by
          rw [diracGrading_mul_diracGrading, Matrix.one_mul]
    _ = diracGrading * (diracGrading * diracOp B₁ B₂ * diracGrading) := by
          simp only [Matrix.mul_assoc]
    _ = diracGrading * (-diracOp B₁ B₂) := by rw [diracGrading_mul_diracOp_mul_diracGrading]
    _ = -(diracGrading * diracOp B₁ B₂) := Matrix.mul_neg _ _

/-- Quadratic form identity `(D *ᵥ x) ⬝ᵥ (D *ᵥ x) = x ⬝ᵥ (ℒ *ᵥ x)` when `B₁ * B₂ = 0`. -/
theorem dotProduct_diracOp_self_eq_laplacian [Fintype V₀] [Fintype V₁] [Fintype V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (x : SpinorIdx V₀ V₁ V₂ → ℝ) :
    dotProduct (diracOp B₁ B₂ *ᵥ x) (diracOp B₁ B₂ *ᵥ x) =
      dotProduct x (diracLaplacian B₁ B₂ *ᵥ x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, (isSymm_diracOp B₁ B₂).eq,
    dotProduct_comm, Matrix.mulVec_mulVec, diracOp_mul_diracOp hcomp]

/-- Harmonic spinors agree for `D` and `ℒ`: `D *ᵥ x = 0 ↔ ℒ *ᵥ x = 0`. -/
theorem diracOp_mulVec_eq_zero_iff_laplacian [Fintype V₀] [Fintype V₁] [Fintype V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0)
    (x : SpinorIdx V₀ V₁ V₂ → ℝ) :
    diracOp B₁ B₂ *ᵥ x = 0 ↔ diracLaplacian B₁ B₂ *ᵥ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rw [← diracOp_mul_diracOp hcomp, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
  · have hdot : dotProduct (diracOp B₁ B₂ *ᵥ x) (diracOp B₁ B₂ *ᵥ x) = 0 := by
      rw [dotProduct_diracOp_self_eq_laplacian hcomp, hx, dotProduct_zero]
    exact dotProduct_self_eq_zero.mp hdot

/-- Chiral symmetry of the spectrum of `D`: `μ` is an eigenvalue of `D` iff `-μ` is. -/
theorem eigenvalue_diracOp_iff_neg [Fintype V₀] [Fintype V₁] [Fintype V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) (μ : ℝ) :
    (∃ x ≠ 0, diracOp B₁ B₂ *ᵥ x = μ • x) ↔ ∃ y ≠ 0, diracOp B₁ B₂ *ᵥ y = (-μ) • y := by
  classical
  have forward : ∀ (ν : ℝ) (x : SpinorIdx V₀ V₁ V₂ → ℝ), x ≠ 0 →
      diracOp B₁ B₂ *ᵥ x = ν • x →
      diracGrading *ᵥ x ≠ 0 ∧
        diracOp B₁ B₂ *ᵥ (diracGrading *ᵥ x) = (-ν) • (diracGrading *ᵥ x) := by
    intro ν x hx0 hx
    refine ⟨fun hzero ↦ hx0 ?_, ?_⟩
    · have h1 : diracGrading *ᵥ (diracGrading *ᵥ x) = 0 := by rw [hzero, Matrix.mulVec_zero]
      rwa [Matrix.mulVec_mulVec, diracGrading_mul_diracGrading, Matrix.one_mulVec] at h1
    · rw [Matrix.mulVec_mulVec, diracOp_mul_diracGrading, Matrix.neg_mulVec,
        ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul, neg_smul]
  refine ⟨fun ⟨x, hx0, hx⟩ ↦ ⟨diracGrading *ᵥ x, forward μ x hx0 hx⟩, fun ⟨y, hy0, hy⟩ ↦ ?_⟩
  have h := forward (-μ) y hy0 hy
  rw [neg_neg] at h
  exact ⟨diracGrading *ᵥ y, h⟩

/-- Dirac spectral squaring: when `B₁ * B₂ = 0`, `μ : ℝ` is an eigenvalue of `D` if and only if
`μ ^ 2` is an eigenvalue of `ℒ = D ^ 2`. -/
theorem eigenvalue_diracOp_iff_laplacian_sq [Fintype V₀] [Fintype V₁] [Fintype V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) (μ : ℝ) :
    (∃ x ≠ 0, diracOp B₁ B₂ *ᵥ x = μ • x) ↔ ∃ x ≠ 0, diracLaplacian B₁ B₂ *ᵥ x = μ ^ 2 • x := by
  refine ⟨?_, ?_⟩
  · rintro ⟨x, hx0, hx⟩
    refine ⟨x, hx0, ?_⟩
    rw [← diracOp_mul_diracOp hcomp, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_smul, hx,
      smul_smul, ← pow_two]
  · rintro ⟨x, hx0, hx⟩
    by_cases hμ : μ = 0
    · subst hμ
      rw [zero_pow two_ne_zero, zero_smul] at hx
      exact ⟨x, hx0, by simpa using (diracOp_mulVec_eq_zero_iff_laplacian hcomp x).mpr hx⟩
    · by_cases hsum : diracOp B₁ B₂ *ᵥ x + μ • x = 0
      · have hneg : diracOp B₁ B₂ *ᵥ x = (-μ) • x := by
          rw [eq_neg_of_add_eq_zero_left hsum, neg_smul]
        exact (eigenvalue_diracOp_iff_neg B₁ B₂ μ).mpr ⟨x, hx0, hneg⟩
      · refine ⟨diracOp B₁ B₂ *ᵥ x + μ • x, hsum, ?_⟩
        rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, diracOp_mul_diracOp hcomp, hx,
          Matrix.mulVec_smul, smul_add, smul_smul, ← pow_two, add_comm]

end DiracOperator

/-! ### 4. Symmetric pseudoinverse identities, projectors, and Dirac decomposition -/

section SymmetricPinvAndDecomposition

section SymmetricPinv

variable {m : Type*} [Fintype m]

/-- The Moore–Penrose pseudoinverse of a real symmetric matrix is symmetric. -/
theorem isSymm_pinv {A : Matrix m m ℝ} (hA : A.IsSymm) : A.pinv.IsSymm := by
  rw [← Matrix.isHermitian_iff_isSymm]
  have hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  change A.pinvᴴ = A.pinv
  rw [← Matrix.pinv_conjTranspose, hH.eq]
/-- A real symmetric matrix commutes with its Moore–Penrose pseudoinverse. -/
theorem mul_pinv_eq_pinv_mul_of_isSymm {A : Matrix m m ℝ} (hA : A.IsSymm) :
    A * A.pinv = A.pinv * A := by
  have h1 : (A * A.pinv)ᵀ = A * A.pinv :=
    Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_pinv A)
  rw [← h1, Matrix.transpose_mul, (isSymm_pinv hA).eq, hA.eq]
/-- For a real symmetric matrix, `(A * A) * (A.pinv * A.pinv) = A * A.pinv`. -/
theorem sq_mul_pinv_sq_self_of_isSymm {A : Matrix m m ℝ} (hA : A.IsSymm) :
    (A * A) * (A.pinv * A.pinv) = A * A.pinv := by
  calc (A * A) * (A.pinv * A.pinv)
      = A * (A * A.pinv) * A.pinv := by simp only [Matrix.mul_assoc]
    _ = A * (A.pinv * A) * A.pinv := by rw [mul_pinv_eq_pinv_mul_of_isSymm hA]
    _ = (A * A.pinv * A) * A.pinv := by simp only [Matrix.mul_assoc]
    _ = A * A.pinv := by rw [Matrix.mul_pinv_mul_self]
/-- For a real symmetric matrix, `(A.pinv * A.pinv) * (A * A) = A.pinv * A`. -/
theorem pinv_sq_mul_sq_self_of_isSymm {A : Matrix m m ℝ} (hA : A.IsSymm) :
    (A.pinv * A.pinv) * (A * A) = A.pinv * A := by
  calc (A.pinv * A.pinv) * (A * A)
      = A.pinv * (A.pinv * A) * A := by simp only [Matrix.mul_assoc]
    _ = A.pinv * (A * A.pinv) * A := by rw [mul_pinv_eq_pinv_mul_of_isSymm hA]
    _ = (A.pinv * A * A.pinv) * A := by simp only [Matrix.mul_assoc]
    _ = A.pinv * A := by rw [Matrix.pinv_mul_self_mul_pinv]
/-- For a real symmetric matrix, `(A * A).pinv = A.pinv * A.pinv`. -/
theorem pinv_mul_self_of_isSymm {A : Matrix m m ℝ} (hA : A.IsSymm) :
    (A * A).pinv = A.pinv * A.pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · calc (A * A) * (A.pinv * A.pinv) * (A * A)
        = (A * A.pinv) * (A * A) := by rw [sq_mul_pinv_sq_self_of_isSymm hA]
      _ = (A * A.pinv * A) * A := by simp only [Matrix.mul_assoc]
      _ = A * A := by rw [Matrix.mul_pinv_mul_self]
  · calc (A.pinv * A.pinv) * (A * A) * (A.pinv * A.pinv)
        = (A.pinv * A) * (A.pinv * A.pinv) := by rw [pinv_sq_mul_sq_self_of_isSymm hA]
      _ = (A.pinv * A * A.pinv) * A.pinv := by simp only [Matrix.mul_assoc]
      _ = A.pinv * A.pinv := by rw [Matrix.pinv_mul_self_mul_pinv]
  · rw [sq_mul_pinv_sq_self_of_isSymm hA]; exact Matrix.isHermitian_mul_pinv A
  · rw [pinv_sq_mul_sq_self_of_isSymm hA]; exact Matrix.isHermitian_pinv_mul A
/-- For a real symmetric matrix, `(A ^ 2).pinv = A.pinv ^ 2`. -/
theorem pinv_sq_of_isSymm [DecidableEq m] {A : Matrix m m ℝ} (hA : A.IsSymm) :
    (A ^ 2).pinv = A.pinv ^ 2 := by
  rw [pow_two, pow_two, pinv_mul_self_of_isSymm hA]
/-- For a real symmetric matrix, `(A * A) * (A * A).pinv = A * A.pinv`. -/
theorem mul_self_mul_pinv_of_isSymm {A : Matrix m m ℝ} (hA : A.IsSymm) :
    (A * A) * (A * A).pinv = A * A.pinv := by
  rw [pinv_mul_self_of_isSymm hA, sq_mul_pinv_sq_self_of_isSymm hA]
/-- For a real symmetric matrix, `(A ^ 2) * (A ^ 2).pinv = A * A.pinv`. -/
theorem sq_mul_pinv_sq_of_isSymm [DecidableEq m] {A : Matrix m m ℝ} (hA : A.IsSymm) :
    A ^ 2 * (A ^ 2).pinv = A * A.pinv := by
  rw [pow_two, mul_self_mul_pinv_of_isSymm hA]
/-- Symmetry of the Moore–Penrose projector `A * A.pinv`. -/
theorem isSymm_mul_pinv (A : Matrix m m ℝ) : (A * A.pinv).IsSymm :=
  Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_mul_pinv A)
/-- Idempotence of the Moore–Penrose projector `(A * A.pinv) * (A * A.pinv) = A * A.pinv`. -/
theorem mul_pinv_mul_self_proj (A : Matrix m m ℝ) :
    (A * A.pinv) * (A * A.pinv) = A * A.pinv := by
  calc (A * A.pinv) * (A * A.pinv) = (A * A.pinv * A) * A.pinv := by simp only [Matrix.mul_assoc]
    _ = A * A.pinv := by rw [Matrix.mul_pinv_mul_self]
/-- For a real symmetric matrix `A`, `A *ᵥ x = 0` implies `(A * A.pinv) *ᵥ x = 0`. -/
theorem mul_pinv_mulVec_eq_zero_of_isSymm {A : Matrix m m ℝ} (hA : A.IsSymm) {x : m → ℝ}
    (hx : A *ᵥ x = 0) : (A * A.pinv) *ᵥ x = 0 := by
  rw [mul_pinv_eq_pinv_mul_of_isSymm hA, ← Matrix.mulVec_mulVec, hx, Matrix.mulVec_zero]
/-- `A * A.pinv *ᵥ x` always lies in `LinearMap.range A.mulVecLin`. -/
theorem mul_pinv_mulVec_mem_range (A : Matrix m m ℝ) (x : m → ℝ) :
    (A * A.pinv) *ᵥ x ∈ LinearMap.range A.mulVecLin :=
  ⟨A.pinv *ᵥ x, by simp [Matrix.mulVec_mulVec]⟩

end SymmetricPinv

section ProjectorsAndDecomposition

variable {V₀ V₁ V₂ : Type*} [Fintype V₀] [Fintype V₁] [Fintype V₂]

/-- Dirac projector `P_{[1]} = D_{[1]} * D_{[1]}^+` onto `im(D_{[1]})`. -/
def diracProjectorOne (B₁ : Matrix V₀ V₁ ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  diracOne B₁ * (diracOne B₁).pinv
/-- Definitional equation for `diracProjectorOne`. -/
theorem diracProjectorOne_def (B₁ : Matrix V₀ V₁ ℝ) :
    diracProjectorOne (V₂ := V₂) B₁ = diracOne B₁ * (diracOne B₁).pinv := rfl
/-- Dirac projector `P_{[2]} = D_{[2]} * D_{[2]}^+` onto `im(D_{[2]})`. -/
def diracProjectorTwo (B₂ : Matrix V₁ V₂ ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  diracTwo B₂ * (diracTwo B₂).pinv
/-- Definitional equation for `diracProjectorTwo`. -/
theorem diracProjectorTwo_def (B₂ : Matrix V₁ V₂ ℝ) :
    diracProjectorTwo (V₀ := V₀) B₂ = diracTwo B₂ * (diracTwo B₂).pinv := rfl
/-- Harmonic projector `P_{harm} = I - P_{[1]} - P_{[2]}`. -/
def harmonicProjector [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    Matrix (SpinorIdx V₀ V₁ V₂) (SpinorIdx V₀ V₁ V₂) ℝ :=
  1 - diracProjectorOne B₁ - diracProjectorTwo B₂
/-- Definitional equation for `harmonicProjector`. -/
theorem harmonicProjector_def [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    harmonicProjector B₁ B₂ = 1 - diracProjectorOne B₁ - diracProjectorTwo B₂ := rfl
/-- `P_{[1]} = ℒ_{[1]} * ℒ_{[1]}^+`. -/
theorem diracProjectorOne_eq_laplacianProjector (B₁ : Matrix V₀ V₁ ℝ) :
    diracProjectorOne (V₂ := V₂) B₁ =
      diracLaplacianOne (V₂ := V₂) B₁ * (diracLaplacianOne (V₂ := V₂) B₁).pinv := by
  rw [diracProjectorOne_def, ← diracOne_mul_diracOne (V₂ := V₂) B₁]
  exact (mul_self_mul_pinv_of_isSymm (isSymm_diracOne B₁)).symm
/-- `P_{[2]} = ℒ_{[2]} * ℒ_{[2]}^+`. -/
theorem diracProjectorTwo_eq_laplacianProjector (B₂ : Matrix V₁ V₂ ℝ) :
    diracProjectorTwo (V₀ := V₀) B₂ =
      diracLaplacianTwo (V₀ := V₀) B₂ * (diracLaplacianTwo (V₀ := V₀) B₂).pinv := by
  rw [diracProjectorTwo_def, ← diracTwo_mul_diracTwo (V₀ := V₀) B₂]
  exact (mul_self_mul_pinv_of_isSymm (isSymm_diracTwo B₂)).symm
/-- Pseudoinverse of `ℒ_{[1]} = diag(L₀, L₁^{down}, 0)`. -/
theorem pinv_diracLaplacianOne (B₁ : Matrix V₀ V₁ ℝ) :
    (diracLaplacianOne (V₂ := V₂) B₁).pinv =
      spinorFromBlocks (hodgeLaplacian₀ B₁).pinv 0 0 0 (hodgeLaplacian₁Down B₁).pinv 0 0 0 0 := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [diracLaplacianOne_def, spinorFromBlocks_mul, spinorFromBlocks_mul]
    simp [Matrix.mul_pinv_mul_self]
  · rw [diracLaplacianOne_def, spinorFromBlocks_mul, spinorFromBlocks_mul]
    simp [Matrix.pinv_mul_self_mul_pinv]
  · rw [diracLaplacianOne_def, spinorFromBlocks_mul, Matrix.isHermitian_iff_isSymm,
      Matrix.IsSymm, spinorFromBlocks_transpose]
    simp [(isSymm_mul_pinv (hodgeLaplacian₀ B₁)).eq,
      (isSymm_mul_pinv (hodgeLaplacian₁Down B₁)).eq]
  · rw [diracLaplacianOne_def, spinorFromBlocks_mul, Matrix.isHermitian_iff_isSymm,
      Matrix.IsSymm, spinorFromBlocks_transpose]
    have h0 : ((hodgeLaplacian₀ B₁).pinv * hodgeLaplacian₀ B₁).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_pinv_mul _)
    have h1 : ((hodgeLaplacian₁Down B₁).pinv * hodgeLaplacian₁Down B₁).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_pinv_mul _)
    simp [h0.eq, h1.eq]
/-- Pseudoinverse of `ℒ_{[2]} = diag(0, L₁^{up}, L₂)`. -/
theorem pinv_diracLaplacianTwo (B₂ : Matrix V₁ V₂ ℝ) :
    (diracLaplacianTwo (V₀ := V₀) B₂).pinv =
      spinorFromBlocks 0 0 0 0 (hodgeLaplacian₁Up B₂).pinv 0 0 0 (hodgeLaplacian₂ B₂).pinv := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
  · rw [diracLaplacianTwo_def, spinorFromBlocks_mul, spinorFromBlocks_mul]
    simp [Matrix.mul_pinv_mul_self]
  · rw [diracLaplacianTwo_def, spinorFromBlocks_mul, spinorFromBlocks_mul]
    simp [Matrix.pinv_mul_self_mul_pinv]
  · rw [diracLaplacianTwo_def, spinorFromBlocks_mul, Matrix.isHermitian_iff_isSymm,
      Matrix.IsSymm, spinorFromBlocks_transpose]
    simp [(isSymm_mul_pinv (hodgeLaplacian₁Up B₂)).eq,
      (isSymm_mul_pinv (hodgeLaplacian₂ B₂)).eq]
  · rw [diracLaplacianTwo_def, spinorFromBlocks_mul, Matrix.isHermitian_iff_isSymm,
      Matrix.IsSymm, spinorFromBlocks_transpose]
    have h1 : ((hodgeLaplacian₁Up B₂).pinv * hodgeLaplacian₁Up B₂).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_pinv_mul _)
    have h2 : ((hodgeLaplacian₂ B₂).pinv * hodgeLaplacian₂ B₂).IsSymm :=
      Matrix.isHermitian_iff_isSymm.mp (Matrix.isHermitian_pinv_mul _)
    simp [h1.eq, h2.eq]
/-- Block-diagonal decomposition `P_{[1]} = diag(L₀ L₀^+, L₁^{down} (L₁^{down})^+, 0)`. -/
theorem diracProjectorOne_eq_block (B₁ : Matrix V₀ V₁ ℝ) :
    diracProjectorOne (V₂ := V₂) B₁ =
      spinorFromBlocks (hodgeLaplacian₀ B₁ * (hodgeLaplacian₀ B₁).pinv) 0 0
        0 (hodgeLaplacian₁Down B₁ * (hodgeLaplacian₁Down B₁).pinv) 0 0 0 0 := by
  rw [diracProjectorOne_eq_laplacianProjector, pinv_diracLaplacianOne, diracLaplacianOne_def,
    spinorFromBlocks_mul]
  simp
/-- Block-diagonal decomposition `P_{[2]} = diag(0, L₁^{up} (L₁^{up})^+, L₂ L₂^+)`. -/
theorem diracProjectorTwo_eq_block (B₂ : Matrix V₁ V₂ ℝ) :
    diracProjectorTwo (V₀ := V₀) B₂ =
      spinorFromBlocks 0 0 0 0 (hodgeLaplacian₁Up B₂ * (hodgeLaplacian₁Up B₂).pinv) 0
        0 0 (hodgeLaplacian₂ B₂ * (hodgeLaplacian₂ B₂).pinv) := by
  rw [diracProjectorTwo_eq_laplacianProjector, pinv_diracLaplacianTwo, diracLaplacianTwo_def,
    spinorFromBlocks_mul]
  simp
/-- Symmetry of `diracProjectorOne`. -/
theorem isSymm_diracProjectorOne (B₁ : Matrix V₀ V₁ ℝ) :
    (diracProjectorOne (V₂ := V₂) B₁).IsSymm := isSymm_mul_pinv _
/-- Symmetry of `diracProjectorTwo`. -/
theorem isSymm_diracProjectorTwo (B₂ : Matrix V₁ V₂ ℝ) :
    (diracProjectorTwo (V₀ := V₀) B₂).IsSymm := isSymm_mul_pinv _
/-- Symmetry of `harmonicProjector`. -/
theorem isSymm_harmonicProjector [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    (B₁ : Matrix V₀ V₁ ℝ) (B₂ : Matrix V₁ V₂ ℝ) :
    (harmonicProjector B₁ B₂).IsSymm :=
  (Matrix.isSymm_one.sub (isSymm_diracProjectorOne B₁)).sub (isSymm_diracProjectorTwo B₂)
/-- Idempotence `P_{[1]} * P_{[1]} = P_{[1]}`. -/
@[simp]
theorem diracProjectorOne_mul_self (B₁ : Matrix V₀ V₁ ℝ) :
    diracProjectorOne (V₂ := V₂) B₁ * diracProjectorOne (V₂ := V₂) B₁ =
      diracProjectorOne (V₂ := V₂) B₁ :=
  mul_pinv_mul_self_proj _
/-- Idempotence `P_{[2]} * P_{[2]} = P_{[2]}`. -/
@[simp]
theorem diracProjectorTwo_mul_self (B₂ : Matrix V₁ V₂ ℝ) :
    diracProjectorTwo (V₀ := V₀) B₂ * diracProjectorTwo (V₀ := V₀) B₂ =
      diracProjectorTwo (V₀ := V₀) B₂ :=
  mul_pinv_mul_self_proj _
/-- Orthogonality of Dirac projectors `P_{[1]} * P_{[2]} = 0` when `B₁ * B₂ = 0`. -/
theorem diracProjectorOne_mul_diracProjectorTwo {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) : diracProjectorOne B₁ * diracProjectorTwo B₂ = 0 := by
  have hL : (hodgeLaplacian₁Down B₁ * (hodgeLaplacian₁Down B₁).pinv) *
      (hodgeLaplacian₁Up B₂ * (hodgeLaplacian₁Up B₂).pinv) = 0 := by
    calc (hodgeLaplacian₁Down B₁ * (hodgeLaplacian₁Down B₁).pinv) *
          (hodgeLaplacian₁Up B₂ * (hodgeLaplacian₁Up B₂).pinv)
        = ((hodgeLaplacian₁Down B₁).pinv * hodgeLaplacian₁Down B₁) *
            (hodgeLaplacian₁Up B₂ * (hodgeLaplacian₁Up B₂).pinv) := by
            rw [mul_pinv_eq_pinv_mul_of_isSymm (isSymm_hodgeLaplacian₁Down B₁)]
      _ = (hodgeLaplacian₁Down B₁).pinv * (hodgeLaplacian₁Down B₁ * hodgeLaplacian₁Up B₂) *
            (hodgeLaplacian₁Up B₂).pinv := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hodgeLaplacian₁Down_mul_hodgeLaplacian₁Up hcomp, Matrix.mul_zero,
          Matrix.zero_mul]
  rw [diracProjectorOne_eq_block, diracProjectorTwo_eq_block, spinorFromBlocks_mul]; simp [hL]
/-- Orthogonality of Dirac projectors `P_{[2]} * P_{[1]} = 0` when `B₁ * B₂ = 0`. -/
theorem diracProjectorTwo_mul_diracProjectorOne {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) : diracProjectorTwo B₂ * diracProjectorOne B₁ = 0 := by
  have hT := congrArg Matrix.transpose (diracProjectorOne_mul_diracProjectorTwo hcomp)
  rw [Matrix.transpose_mul, (isSymm_diracProjectorOne B₁).eq,
    (isSymm_diracProjectorTwo B₂).eq, Matrix.transpose_zero] at hT
  exact hT
/-- Idempotence `P_{harm} * P_{harm} = P_{harm}` when `B₁ * B₂ = 0`. -/
theorem harmonicProjector_mul_self [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    harmonicProjector B₁ B₂ * harmonicProjector B₁ B₂ = harmonicProjector B₁ B₂ := by
  rw [harmonicProjector_def]
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    diracProjectorOne_mul_self, diracProjectorTwo_mul_self,
    diracProjectorOne_mul_diracProjectorTwo hcomp,
    diracProjectorTwo_mul_diracProjectorOne hcomp]
  abel
/-- `P_{[1]} * D_{[1]} = D_{[1]}`. -/
@[simp]
theorem diracProjectorOne_mul_diracOne (B₁ : Matrix V₀ V₁ ℝ) :
    diracProjectorOne (V₂ := V₂) B₁ * diracOne B₁ = diracOne B₁ := by
  rw [diracProjectorOne_def, Matrix.mul_pinv_mul_self]
/-- `D_{[1]} * P_{[1]} = D_{[1]}`. -/
@[simp]
theorem diracOne_mul_diracProjectorOne (B₁ : Matrix V₀ V₁ ℝ) :
    diracOne (V₂ := V₂) B₁ * diracProjectorOne B₁ = diracOne B₁ := by
  rw [diracProjectorOne_def, mul_pinv_eq_pinv_mul_of_isSymm (isSymm_diracOne B₁),
    ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
/-- `P_{[2]} * D_{[2]} = D_{[2]}`. -/
@[simp]
theorem diracProjectorTwo_mul_diracTwo (B₂ : Matrix V₁ V₂ ℝ) :
    diracProjectorTwo (V₀ := V₀) B₂ * diracTwo B₂ = diracTwo B₂ := by
  rw [diracProjectorTwo_def, Matrix.mul_pinv_mul_self]
/-- `D_{[2]} * P_{[2]} = D_{[2]}`. -/
@[simp]
theorem diracTwo_mul_diracProjectorTwo (B₂ : Matrix V₁ V₂ ℝ) :
    diracTwo (V₀ := V₀) B₂ * diracProjectorTwo B₂ = diracTwo B₂ := by
  rw [diracProjectorTwo_def, mul_pinv_eq_pinv_mul_of_isSymm (isSymm_diracTwo B₂),
    ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
/-- `P_{[1]} * D_{[2]} = 0` when `B₁ * B₂ = 0`. -/
theorem diracProjectorOne_mul_diracTwo {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) : diracProjectorOne B₁ * diracTwo B₂ = 0 := by
  rw [diracProjectorOne_def, mul_pinv_eq_pinv_mul_of_isSymm (isSymm_diracOne B₁),
    Matrix.mul_assoc, diracOne_mul_diracTwo hcomp, Matrix.mul_zero]
/-- `D_{[2]} * P_{[1]} = 0` when `B₁ * B₂ = 0`. -/
theorem diracTwo_mul_diracProjectorOne {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) : diracTwo B₂ * diracProjectorOne B₁ = 0 := by
  rw [diracProjectorOne_def, ← Matrix.mul_assoc, diracTwo_mul_diracOne hcomp, Matrix.zero_mul]
/-- `P_{[2]} * D_{[1]} = 0` when `B₁ * B₂ = 0`. -/
theorem diracProjectorTwo_mul_diracOne {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) : diracProjectorTwo B₂ * diracOne B₁ = 0 := by
  rw [diracProjectorTwo_def, mul_pinv_eq_pinv_mul_of_isSymm (isSymm_diracTwo B₂),
    Matrix.mul_assoc, diracTwo_mul_diracOne hcomp, Matrix.mul_zero]
/-- `D_{[1]} * P_{[2]} = 0` when `B₁ * B₂ = 0`. -/
theorem diracOne_mul_diracProjectorTwo {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) : diracOne B₁ * diracProjectorTwo B₂ = 0 := by
  rw [diracProjectorTwo_def, ← Matrix.mul_assoc, diracOne_mul_diracTwo hcomp, Matrix.zero_mul]
/-- Intertwining `P_{[1]} * D = D_{[1]}` when `B₁ * B₂ = 0`. -/
theorem diracProjectorOne_mul_diracOp {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) : diracProjectorOne B₁ * diracOp B₁ B₂ = diracOne B₁ := by
  rw [diracOp_def, Matrix.mul_add, diracProjectorOne_mul_diracOne,
    diracProjectorOne_mul_diracTwo hcomp, add_zero]
/-- Intertwining `D * P_{[1]} = D_{[1]}` when `B₁ * B₂ = 0`. -/
theorem diracOp_mul_diracProjectorOne {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) : diracOp B₁ B₂ * diracProjectorOne B₁ = diracOne B₁ := by
  rw [diracOp_def, Matrix.add_mul, diracOne_mul_diracProjectorOne,
    diracTwo_mul_diracProjectorOne hcomp, add_zero]
/-- Intertwining `P_{[2]} * D = D_{[2]}` when `B₁ * B₂ = 0`. -/
theorem diracProjectorTwo_mul_diracOp {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) : diracProjectorTwo B₂ * diracOp B₁ B₂ = diracTwo B₂ := by
  rw [diracOp_def, Matrix.mul_add, diracProjectorTwo_mul_diracOne hcomp,
    diracProjectorTwo_mul_diracTwo, zero_add]
/-- Intertwining `D * P_{[2]} = D_{[2]}` when `B₁ * B₂ = 0`. -/
theorem diracOp_mul_diracProjectorTwo {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) : diracOp B₁ B₂ * diracProjectorTwo B₂ = diracTwo B₂ := by
  rw [diracOp_def, Matrix.add_mul, diracOne_mul_diracProjectorTwo hcomp,
    diracTwo_mul_diracProjectorTwo, zero_add]
/-- `D_{[1]} * P_{harm} = 0` when `B₁ * B₂ = 0`. -/
theorem diracOne_mul_harmonicProjector [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    diracOne B₁ * harmonicProjector B₁ B₂ = 0 := by
  rw [harmonicProjector_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
    diracOne_mul_diracProjectorOne, diracOne_mul_diracProjectorTwo hcomp, sub_self, sub_zero]
/-- `D_{[2]} * P_{harm} = 0` when `B₁ * B₂ = 0`. -/
theorem diracTwo_mul_harmonicProjector [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    diracTwo B₂ * harmonicProjector B₁ B₂ = 0 := by
  rw [harmonicProjector_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
    diracTwo_mul_diracProjectorOne hcomp, diracTwo_mul_diracProjectorTwo, sub_zero, sub_self]
/-- `P_{harm} * D = 0` when `B₁ * B₂ = 0`. -/
theorem harmonicProjector_mul_diracOp [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    harmonicProjector B₁ B₂ * diracOp B₁ B₂ = 0 := by
  rw [harmonicProjector_def, Matrix.sub_mul, Matrix.sub_mul, Matrix.one_mul,
    diracProjectorOne_mul_diracOp hcomp, diracProjectorTwo_mul_diracOp hcomp, diracOp_def]
  abel
/-- `D * P_{harm} = 0` when `B₁ * B₂ = 0`. -/
theorem diracOp_mul_harmonicProjector [DecidableEq V₀] [DecidableEq V₁] [DecidableEq V₂]
    {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ} (hcomp : B₁ * B₂ = 0) :
    diracOp B₁ B₂ * harmonicProjector B₁ B₂ = 0 := by
  rw [harmonicProjector_def, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_one,
    diracOp_mul_diracProjectorOne hcomp, diracOp_mul_diracProjectorTwo hcomp, diracOp_def]
  abel

/-- Pairwise orthogonality of any Dirac decomposition `(X₁, X₂, Xh)`. -/
theorem diracDecomposition_pairwise_ortho {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) {X₁ X₂ Xh : SpinorIdx V₀ V₁ V₂ → ℝ}
    (h₁ : X₁ ∈ LinearMap.range (diracOne B₁).mulVecLin)
    (h₂ : X₂ ∈ LinearMap.range (diracTwo B₂).mulVecLin)
    (hh₁ : diracOne B₁ *ᵥ Xh = 0) (hh₂ : diracTwo B₂ *ᵥ Xh = 0) :
    dotProduct X₁ X₂ = 0 ∧ dotProduct X₁ Xh = 0 ∧ dotProduct X₂ Xh = 0 := by
  obtain ⟨u₁, rfl⟩ := h₁; obtain ⟨u₂, rfl⟩ := h₂
  change dotProduct (diracOne B₁ *ᵥ u₁) (diracTwo B₂ *ᵥ u₂) = 0 ∧
    dotProduct (diracOne B₁ *ᵥ u₁) Xh = 0 ∧ dotProduct (diracTwo B₂ *ᵥ u₂) Xh = 0
  refine ⟨?_, ?_, ?_⟩
  · rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_diracOne B₁).eq, dotProduct_comm, Matrix.mulVec_mulVec,
      diracOne_mul_diracTwo hcomp, Matrix.zero_mulVec, dotProduct_zero]
  · rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_diracOne B₁).eq, dotProduct_comm, hh₁, dotProduct_zero]
  · rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      (isSymm_diracTwo B₂).eq, dotProduct_comm, hh₂, dotProduct_zero]

/-- **Unique three-way orthogonal Dirac decomposition:** when `B₁ * B₂ = 0`, every topological
spinor `X` splits uniquely as `X = X₁ + X₂ + Xh` with `X₁ ∈ im(D_{[1]})`, `X₂ ∈ im(D_{[2]})`,
and `D_{[1]} Xh = D_{[2]} Xh = 0`. -/
theorem existsUnique_diracDecomposition {B₁ : Matrix V₀ V₁ ℝ} {B₂ : Matrix V₁ V₂ ℝ}
    (hcomp : B₁ * B₂ = 0) (X : SpinorIdx V₀ V₁ V₂ → ℝ) :
    ∃! t : (SpinorIdx V₀ V₁ V₂ → ℝ) × (SpinorIdx V₀ V₁ V₂ → ℝ) ×
        (SpinorIdx V₀ V₁ V₂ → ℝ),
      t.1 ∈ LinearMap.range (diracOne B₁).mulVecLin ∧
        t.2.1 ∈ LinearMap.range (diracTwo B₂).mulVecLin ∧
        diracOne B₁ *ᵥ t.2.2 = 0 ∧
        diracTwo B₂ *ᵥ t.2.2 = 0 ∧
        X = t.1 + t.2.1 + t.2.2 := by
  classical
  have hsum0 : diracProjectorOne B₁ *ᵥ X + diracProjectorTwo B₂ *ᵥ X +
      harmonicProjector B₁ B₂ *ᵥ X = X := by
    rw [harmonicProjector_def, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
    ext i; dsimp; ring
  refine ⟨(diracProjectorOne B₁ *ᵥ X, diracProjectorTwo B₂ *ᵥ X,
      harmonicProjector B₁ B₂ *ᵥ X), ⟨?_, ?_, ?_, ?_, hsum0.symm⟩, ?_⟩
  · exact mul_pinv_mulVec_mem_range (diracOne B₁) X
  · exact mul_pinv_mulVec_mem_range (diracTwo B₂) X
  · rw [Matrix.mulVec_mulVec, diracOne_mul_harmonicProjector hcomp, Matrix.zero_mulVec]
  · rw [Matrix.mulVec_mulVec, diracTwo_mul_harmonicProjector hcomp, Matrix.zero_mulVec]
  · rintro ⟨Y₁, Y₂, Yh⟩ ⟨hY₁, hY₂, hh₁, hh₂, hsum⟩
    have hdiff_sum : (diracProjectorOne B₁ *ᵥ X - Y₁) + (diracProjectorTwo B₂ *ᵥ X - Y₂) +
        (harmonicProjector B₁ B₂ *ᵥ X - Yh) = 0 := by
      calc (diracProjectorOne B₁ *ᵥ X - Y₁) + (diracProjectorTwo B₂ *ᵥ X - Y₂) +
            (harmonicProjector B₁ B₂ *ᵥ X - Yh)
          = (diracProjectorOne B₁ *ᵥ X + diracProjectorTwo B₂ *ᵥ X +
              harmonicProjector B₁ B₂ *ᵥ X) - (Y₁ + Y₂ + Yh) := by abel
        _ = 0 := by rw [hsum0, ← hsum, sub_self]
    have hD1_mem : diracProjectorOne B₁ *ᵥ X - Y₁ ∈ LinearMap.range (diracOne B₁).mulVecLin :=
      Submodule.sub_mem _ (mul_pinv_mulVec_mem_range (diracOne B₁) X) hY₁
    have hD2_mem : diracProjectorTwo B₂ *ᵥ X - Y₂ ∈ LinearMap.range (diracTwo B₂).mulVecLin :=
      Submodule.sub_mem _ (mul_pinv_mulVec_mem_range (diracTwo B₂) X) hY₂
    have hD1_ker : diracOne B₁ *ᵥ (harmonicProjector B₁ B₂ *ᵥ X - Yh) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, diracOne_mul_harmonicProjector hcomp,
        Matrix.zero_mulVec, hh₁, sub_self]
    have hD2_ker : diracTwo B₂ *ᵥ (harmonicProjector B₁ B₂ *ᵥ X - Yh) = 0 := by
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, diracTwo_mul_harmonicProjector hcomp,
        Matrix.zero_mulVec, hh₂, sub_self]
    obtain ⟨h12, h1h, h2h⟩ :=
      diracDecomposition_pairwise_ortho hcomp hD1_mem hD2_mem hD1_ker hD2_ker
    have hZ1 : diracProjectorOne B₁ *ᵥ X - Y₁ = 0 := by
      refine dotProduct_self_eq_zero.mp ?_
      calc dotProduct (diracProjectorOne B₁ *ᵥ X - Y₁) (diracProjectorOne B₁ *ᵥ X - Y₁)
          = dotProduct (diracProjectorOne B₁ *ᵥ X - Y₁)
              ((diracProjectorOne B₁ *ᵥ X - Y₁) + (diracProjectorTwo B₂ *ᵥ X - Y₂) +
                (harmonicProjector B₁ B₂ *ᵥ X - Yh)) := by
              simp only [dotProduct_add, h12, h1h, add_zero]
        _ = 0 := by rw [hdiff_sum, dotProduct_zero]
    have hZ2 : diracProjectorTwo B₂ *ᵥ X - Y₂ = 0 := by
      refine dotProduct_self_eq_zero.mp ?_
      calc dotProduct (diracProjectorTwo B₂ *ᵥ X - Y₂) (diracProjectorTwo B₂ *ᵥ X - Y₂)
          = dotProduct (diracProjectorTwo B₂ *ᵥ X - Y₂)
              ((diracProjectorOne B₁ *ᵥ X - Y₁) + (diracProjectorTwo B₂ *ᵥ X - Y₂) +
                (harmonicProjector B₁ B₂ *ᵥ X - Yh)) := by
              simp only [dotProduct_add, dotProduct_comm _ (diracProjectorOne _ *ᵥ _ - _),
                h12, h2h, zero_add, add_zero]
        _ = 0 := by rw [hdiff_sum, dotProduct_zero]
    have hZh : harmonicProjector B₁ B₂ *ᵥ X - Yh = 0 := by
      rwa [hZ1, hZ2, zero_add, zero_add] at hdiff_sum
    exact Prod.ext (sub_eq_zero.mp hZ1).symm
      (Prod.ext (sub_eq_zero.mp hZ2).symm (sub_eq_zero.mp hZh).symm)

end ProjectorsAndDecomposition

end SymmetricPinvAndDecomposition

/-! ### 5. Bridge to `AbstractSimplicialComplex` (`K = 2` truncation) -/

section SimplicialBridge

universe u

variable {ι : Type u} [LinearOrder ι]

/-- Matrix representation of the unweighted simplicial boundary operator `∂_n` on `K`. -/
def simplicialUnweightedBoundary (K : AbstractSimplicialComplex ι) (n : ℕ) :
    Matrix (K.RealizationCell n) (K.RealizationCell (n + 1)) ℝ :=
  Matrix.of fun d c ↦ TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d

/-- Definitional equation for `simplicialUnweightedBoundary`. -/
theorem simplicialUnweightedBoundary_def (K : AbstractSimplicialComplex ι) (n : ℕ) :
    simplicialUnweightedBoundary K n =
      Matrix.of fun d c ↦ TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d := rfl

/-- Entry of `simplicialUnweightedBoundary`. -/
@[simp, grind =]
theorem simplicialUnweightedBoundary_apply (K : AbstractSimplicialComplex ι) (n : ℕ)
    (d : K.RealizationCell n) (c : K.RealizationCell (n + 1)) :
    simplicialUnweightedBoundary K n d c = TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d := rfl

/-- Unweighted boundary composition `B_n * B_{n+1} = 0`, deduced from `boundary_boundary`. -/
@[simp]
theorem simplicialUnweightedBoundary_comp_eq_zero (K : AbstractSimplicialComplex ι) (n : ℕ)
    [Fintype (K.RealizationCell (n + 1))] :
    simplicialUnweightedBoundary K n * simplicialUnweightedBoundary K (n + 1) = 0 := by
  ext d e
  rw [Matrix.mul_apply, Matrix.zero_apply]
  have hbb := congrArg (fun f : TauCeti.OrderedSimplicialChain K ℝ (n + 2) →ₗ[ℝ]
        TauCeti.OrderedSimplicialChain K ℝ n ↦ (f (Finsupp.single e 1)) d)
      (TauCeti.OrderedSimplicialChain.boundary_boundary (K := K) ℝ n)
  rw [LinearMap.comp_apply, TauCeti.OrderedSimplicialChain.boundary_single_one,
    LinearMap.zero_apply, Finsupp.zero_apply] at hbb
  have hsum : TauCeti.OrderedSimplicialChain.boundaryCell (K := K) ℝ e =
      ∑ c : K.RealizationCell (n + 1),
        Finsupp.single c (TauCeti.OrderedSimplicialChain.boundaryCell ℝ e c) := by
    ext c; simp
  have hexpand : (TauCeti.OrderedSimplicialChain.boundary (K := K) ℝ n
        (TauCeti.OrderedSimplicialChain.boundaryCell ℝ e)) d =
      ∑ c : K.RealizationCell (n + 1),
        TauCeti.OrderedSimplicialChain.boundaryCell ℝ c d *
          TauCeti.OrderedSimplicialChain.boundaryCell ℝ e c := by
    conv_lhs => rw [hsum]
    rw [map_sum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [← Finsupp.smul_single_one, map_smul, TauCeti.OrderedSimplicialChain.boundary_single_one,
      Finsupp.smul_apply, smul_eq_mul, mul_comm]
  simpa [simplicialUnweightedBoundary_apply] using hexpand.symm.trans hbb

/-- Coincidence between `weightedBoundaryMatrix` and the `ℓ²` operator `K.weightedBoundary` with
Hodge weights `hwHodge := fun n c ↦ (w n c)⁻¹`. -/
theorem weightedBoundaryMatrix_simplicial_eq_inner_weightedBoundary
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)] (n : ℕ)
    [Fintype (K.RealizationCell n)] [Fintype (K.RealizationCell (n + 1))]
    [DecidableEq (K.RealizationCell n)] [DecidableEq (K.RealizationCell (n + 1))]
    (w : ∀ m : ℕ, K.RealizationCell m → ℝ) (hw : ∀ m c, 0 < w m c)
    (d : K.RealizationCell n) (c : K.RealizationCell (n + 1)) :
    weightedBoundaryMatrix (w n) (w (n + 1)) (simplicialUnweightedBoundary K n) d c =
      ⟪K.hilbertBasis n d,
        K.weightedBoundary (fun m x ↦ inv_pos.mpr (hw m x)) n (K.hilbertBasis (n + 1) c)⟫_ℝ := by
  have hwH : K.IsPositiveSimplicialWeight (fun m x ↦ (w m x)⁻¹) := fun m x ↦ inv_pos.mpr (hw m x)
  rw [weightedBoundaryMatrix_apply (hw n) (hw (n + 1)),
    simplicialUnweightedBoundary_apply, K.weightedBoundary_hilbertBasis hwH n c,
    K.inner_hilbertBasis_left, lp.coeFn_sum, Finset.sum_apply]
  classical
  by_cases hsub : d.1.1 ⊆ c.1.1
  · obtain ⟨j, hj⟩ := (c.exists_face_eq_iff_subset d).mpr hsub
    rw [← hj, TauCeti.OrderedSimplicialChain.boundaryCell_apply_face, Finset.sum_eq_single j]
    · simp [div_eq_mul_inv, mul_comm]
    · intro i _ hij
      have hne : c.face j ≠ c.face i := fun h ↦ hij (c.face_injective h.symm)
      simp [hne]
    · simp
  · rw [TauCeti.OrderedSimplicialChain.boundaryCell_apply_eq_zero_of_not_subset ℝ c d hsub,
      mul_zero, Finset.sum_eq_zero]
    intro j _
    have hne : d ≠ c.face j := fun h ↦ hsub (h ▸ c.face_val_subset j)
    simp [hne]

/-- `K = 2` truncation bridge: weighted simplicial boundary matrices `B₁, B₂` on `K` satisfy
`B₁ * B₂ = 0` and `(diracOp B₁ B₂) ^ 2 = diracLaplacian B₁ B₂`. -/
theorem simplicial_K2_diracOp_sq (K : AbstractSimplicialComplex ι)
    [Fintype (K.RealizationCell 0)] [Fintype (K.RealizationCell 1)]
    [Fintype (K.RealizationCell 2)]
    [DecidableEq (K.RealizationCell 0)] [DecidableEq (K.RealizationCell 1)]
    [DecidableEq (K.RealizationCell 2)]
    (w : ∀ m : ℕ, K.RealizationCell m → ℝ) (hw : ∀ m c, 0 < w m c) :
    let B₁ := weightedBoundaryMatrix (w 0) (w 1) (simplicialUnweightedBoundary K 0)
    let B₂ := weightedBoundaryMatrix (w 1) (w 2) (simplicialUnweightedBoundary K 1)
    B₁ * B₂ = 0 ∧ (diracOp B₁ B₂) ^ 2 = diracLaplacian B₁ B₂ := by
  intro B₁ B₂
  have hcomp : B₁ * B₂ = 0 :=
    weightedBoundary_comp_eq_zero (hw 0) (hw 1) (hw 2)
      (simplicialUnweightedBoundary_comp_eq_zero K 0)
  exact ⟨hcomp, diracOp_sq hcomp⟩

private theorem inner_comp_adjoint_hilbertBasis (K : AbstractSimplicialComplex ι) (m : ℕ)
    [Fintype (K.RealizationCell (m + 1))]
    (T : K.HilbertChain (m + 1) →L[ℝ] K.HilbertChain m)
    (B : Matrix (K.RealizationCell m) (K.RealizationCell (m + 1)) ℝ)
    (hB : ∀ d c, B d c = ⟪K.hilbertBasis m d, T (K.hilbertBasis (m + 1) c)⟫_ℝ)
    (d c : K.RealizationCell m) :
    ⟪K.hilbertBasis m d, (T ∘L ContinuousLinearMap.adjoint T) (K.hilbertBasis m c)⟫_ℝ =
      (B * Bᵀ) d c := by
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left,
    lp.inner_eq_tsum, tsum_fintype, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hd := real_inner_comm (K.hilbertBasis m d) (T (K.hilbertBasis (m + 1) x))
  have hc := real_inner_comm (K.hilbertBasis m c) (T (K.hilbertBasis (m + 1) x))
  rw [Real.inner_apply, ← K.inner_hilbertBasis_left (m + 1) x,
    ← K.inner_hilbertBasis_left (m + 1) x, ContinuousLinearMap.adjoint_inner_right,
    ContinuousLinearMap.adjoint_inner_right, hd, hc, ← hB d x, ← hB c x,
    Matrix.transpose_apply]

private theorem inner_adjoint_comp_hilbertBasis (K : AbstractSimplicialComplex ι) (m : ℕ)
    [Fintype (K.RealizationCell m)]
    (T : K.HilbertChain (m + 1) →L[ℝ] K.HilbertChain m)
    (B : Matrix (K.RealizationCell m) (K.RealizationCell (m + 1)) ℝ)
    (hB : ∀ d c, B d c = ⟪K.hilbertBasis m d, T (K.hilbertBasis (m + 1) c)⟫_ℝ)
    (d c : K.RealizationCell (m + 1)) :
    ⟪K.hilbertBasis (m + 1) d, (ContinuousLinearMap.adjoint T ∘L T) (K.hilbertBasis (m + 1) c)⟫_ℝ =
      (Bᵀ * B) d c := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, lp.inner_eq_tsum,
    tsum_fintype, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Real.inner_apply, ← K.inner_hilbertBasis_left m x, ← K.inner_hilbertBasis_left m x,
    ← hB x d, ← hB x c, Matrix.transpose_apply]

/-- Matrix coincidence in degree `0` between `hodgeLaplacian₀` and `K.hodgeLaplacian hwH 0`. -/
theorem hodgeLaplacian₀_simplicial_eq_inner
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    [Fintype (K.RealizationCell 0)] [Fintype (K.RealizationCell 1)]
    [DecidableEq (K.RealizationCell 0)] [DecidableEq (K.RealizationCell 1)]
    (w : ∀ m : ℕ, K.RealizationCell m → ℝ) (hw : ∀ m c, 0 < w m c)
    (d c : K.RealizationCell 0) :
    hodgeLaplacian₀ (weightedBoundaryMatrix (w 0) (w 1) (simplicialUnweightedBoundary K 0)) d c =
      ⟪K.hilbertBasis 0 d,
        K.hodgeLaplacian (fun m x ↦ inv_pos.mpr (hw m x)) 0 (K.hilbertBasis 0 c)⟫_ℝ := by
  have hwH : K.IsPositiveSimplicialWeight (fun m x ↦ (w m x)⁻¹) := fun m x ↦ inv_pos.mpr (hw m x)
  rw [K.hodgeLaplacian_zero hwH, hodgeLaplacian₀_def]
  exact (inner_comp_adjoint_hilbertBasis K 0 _ _
    (weightedBoundaryMatrix_simplicial_eq_inner_weightedBoundary K 0 w hw) d c).symm

/-- Matrix coincidence in degree `1` between `hodgeLaplacian₁` and `K.hodgeLaplacian hwH 1`. -/
theorem hodgeLaplacian₁_simplicial_eq_inner
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    [Fintype (K.RealizationCell 0)] [Fintype (K.RealizationCell 1)]
    [Fintype (K.RealizationCell 2)]
    [DecidableEq (K.RealizationCell 0)] [DecidableEq (K.RealizationCell 1)]
    [DecidableEq (K.RealizationCell 2)]
    (w : ∀ m : ℕ, K.RealizationCell m → ℝ) (hw : ∀ m c, 0 < w m c)
    (d c : K.RealizationCell 1) :
    hodgeLaplacian₁
        (weightedBoundaryMatrix (w 0) (w 1) (simplicialUnweightedBoundary K 0))
        (weightedBoundaryMatrix (w 1) (w 2) (simplicialUnweightedBoundary K 1)) d c =
      ⟪K.hilbertBasis 1 d,
        K.hodgeLaplacian (fun m x ↦ inv_pos.mpr (hw m x)) 1 (K.hilbertBasis 1 c)⟫_ℝ := by
  have hwH : K.IsPositiveSimplicialWeight (fun m x ↦ (w m x)⁻¹) := fun m x ↦ inv_pos.mpr (hw m x)
  rw [K.hodgeLaplacian_succ hwH 0, add_apply, inner_add_right,
    hodgeLaplacian₁_def, Matrix.add_apply, hodgeLaplacian₁Up_def, hodgeLaplacian₁Down_def,
    ← inner_comp_adjoint_hilbertBasis K 1 _ _
      (weightedBoundaryMatrix_simplicial_eq_inner_weightedBoundary K 1 w hw) d c,
    ← inner_adjoint_comp_hilbertBasis K 0 _ _
      (weightedBoundaryMatrix_simplicial_eq_inner_weightedBoundary K 0 w hw) d c]

/-- Matrix coincidence in degree `2` for a `2`-dimensional complex (`IsEmpty (RealizationCell 3)`):
`hodgeLaplacian₂` coincides entrywise with `K.hodgeLaplacian hwH 2`. -/
theorem hodgeLaplacian₂_simplicial_eq_inner
    (K : AbstractSimplicialComplex ι) [Finite (TauCeti.SetLike.Face K)]
    [Fintype (K.RealizationCell 1)] [Fintype (K.RealizationCell 2)]
    [DecidableEq (K.RealizationCell 1)] [DecidableEq (K.RealizationCell 2)]
    [IsEmpty (K.RealizationCell 3)]
    (w : ∀ m : ℕ, K.RealizationCell m → ℝ) (hw : ∀ m c, 0 < w m c)
    (d c : K.RealizationCell 2) :
    hodgeLaplacian₂ (weightedBoundaryMatrix (w 1) (w 2) (simplicialUnweightedBoundary K 1)) d c =
      ⟪K.hilbertBasis 2 d,
        K.hodgeLaplacian (fun m x ↦ inv_pos.mpr (hw m x)) 2 (K.hilbertBasis 2 c)⟫_ℝ := by
  have hwH : K.IsPositiveSimplicialWeight (fun m x ↦ (w m x)⁻¹) := fun m x ↦ inv_pos.mpr (hw m x)
  have h2 : K.weightedBoundary hwH 2 = 0 := by
    ext x c; have hx : x = 0 := by ext a; exact isEmptyElim a
    simp [hx]
  rw [K.hodgeLaplacian_succ hwH 1, h2, ContinuousLinearMap.zero_comp, zero_add,
    hodgeLaplacian₂_def]
  exact (inner_adjoint_comp_hilbertBasis K 1 _ _
    (weightedBoundaryMatrix_simplicial_eq_inner_weightedBoundary K 1 w hw) d c).symm

/-- Concrete `K = 2` non-vacuity witness on the filled `2`-simplex `⊤` over `Fin 3`: `2`-cells
are nonempty, `3`-cells are empty, and the weighted Dirac operator squares to `ℒ`. -/
theorem simplicial_K2_triangle_witness :
    let K : AbstractSimplicialComplex (Fin 3) := ⊤
    Nonempty (K.RealizationCell 2) ∧ IsEmpty (K.RealizationCell 3) ∧
      ∀ [Fintype (K.RealizationCell 0)] [Fintype (K.RealizationCell 1)]
        [Fintype (K.RealizationCell 2)] [DecidableEq (K.RealizationCell 0)]
        [DecidableEq (K.RealizationCell 1)] [DecidableEq (K.RealizationCell 2)],
        let B₁ := weightedBoundaryMatrix (fun _ : K.RealizationCell 0 ↦ (1 : ℝ))
          (fun _ : K.RealizationCell 1 ↦ 1) (simplicialUnweightedBoundary K 0)
        let B₂ := weightedBoundaryMatrix (fun _ : K.RealizationCell 1 ↦ (1 : ℝ))
          (fun _ : K.RealizationCell 2 ↦ 1) (simplicialUnweightedBoundary K 1)
        B₁ * B₂ = 0 ∧ (diracOp B₁ B₂) ^ 2 = diracLaplacian B₁ B₂ := by
  refine ⟨⟨⟨⟨Finset.univ, TauCeti.AbstractSimplicialComplex.mem_top_iff.mpr Finset.univ_nonempty⟩,
    by simp⟩⟩, ⟨fun c ↦ ?_⟩, fun {_ _ _ _ _ _} ↦ ?_⟩
  · have hle : c.1.1.card ≤ 3 := by simpa using Finset.card_le_univ c.1.1
    have h4 : c.1.1.card = 4 := c.2
    omega
  · exact simplicial_K2_diracOp_sq (⊤ : AbstractSimplicialComplex (Fin 3))
      (fun _ _ ↦ 1) (fun _ _ ↦ zero_lt_one)

end SimplicialBridge

end Papers.arxiv_2410_15338
