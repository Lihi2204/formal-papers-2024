module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas G. Brooks, "Sampling Spiked Wishart
   Eigenvalues", arXiv:2410.05280 (v1), https://arxiv.org/abs/2410.05280v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Probability.IdentDistrib
public import TauCeti.Analysis.Matrix.Eigenvalues.Continuous
public import TauCeti.Analysis.Matrix.SingularValues
public import TauCeti.Probability.Distributions.Chi.Gaussian
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Householder Reflections, Wishart Eigenvalues, and Isotropic Gaussian Invariance

This module formalizes Section 2 and the rotational-invariance
foundations of Section 3 of
Thomas G. Brooks, *Sampling Spiked Wishart Eigenvalues*, `arXiv:2410.05280v1`:

1. **Householder reflections and vector alignment**:
   * `householderMatrix v = 1 - 2 • vecMulVec v v`: symmetric, involutive, orthogonal reflection
     for any unit vector `v : Fin d → ℝ` (`dotProduct v v = 1`).
   * `householderAlign w`: canonical Borel-measurable symmetric orthogonal matrix mapping any
     vector `w : Fin (d + 1) → ℝ` to `euclidNorm w • Pi.single 0 1` under both left (`mulVec`)
     and right (`vecMul`) multiplication.
2. **Wishart Gram matrices, ordered eigenvalues, and singular values**:
   * `wishartMatrix G = G * Gᵀ`, its Hermitian and positive-semidefinite structure, and its
     decreasingly ordered eigenvalues `wishartEigenvalues G`.
   * Exact invariance of `wishartEigenvalues` and `(Matrix.toEuclideanLin G).singularValues` under
     two-sided orthogonal transformations `G ↦ U * G * V`.
   * Exact identification `(toEuclideanLin G).singularValues i = √(wishartEigenvalues G i)` and
     `((toEuclideanLin G).singularValues i) ^ 2 = wishartEigenvalues G i`.
3. **Isotropic Gaussian rotational invariance and chi norm distribution**:
   * `hasLaw_euclidNorm_gaussian`: the Euclidean `2`-norm of an i.i.d. `N(0, σ²)` vector in `ℝ^d`
     (`σ > 0`) has the scaled chi distribution `TauCeti.Probability.chiMeasure d σ`.
   * `map_vecMul_orthogonal_pi_gaussianReal` and `map_mulVec_orthogonal_pi_gaussianReal`:
     invariance of i.i.d. `N(0, σ²)` rows and columns under deterministic orthogonal matrices.
   * `map_prod_fiber_measurePreserving` and `hasLaw_vecMul_random_orthogonal_of_indepFun`:
     invariance and preserved independence when an isotropic Gaussian row is multiplied by an
     independent random orthogonal matrix.

## Main declarations

* `Papers.arxiv_2410_05280.euclidNorm`, `Papers.arxiv_2410_05280.householderMatrix`,
  `Papers.arxiv_2410_05280.householderAlign`: Euclidean norm, Householder reflection, and
  measurable Householder alignment to the first standard basis vector.
* `Papers.arxiv_2410_05280.householderAlign_mulVec`,
  `Papers.arxiv_2410_05280.vecMul_householderAlign`,
  `Papers.arxiv_2410_05280.exists_householderMatrix_mulVec_eq_euclidNorm_single`: alignment of
  any vector `w` to `‖w‖₂ e₁`.
* `Papers.arxiv_2410_05280.wishartMatrix`, `Papers.arxiv_2410_05280.wishartEigenvalues`,
  `Papers.arxiv_2410_05280.wishartEigenvalues_orthogonal_mul_mul_orthogonal`,
  `Papers.arxiv_2410_05280.singularValues_eq_sqrt_wishartEigenvalues`: Wishart matrix, ordered
  eigenvalues, two-sided orthogonal invariance, and singular-value square-root relation.
* `Papers.arxiv_2410_05280.gaussianVar`,
  `Papers.arxiv_2410_05280.hasLaw_euclidNorm_gaussian`,
  `Papers.arxiv_2410_05280.map_vecMul_orthogonal_pi_gaussianReal`,
  `Papers.arxiv_2410_05280.hasLaw_vecMul_random_orthogonal_of_indepFun`: chi norm distribution
  and rotational invariance under deterministic and independent random orthogonal transformations.

## Source correspondence

* `sampling_spiked_wishart_eigenvalues.tex` (`arXiv:2410.05280v1`):
  * Section `Preliminaries` (`\label{preliminaries}`, lines 264–272): `householderMatrix`,
    `householderMatrix_mem_orthogonalGroup`, `householderAlign_mulVec`, `vecMul_householderAlign`,
    `exists_householderMatrix_mulVec_eq_euclidNorm_single`, `hasLaw_euclidNorm_gaussian`.
  * Section `Sampling eigenvalues of the k spiked Wishart`
    (`\label{sampling-eigenvalues-of-the-k-spiked-wishart}`, lines 311–318 and 375–381):
    `map_vecMul_orthogonal_pi_gaussianReal`, `hasLaw_vecMul_random_orthogonal_of_indepFun`,
    `wishartEigenvalues_orthogonal_mul_mul_orthogonal`,
    `singularValues_eq_sqrt_wishartEigenvalues`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Matrix MatrixOrder

namespace Papers.arxiv_2410_05280

/-! ### 1. Euclidean 2-norm and Householder reflections -/

section Householder

variable {d : ℕ}

/-- The Euclidean `2`-norm `‖w‖₂` of a coordinate vector `w : Fin d → ℝ`, defined via the canonical
`EuclideanSpace ℝ (Fin d)` carrier `WithLp.toLp 2 w`. -/
def euclidNorm (w : Fin d → ℝ) : ℝ :=
  ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖

/-- Definitional unfolding of `euclidNorm`. -/
theorem euclidNorm_def (w : Fin d → ℝ) :
    euclidNorm w = ‖(WithLp.toLp 2 w : EuclideanSpace ℝ (Fin d))‖ := rfl

/-- `euclidNorm w` is nonnegative. -/
theorem euclidNorm_nonneg (w : Fin d → ℝ) : 0 ≤ euclidNorm w :=
  norm_nonneg _

/-- `euclidNorm` is continuous on `Fin d → ℝ`. -/
@[fun_prop]
theorem continuous_euclidNorm : Continuous (euclidNorm (d := d)) :=
  continuous_norm.comp (PiLp.continuous_toLp 2 _)

/-- `euclidNorm` is Borel measurable on `Fin d → ℝ`. -/
@[fun_prop]
theorem measurable_euclidNorm : Measurable (euclidNorm (d := d)) :=
  continuous_euclidNorm.measurable

/-- The squared Euclidean norm `(euclidNorm w) ^ 2` equals `dotProduct w w`. -/
theorem euclidNorm_sq (w : Fin d → ℝ) : (euclidNorm w) ^ 2 = dotProduct w w := by
  rw [euclidNorm_def, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

/-- `euclidNorm w` equals `Real.sqrt (dotProduct w w)`. -/
theorem euclidNorm_eq_sqrt_dotProduct (w : Fin d → ℝ) :
    euclidNorm w = Real.sqrt (dotProduct w w) := by
  rw [← euclidNorm_sq, Real.sqrt_sq (euclidNorm_nonneg w)]

/-- `euclidNorm w = 0` if and only if `w = 0`. -/
@[simp]
theorem euclidNorm_eq_zero_iff (w : Fin d → ℝ) : euclidNorm w = 0 ↔ w = 0 := by
  rw [euclidNorm_def, norm_eq_zero]
  exact WithLp.toLp_eq_zero 2

/-- The Householder reflection matrix `R = I - 2 v vᵀ` associated to a vector `v : Fin d → ℝ`. -/
def householderMatrix (v : Fin d → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  1 - (2 : ℝ) • Matrix.vecMulVec v v

/-- Definitional unfolding of `householderMatrix`. -/
theorem householderMatrix_def (v : Fin d → ℝ) :
    householderMatrix v = 1 - (2 : ℝ) • Matrix.vecMulVec v v := rfl

/-- Entrywise formula for `householderMatrix v`. -/
theorem householderMatrix_apply (v : Fin d → ℝ) (i j : Fin d) :
    householderMatrix v i j = (if i = j then 1 else 0) - 2 * (v i * v j) := by
  simp [householderMatrix_def, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Every Householder matrix is symmetric. -/
@[simp]
theorem householderMatrix_transpose (v : Fin d → ℝ) :
    (householderMatrix v)ᵀ = householderMatrix v := by
  ext i j
  simp [householderMatrix_apply, eq_comm, mul_comm]

/-- Action of `householderMatrix v` on a vector `u` via `mulVec`. -/
theorem householderMatrix_mulVec (v u : Fin d → ℝ) :
    householderMatrix v *ᵥ u = u - (2 * dotProduct v u) • v := by
  ext i
  simp only [Matrix.mulVec, dotProduct, householderMatrix_apply, Pi.sub_apply, Pi.smul_apply,
    smul_eq_mul]
  simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true,
    show ∀ x : Fin d, 2 * (v i * v x) * u x = (2 * v i) * (v x * u x) from fun _ ↦ by ring,
    ← Finset.mul_sum]
  ring

/-- Right action of `householderMatrix v` on a row vector `u` via `vecMul`. -/
theorem vecMul_householderMatrix (v u : Fin d → ℝ) :
    u ᵥ* householderMatrix v = u - (2 * dotProduct v u) • v := by
  rw [← Matrix.mulVec_transpose, householderMatrix_transpose, householderMatrix_mulVec]

/-- For a unit vector `v` (`dotProduct v v = 1`), `householderMatrix v` negates `v`. -/
theorem householderMatrix_mulVec_self {v : Fin d → ℝ} (hv : dotProduct v v = 1) :
    householderMatrix v *ᵥ v = -v := by
  rw [householderMatrix_mulVec, hv, mul_one]
  ext i; simp; ring

/-- `householderMatrix v` fixes any vector `u` orthogonal to `v`. -/
theorem householderMatrix_mulVec_of_dotProduct_eq_zero {v u : Fin d → ℝ}
    (hvu : dotProduct v u = 0) : householderMatrix v *ᵥ u = u := by
  rw [householderMatrix_mulVec, hvu, mul_zero, zero_smul, sub_zero]

/-- For a unit vector `v` (`dotProduct v v = 1`), `householderMatrix v` is an involution. -/
theorem householderMatrix_mul_self {v : Fin d → ℝ} (hv : dotProduct v v = 1) :
    householderMatrix v * householderMatrix v = 1 := by
  have hsq : Matrix.vecMulVec v v * Matrix.vecMulVec v v =
      (dotProduct v v) • Matrix.vecMulVec v v := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      dotProduct]
    simp_rw [show ∀ k, v i * v k * (v k * v j) = (v k * v k) * (v i * v j) from fun _ ↦ by ring,
      ← Finset.sum_mul]
  rw [householderMatrix_def, mul_sub, sub_mul, sub_mul, Matrix.one_mul, Matrix.mul_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, hsq, hv, one_smul,
    smul_smul]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- For a unit vector `v` (`dotProduct v v = 1`), `householderMatrix v` lies in
`Matrix.orthogonalGroup (Fin d) ℝ`. -/
theorem householderMatrix_mem_orthogonalGroup {v : Fin d → ℝ} (hv : dotProduct v v = 1) :
    householderMatrix v ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, householderMatrix_transpose]
  exact householderMatrix_mul_self hv

/-! ### 2. Canonical measurable Householder alignment to `‖w‖₂ e₁` -/

/-- The unnormalized Householder difference vector `w - ‖w‖₂ e₁` in `Fin (d + 1) → ℝ`. -/
def householderDiff (w : Fin (d + 1) → ℝ) : Fin (d + 1) → ℝ :=
  w - euclidNorm w • Pi.single 0 (1 : ℝ)

/-- Fundamental inner-product identity: `dotProduct (w - ‖w‖₂ e₁) (w - ‖w‖₂ e₁) =
2 * dotProduct (w - ‖w‖₂ e₁) w`. -/
theorem dotProduct_householderDiff_self (w : Fin (d + 1) → ℝ) :
    dotProduct (householderDiff w) (householderDiff w) =
      2 * dotProduct (householderDiff w) w := by
  have h1 : dotProduct (householderDiff w) w =
      dotProduct w w - euclidNorm w * w 0 := by
    simp [householderDiff, sub_dotProduct, smul_dotProduct, single_dotProduct]
  have h2 : dotProduct (householderDiff w) (Pi.single 0 (1 : ℝ)) =
      w 0 - euclidNorm w := by
    simp [householderDiff, dotProduct_single]
  calc dotProduct (householderDiff w) (householderDiff w)
      = dotProduct (householderDiff w) w -
          euclidNorm w * dotProduct (householderDiff w) (Pi.single 0 (1 : ℝ)) := by
        simp [householderDiff, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    _ = 2 * dotProduct (householderDiff w) w := by
        rw [h1, h2, ← euclidNorm_sq]
        ring

/-- Whenever `householderDiff w ≠ 0`, normalizing `householderDiff w` produces a unit vector. -/
theorem dotProduct_normalized_householderDiff {w : Fin (d + 1) → ℝ}
    (hw : euclidNorm (householderDiff w) ≠ 0) :
    dotProduct ((euclidNorm (householderDiff w))⁻¹ • householderDiff w)
      ((euclidNorm (householderDiff w))⁻¹ • householderDiff w) = 1 := by
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← euclidNorm_sq]
  field_simp [hw]

/-- Canonical symmetric orthogonal matrix aligning `w : Fin (d + 1) → ℝ` with `‖w‖₂ e₁`:
equals the Householder reflection across `w - ‖w‖₂ e₁` when `w ≠ ‖w‖₂ e₁`, and `1` when
`w = ‖w‖₂ e₁`. -/
def householderAlign (w : Fin (d + 1) → ℝ) : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  if euclidNorm (householderDiff w) = 0 then 1
  else householderMatrix ((euclidNorm (householderDiff w))⁻¹ • householderDiff w)

/-- `householderAlign w` is symmetric. -/
@[simp]
theorem householderAlign_transpose (w : Fin (d + 1) → ℝ) :
    (householderAlign w)ᵀ = householderAlign w := by
  unfold householderAlign
  split_ifs <;> simp

/-- `householderAlign w` is an involution (`R * R = 1`). -/
@[simp]
theorem householderAlign_mul_self (w : Fin (d + 1) → ℝ) :
    householderAlign w * householderAlign w = 1 := by
  unfold householderAlign
  split_ifs with h
  · exact Matrix.one_mul 1
  · exact householderMatrix_mul_self (dotProduct_normalized_householderDiff h)

/-- `householderAlign w` belongs to `Matrix.orthogonalGroup (Fin (d + 1)) ℝ`. -/
theorem householderAlign_mem_orthogonalGroup (w : Fin (d + 1) → ℝ) :
    householderAlign w ∈ Matrix.orthogonalGroup (Fin (d + 1)) ℝ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
    Matrix.conjTranspose_eq_transpose_of_trivial, householderAlign_transpose]
  exact householderAlign_mul_self w

/-- Bundled orthogonal-group element for `householderAlign w`. -/
def householderAlignOrthogonal (w : Fin (d + 1) → ℝ) :
    Matrix.orthogonalGroup (Fin (d + 1)) ℝ :=
  ⟨householderAlign w, householderAlign_mem_orthogonalGroup w⟩

@[simp]
theorem coe_householderAlignOrthogonal (w : Fin (d + 1) → ℝ) :
    (householderAlignOrthogonal w : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) =
      householderAlign w := rfl

/-- Left multiplication by `householderAlign w` sends `w` to `‖w‖₂ e₁`. -/
@[simp]
theorem householderAlign_mulVec (w : Fin (d + 1) → ℝ) :
    householderAlign w *ᵥ w = euclidNorm w • Pi.single 0 (1 : ℝ) := by
  unfold householderAlign
  split_ifs with h
  · rw [Matrix.one_mulVec]
    have hu0 : householderDiff w = 0 := (euclidNorm_eq_zero_iff _).mp h
    exact sub_eq_zero.mp hu0
  · set u := householderDiff w
    rw [householderMatrix_mulVec, smul_dotProduct, smul_smul, smul_eq_mul]
    have hcoeff : 2 * ((euclidNorm u)⁻¹ * dotProduct u w) * (euclidNorm u)⁻¹ = 1 := by
      have hsq : (euclidNorm u) ^ 2 = 2 * dotProduct u w := by
        rw [euclidNorm_sq, dotProduct_householderDiff_self]
      have hne2 : (euclidNorm u) ^ 2 ≠ 0 := pow_ne_zero 2 h
      calc 2 * ((euclidNorm u)⁻¹ * dotProduct u w) * (euclidNorm u)⁻¹
          = (2 * dotProduct u w) * ((euclidNorm u) ^ 2)⁻¹ := by ring
        _ = (euclidNorm u) ^ 2 * ((euclidNorm u) ^ 2)⁻¹ := by rw [hsq]
        _ = 1 := mul_inv_cancel₀ hne2
    rw [hcoeff, one_smul]
    simp [u, householderDiff]

/-- Right multiplication of a row vector `w` by `householderAlign w` sends `w` to `‖w‖₂ e₁`. -/
@[simp]
theorem vecMul_householderAlign (w : Fin (d + 1) → ℝ) :
    w ᵥ* householderAlign w = euclidNorm w • Pi.single 0 (1 : ℝ) := by
  rw [← Matrix.mulVec_transpose, householderAlign_transpose, householderAlign_mulVec]

/-- For every vector `w : Fin (d + 2) → ℝ` in dimension `≥ 2`, there exists a unit vector `v`
such that the literal Householder reflection `householderMatrix v = I - 2 v vᵀ` sends `w` to
`‖w‖₂ e₁`. -/
theorem exists_householderMatrix_mulVec_eq_euclidNorm_single (w : Fin (d + 2) → ℝ) :
    ∃ v : Fin (d + 2) → ℝ, dotProduct v v = 1 ∧
      householderMatrix v *ᵥ w = euclidNorm w • Pi.single 0 (1 : ℝ) := by
  by_cases h : euclidNorm (householderDiff w) = 0
  · refine ⟨Pi.single 1 (1 : ℝ), ?_, ?_⟩
    · simp [dotProduct, Pi.single_apply]
    · have hw : w = euclidNorm w • Pi.single 0 (1 : ℝ) :=
        sub_eq_zero.mp ((euclidNorm_eq_zero_iff _).mp h)
      have hne10 : (1 : Fin (d + 2)) ≠ 0 := fun h10 ↦
        Nat.one_ne_zero (congrArg Fin.val h10)
      have horth : dotProduct (Pi.single 1 (1 : ℝ) : Fin (d + 2) → ℝ) w = 0 := by
        rw [hw, dotProduct_smul, single_dotProduct, Pi.single_eq_of_ne hne10, mul_zero,
          smul_eq_mul, mul_zero]
      rw [householderMatrix_mulVec_of_dotProduct_eq_zero horth, ← hw]
  · refine ⟨(euclidNorm (householderDiff w))⁻¹ • householderDiff w,
      dotProduct_normalized_householderDiff h, ?_⟩
    have halign := householderAlign_mulVec w
    unfold householderAlign at halign
    rwa [ite_eq_right h] at halign

/-- `householderAlign` is Borel measurable on `Fin (d + 1) → ℝ`. -/
@[fun_prop]
theorem measurable_householderAlign :
    Measurable (householderAlign (d := d)) := by
  have hu : Continuous (householderDiff (d := d)) :=
    continuous_id.sub (continuous_euclidNorm.smul continuous_const)
  have hnorm : Measurable fun w : Fin (d + 1) → ℝ ↦ euclidNorm (householderDiff w) :=
    (continuous_euclidNorm.comp hu).measurable
  have hset : MeasurableSet {w : Fin (d + 1) → ℝ | euclidNorm (householderDiff w) = 0} :=
    hnorm (measurableSet_singleton 0)
  have hrefl : Measurable fun w : Fin (d + 1) → ℝ ↦
      householderMatrix ((euclidNorm (householderDiff w))⁻¹ • householderDiff w) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
    simp only [householderMatrix_apply, Pi.smul_apply, smul_eq_mul]
    have hvi (k : Fin (d + 1)) :
        Measurable fun w : Fin (d + 1) → ℝ ↦
          (euclidNorm (householderDiff w))⁻¹ * householderDiff w k :=
      hnorm.inv.mul ((continuous_apply k).comp hu).measurable
    exact measurable_const.sub (measurable_const.mul ((hvi i).mul (hvi j)))
  exact Measurable.ite hset measurable_const hrefl

/-- `householderAlignOrthogonal` is Borel measurable into
`Matrix.orthogonalGroup (Fin (d + 1)) ℝ`. -/
@[fun_prop]
theorem measurable_householderAlignOrthogonal :
    Measurable (householderAlignOrthogonal (d := d)) :=
  measurable_householderAlign.subtype_mk

end Householder

/-! ### 3. Wishart Gram matrices, ordered eigenvalues, and singular values -/

section WishartEigenvalues

variable {m n : ℕ}

/-- The `m × m` Wishart Gram matrix `W = G * Gᵀ` of an `m × n` real data matrix `G`. -/
def wishartMatrix (G : Matrix (Fin m) (Fin n) ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  G * Gᵀ

/-- Definitional unfolding of `wishartMatrix`. -/
theorem wishartMatrix_def (G : Matrix (Fin m) (Fin n) ℝ) :
    wishartMatrix G = G * Gᵀ := rfl

/-- `wishartMatrix G` is symmetric/Hermitian. -/
theorem isHermitian_wishartMatrix (G : Matrix (Fin m) (Fin n) ℝ) :
    (wishartMatrix G).IsHermitian := by
  simpa [wishartMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_mul_conjTranspose_self G

/-- `wishartMatrix G` is positive semidefinite. -/
theorem posSemidef_wishartMatrix (G : Matrix (Fin m) (Fin n) ℝ) :
    (wishartMatrix G).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self Gᵀ
  simpa [wishartMatrix_def, Matrix.conjTranspose_eq_transpose_of_trivial] using h

/-- The decreasingly ordered eigenvalues of `W = G * Gᵀ`. -/
def wishartEigenvalues (G : Matrix (Fin m) (Fin n) ℝ) :
    Fin (Fintype.card (Fin m)) → ℝ :=
  (isHermitian_wishartMatrix G).eigenvalues₀

/-- Definitional unfolding of `wishartEigenvalues`. -/
theorem wishartEigenvalues_def (G : Matrix (Fin m) (Fin n) ℝ) :
    wishartEigenvalues G = (isHermitian_wishartMatrix G).eigenvalues₀ := rfl

/-- Every Wishart eigenvalue is nonnegative. -/
theorem wishartEigenvalues_nonneg (G : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (Fintype.card (Fin m))) : 0 ≤ wishartEigenvalues G i :=
  (posSemidef_wishartMatrix G).eigenvalues₀_nonneg i

/-- `wishartEigenvalues G` is antitone (decreasingly ordered). -/
theorem wishartEigenvalues_antitone (G : Matrix (Fin m) (Fin n) ℝ) :
    Antitone (wishartEigenvalues G) :=
  (isHermitian_wishartMatrix G).eigenvalues₀_antitone

/-- `wishartEigenvalues` is continuous in the data matrix `G`. -/
@[fun_prop]
theorem continuous_wishartEigenvalues :
    Continuous (wishartEigenvalues (m := m) (n := n)) := by
  have hW : Continuous (wishartMatrix (m := m) (n := n)) :=
    continuous_id.matrix_mul continuous_id.matrix_transpose
  exact Matrix.continuous_eigenvalues₀.comp (hW.subtype_mk isHermitian_wishartMatrix)

/-- `wishartEigenvalues` is Borel measurable in the data matrix `G`. -/
@[fun_prop]
theorem measurable_wishartEigenvalues :
    Measurable (wishartEigenvalues (m := m) (n := n)) :=
  continuous_wishartEigenvalues.measurable

/-- Two-sided orthogonal transformation of `G` conjugates `wishartMatrix G` by `U`:
`wishartMatrix (U * G * V) = U * wishartMatrix G * Uᵀ`. -/
theorem wishartMatrix_orthogonal_mul_mul_orthogonal (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    wishartMatrix (U.1 * G * V.1) = U.1 * wishartMatrix G * U.1ᵀ := by
  have hV : V.1 * V.1ᵀ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem V.2
  calc wishartMatrix (U.1 * G * V.1)
      = U.1 * G * V.1 * (V.1ᵀ * (Gᵀ * U.1ᵀ)) := by
        simp [wishartMatrix_def, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = U.1 * G * (V.1 * V.1ᵀ) * (Gᵀ * U.1ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = U.1 * wishartMatrix G * U.1ᵀ := by
        rw [hV, Matrix.mul_one]
        simp [wishartMatrix_def, Matrix.mul_assoc]

/-- Two-sided orthogonal transformation preserves the characteristic polynomial of
`wishartMatrix G`. -/
theorem charpoly_wishartMatrix_orthogonal_mul_mul_orthogonal (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (wishartMatrix (U.1 * G * V.1)).charpoly = (wishartMatrix G).charpoly := by
  have hU : U.1ᵀ * U.1 = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Unitary.star_mul_self_of_mem U.2
  rw [wishartMatrix_orthogonal_mul_mul_orthogonal, Matrix.charpoly_mul_comm,
    ← Matrix.mul_assoc, hU, Matrix.one_mul]

/-- Two-sided orthogonal transformation preserves the ordered eigenvalues of `W = G * Gᵀ`. -/
@[simp]
theorem wishartEigenvalues_orthogonal_mul_mul_orthogonal (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    wishartEigenvalues (U.1 * G * V.1) = wishartEigenvalues G := by
  have hchar := charpoly_wishartMatrix_orthogonal_mul_mul_orthogonal G U V
  simp_rw [wishartEigenvalues_def, ← List.ofFn_inj,
    ← Matrix.IsHermitian.sort_roots_charpoly_eq_eigenvalues₀, hchar]

/-- Two-sided orthogonal transformation preserves all singular values of `G`. -/
theorem singularValues_orthogonal_mul_mul_orthogonal (G : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix.orthogonalGroup (Fin m) ℝ) (V : Matrix.orthogonalGroup (Fin n) ℝ) :
    (Matrix.toEuclideanLin (U.1 * G * V.1)).singularValues =
      (Matrix.toEuclideanLin G).singularValues := by
  rw [Matrix.singularValues_toEuclideanLin_mul_unitary _ V,
    Matrix.singularValues_toEuclideanLin_unitary_mul _ U]

/-- The singular values of `G` equal the square roots of the ordered eigenvalues of
`W = G * Gᵀ` (lines 377–380 and 450–451 of the paper). -/
theorem singularValues_eq_sqrt_wishartEigenvalues (G : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (Fintype.card (Fin m))) :
    (Matrix.toEuclideanLin G).singularValues i = Real.sqrt (wishartEigenvalues G i) := by
  rw [← LinearMap.singularValues_adjoint, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.singularValues_fin _ finrank_euclideanSpace]
  congr 1
  have hlin :
      (Matrix.toEuclideanLin Gᴴ).adjoint ∘ₗ Matrix.toEuclideanLin Gᴴ =
        Matrix.toEuclideanLin (wishartMatrix G) := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.toLpLin_mul_same 2 G Gᵀ).symm
  exact congrFun (LinearMap.IsSymmetric.eigenvalues_congr hlin _ _ finrank_euclideanSpace) i

/-- The ordered eigenvalues of `W = G * Gᵀ` equal the squares of the singular values of `G`. -/
theorem wishartEigenvalues_eq_singularValues_sq (G : Matrix (Fin m) (Fin n) ℝ)
    (i : Fin (Fintype.card (Fin m))) :
    wishartEigenvalues G i = ((Matrix.toEuclideanLin G).singularValues i) ^ 2 := by
  rw [singularValues_eq_sqrt_wishartEigenvalues, Real.sq_sqrt (wishartEigenvalues_nonneg G i)]

end WishartEigenvalues

/-! ### 4. Isotropic Gaussian rotational invariance and chi norm distribution -/

section GaussianInvariance

/-- Nonnegative variance parameter `⟨σ², _⟩ : ℝ≥0` associated to standard deviation `σ : ℝ`. -/
def gaussianVar (σ : ℝ) : ℝ≥0 :=
  ⟨σ ^ 2, sq_nonneg σ⟩

@[simp]
theorem coe_gaussianVar (σ : ℝ) : (gaussianVar σ : ℝ) = σ ^ 2 := rfl

theorem sqrt_gaussianVar_of_pos {σ : ℝ} (hσ : 0 < σ) :
    Real.sqrt (gaussianVar σ : ℝ) = σ :=
  Real.sqrt_sq hσ.le

theorem gaussianVar_ne_zero {σ : ℝ} (hσ : 0 < σ) : gaussianVar σ ≠ 0 := by
  intro h
  have h0 : (gaussianVar σ : ℝ) = 0 := congrArg NNReal.toReal h
  simp only [coe_gaussianVar, sq_eq_zero_iff] at h0
  exact hσ.ne' h0

/-- The product measure on `Fin d → ℝ` with i.i.d. `N(0, σ²)` coordinates pushes forward under
`euclidNorm` to `TauCeti.Probability.chiMeasure d σ` whenever `σ > 0` (lines 269–271). -/
theorem map_euclidNorm_pi_gaussianReal {d : ℕ} {σ : ℝ} (hσ : 0 < σ) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ)).map euclidNorm =
      chiMeasure d σ := by
  have h := map_norm_pi_gaussianReal (ι := Fin d) (gaussianVar_ne_zero hσ)
  rw [Fintype.card_fin, sqrt_gaussianVar_of_pos hσ] at h
  exact h

/-- If a random vector `w : Ω → Fin d → ℝ` has independent `N(0, σ²)` entries (`σ > 0`), its
Euclidean norm `euclidNorm (w ω)` has law `TauCeti.Probability.chiMeasure d σ`. -/
theorem hasLaw_euclidNorm_gaussian {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {d : ℕ} {w : Ω → Fin d → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hindep : iIndepFun (fun j ω ↦ w ω j) P)
    (hlaw : ∀ j : Fin d, HasLaw (fun ω ↦ w ω j) (gaussianReal 0 (gaussianVar σ)) P) :
    HasLaw (fun ω ↦ euclidNorm (w ω)) (chiMeasure d σ) P := by
  simpa only [euclidNorm_def, Fintype.card_fin, sqrt_gaussianVar_of_pos hσ] using
    hindep.hasLaw_norm_gaussianReal (gaussianVar_ne_zero hσ) hlaw

/-- Left multiplication by an orthogonal matrix `L ∈ Matrix.orthogonalGroup (Fin d) ℝ` preserves
the i.i.d. `N(0, σ²)` measure on `Fin d → ℝ`. -/
theorem map_mulVec_orthogonal_pi_gaussianReal {d : ℕ} (σ : ℝ)
    (L : Matrix.orthogonalGroup (Fin d) ℝ) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ)).map (fun x ↦ L.1 *ᵥ x) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ) := by
  have hscale :
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ)) =
        (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun x i ↦ σ * x i) := by
    have h1 : gaussianReal 0 (gaussianVar σ) = (gaussianReal 0 1).map (fun t ↦ σ * t) := by
      rw [gaussianReal_map_const_mul, mul_zero, mul_one]
      rfl
    have : ∀ _ : Fin d, SigmaFinite ((gaussianReal 0 1).map (fun t ↦ σ * t)) := fun _ ↦ by
      rw [← h1]; infer_instance
    simp_rw [h1]
    exact (Measure.pi_map_pi fun _ ↦ (by fun_prop : Measurable _).aemeasurable).symm
  have hunit :
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 1).map (fun x ↦ L.1 *ᵥ x) =
        Measure.pi fun _ : Fin d ↦ gaussianReal 0 1 := by
    have hmv := map_affine_multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
      Matrix.PosSemidef.one L.1 0
    have hLLt : L.1 * (1 : Matrix (Fin d) (Fin d) ℝ) * L.1ᵀ = 1 := by
      rw [Matrix.mul_one]
      simpa [Matrix.star_eq_conjTranspose] using Unitary.mul_star_self_of_mem L.2
    simp only [map_zero, add_zero, hLLt] at hmv
    have hpi := multivariateGaussian_one_eq_map_pi (0 : EuclideanSpace ℝ (Fin d))
    simp only [PiLp.zero_apply] at hpi
    have heq := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦
      μ.map (WithLp.ofLp : EuclideanSpace ℝ (Fin d) → Fin d → ℝ)) hmv
    rw [hpi, Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_map (by fun_prop) (by fun_prop)] at heq
    simpa [Function.comp_def, Matrix.toLin'_apply] using heq
  rw [hscale, Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomm : ((fun x : Fin d → ℝ ↦ L.1 *ᵥ x) ∘ fun x i ↦ σ * x i) =
      (fun x i ↦ σ * x i) ∘ (fun x ↦ L.1 *ᵥ x) := by
    funext x
    change L.1 *ᵥ (σ • x) = σ • (L.1 *ᵥ x)
    exact Matrix.mulVec_smul L.1 σ x
  rw [hcomm, ← Measure.map_map (by fun_prop) (by fun_prop), hunit]

/-- Right multiplication by an orthogonal matrix `R ∈ Matrix.orthogonalGroup (Fin d) ℝ` preserves
the i.i.d. `N(0, σ²)` measure on `Fin d → ℝ` (lines 311–315). -/
theorem map_vecMul_orthogonal_pi_gaussianReal {d : ℕ} (σ : ℝ)
    (R : Matrix.orthogonalGroup (Fin d) ℝ) :
    (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ)).map (fun x ↦ x ᵥ* R.1) =
      Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ) := by
  have h := map_mulVec_orthogonal_pi_gaussianReal σ (star R)
  simpa [Matrix.star_eq_conjTranspose, Matrix.mulVec_transpose] using h

/-- **Fiberwise measure-preserving product transformation.**
If `T : α → β → β` is jointly measurable and `T a` preserves `ν` for every `a : α`, then
`p ↦ (p.1, T p.1 p.2)` preserves the product measure `μ.prod ν`. -/
theorem map_prod_fiber_measurePreserving {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SigmaFinite ν]
    {T : α → β → β} (hT_meas : Measurable (Function.uncurry T))
    (hT_pres : ∀ a : α, ν.map (T a) = ν) :
    (μ.prod ν).map (fun p : α × β ↦ (p.1, T p.1 p.2)) = μ.prod ν := by
  have hpair_meas : Measurable (fun p : α × β ↦ (p.1, T p.1 p.2)) :=
    measurable_fst.prodMk hT_meas
  ext s hs
  rw [Measure.map_apply hpair_meas hs, Measure.prod_apply (hpair_meas hs), Measure.prod_apply hs]
  refine lintegral_congr fun a ↦ ?_
  have ha_meas : Measurable (T a) := hT_meas.comp (measurable_const.prodMk measurable_id)
  have hsec : MeasurableSet (Prod.mk a ⁻¹' s) :=
    hs.preimage (measurable_const.prodMk measurable_id)
  have hmap := congrArg (fun m : Measure β ↦ m (Prod.mk a ⁻¹' s)) (hT_pres a)
  rw [Measure.map_apply ha_meas hsec] at hmap
  exact hmap

/-- **Rotational invariance under an independent random orthogonal matrix (lines 314–317).**
If a row vector `g : Ω → Fin d → ℝ` with i.i.d. `N(0, σ²)` entries is independent of a random
orthogonal matrix `R : Ω → Matrix.orthogonalGroup (Fin d) ℝ`, then the pair `(R, g ᵥ* R)` has the
same joint distribution as `(R, g)`, so `g ᵥ* R` is independent of `R` and has the same
i.i.d. `N(0, σ²)` distribution as `g`. -/
theorem hasLaw_vecMul_random_orthogonal_of_indepFun {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {d : ℕ} (σ : ℝ)
    {R : Ω → Matrix.orthogonalGroup (Fin d) ℝ} {g : Ω → Fin d → ℝ}
    (hR : AEMeasurable R P)
    (hg : HasLaw g (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ)) P)
    (hindep : IndepFun R g P) :
    HasLaw (fun ω ↦ g ω ᵥ* (R ω).1)
      (Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ)) P ∧
    IndepFun R (fun ω ↦ g ω ᵥ* (R ω).1) P := by
  let _ : IsProbabilityMeasure P := hg.isProbabilityMeasure
  let μR : Measure (Matrix.orthogonalGroup (Fin d) ℝ) := P.map R
  let _ : IsProbabilityMeasure μR := (Measure.isProbabilityMeasure_map_iff hR).2 inferInstance
  let μG : Measure (Fin d → ℝ) := Measure.pi fun _ : Fin d ↦ gaussianReal 0 (gaussianVar σ)
  have hpair : HasLaw (fun ω ↦ (R ω, g ω)) (μR.prod μG) P := by
    refine ⟨hR.prodMk hg.aemeasurable, ?_⟩
    rw [(indepFun_iff_map_prod_eq_prod_map_map hR hg.aemeasurable).mp hindep, hg.map_eq]
  let T : Matrix.orthogonalGroup (Fin d) ℝ → (Fin d → ℝ) → (Fin d → ℝ) :=
    fun M x ↦ x ᵥ* M.1
  have hT_meas : Measurable (Function.uncurry T) := by
    change Measurable fun p : Matrix.orthogonalGroup (Fin d) ℝ × (Fin d → ℝ) ↦ p.2 ᵥ* p.1.1
    exact (continuous_snd.matrix_vecMul (continuous_subtype_val.comp continuous_fst)).measurable
  have hPhi_pres : (μR.prod μG).map (fun p ↦ (p.1, T p.1 p.2)) = μR.prod μG :=
    map_prod_fiber_measurePreserving μR μG hT_meas (map_vecMul_orthogonal_pi_gaussianReal σ)
  have hpair' : HasLaw (fun ω ↦ (R ω, g ω ᵥ* (R ω).1)) (μR.prod μG) P :=
    (HasLaw.mk (measurable_fst.prodMk hT_meas).aemeasurable hPhi_pres).fun_comp hpair
  have hlaw' : HasLaw (fun ω ↦ g ω ᵥ* (R ω).1) μG P := by
    have hsnd : HasLaw Prod.snd μG (μR.prod μG) :=
      ⟨measurable_snd.aemeasurable, by simp [Measure.map_snd_prod]⟩
    exact hsnd.fun_comp hpair'
  have hindep' : IndepFun R (fun ω ↦ g ω ᵥ* (R ω).1) P := by
    rw [indepFun_iff_map_prod_eq_prod_map_map hR hlaw'.aemeasurable, hpair'.map_eq, hlaw'.map_eq]
  exact ⟨hlaw', hindep'⟩

end GaussianInvariance

end Papers.arxiv_2410_05280
