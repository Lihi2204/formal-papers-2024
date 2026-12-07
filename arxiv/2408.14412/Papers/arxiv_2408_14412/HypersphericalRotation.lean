module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicholas P. Nurre, Saeid Tafazzol, Ehsan
   Taheri, "Expanding the Class of Quadratic Control-Lyapunov Functions for Low-Thrust
   Trajectory Optimization", arXiv:2408.14412 (v2), https://arxiv.org/abs/2408.14412v2. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.Order.Interval.Set.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperspherical Unit Vectors and N-Dimensional Rotation Matrix Parameterization

This module formalizes the minimal-parameter hyperspherical construction of `N × N` rotation
matrices used in `arXiv:2408.14412v2` to parameterize eigenvector frames of symmetric
positive-definite weighting matrices under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_14412.rotationMatrix2D`: planar `2 × 2` rotation matrix parameterized by a
  single angle `θ : ℝ`, together with orthogonality, unit determinant, and surjectivity onto
  `Matrix.specialOrthogonalGroup (Fin 2) ℝ` on `[0, 2π]`.
* `Papers.arxiv_2408_14412.hypersphericalUnitVec`: hyperspherical unit vector in `ℝ^(d + 1)`
  parameterized by `d` angles `φ : Fin d → ℝ`, together with its recursive decomposition, unit
  Euclidean norm, and box-constrained surjectivity onto the unit sphere for `1 ≤ d`.
* `Papers.arxiv_2408_14412.HypersphericalAngles` and
  `Papers.arxiv_2408_14412.hypersphericalAnglesLinearEquiv`: triangular array of
  `N * (N - 1) / 2` angle parameters and its `ℝ`-linear equivalence with
  `Fin (N * (N - 1) / 2) → ℝ`.
* `Papers.arxiv_2408_14412.NullSpaceBasisChoice` and
  `Papers.arxiv_2408_14412.algorithm1Rotation`: sequential null-space orthonormal basis interface
  and column-by-column rotation matrix parameterization, proved orthogonal and column-surjective
  up to final-column sign for every valid basis choice.
* `Papers.arxiv_2408_14412.orientedGramSchmidtBasis` and
  `Papers.arxiv_2408_14412.hypersphericalRotation`: canonical oriented sequential Gram-Schmidt
  instantiation yielding a determinant-one rotation matrix that maps `0` to `1`, agrees with
  `rotationMatrix2D` at `N = 2`, and surjects box-constrained angles onto `SO(N)`.

## Source correspondence

* Section "Symmetric Positive-Definite Matrix Parameterization", planar `2 × 2` rotation display
  (`main.tex` lines 98–102): `rotationMatrix2D`,
  `rotationMatrix2D_mem_specialOrthogonalGroup`,
  `exists_rotationMatrix2D_eq_of_mem_specialOrthogonalGroup`.
* Hyperspherical unit vector display `\label{eq:unit_vec}` (`main.tex` lines 104–113):
  `hypersphericalUnitVec`, `dotProduct_hypersphericalUnitVec_self`,
  `norm_toLp_hypersphericalUnitVec`, `exists_hypersphericalUnitVec_eq_of_dotProduct_eq_one`.
* Sequential rotation parameterization `\label{alg:rotation}` and parameter count `N(N - 1)/2`
  (`main.tex` lines 115–141): `HypersphericalAngles`, `sum_angle_counts`,
  `hypersphericalAnglesLinearEquiv`, `NullSpaceBasisChoice`, `algorithm1Rotation`,
  `algorithm1Rotation_mem_orthogonalGroup`, `orientedGramSchmidtBasis`,
  `hypersphericalRotation`, `hypersphericalRotation_mem_specialOrthogonalGroup`,
  `exists_hypersphericalRotation_eq_of_mem_specialOrthogonalGroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2408_14412

open scoped Matrix

/-! ### Planar 2D rotation matrix -/

/-- Planar `2 × 2` rotation matrix parameterized by angle `θ : ℝ`. -/
noncomputable def rotationMatrix2D (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Definitional unfolding of `rotationMatrix2D`. -/
theorem rotationMatrix2D_def (θ : ℝ) :
    rotationMatrix2D θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by
  rfl

/-- Top-left `(0, 0)` entry of `rotationMatrix2D θ`. -/
@[simp, grind =]
theorem rotationMatrix2D_apply_zero_zero (θ : ℝ) : rotationMatrix2D θ 0 0 = Real.cos θ := by rfl

/-- Top-right `(0, 1)` entry of `rotationMatrix2D θ`. -/
@[simp, grind =]
theorem rotationMatrix2D_apply_zero_one (θ : ℝ) : rotationMatrix2D θ 0 1 = -Real.sin θ := by rfl

/-- Bottom-left `(1, 0)` entry of `rotationMatrix2D θ`. -/
@[simp, grind =]
theorem rotationMatrix2D_apply_one_zero (θ : ℝ) : rotationMatrix2D θ 1 0 = Real.sin θ := by rfl

/-- Bottom-right `(1, 1)` entry of `rotationMatrix2D θ`. -/
@[simp, grind =]
theorem rotationMatrix2D_apply_one_one (θ : ℝ) : rotationMatrix2D θ 1 1 = Real.cos θ := by rfl

/-- At angle zero, `rotationMatrix2D` is the `2 × 2` identity matrix. -/
@[simp, grind =]
theorem rotationMatrix2D_zero : rotationMatrix2D 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotationMatrix2D]

/-- Angle addition becomes matrix multiplication under `rotationMatrix2D`. -/
theorem rotationMatrix2D_add (θ₁ θ₂ : ℝ) :
    rotationMatrix2D (θ₁ + θ₂) = rotationMatrix2D θ₁ * rotationMatrix2D θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Transposing `rotationMatrix2D θ` negates the rotation angle. -/
theorem transpose_rotationMatrix2D (θ : ℝ) :
    (rotationMatrix2D θ)ᵀ = rotationMatrix2D (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Columns of `rotationMatrix2D θ` are orthonormal. -/
@[simp, grind =]
theorem transpose_rotationMatrix2D_mul_self (θ : ℝ) :
    (rotationMatrix2D θ)ᵀ * rotationMatrix2D θ = 1 := by
  rw [transpose_rotationMatrix2D, ← rotationMatrix2D_add, neg_add_cancel, rotationMatrix2D_zero]

/-- Rows of `rotationMatrix2D θ` are orthonormal. -/
@[simp, grind =]
theorem mul_transpose_rotationMatrix2D_self (θ : ℝ) :
    rotationMatrix2D θ * (rotationMatrix2D θ)ᵀ = 1 := by
  rw [transpose_rotationMatrix2D, ← rotationMatrix2D_add, add_neg_cancel, rotationMatrix2D_zero]

/-- Every `rotationMatrix2D θ` has determinant `1`. -/
@[simp, grind =]
theorem det_rotationMatrix2D (θ : ℝ) : (rotationMatrix2D θ).det = 1 := by
  simp [Matrix.det_fin_two, sub_neg_eq_add, ← sq, Real.cos_sq_add_sin_sq]

/-- Every `rotationMatrix2D θ` belongs to `O(2)`. -/
theorem rotationMatrix2D_mem_orthogonalGroup (θ : ℝ) :
    rotationMatrix2D θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  exact mul_transpose_rotationMatrix2D_self θ

/-- Every `rotationMatrix2D θ` belongs to `SO(2)`. -/
theorem rotationMatrix2D_mem_specialOrthogonalGroup (θ : ℝ) :
    rotationMatrix2D θ ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨rotationMatrix2D_mem_orthogonalGroup θ, det_rotationMatrix2D θ⟩

private theorem exists_cos_sin_eq_of_sq_add_sq_eq_one {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi), Real.cos θ = x ∧ Real.sin θ = y := by
  have hx_sq : x ^ 2 ≤ 1 := by nlinarith [sq_nonneg y]
  let α : ℝ := Real.arccos x
  have hα_nonneg : 0 ≤ α := Real.arccos_nonneg x
  have hα_le_pi : α ≤ Real.pi := Real.arccos_le_pi x
  have hcos : Real.cos α = x := Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin : Real.sin α = |y| := by
    have hy_sq : 1 - x ^ 2 = y ^ 2 := by linarith
    rw [Real.sin_arccos, hy_sq, Real.sqrt_sq_eq_abs]
  by_cases hy : 0 ≤ y
  · exact ⟨α, ⟨hα_nonneg, by linarith [Real.pi_pos]⟩, hcos, by rw [hsin, abs_of_nonneg hy]⟩
  · have hy_neg : y < 0 := lt_of_not_ge hy
    have hshift : 2 * Real.pi - α = -α + 2 * Real.pi := by ring
    refine ⟨2 * Real.pi - α, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_, ?_⟩
    · rw [hshift, Real.cos_add_two_pi, Real.cos_neg, hcos]
    · rw [hshift, Real.sin_add_two_pi, Real.sin_neg, hsin, abs_of_neg hy_neg, neg_neg]

/-- Every matrix in `SO(2)` is realized by `rotationMatrix2D θ` for some `θ ∈ [0, 2π]`. -/
theorem exists_rotationMatrix2D_eq_of_mem_specialOrthogonalGroup
    {Q : Matrix (Fin 2) (Fin 2) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin 2) ℝ) :
    ∃ θ ∈ Set.Icc 0 (2 * Real.pi), rotationMatrix2D θ = Q := by
  obtain ⟨h00, h01, hsq⟩ := Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp hQ
  rw [h01, neg_sq] at hsq
  obtain ⟨θ, hθ_mem, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hsq
  refine ⟨θ, hθ_mem, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;> simp [hcos, hsin, h00, h01]

/-! ### Hyperspherical unit vector parameterization -/

/-- Hyperspherical unit vector in `ℝ^(d + 1)` constructed from `d` angles `φ : Fin d → ℝ`. -/
noncomputable def hypersphericalUnitVec {d : ℕ} (φ : Fin d → ℝ) : Fin (d + 1) → ℝ :=
  fun k ↦
    if hk : k.1 < d then
      (∏ j : Fin k.1, Real.sin (φ ⟨j.1, lt_trans j.2 hk⟩)) * Real.cos (φ ⟨k.1, hk⟩)
    else
      ∏ j : Fin d, Real.sin (φ j)

/-- Definitional unfolding of `hypersphericalUnitVec`. -/
theorem hypersphericalUnitVec_def {d : ℕ} (φ : Fin d → ℝ) (k : Fin (d + 1)) :
    hypersphericalUnitVec φ k =
      if hk : k.1 < d then
        (∏ j : Fin k.1, Real.sin (φ ⟨j.1, lt_trans j.2 hk⟩)) * Real.cos (φ ⟨k.1, hk⟩)
      else
        ∏ j : Fin d, Real.sin (φ j) := by
  rfl

/-- Coordinate `k` of `hypersphericalUnitVec φ` for `k.1 < d`. -/
theorem hypersphericalUnitVec_apply_of_lt {d : ℕ} (φ : Fin d → ℝ) {k : Fin (d + 1)}
    (hk : k.1 < d) :
    hypersphericalUnitVec φ k =
      (∏ j : Fin k.1, Real.sin (φ ⟨j.1, lt_trans j.2 hk⟩)) * Real.cos (φ ⟨k.1, hk⟩) := by
  simp [hypersphericalUnitVec, hk]

/-- Final coordinate `Fin.last d` of `hypersphericalUnitVec φ`. -/
@[simp, grind =]
theorem hypersphericalUnitVec_apply_last {d : ℕ} (φ : Fin d → ℝ) :
    hypersphericalUnitVec φ (Fin.last d) = ∏ j : Fin d, Real.sin (φ j) := by
  simp [hypersphericalUnitVec]

/-- In ambient dimension `1` (`d = 0`), `hypersphericalUnitVec` is constantly `![1]`. -/
@[simp, grind =]
theorem hypersphericalUnitVec_zero_dim (φ : Fin 0 → ℝ) : hypersphericalUnitVec φ = ![1] := by
  ext k; fin_cases k; simp [hypersphericalUnitVec]

/-- Recursive head-tail decomposition of `hypersphericalUnitVec` in dimension `d + 2`. -/
theorem hypersphericalUnitVec_succ {d : ℕ} (φ : Fin (d + 1) → ℝ) :
    hypersphericalUnitVec φ =
      Fin.cons (Real.cos (φ 0)) (Real.sin (φ 0) • hypersphericalUnitVec (Fin.tail φ)) := by
  ext k
  refine Fin.cases ?_ ?_ k
  · rw [Fin.cons_zero, hypersphericalUnitVec_apply_of_lt φ (Nat.zero_lt_succ d)]
    change (∏ j : Fin 0, Real.sin (φ ⟨j.1, _⟩)) * Real.cos (φ 0) = Real.cos (φ 0)
    simp
  · intro m
    simp only [Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    by_cases hm : m.1 < d
    · have hm' : (m.succ).1 < d + 1 := Nat.succ_lt_succ hm
      rw [hypersphericalUnitVec_apply_of_lt φ hm', hypersphericalUnitVec_apply_of_lt _ hm]
      change (∏ j : Fin (m.1 + 1), Real.sin (φ ⟨j.1, _⟩)) * Real.cos (φ ⟨m.1 + 1, hm'⟩) =
        Real.sin (φ 0) *
          ((∏ j : Fin m.1, Real.sin (Fin.tail φ ⟨j.1, _⟩)) * Real.cos (Fin.tail φ ⟨m.1, hm⟩))
      rw [Fin.prod_univ_succ, mul_assoc]; rfl
    · have hm_lt : m.1 < d + 1 := m.2
      have hm_eq : m = Fin.last d := Fin.ext (by simp; omega)
      subst hm_eq
      have hlast : (Fin.last d).succ = Fin.last (d + 1) := Fin.ext (by simp)
      rw [hlast, hypersphericalUnitVec_apply_last, hypersphericalUnitVec_apply_last,
        Fin.prod_univ_succ]; rfl

/-- At zero angles, `hypersphericalUnitVec` is the first standard basis vector `Pi.single 0 1`. -/
@[simp, grind =]
theorem hypersphericalUnitVec_zero_angles {d : ℕ} :
    hypersphericalUnitVec (0 : Fin d → ℝ) = Pi.single 0 1 := by
  induction d with
  | zero => ext k; fin_cases k; simp [hypersphericalUnitVec]
  | succ d _ => rw [hypersphericalUnitVec_succ]; ext k; refine Fin.cases ?_ ?_ k <;> simp

/-- Every `hypersphericalUnitVec φ` has unit Euclidean self-dot-product. -/
@[simp, grind =]
theorem dotProduct_hypersphericalUnitVec_self {d : ℕ} (φ : Fin d → ℝ) :
    hypersphericalUnitVec φ ⬝ᵥ hypersphericalUnitVec φ = 1 := by
  induction d with
  | zero => simp [dotProduct]
  | succ d ih =>
    rw [hypersphericalUnitVec_succ]
    unfold dotProduct
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Pi.smul_apply, smul_eq_mul]
    have hsum :
        (∑ i : Fin (d + 1),
          Real.sin (φ 0) * hypersphericalUnitVec (Fin.tail φ) i *
            (Real.sin (φ 0) * hypersphericalUnitVec (Fin.tail φ) i)) =
        Real.sin (φ 0) ^ 2 *
          (hypersphericalUnitVec (Fin.tail φ) ⬝ᵥ hypersphericalUnitVec (Fin.tail φ)) := by
      simp only [dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hsum, ih, mul_one]
    linarith [Real.cos_sq_add_sin_sq (φ 0), sq (Real.cos (φ 0))]

/-- Every `hypersphericalUnitVec φ` has unit Euclidean `L²` norm. -/
@[simp, grind =]
theorem norm_toLp_hypersphericalUnitVec {d : ℕ} (φ : Fin d → ℝ) :
    ‖WithLp.toLp 2 (hypersphericalUnitVec φ)‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  have hsq :
      (∑ i : Fin (d + 1), ‖(WithLp.toLp 2 (hypersphericalUnitVec φ)) i‖ ^ 2) =
        hypersphericalUnitVec φ ⬝ᵥ hypersphericalUnitVec φ := by
    simp only [dotProduct, Real.norm_eq_abs, sq_abs]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsq, dotProduct_hypersphericalUnitVec_self, Real.sqrt_one]

/-- Viewed in `EuclideanSpace ℝ (Fin (d + 1))`, `hypersphericalUnitVec φ` is on the unit sphere. -/
theorem toLp_hypersphericalUnitVec_mem_sphere {d : ℕ} (φ : Fin d → ℝ) :
    WithLp.toLp 2 (hypersphericalUnitVec φ) ∈
      Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
  simp [norm_toLp_hypersphericalUnitVec]

/-- Standard hyperspherical box bounds: polar angles lie in `[0, π]` and the final azimuthal angle
lies in `[0, 2π]`. -/
def SphereAnglesInBox {d : ℕ} (φ : Fin d → ℝ) : Prop :=
  ∀ j : Fin d,
    (j.1 + 1 < d → φ j ∈ Set.Icc 0 Real.pi) ∧
      (j.1 + 1 = d → φ j ∈ Set.Icc 0 (2 * Real.pi))

/-- Unfolding equivalence for `SphereAnglesInBox`. -/
theorem SphereAnglesInBox_iff {d : ℕ} {φ : Fin d → ℝ} :
    SphereAnglesInBox φ ↔
      ∀ j : Fin d,
        (j.1 + 1 < d → φ j ∈ Set.Icc 0 Real.pi) ∧
          (j.1 + 1 = d → φ j ∈ Set.Icc 0 (2 * Real.pi)) := by
  rfl

/-- The zero angle vector satisfies `SphereAnglesInBox`. -/
theorem sphereAnglesInBox_zero {d : ℕ} : SphereAnglesInBox (0 : Fin d → ℝ) :=
  fun _ ↦ ⟨fun _ ↦ ⟨le_rfl, Real.pi_pos.le⟩, fun _ ↦ ⟨le_rfl, by positivity⟩⟩

private theorem sphereAnglesInBox_cons {d : ℕ} {α : ℝ} (hα : α ∈ Set.Icc 0 Real.pi)
    {ψ : Fin (d + 1) → ℝ} (hψ : SphereAnglesInBox ψ) :
    SphereAnglesInBox (Fin.cons α ψ) := by
  intro j
  refine Fin.cases ⟨fun _ ↦ hα, fun h ↦ by simp only [Fin.val_zero] at h; omega⟩ ?_ j
  intro m
  exact ⟨fun hm ↦ (hψ m).1 (by simp only [Fin.val_succ] at hm; omega),
    fun hm ↦ (hψ m).2 (by simp only [Fin.val_succ] at hm; omega)⟩

private theorem dotProduct_self_nonneg {n : ℕ} (v : Fin n → ℝ) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (v i)

private theorem eq_zero_of_dotProduct_self_eq_zero {n : ℕ} {v : Fin n → ℝ} (hv : v ⬝ᵥ v = 0) :
    v = 0 := by
  have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ mul_self_nonneg (v i))).mp hv
  ext i; exact mul_self_eq_zero.mp (hall i (Finset.mem_univ i))

private theorem exists_hypersphericalUnitVec_succ_dim :
    ∀ (m : ℕ) {u : Fin (m + 2) → ℝ}, u ⬝ᵥ u = 1 →
      ∃ φ : Fin (m + 1) → ℝ, SphereAnglesInBox φ ∧ hypersphericalUnitVec φ = u
  | 0, u, hu => by
    have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by simpa [dotProduct, Fin.sum_univ_two, sq] using hu
    obtain ⟨θ, hθ_mem, hcos, hsin⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one hsq
    refine ⟨![θ], fun j ↦ by fin_cases j; exact ⟨fun h ↦ by simp at h, fun _ ↦ hθ_mem⟩, ?_⟩
    ext k; fin_cases k
    · simpa [hypersphericalUnitVec] using hcos
    · simpa [hypersphericalUnitVec] using hsin
  | m + 1, u, hu => by
    let w : Fin (m + 2) → ℝ := Fin.tail u
    have hu_split : u 0 * u 0 + w ⬝ᵥ w = 1 := by
      have h1 := hu; unfold dotProduct at h1; rw [Fin.sum_univ_succ] at h1; exact h1
    have hw_nonneg : 0 ≤ w ⬝ᵥ w := dotProduct_self_nonneg w
    let α : ℝ := Real.arccos (u 0)
    have hα_box : α ∈ Set.Icc 0 Real.pi := ⟨Real.arccos_nonneg (u 0), Real.arccos_le_pi (u 0)⟩
    have hcos : Real.cos α = u 0 := Real.cos_arccos (by nlinarith) (by nlinarith)
    have hw_eq : 1 - u 0 ^ 2 = w ⬝ᵥ w := by linarith [sq (u 0)]
    have hsin : Real.sin α = √(w ⬝ᵥ w) := by rw [Real.sin_arccos, hw_eq]
    by_cases hsin0 : Real.sin α = 0
    · have hw_zero_dot : w ⬝ᵥ w = 0 := by nlinarith [Real.sq_sqrt hw_nonneg]
      have hw_zero : w = 0 := eq_zero_of_dotProduct_self_eq_zero hw_zero_dot
      refine ⟨Fin.cons α 0, sphereAnglesInBox_cons hα_box sphereAnglesInBox_zero, ?_⟩
      rw [hypersphericalUnitVec_succ, Fin.cons_zero, Fin.tail_cons, hcos, hsin0, zero_smul,
        ← hw_zero, Fin.cons_self_tail]
    · have hsin_sq : Real.sin α ^ 2 = w ⬝ᵥ w := by rw [hsin, Real.sq_sqrt hw_nonneg]
      let w' : Fin (m + 2) → ℝ := (Real.sin α)⁻¹ • w
      have hw'_unit : w' ⬝ᵥ w' = 1 := by
        have hdot : w' ⬝ᵥ w' = (Real.sin α)⁻¹ ^ 2 * (w ⬝ᵥ w) := by
          simp only [w', dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        rw [hdot, ← hsin_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hsin0)]
      obtain ⟨ψ, hψ_box, hψ_eq⟩ := exists_hypersphericalUnitVec_succ_dim m hw'_unit
      refine ⟨Fin.cons α ψ, sphereAnglesInBox_cons hα_box hψ_box, ?_⟩
      rw [hypersphericalUnitVec_succ, Fin.cons_zero, Fin.tail_cons, hcos, hψ_eq,
        smul_inv_smul₀ hsin0, Fin.cons_self_tail]

/-- Every unit vector in `ℝ^(d + 1)` with `1 ≤ d` is realized by `hypersphericalUnitVec φ` for an
angle tuple `φ` satisfying `SphereAnglesInBox`. -/
theorem exists_hypersphericalUnitVec_eq_of_dotProduct_eq_one {d : ℕ} (hd : 1 ≤ d)
    {u : Fin (d + 1) → ℝ} (hu : u ⬝ᵥ u = 1) :
    ∃ φ : Fin d → ℝ, SphereAnglesInBox φ ∧ hypersphericalUnitVec φ = u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact exists_hypersphericalUnitVec_succ_dim m hu

/-- Euclidean unit-sphere surjectivity of `hypersphericalUnitVec` for `1 ≤ d`. -/
theorem exists_toLp_hypersphericalUnitVec_eq_of_mem_sphere {d : ℕ} (hd : 1 ≤ d)
    {u : EuclideanSpace ℝ (Fin (d + 1))}
    (hu : u ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) :
    ∃ φ : Fin d → ℝ, SphereAnglesInBox φ ∧ WithLp.toLp 2 (hypersphericalUnitVec φ) = u := by
  rw [EuclideanSpace.sphere_zero_eq 1 zero_le_one, Set.mem_ofPred_eq, one_pow] at hu
  have hdot : u.ofLp ⬝ᵥ u.ofLp = 1 := by simpa [dotProduct, sq] using hu
  obtain ⟨φ, hφ_box, hφ_eq⟩ := exists_hypersphericalUnitVec_eq_of_dotProduct_eq_one hd hdot
  exact ⟨φ, hφ_box, by rw [hφ_eq, WithLp.toLp_ofLp]⟩

/-- Sharpness of `1 ≤ d` in unit-sphere surjectivity: at `d = 0`, `![-1]` is not attained. -/
theorem not_exists_hypersphericalUnitVec_eq_neg_one :
    ¬ ∃ φ : Fin 0 → ℝ, hypersphericalUnitVec φ = ![-1] := by
  rintro ⟨φ, hφ⟩
  have h0 := congr_fun ((hypersphericalUnitVec_zero_dim φ).symm.trans hφ) 0
  norm_num at h0

/-! ### Triangular angle space and parameter count -/

/-- Triangular array of hyperspherical angles `θ i j` (`i : Fin N`, `j : Fin (N - 1 - i.1)`)
parameterizing an `N × N` rotation matrix. -/
abbrev HypersphericalAngles (N : ℕ) : Type :=
  (i : Fin N) → Fin (N - 1 - i.1) → ℝ

/-- Box constraints across all rows of a `HypersphericalAngles N` parameter array. -/
def AnglesInBox {N : ℕ} (θ : HypersphericalAngles N) : Prop :=
  ∀ i : Fin N, SphereAnglesInBox (θ i)

/-- Unfolding equivalence for `AnglesInBox`. -/
theorem AnglesInBox_iff {N : ℕ} {θ : HypersphericalAngles N} :
    AnglesInBox θ ↔ ∀ i : Fin N, SphereAnglesInBox (θ i) := by rfl

/-- The zero angle array satisfies `AnglesInBox`. -/
theorem anglesInBox_zero {N : ℕ} : AnglesInBox (0 : HypersphericalAngles N) :=
  fun _ ↦ sphereAnglesInBox_zero

/-- Total number of hyperspherical angles across steps `i = 0, ..., N - 1` is `N * (N - 1) / 2`. -/
theorem sum_angle_counts (N : ℕ) : (∑ i : Fin N, (N - 1 - i.1)) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ]
    have htail : (∑ i : Fin n, (n + 1 - 1 - (i.1 + 1))) = ∑ i : Fin n, (n - 1 - i.1) :=
      Finset.sum_congr rfl fun _ _ ↦ by omega
    rw [htail, ih]
    cases n with
    | zero => simp
    | succ m =>
      have hhead : m + 1 + 1 - 1 - 0 = m + 1 := by omega
      have hsub1 : m + 1 - 1 = m := by omega
      have hsub2 : m + 1 + 1 - 1 = m + 1 := by omega
      have hmul : (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) := by ring
      rw [hhead, hsub1, hsub2, hmul, Nat.add_mul_div_left _ _ (by positivity : 0 < 2),
        Nat.add_comm]

private noncomputable def angleIndexEquiv (N : ℕ) :
    (Σ i : Fin N, Fin (N - 1 - i.1)) ≃ Fin (N * (N - 1) / 2) :=
  Fintype.equivFinOfCardEq (by simp [sum_angle_counts])

/-- Linear equivalence flattening `HypersphericalAngles N` to `Fin (N * (N - 1) / 2) → ℝ`. -/
noncomputable def hypersphericalAnglesLinearEquiv (N : ℕ) :
    HypersphericalAngles N ≃ₗ[ℝ] (Fin (N * (N - 1) / 2) → ℝ) where
  toFun θ k := θ ((angleIndexEquiv N).symm k).1 ((angleIndexEquiv N).symm k).2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v i j := v (angleIndexEquiv N ⟨i, j⟩)
  left_inv θ := by ext i j; dsimp only; rw [Equiv.symm_apply_apply]
  right_inv v := by ext k; simp

/-- The real vector space `HypersphericalAngles N` has dimension `N * (N - 1) / 2`. -/
@[simp]
theorem finrank_hypersphericalAngles (N : ℕ) :
    Module.finrank ℝ (HypersphericalAngles N) = N * (N - 1) / 2 := by
  rw [(hypersphericalAnglesLinearEquiv N).finrank_eq, Module.finrank_fin_fun]

/-! ### Partial orthonormal frames and abstract null-space rotation algorithm -/

/-- Matrix in `ℝ^(N × k)` whose columns are `q 0, ..., q (k - 1)`. -/
def partialFrameMatrix {N k : ℕ} (q : Fin k → Fin N → ℝ) : Matrix (Fin N) (Fin k) ℝ :=
  Matrix.of fun r c ↦ q c r

/-- Definitional unfolding of `partialFrameMatrix`. -/
theorem partialFrameMatrix_def {N k : ℕ} (q : Fin k → Fin N → ℝ) :
    partialFrameMatrix q = Matrix.of fun r c ↦ q c r := by rfl

/-- Entry `(r, c)` of `partialFrameMatrix q` is `q c r`. -/
@[simp, grind =]
theorem partialFrameMatrix_apply {N k : ℕ} (q : Fin k → Fin N → ℝ) (r : Fin N) (c : Fin k) :
    partialFrameMatrix q r c = q c r := by rfl

/-- Column `c` of `partialFrameMatrix q` is `q c`. -/
@[simp, grind =]
theorem partialFrameMatrix_col {N k : ℕ} (q : Fin k → Fin N → ℝ) (c : Fin k) :
    (partialFrameMatrix q).col c = q c := by rfl

/-- Predicate asserting that the columns of `B : Matrix (Fin m) (Fin n) ℝ` are orthonormal. -/
def IsOrthonormalCols {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  Bᵀ * B = 1

/-- Unfolding equivalence for `IsOrthonormalCols`. -/
theorem isOrthonormalCols_iff {m n : ℕ} {B : Matrix (Fin m) (Fin n) ℝ} :
    IsOrthonormalCols B ↔ Bᵀ * B = 1 := by rfl

/-- Column-dot-product characterization of `IsOrthonormalCols (partialFrameMatrix q)`. -/
theorem isOrthonormalCols_partialFrameMatrix_iff {N k : ℕ} {q : Fin k → Fin N → ℝ} :
    IsOrthonormalCols (partialFrameMatrix q) ↔
      ∀ c₁ c₂ : Fin k, q c₁ ⬝ᵥ q c₂ = if c₁ = c₂ then 1 else 0 := by
  rw [isOrthonormalCols_iff, ← Matrix.ext_iff]
  simp [Matrix.mul_apply, dotProduct, Matrix.one_apply]

private theorem isOrthonormalCols_snoc {N k : ℕ} {q : Fin k → Fin N → ℝ}
    (hq : IsOrthonormalCols (partialFrameMatrix q)) {v : Fin N → ℝ}
    (hv_norm : v ⬝ᵥ v = 1) (hv_orth : ∀ c : Fin k, q c ⬝ᵥ v = 0) :
    IsOrthonormalCols (partialFrameMatrix (Fin.snoc q v)) := by
  rw [isOrthonormalCols_partialFrameMatrix_iff] at hq ⊢
  intro c₁ c₂
  refine Fin.lastCases ?_ ?_ c₁
  · refine Fin.lastCases (by simp [Fin.snoc_last, hv_norm]) (fun j₂ ↦ ?_) c₂
    have hne : Fin.last k ≠ j₂.castSucc := (Fin.castSucc_lt_last j₂).ne'
    simp only [Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
    rw [dotProduct_comm]; exact hv_orth j₂
  · intro j₁
    refine Fin.lastCases ?_ (fun j₂ ↦ by simp [Fin.snoc_castSucc, Fin.castSucc_inj, hq j₁ j₂]) c₂
    have hne : j₁.castSucc ≠ Fin.last k := (Fin.castSucc_lt_last j₁).ne
    simp only [Fin.snoc_last, Fin.snoc_castSucc, hne, ↓reduceIte]
    exact hv_orth j₁

/-- Family of orthonormal null-space basis routines for sequential rotation matrix construction:
at step `i : Fin N`, given `i.1` orthonormal columns `q`, `basis i q hq` returns an
`N × (N - 1 - i.1 + 1)` matrix with orthonormal columns orthogonal to `q`. -/
structure NullSpaceBasisChoice (N : ℕ) where
  /-- Orthonormal basis matrix for the null space of `(partialFrameMatrix q)ᵀ` at step `i`. -/
  basis : ∀ (i : Fin N) (q : Fin i.1 → Fin N → ℝ),
    IsOrthonormalCols (partialFrameMatrix q) → Matrix (Fin N) (Fin (N - 1 - i.1 + 1)) ℝ
  /-- Columns of `basis i q hq` are orthonormal. -/
  orthonormal_cols : ∀ i q hq, IsOrthonormalCols (basis i q hq)
  /-- Every column of `basis i q hq` lies in the null space of `(partialFrameMatrix q)ᵀ`. -/
  in_nullSpace : ∀ i q hq, (partialFrameMatrix q)ᵀ * (basis i q hq) = 0

private theorem dotProduct_mulVec_self_of_isOrthonormalCols {m n : ℕ}
    {B : Matrix (Fin m) (Fin n) ℝ} (hB : IsOrthonormalCols B)
    {u : Fin n → ℝ} (hu : u ⬝ᵥ u = 1) :
    (B *ᵥ u) ⬝ᵥ (B *ᵥ u) = 1 := by
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, hB, Matrix.vecMul_one, hu]

private theorem dotProduct_col_mulVec_eq_zero_of_in_nullSpace {N k n : ℕ}
    {q : Fin k → Fin N → ℝ} {B : Matrix (Fin N) (Fin n) ℝ}
    (hnull : (partialFrameMatrix q)ᵀ * B = 0) (u : Fin n → ℝ) (c : Fin k) :
    q c ⬝ᵥ (B *ᵥ u) = 0 := by
  have h0 : ((partialFrameMatrix q)ᵀ *ᵥ (B *ᵥ u)) c = 0 := by
    rw [Matrix.mulVec_mulVec, hnull, Matrix.zero_mulVec, Pi.zero_apply]
  simpa [Matrix.mulVec, dotProduct] using h0

/-- Single column-append step of sequential rotation construction at step `k < N`. -/
noncomputable def algorithm1Step {N k : ℕ} (C : NullSpaceBasisChoice N) (hk : k < N)
    (prev : { q : Fin k → Fin N → ℝ // IsOrthonormalCols (partialFrameMatrix q) })
    (φ : Fin (N - 1 - k) → ℝ) :
    { q : Fin (k + 1) → Fin N → ℝ // IsOrthonormalCols (partialFrameMatrix q) } :=
  let i : Fin N := ⟨k, hk⟩
  let B := C.basis i prev.1 prev.2
  ⟨Fin.snoc prev.1 (B *ᵥ hypersphericalUnitVec φ),
    isOrthonormalCols_snoc prev.2
      (dotProduct_mulVec_self_of_isOrthonormalCols (C.orthonormal_cols i prev.1 prev.2)
        (dotProduct_hypersphericalUnitVec_self φ))
      (dotProduct_col_mulVec_eq_zero_of_in_nullSpace (C.in_nullSpace i prev.1 prev.2)
        (hypersphericalUnitVec φ))⟩

/-- Partial orthonormal frame built after `k` iterations (`0 ≤ k ≤ N`) of sequential projection. -/
noncomputable def algorithm1PartialFrame {N : ℕ} (C : NullSpaceBasisChoice N)
    (θ : HypersphericalAngles N) :
    ∀ (k : ℕ), k ≤ N → { q : Fin k → Fin N → ℝ // IsOrthonormalCols (partialFrameMatrix q) }
  | 0, _ =>
    ⟨Fin.elim0, by rw [isOrthonormalCols_partialFrameMatrix_iff]; intro c₁; exact c₁.elim0⟩
  | k + 1, hk =>
    algorithm1Step C hk (algorithm1PartialFrame C θ k (Nat.le_of_succ_le hk)) (θ ⟨k, hk⟩)

private theorem algorithm1PartialFrame_lt {N : ℕ} (C : NullSpaceBasisChoice N)
    (θ : HypersphericalAngles N) {k₁ k₂ : ℕ} (hk₁ : k₁ ≤ N) (hk₂ : k₂ ≤ N) (hle : k₁ ≤ k₂)
    (c : Fin k₁) :
    (algorithm1PartialFrame C θ k₂ hk₂).1 ⟨c.1, lt_of_lt_of_le c.2 hle⟩ =
      (algorithm1PartialFrame C θ k₁ hk₁).1 c := by
  induction k₂ with
  | zero =>
    have hk10 : k₁ = 0 := Nat.eq_zero_of_le_zero hle
    subst hk10; exact c.elim0
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le hle with rfl | hlt
    · rfl
    · have hle' : k₁ ≤ m := Nat.lt_succ_iff.mp hlt
      have hsnoc :
          (algorithm1PartialFrame C θ (m + 1) hk₂).1 ⟨c.1, lt_of_lt_of_le c.2 hle⟩ =
            (algorithm1PartialFrame C θ m (Nat.le_of_succ_le hk₂)).1
              ⟨c.1, lt_of_lt_of_le c.2 hle'⟩ := by
        simp only [algorithm1PartialFrame, algorithm1Step]
        exact Fin.snoc_castSucc _ _ ⟨c.1, lt_of_lt_of_le c.2 hle'⟩
      rw [hsnoc, ih (Nat.le_of_succ_le hk₂) hle']

private theorem algorithm1PartialFrame_congr {N : ℕ} (C : NullSpaceBasisChoice N)
    {θ₁ θ₂ : HypersphericalAngles N} {k : ℕ} (hk : k ≤ N)
    (hθ : ∀ m : Fin N, m.1 < k → θ₁ m = θ₂ m) :
    algorithm1PartialFrame C θ₁ k hk = algorithm1PartialFrame C θ₂ k hk := by
  induction k with
  | zero => simp [algorithm1PartialFrame]
  | succ m ih =>
    have hprev := ih (Nat.le_of_succ_le hk) fun j hj ↦ hθ j (Nat.lt_succ_of_lt hj)
    have hm : θ₁ ⟨m, hk⟩ = θ₂ ⟨m, hk⟩ := hθ ⟨m, hk⟩ (Nat.lt_succ_self m)
    simp only [algorithm1PartialFrame]
    rw [hprev, hm]

/-- Sequential `N`-dimensional rotation matrix parameterization associated with a null-space
orthonormal basis routine `C` and angle array `θ`. -/
noncomputable def algorithm1Rotation {N : ℕ} (C : NullSpaceBasisChoice N)
    (θ : HypersphericalAngles N) : Matrix (Fin N) (Fin N) ℝ :=
  partialFrameMatrix (algorithm1PartialFrame C θ N le_rfl).1

/-- Definitional unfolding of `algorithm1Rotation`. -/
theorem algorithm1Rotation_def {N : ℕ} (C : NullSpaceBasisChoice N)
    (θ : HypersphericalAngles N) :
    algorithm1Rotation C θ = partialFrameMatrix (algorithm1PartialFrame C θ N le_rfl).1 := by
  rfl

/-- Explicit formula for column `i` of `algorithm1Rotation C θ` via null-space basis projection. -/
theorem algorithm1Rotation_col {N : ℕ} (C : NullSpaceBasisChoice N)
    (θ : HypersphericalAngles N) (i : Fin N) :
    (algorithm1Rotation C θ).col i =
      let prev := algorithm1PartialFrame C θ i.1 (Nat.le_of_lt i.2)
      C.basis i prev.1 prev.2 *ᵥ hypersphericalUnitVec (θ i) := by
  change (algorithm1PartialFrame C θ N le_rfl).1 i = _
  have hlt := algorithm1PartialFrame_lt C θ i.2 le_rfl i.2 (Fin.last i.1)
  have hi_eta : (⟨(Fin.last i.1).1, lt_of_lt_of_le (Fin.last i.1).2 i.2⟩ : Fin N) = i :=
    Fin.ext rfl
  rw [hi_eta] at hlt
  rw [hlt]
  simp [algorithm1PartialFrame, algorithm1Step]

/-- Columns of `algorithm1Rotation C θ` are orthonormal (`Qᵀ * Q = 1`). -/
@[simp, grind =]
theorem transpose_algorithm1Rotation_mul_self {N : ℕ} (C : NullSpaceBasisChoice N)
    (θ : HypersphericalAngles N) :
    (algorithm1Rotation C θ)ᵀ * algorithm1Rotation C θ = 1 :=
  (algorithm1PartialFrame C θ N le_rfl).2

/-- Every `algorithm1Rotation C θ` belongs to the orthogonal group `O(N)`. -/
theorem algorithm1Rotation_mem_orthogonalGroup {N : ℕ} (C : NullSpaceBasisChoice N)
    (θ : HypersphericalAngles N) :
    algorithm1Rotation C θ ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  exact transpose_algorithm1Rotation_mul_self C θ

/-- Rows of `algorithm1Rotation C θ` are orthonormal (`Q * Qᵀ = 1`). -/
@[simp, grind =]
theorem mul_transpose_algorithm1Rotation_self {N : ℕ} (C : NullSpaceBasisChoice N)
    (θ : HypersphericalAngles N) :
    algorithm1Rotation C θ * (algorithm1Rotation C θ)ᵀ = 1 := by
  have h := algorithm1Rotation_mem_orthogonalGroup C θ
  rwa [Matrix.mem_orthogonalGroup_iff] at h

private def combinedFrameMatrix {N : ℕ} (i : Fin N) (q : Fin i.1 → Fin N → ℝ)
    (B : Matrix (Fin N) (Fin (N - 1 - i.1 + 1)) ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun r c ↦
    if hc : c.1 < i.1 then q ⟨c.1, hc⟩ r
    else B r ⟨c.1 - i.1, by omega⟩

private theorem combinedFrameMatrix_mem_orthogonalGroup {N : ℕ} (i : Fin N)
    {q : Fin i.1 → Fin N → ℝ} (hq : IsOrthonormalCols (partialFrameMatrix q))
    {B : Matrix (Fin N) (Fin (N - 1 - i.1 + 1)) ℝ}
    (hB : IsOrthonormalCols B) (hnull : (partialFrameMatrix q)ᵀ * B = 0) :
    combinedFrameMatrix i q B ∈ Matrix.orthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff', ← Matrix.ext_iff]
  intro c₁ c₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, combinedFrameMatrix, Matrix.of_apply,
    Matrix.one_apply]
  by_cases hc₁ : c₁.1 < i.1 <;> by_cases hc₂ : c₂.1 < i.1
  · simp only [hc₁, hc₂, ↓reduceDIte]
    simpa [dotProduct, Fin.ext_iff] using
      (isOrthonormalCols_partialFrameMatrix_iff.mp hq) ⟨c₁.1, hc₁⟩ ⟨c₂.1, hc₂⟩
  · have hne : c₁ ≠ c₂ := fun h ↦ hc₂ (h ▸ hc₁)
    simp only [hc₁, hc₂, ↓reduceDIte, hne, ↓reduceIte]
    simpa [Matrix.mul_apply] using congr_fun (congr_fun hnull ⟨c₁.1, hc₁⟩) ⟨c₂.1 - i.1, by omega⟩
  · have hne : c₁ ≠ c₂ := fun h ↦ hc₁ (h ▸ hc₂)
    simp only [hc₁, hc₂, ↓reduceDIte, hne, ↓reduceIte]
    have h0 := congr_fun (congr_fun hnull ⟨c₂.1, hc₂⟩) ⟨c₁.1 - i.1, by omega⟩
    have hcomm :
        (∑ x : Fin N, B x ⟨c₁.1 - i.1, by omega⟩ * q ⟨c₂.1, hc₂⟩ x) =
          ∑ x : Fin N, q ⟨c₂.1, hc₂⟩ x * B x ⟨c₁.1 - i.1, by omega⟩ :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm]; simpa [Matrix.mul_apply] using h0
  · simp only [hc₁, hc₂, ↓reduceDIte]
    have hB' := congr_fun (congr_fun hB ⟨c₁.1 - i.1, by omega⟩) ⟨c₂.1 - i.1, by omega⟩
    have hiff : (⟨c₁.1 - i.1, by omega⟩ : Fin (N - 1 - i.1 + 1)) = ⟨c₂.1 - i.1, by omega⟩ ↔
        c₁ = c₂ := by simp [Fin.ext_iff]; omega
    simpa [Matrix.mul_apply, Matrix.one_apply, hiff] using hB'

private theorem partialFrame_mul_transpose_add_basis_mul_transpose {N : ℕ} (i : Fin N)
    {q : Fin i.1 → Fin N → ℝ} (hq : IsOrthonormalCols (partialFrameMatrix q))
    {B : Matrix (Fin N) (Fin (N - 1 - i.1 + 1)) ℝ}
    (hB : IsOrthonormalCols B) (hnull : (partialFrameMatrix q)ᵀ * B = 0) :
    partialFrameMatrix q * (partialFrameMatrix q)ᵀ + B * Bᵀ = 1 := by
  have hM := (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp
    (combinedFrameMatrix_mem_orthogonalGroup i hq hB hnull)
  rw [← hM]
  ext r₁ r₂
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, partialFrameMatrix_apply,
    combinedFrameMatrix, Matrix.of_apply]
  let e : Fin i.1 ⊕ Fin (N - 1 - i.1 + 1) ≃ Fin N :=
    finSumFinEquiv.trans (Fin.castOrderIso (by omega)).toEquiv
  rw [← e.sum_comp, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun a _ ↦ by simp [e]
  · refine Finset.sum_congr rfl fun b _ ↦ ?_
    have hb : ¬ (e (Sum.inr b)).1 < i.1 := by simp [e]
    have hsub : (⟨(e (Sum.inr b)).1 - i.1, by omega⟩ : Fin (N - 1 - i.1 + 1)) = b := by
      ext; simp [e]
    simp [hb, hsub]

private theorem mulVec_transpose_mulVec_of_orth {N : ℕ} (i : Fin N)
    {q : Fin i.1 → Fin N → ℝ} (hq : IsOrthonormalCols (partialFrameMatrix q))
    {B : Matrix (Fin N) (Fin (N - 1 - i.1 + 1)) ℝ}
    (hB : IsOrthonormalCols B) (hnull : (partialFrameMatrix q)ᵀ * B = 0)
    {w : Fin N → ℝ} (hw_unit : w ⬝ᵥ w = 1) (hw_orth : ∀ c : Fin i.1, q c ⬝ᵥ w = 0) :
    B *ᵥ (Bᵀ *ᵥ w) = w ∧ (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) = 1 := by
  have hpart := partialFrame_mul_transpose_add_basis_mul_transpose i hq hB hnull
  have hPw : (partialFrameMatrix q)ᵀ *ᵥ w = 0 := by
    ext c; simpa [Matrix.mulVec, dotProduct] using hw_orth c
  have hBw : B *ᵥ (Bᵀ *ᵥ w) = w := by
    calc
      B *ᵥ (Bᵀ *ᵥ w) = (partialFrameMatrix q * (partialFrameMatrix q)ᵀ + B * Bᵀ) *ᵥ w := by
        rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hPw,
          Matrix.mulVec_zero, zero_add]
      _ = 1 *ᵥ w := by rw [hpart]
      _ = w := Matrix.one_mulVec w
  refine ⟨hBw, ?_⟩
  calc
    (Bᵀ *ᵥ w) ⬝ᵥ (Bᵀ *ᵥ w) = w ⬝ᵥ (B *ᵥ (Bᵀ *ᵥ w)) := by
      rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, dotProduct_comm]
    _ = w ⬝ᵥ w := by rw [hBw]
    _ = 1 := hw_unit

private theorem exists_angles_matching_prefix {N : ℕ} (C : NullSpaceBasisChoice N)
    {U : Matrix (Fin N) (Fin N) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    ∀ (k : ℕ) (hk : k ≤ N - 1),
      ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧
        ∀ c : Fin k,
          (algorithm1PartialFrame C θ k (by omega)).1 c = U.col ⟨c.1, by omega⟩ := by
  have hUtU := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hU
  have hU_dot : ∀ a b : Fin N, U.col a ⬝ᵥ U.col b = if a = b then 1 else 0 := fun a b ↦ by
    simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using congr_fun (congr_fun hUtU a) b
  intro k hk
  induction k with
  | zero => exact ⟨0, anglesInBox_zero, fun c ↦ c.elim0⟩
  | succ m ih =>
    obtain ⟨θ₀, hθ₀_box, hθ₀_cols⟩ := ih (Nat.le_of_succ_le hk)
    have hm_lt : m < N := by omega
    let i : Fin N := ⟨m, hm_lt⟩
    let prev := algorithm1PartialFrame C θ₀ m (by omega)
    let w := U.col i
    have hw_unit : w ⬝ᵥ w = 1 := by simpa [w] using hU_dot i i
    have hw_orth : ∀ c : Fin i.1, prev.1 c ⬝ᵥ w = 0 := fun c ↦ by
      rw [hθ₀_cols c]
      have hne : (⟨c.1, by omega⟩ : Fin N) ≠ i := by simp [i, Fin.ext_iff, c.2.ne]
      simpa [w, hne] using hU_dot ⟨c.1, by omega⟩ i
    obtain ⟨hBw, hu_unit⟩ :=
      mulVec_transpose_mulVec_of_orth i prev.2 (C.orthonormal_cols i prev.1 prev.2)
        (C.in_nullSpace i prev.1 prev.2) hw_unit hw_orth
    have hd : 1 ≤ N - 1 - i.1 := by simp [i]; omega
    obtain ⟨φ, hφ_box, hφ_eq⟩ := exists_hypersphericalUnitVec_eq_of_dotProduct_eq_one hd hu_unit
    let θ : HypersphericalAngles N := Function.update θ₀ i φ
    have hθ_box : AnglesInBox θ := fun j ↦ by
      by_cases hj : j = i
      · subst hj; simpa [θ] using hφ_box
      · simpa [θ, hj] using hθ₀_box j
    have hcongr : algorithm1PartialFrame C θ m (by omega) = prev :=
      algorithm1PartialFrame_congr C (by omega) fun j hj ↦ by
        have hj_ne : j ≠ i := by simp [i, Fin.ext_iff]; omega
        simp [θ, hj_ne]
    refine ⟨θ, hθ_box, fun c ↦ ?_⟩
    simp only [algorithm1PartialFrame]
    rw [hcongr]
    refine Fin.lastCases ?_ (fun c₀ ↦ ?_) c
    · simp only [algorithm1Step, Fin.snoc_last]
      have hθi : θ i = φ := Function.update_self i φ θ₀
      change C.basis i prev.1 prev.2 *ᵥ hypersphericalUnitVec (θ i) = U.col i
      rw [hθi, hφ_eq]; exact hBw
    · simp only [algorithm1Step, Fin.snoc_castSucc]
      exact hθ₀_cols c₀

/-- For every orthogonal matrix `U ∈ O(N)` and any null-space basis routine `C`, there exist
box-constrained angles `θ` and a sign `s ∈ {1, -1}` such that `algorithm1Rotation C θ` matches
columns `0, ..., N - 2` of `U` and matches the final column up to `s`. -/
theorem exists_algorithm1Rotation_col_eq_up_to_last_sign {N : ℕ} (C : NullSpaceBasisChoice N)
    {U : Matrix (Fin N) (Fin N) ℝ} (hU : U ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧
      ∃ s ∈ ({1, -1} : Set ℝ), ∀ j : Fin N,
        if j.1 + 1 < N then (algorithm1Rotation C θ).col j = U.col j
        else (algorithm1Rotation C θ).col j = s • U.col j := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, anglesInBox_zero, 1, by simp, fun j ↦ j.elim0⟩
  · obtain ⟨θ, hθ_box, hθ_cols⟩ := exists_angles_matching_prefix C hU (N - 1) le_rfl
    have hUtU := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hU
    have hU_dot : ∀ a b : Fin N, U.col a ⬝ᵥ U.col b = if a = b then 1 else 0 := fun a b ↦ by
      simpa [Matrix.mul_apply, dotProduct, Matrix.one_apply] using congr_fun (congr_fun hUtU a) b
    let i_last : Fin N := ⟨N - 1, by omega⟩
    let prev := algorithm1PartialFrame C θ (N - 1) (by omega)
    let B := C.basis i_last prev.1 prev.2
    let w := U.col i_last
    have hw_unit : w ⬝ᵥ w = 1 := by simpa [w] using hU_dot i_last i_last
    have hw_orth : ∀ c : Fin i_last.1, prev.1 c ⬝ᵥ w = 0 := fun c ↦ by
      rw [hθ_cols c]
      have hne : (⟨c.1, by omega⟩ : Fin N) ≠ i_last := by simp [i_last, Fin.ext_iff, c.2.ne]
      simpa [w, hne] using hU_dot ⟨c.1, by omega⟩ i_last
    obtain ⟨hBw, hu_unit⟩ :=
      mulVec_transpose_mulVec_of_orth i_last prev.2 (C.orthonormal_cols i_last prev.1 prev.2)
        (C.in_nullSpace i_last prev.1 prev.2) hw_unit hw_orth
    let u := Bᵀ *ᵥ w
    have hd0 : N - 1 - i_last.1 = 0 := by simp [i_last]
    have hsub : Subsingleton (Fin (N - 1 - i_last.1 + 1)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by simp [hd0])
    have hu0_sq : u 0 ^ 2 = 1 := by
      have hsum : u ⬝ᵥ u = u 0 * u 0 := by
        simp only [dotProduct]
        exact Finset.sum_eq_single 0 (fun b _ hb ↦ absurd (Subsingleton.elim b 0) hb) (by simp)
      nlinarith [hu_unit]
    let s : ℝ := u 0
    have hs_mem : s ∈ ({1, -1} : Set ℝ) := by
      rcases sq_eq_one_iff.mp hu0_sq with hs1 | hs1 <;> simp [s, hs1]
    refine ⟨θ, hθ_box, s, hs_mem, fun j ↦ ?_⟩
    by_cases hj : j.1 + 1 < N
    · simp only [hj, ↓reduceIte, algorithm1Rotation, partialFrameMatrix_col]
      exact (algorithm1PartialFrame_lt C θ (k₁ := N - 1) (k₂ := N) (by omega) le_rfl
        (by omega) ⟨j.1, by omega⟩).trans (hθ_cols ⟨j.1, by omega⟩)
    · simp only [hj, ↓reduceIte]
      have hj_eq : j = i_last := Fin.ext (by simp [i_last]; omega)
      subst hj_eq
      rw [algorithm1Rotation_col]
      have hunit_eq : s • hypersphericalUnitVec (θ i_last) = u := by
        ext a
        rcases Subsingleton.elim a 0 with rfl
        have hv0 : hypersphericalUnitVec (θ i_last) 0 = 1 := by
          rw [Subsingleton.elim (0 : Fin (N - 1 - i_last.1 + 1)) (Fin.last _),
            hypersphericalUnitVec_apply_last]
          have hempty : IsEmpty (Fin (N - 1 - i_last.1)) := by rw [hd0]; infer_instance
          simp
        simp [s, hv0]
      have hcol : s • (B *ᵥ hypersphericalUnitVec (θ i_last)) = w := by
        rw [← Matrix.mulVec_smul, hunit_eq, hBw]
      calc
        B *ᵥ hypersphericalUnitVec (θ i_last) =
            (s * s) • (B *ᵥ hypersphericalUnitVec (θ i_last)) := by
          have hss : s * s = 1 := by nlinarith [hu0_sq]
          rw [hss, one_smul]
        _ = s • (s • (B *ᵥ hypersphericalUnitVec (θ i_last))) := mul_smul s s _
        _ = s • w := by rw [hcol]

/-! ### Canonical oriented sequential Gram-Schmidt basis and `SO(N)` parameterization -/

private def gsResidual {N k : ℕ} (u : Fin k → Fin N → ℝ) (r : Fin N) : Fin N → ℝ :=
  Pi.single r 1 - ∑ c : Fin k, (u c r) • u c

private theorem dotProduct_gsResidual {N k : ℕ} {u : Fin k → Fin N → ℝ}
    (hu : IsOrthonormalCols (partialFrameMatrix u)) (c₀ : Fin k) (r : Fin N) :
    u c₀ ⬝ᵥ gsResidual u r = 0 := by
  have hu' := isOrthonormalCols_partialFrameMatrix_iff.mp hu
  simp [gsResidual, dotProduct_sub, dotProduct_single, dotProduct_sum, dotProduct_smul, hu']

private theorem gsResidual_dotProduct_self {N k : ℕ} {u : Fin k → Fin N → ℝ}
    (hu : IsOrthonormalCols (partialFrameMatrix u)) (r : Fin N) :
    gsResidual u r ⬝ᵥ gsResidual u r = 1 - ∑ c : Fin k, u c r ^ 2 := by
  calc
    gsResidual u r ⬝ᵥ gsResidual u r =
        gsResidual u r ⬝ᵥ Pi.single r 1 - ∑ c : Fin k, u c r * (gsResidual u r ⬝ᵥ u c) := by
      simp only [gsResidual, dotProduct_sub, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    _ = gsResidual u r r := by
      have horth : ∀ c : Fin k, gsResidual u r ⬝ᵥ u c = 0 := fun c ↦ by
        rw [dotProduct_comm, dotProduct_gsResidual hu c r]
      simp [horth, dotProduct_single]
    _ = 1 - ∑ c : Fin k, u c r ^ 2 := by simp [gsResidual, sq]

private theorem exists_gsResidual_ne_zero {N k : ℕ} {u : Fin k → Fin N → ℝ}
    (hu : IsOrthonormalCols (partialFrameMatrix u)) (hk : k < N) :
    ∃ r : Fin N, gsResidual u r ≠ 0 := by
  by_contra hall
  push Not at hall
  have hsum_zero : (∑ r : Fin N, (gsResidual u r ⬝ᵥ gsResidual u r)) = 0 := by simp [hall]
  have hsum_val : (∑ r : Fin N, (gsResidual u r ⬝ᵥ gsResidual u r)) = (N : ℝ) - (k : ℝ) := by
    have h1 :
        (∑ r : Fin N, (gsResidual u r ⬝ᵥ gsResidual u r)) =
          (N : ℝ) - ∑ r : Fin N, ∑ c : Fin k, u c r ^ 2 := by
      simp [gsResidual_dotProduct_self hu, Finset.sum_sub_distrib]
    rw [h1, Finset.sum_comm]
    have hu' := isOrthonormalCols_partialFrameMatrix_iff.mp hu
    have hcol : ∀ c : Fin k, (∑ r : Fin N, u c r ^ 2) = 1 := fun c ↦ by
      simpa [dotProduct, sq] using hu' c c
    simp [hcol]
  linarith [ (Nat.cast_lt (α := ℝ)).mpr hk ]

private noncomputable def gsPivot {N k : ℕ} (u : Fin k → Fin N → ℝ)
    (hu : IsOrthonormalCols (partialFrameMatrix u)) (hk : k < N) : Fin N :=
  let S : Finset (Fin N) :=
    @Finset.filter (Fin N) (fun r ↦ gsResidual u r ≠ 0) (Classical.decPred _) Finset.univ
  have hS : S.Nonempty := by
    obtain ⟨r, hr⟩ := exists_gsResidual_ne_zero hu hk
    exact ⟨r, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ r, hr⟩⟩
  S.min' hS

private theorem gsResidual_gsPivot_ne_zero {N k : ℕ} (u : Fin k → Fin N → ℝ)
    (hu : IsOrthonormalCols (partialFrameMatrix u)) (hk : k < N) :
    gsResidual u (gsPivot u hu hk) ≠ 0 := by
  let S : Finset (Fin N) :=
    @Finset.filter (Fin N) (fun r ↦ gsResidual u r ≠ 0) (Classical.decPred _) Finset.univ
  have hS : S.Nonempty := by
    obtain ⟨r, hr⟩ := exists_gsResidual_ne_zero hu hk
    exact ⟨r, (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ r, hr⟩⟩
  exact ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp (Finset.min'_mem S hS)).2

private theorem gsPivot_le_of_ne_zero {N k : ℕ} (u : Fin k → Fin N → ℝ)
    (hu : IsOrthonormalCols (partialFrameMatrix u)) (hk : k < N)
    {r : Fin N} (hr : gsResidual u r ≠ 0) :
    gsPivot u hu hk ≤ r := by
  let S : Finset (Fin N) :=
    @Finset.filter (Fin N) (fun r ↦ gsResidual u r ≠ 0) (Classical.decPred _) Finset.univ
  exact Finset.min'_le S r
    ((@Finset.mem_filter _ _ (Classical.decPred _) _ _).mpr ⟨Finset.mem_univ r, hr⟩)

private noncomputable def gsStep {N k : ℕ} (u : Fin k → Fin N → ℝ)
    (hu : IsOrthonormalCols (partialFrameMatrix u)) (hk : k < N) :
    { u' : Fin (k + 1) → Fin N → ℝ // IsOrthonormalCols (partialFrameMatrix u') } :=
  let r₀ := gsPivot u hu hk
  let w := gsResidual u r₀
  let v : Fin N → ℝ := (√(w ⬝ᵥ w))⁻¹ • w
  ⟨Fin.snoc u v, isOrthonormalCols_snoc hu
    (by
      have hr₀_ne : w ≠ 0 := gsResidual_gsPivot_ne_zero u hu hk
      have hw_pos : 0 < w ⬝ᵥ w :=
        (lt_or_eq_of_le (dotProduct_self_nonneg w)).resolve_right fun hz ↦
          hr₀_ne (eq_zero_of_dotProduct_self_eq_zero hz.symm)
      have hdot : v ⬝ᵥ v = (√(w ⬝ᵥ w))⁻¹ ^ 2 * (w ⬝ᵥ w) := by
        simp only [v, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [hdot, inv_pow, Real.sq_sqrt hw_pos.le, inv_mul_cancel₀ hw_pos.ne'])
    (fun c ↦ by simp only [v]; rw [dotProduct_smul, dotProduct_gsResidual hu c r₀, smul_zero])⟩

private theorem gsStep_castSucc {N k : ℕ} (u : Fin k → Fin N → ℝ)
    (hu : IsOrthonormalCols (partialFrameMatrix u)) (hk : k < N) (c : Fin k) :
    (gsStep u hu hk).1 c.castSucc = u c := by simp [gsStep]

private theorem gsStep_stdPrefix {N k : ℕ} (u : Fin k → Fin N → ℝ)
    (hu : IsOrthonormalCols (partialFrameMatrix u)) (hk : k < N)
    (hstd : ∀ c : Fin k, u c = Pi.single ⟨c.1, lt_trans c.2 hk⟩ 1) :
    (gsStep u hu hk).1 (Fin.last k) = Pi.single ⟨k, hk⟩ 1 := by
  have hw_lt : ∀ r : Fin N, r.1 < k → gsResidual u r = 0 := by
    intro r hr
    let c₀ : Fin k := ⟨r.1, hr⟩
    ext s
    simp only [gsResidual, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.zero_apply]
    have hsum : (∑ c : Fin k, u c r * u c s) = (Pi.single r (1 : ℝ) : Fin N → ℝ) s := by
      rw [Finset.sum_eq_single c₀]
      · have hc₀ : (⟨c₀.1, lt_trans c₀.2 hk⟩ : Fin N) = r := Fin.ext rfl
        rw [hstd c₀, hc₀]; simp [Pi.single_apply]
      · intro c _ hc
        have hcr : u c r = 0 := by
          rw [hstd c, Pi.single_eq_of_ne]
          exact fun heq ↦ hc (Fin.ext (by simpa [c₀, Fin.ext_iff] using heq.symm))
        simp [hcr]
      · simp
    linarith
  have hw_eq : gsResidual u ⟨k, hk⟩ = Pi.single ⟨k, hk⟩ 1 := by
    ext s
    simp only [gsResidual, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hsum : (∑ c : Fin k, u c ⟨k, hk⟩ * u c s) = 0 :=
      Finset.sum_eq_zero fun c _ ↦ by
        rw [hstd c, Pi.single_eq_of_ne (by simp [Fin.ext_iff, c.2.ne']), zero_mul]
    linarith
  have hwk_ne : gsResidual u ⟨k, hk⟩ ≠ 0 := fun h0 ↦ by
    simpa using congr_fun (hw_eq.symm.trans h0) ⟨k, hk⟩
  have hpivot : gsPivot u hu hk = ⟨k, hk⟩ :=
    le_antisymm (gsPivot_le_of_ne_zero u hu hk hwk_ne) <| by
      by_contra hlt; push Not at hlt
      exact gsResidual_gsPivot_ne_zero u hu hk (hw_lt _ hlt)
  have hdot_one :
      ((Pi.single ⟨k, hk⟩ (1 : ℝ) : Fin N → ℝ) ⬝ᵥ (Pi.single ⟨k, hk⟩ (1 : ℝ) : Fin N → ℝ)) =
        1 := by simp
  simp only [gsStep, Fin.snoc_last]
  rw [hpivot, hw_eq, hdot_one, Real.sqrt_one, inv_one, one_smul]

private noncomputable def gsExtend {N k : ℕ} (q : Fin k → Fin N → ℝ)
    (hq : IsOrthonormalCols (partialFrameMatrix q)) :
    ∀ (m : ℕ), k + m ≤ N →
      { u : Fin (k + m) → Fin N → ℝ // IsOrthonormalCols (partialFrameMatrix u) }
  | 0, _ => ⟨q, hq⟩
  | m + 1, hm =>
    let prev := gsExtend q hq m (Nat.le_of_succ_le hm)
    gsStep prev.1 prev.2 (Nat.lt_of_succ_le hm)

private theorem gsExtend_prefix {N k : ℕ} (q : Fin k → Fin N → ℝ)
    (hq : IsOrthonormalCols (partialFrameMatrix q)) (m : ℕ) (hm : k + m ≤ N) (c : Fin k) :
    (gsExtend q hq m hm).1 ⟨c.1, lt_of_lt_of_le c.2 (Nat.le_add_right k m)⟩ = q c := by
  induction m with
  | zero => rfl
  | succ m ih =>
    exact (gsStep_castSucc _ _ _ ⟨c.1, lt_of_lt_of_le c.2 (Nat.le_add_right k m)⟩).trans
      (ih (Nat.le_of_succ_le hm))

private theorem gsExtend_stdPrefix {N k : ℕ} (q : Fin k → Fin N → ℝ)
    (hq : IsOrthonormalCols (partialFrameMatrix q)) (m : ℕ) (hm : k + m ≤ N)
    (hstd : ∀ c : Fin k,
      q c = Pi.single ⟨c.1, lt_of_lt_of_le c.2 (le_trans (Nat.le_add_right k m) hm)⟩ 1) :
    ∀ a : Fin (k + m), (gsExtend q hq m hm).1 a = Pi.single ⟨a.1, lt_of_lt_of_le a.2 hm⟩ 1 := by
  induction m with
  | zero => exact hstd
  | succ m ih =>
    let prev := gsExtend q hq m (Nat.le_of_succ_le hm)
    intro a
    refine Fin.lastCases ?_ ?_ a
    · exact gsStep_stdPrefix prev.1 prev.2 (Nat.lt_of_succ_le hm) (ih (Nat.le_of_succ_le hm) hstd)
    · exact fun a₀ ↦ (gsStep_castSucc prev.1 prev.2 (Nat.lt_of_succ_le hm) a₀).trans
        (ih (Nat.le_of_succ_le hm) hstd a₀)

private noncomputable def unorientedGSCols {N : ℕ} (i : Fin N) (q : Fin i.1 → Fin N → ℝ)
    (hq : IsOrthonormalCols (partialFrameMatrix q)) : Fin (N - 1 - i.1 + 1) → Fin N → ℝ :=
  fun j ↦ (gsExtend q hq (N - 1 - i.1 + 1) (by omega)).1 ⟨i.1 + j.1, by omega⟩

private theorem isOrthonormalCols_unorientedGSCols {N : ℕ} (i : Fin N) (q : Fin i.1 → Fin N → ℝ)
    (hq : IsOrthonormalCols (partialFrameMatrix q)) :
    IsOrthonormalCols (partialFrameMatrix (unorientedGSCols i q hq)) := by
  rw [isOrthonormalCols_partialFrameMatrix_iff]
  intro j₁ j₂
  have hext := (isOrthonormalCols_partialFrameMatrix_iff.mp
    (gsExtend q hq (N - 1 - i.1 + 1) (by omega)).2)
    ⟨i.1 + j₁.1, by omega⟩ ⟨i.1 + j₂.1, by omega⟩
  have hiff : (⟨i.1 + j₁.1, by omega⟩ : Fin (i.1 + (N - 1 - i.1 + 1))) =
      ⟨i.1 + j₂.1, by omega⟩ ↔ j₁ = j₂ := by simp [Fin.ext_iff]
  simpa [unorientedGSCols, hiff] using hext

private theorem in_nullSpace_unorientedGSCols {N : ℕ} (i : Fin N) (q : Fin i.1 → Fin N → ℝ)
    (hq : IsOrthonormalCols (partialFrameMatrix q)) :
    (partialFrameMatrix q)ᵀ * partialFrameMatrix (unorientedGSCols i q hq) = 0 := by
  ext c j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, partialFrameMatrix_apply, Matrix.zero_apply]
  have hpref := gsExtend_prefix q hq (N - 1 - i.1 + 1) (by omega) c
  have hext := (isOrthonormalCols_partialFrameMatrix_iff.mp
    (gsExtend q hq (N - 1 - i.1 + 1) (by omega)).2)
    ⟨c.1, lt_of_lt_of_le c.2 (Nat.le_add_right _ _)⟩ ⟨i.1 + j.1, by omega⟩
  have hne :
      (⟨c.1, lt_of_lt_of_le c.2 (Nat.le_add_right _ _)⟩ : Fin (i.1 + (N - 1 - i.1 + 1))) ≠
        ⟨i.1 + j.1, by omega⟩ := by simp [Fin.ext_iff]; omega
  rw [← hpref]
  simpa [unorientedGSCols, dotProduct, hne] using hext

private theorem isOrthonormalCols_update_neg {N m : ℕ} {b : Fin m → Fin N → ℝ}
    (hb : IsOrthonormalCols (partialFrameMatrix b)) (k : Fin m) :
    IsOrthonormalCols (partialFrameMatrix (Function.update b k (-b k))) := by
  rw [isOrthonormalCols_partialFrameMatrix_iff] at hb ⊢
  intro j₁ j₂
  by_cases hj₁ : j₁ = k <;> by_cases hj₂ : j₂ = k
  · subst hj₁; subst hj₂; rw [Function.update_self, neg_dotProduct_neg]; exact hb _ _
  · subst hj₁
    have hne : j₁ ≠ j₂ := Ne.symm hj₂
    rw [Function.update_self, Function.update_of_ne hj₂, neg_dotProduct, hb j₁ j₂]; simp [hne]
  · subst hj₂
    rw [Function.update_of_ne hj₁, Function.update_self, dotProduct_neg, hb j₁ _]; simp [hj₁]
  · rw [Function.update_of_ne hj₁, Function.update_of_ne hj₂]; exact hb j₁ j₂

private noncomputable def orientedGSCols {N : ℕ} (i : Fin N) (q : Fin i.1 → Fin N → ℝ)
    (hq : IsOrthonormalCols (partialFrameMatrix q)) : Fin (N - 1 - i.1 + 1) → Fin N → ℝ :=
  let b' := unorientedGSCols i q hq
  let M' := combinedFrameMatrix i q (partialFrameMatrix b')
  if 0 ≤ M'.det then b'
  else Function.update b' (Fin.last (N - 1 - i.1)) (-b' (Fin.last (N - 1 - i.1)))

/-- Canonical `NullSpaceBasisChoice N` built via sequential Gram-Schmidt orthogonalization of the
standard basis together with final-column orientation so that `[Q, B]` has determinant `1`. -/
noncomputable def orientedGramSchmidtBasis (N : ℕ) : NullSpaceBasisChoice N where
  basis i q hq := partialFrameMatrix (orientedGSCols i q hq)
  orthonormal_cols i q hq := by
    dsimp only [orientedGSCols]
    split_ifs
    · exact isOrthonormalCols_unorientedGSCols i q hq
    · exact isOrthonormalCols_update_neg (isOrthonormalCols_unorientedGSCols i q hq) _
  in_nullSpace i q hq := by
    have hnull' := in_nullSpace_unorientedGSCols i q hq
    dsimp only [orientedGSCols]
    split_ifs
    · exact hnull'
    · ext c j
      have hcj := congr_fun (congr_fun hnull' c) j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, partialFrameMatrix_apply,
        Matrix.zero_apply] at hcj ⊢
      by_cases hj : j = Fin.last (N - 1 - i.1)
      · subst hj
        rw [Function.update_self]
        simp [mul_neg, Finset.sum_neg_distrib, hcj]
      · rw [Function.update_of_ne hj]; exact hcj

private theorem det_eq_one_or_neg_one_of_mem_orthogonalGroup {N : ℕ}
    {M : Matrix (Fin N) (Fin N) ℝ} (hM : M ∈ Matrix.orthogonalGroup (Fin N) ℝ) :
    M.det = 1 ∨ M.det = -1 := by
  have h1 := congr_arg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp hM)
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one, ← sq] at h1
  exact sq_eq_one_iff.mp h1

private theorem det_combinedFrameMatrix_orientedGramSchmidtBasis {N : ℕ} (i : Fin N)
    (q : Fin i.1 → Fin N → ℝ) (hq : IsOrthonormalCols (partialFrameMatrix q)) :
    (combinedFrameMatrix i q ((orientedGramSchmidtBasis N).basis i q hq)).det = 1 := by
  let b' := unorientedGSCols i q hq
  let M' := combinedFrameMatrix i q (partialFrameMatrix b')
  have hM'_det := det_eq_one_or_neg_one_of_mem_orthogonalGroup
    (combinedFrameMatrix_mem_orthogonalGroup i hq
      (isOrthonormalCols_unorientedGSCols i q hq) (in_nullSpace_unorientedGSCols i q hq))
  change (combinedFrameMatrix i q (partialFrameMatrix (orientedGSCols i q hq))).det = 1
  dsimp only [orientedGSCols]
  split_ifs with hdet
  · rcases hM'_det with h1 | hm1
    · exact h1
    · linarith
  · have hm1 : M'.det = -1 := hM'_det.resolve_left fun h1 ↦ hdet (by linarith)
    have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i.1) i.2
    let c_last : Fin N := ⟨N - 1, by omega⟩
    have hupd :
        combinedFrameMatrix i q
          (partialFrameMatrix
            (Function.update b' (Fin.last (N - 1 - i.1)) (-b' (Fin.last (N - 1 - i.1))))) =
          M'.updateCol c_last ((-1 : ℝ) • fun r ↦ M' r c_last) := by
      ext r c
      by_cases hc : c = c_last
      · subst hc
        have hnotlt : ¬ c_last.1 < i.1 := by simp [c_last]; omega
        have hidx : (⟨c_last.1 - i.1, by omega⟩ : Fin (N - 1 - i.1 + 1)) =
            Fin.last (N - 1 - i.1) := by ext; simp [c_last]
        simp only [Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul, combinedFrameMatrix, M',
          Matrix.of_apply, hnotlt, ↓reduceDIte, partialFrameMatrix_apply, hidx,
          Function.update_self, Pi.neg_apply]
        ring
      · rw [Matrix.updateCol_ne hc]
        by_cases hlt : c.1 < i.1
        · simp only [combinedFrameMatrix, M', Matrix.of_apply, hlt, ↓reduceDIte]
        · have hne : (⟨c.1 - i.1, by omega⟩ : Fin (N - 1 - i.1 + 1)) ≠
              Fin.last (N - 1 - i.1) := fun heq ↦ hc <| Fin.ext <| by
            have hval := congr_arg Fin.val heq
            simp only [Fin.val_last] at hval; simp [c_last]; omega
          simp only [combinedFrameMatrix, M', Matrix.of_apply, hlt, ↓reduceDIte,
            partialFrameMatrix_apply, Function.update_of_ne hne]
    rw [hupd, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, hm1]; ring

/-- Canonical `N`-dimensional hyperspherical rotation matrix parameterization. -/
noncomputable def hypersphericalRotation {N : ℕ} (θ : HypersphericalAngles N) :
    Matrix (Fin N) (Fin N) ℝ :=
  algorithm1Rotation (orientedGramSchmidtBasis N) θ

/-- Definitional unfolding of `hypersphericalRotation`. -/
theorem hypersphericalRotation_def {N : ℕ} (θ : HypersphericalAngles N) :
    hypersphericalRotation θ = algorithm1Rotation (orientedGramSchmidtBasis N) θ := by rfl

/-- Columns of `hypersphericalRotation θ` are orthonormal (`Qᵀ * Q = 1`). -/
@[simp, grind =]
theorem transpose_hypersphericalRotation_mul_self {N : ℕ} (θ : HypersphericalAngles N) :
    (hypersphericalRotation θ)ᵀ * hypersphericalRotation θ = 1 :=
  transpose_algorithm1Rotation_mul_self (orientedGramSchmidtBasis N) θ

/-- Rows of `hypersphericalRotation θ` are orthonormal (`Q * Qᵀ = 1`). -/
@[simp, grind =]
theorem mul_transpose_hypersphericalRotation_self {N : ℕ} (θ : HypersphericalAngles N) :
    hypersphericalRotation θ * (hypersphericalRotation θ)ᵀ = 1 :=
  mul_transpose_algorithm1Rotation_self (orientedGramSchmidtBasis N) θ

/-- Every `hypersphericalRotation θ` belongs to the orthogonal group `O(N)`. -/
theorem hypersphericalRotation_mem_orthogonalGroup {N : ℕ} (θ : HypersphericalAngles N) :
    hypersphericalRotation θ ∈ Matrix.orthogonalGroup (Fin N) ℝ :=
  algorithm1Rotation_mem_orthogonalGroup (orientedGramSchmidtBasis N) θ

/-- Every `hypersphericalRotation θ` has determinant `1`. -/
@[simp, grind =]
theorem det_hypersphericalRotation {N : ℕ} (θ : HypersphericalAngles N) :
    (hypersphericalRotation θ).det = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · let i_last : Fin N := ⟨N - 1, by omega⟩
    let prev :=
      algorithm1PartialFrame (orientedGramSchmidtBasis N) θ i_last.1 (Nat.le_of_lt i_last.2)
    let B := (orientedGramSchmidtBasis N).basis i_last prev.1 prev.2
    have h_eq : hypersphericalRotation θ = combinedFrameMatrix i_last prev.1 B := by
      ext r c
      by_cases hc : c.1 < i_last.1
      · simp only [combinedFrameMatrix, Matrix.of_apply, hc, ↓reduceDIte, hypersphericalRotation,
          algorithm1Rotation, partialFrameMatrix_apply]
        exact congr_fun (algorithm1PartialFrame_lt (orientedGramSchmidtBasis N) θ
          (Nat.le_of_lt i_last.2) le_rfl (Nat.le_of_lt i_last.2) ⟨c.1, hc⟩) r
      · have hc_eq : c = i_last := Fin.ext (by simp [i_last] at hc ⊢; omega)
        subst hc_eq
        simp only [combinedFrameMatrix, Matrix.of_apply, lt_irrefl, ↓reduceDIte, Nat.sub_self]
        change (hypersphericalRotation θ).col i_last r = B r ⟨0, by omega⟩
        rw [hypersphericalRotation_def, algorithm1Rotation_col]
        have hd0 : N - 1 - i_last.1 = 0 := by simp [i_last]
        have hsub : Subsingleton (Fin (N - 1 - i_last.1 + 1)) :=
          Fintype.card_le_one_iff_subsingleton.mp (by simp [hd0])
        have hv0 : hypersphericalUnitVec (θ i_last) ⟨0, by omega⟩ = 1 := by
          rw [Subsingleton.elim (⟨0, by omega⟩ : Fin (N - 1 - i_last.1 + 1)) (Fin.last _),
            hypersphericalUnitVec_apply_last]
          have hempty : IsEmpty (Fin (N - 1 - i_last.1)) := by rw [hd0]; infer_instance
          simp
        simp only [Matrix.mulVec, dotProduct]
        rw [Finset.sum_eq_single ⟨0, by omega⟩ (fun b _ hb ↦ absurd (Subsingleton.elim b _) hb)
          (by simp), hv0, mul_one]
    rw [h_eq]
    exact det_combinedFrameMatrix_orientedGramSchmidtBasis i_last prev.1 prev.2

/-- Every `hypersphericalRotation θ` belongs to the special orthogonal group `SO(N)`. -/
theorem hypersphericalRotation_mem_specialOrthogonalGroup {N : ℕ} (θ : HypersphericalAngles N) :
    hypersphericalRotation θ ∈ Matrix.specialOrthogonalGroup (Fin N) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨hypersphericalRotation_mem_orthogonalGroup θ, det_hypersphericalRotation θ⟩

private theorem orientedGramSchmidtBasis_stdPrefix {N : ℕ} (i : Fin N)
    (q : Fin i.1 → Fin N → ℝ) (hq : IsOrthonormalCols (partialFrameMatrix q))
    (hstd : ∀ c : Fin i.1, q c = Pi.single ⟨c.1, lt_trans c.2 i.2⟩ 1) :
    (orientedGramSchmidtBasis N).basis i q hq =
      partialFrameMatrix fun j ↦ Pi.single ⟨i.1 + j.1, by omega⟩ 1 := by
  have hext := gsExtend_stdPrefix q hq (N - 1 - i.1 + 1) (by omega) hstd
  have hb' : unorientedGSCols i q hq = fun j ↦ Pi.single ⟨i.1 + j.1, by omega⟩ 1 := by
    ext j r; exact congr_fun (hext ⟨i.1 + j.1, by omega⟩) r
  have hM'_one : combinedFrameMatrix i q (partialFrameMatrix (unorientedGSCols i q hq)) = 1 := by
    ext r c
    simp only [combinedFrameMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases hc : c.1 < i.1
    · simp only [hc, ↓reduceDIte]
      have hc_eq : (⟨c.1, lt_trans hc i.2⟩ : Fin N) = c := Fin.ext rfl
      rw [hstd ⟨c.1, hc⟩, hc_eq, Pi.single_apply]
    · simp only [hc, ↓reduceDIte, partialFrameMatrix_apply, hb', Pi.single_apply]
      have hidx : (⟨i.1 + (c.1 - i.1), by omega⟩ : Fin N) = c := Fin.ext (by simp; omega)
      rw [hidx]
  have hdet_nonneg :
      0 ≤ (combinedFrameMatrix i q (partialFrameMatrix (unorientedGSCols i q hq))).det := by
    rw [hM'_one, Matrix.det_one]; exact zero_le_one
  change partialFrameMatrix (orientedGSCols i q hq) = _
  dsimp only [orientedGSCols]
  split_ifs
  exact congr_arg partialFrameMatrix hb'

/-- At zero angles, `hypersphericalRotation` is the `N × N` identity matrix. -/
@[simp, grind =]
theorem hypersphericalRotation_zero (N : ℕ) :
    hypersphericalRotation (0 : HypersphericalAngles N) = 1 := by
  have hframe : ∀ (k : ℕ) (hk : k ≤ N) (c : Fin k),
      (algorithm1PartialFrame (orientedGramSchmidtBasis N) 0 k hk).1 c =
        Pi.single ⟨c.1, lt_of_lt_of_le c.2 hk⟩ 1 := by
    intro k hk
    induction k with
    | zero => exact fun c ↦ c.elim0
    | succ m ih =>
      intro c
      refine Fin.lastCases ?_ (fun c₀ ↦ ?_) c
      · simp only [algorithm1PartialFrame, algorithm1Step]
        rw [Fin.snoc_last]
        let prev := algorithm1PartialFrame (orientedGramSchmidtBasis N) 0 m (Nat.le_of_succ_le hk)
        rw [orientedGramSchmidtBasis_stdPrefix ⟨m, hk⟩ prev.1 prev.2 (ih (Nat.le_of_succ_le hk))]
        have hzero : (0 : HypersphericalAngles N) ⟨m, hk⟩ = 0 := rfl
        rw [hzero, hypersphericalUnitVec_zero_angles]
        ext r; simp [Matrix.mulVec]
      · simp only [algorithm1PartialFrame, algorithm1Step]
        rw [Fin.snoc_castSucc]
        exact ih (Nat.le_of_succ_le hk) c₀
  ext r c
  simp only [hypersphericalRotation, algorithm1Rotation, partialFrameMatrix_apply,
    Matrix.one_apply]
  rw [hframe N le_rfl c, Pi.single_apply]

/-- At `N = 2`, `hypersphericalRotation θ` coincides with `rotationMatrix2D (θ 0 0)`. -/
theorem hypersphericalRotation_two (θ : HypersphericalAngles 2) :
    hypersphericalRotation θ = rotationMatrix2D (θ 0 0) := by
  have hcol0 : (hypersphericalRotation θ).col 0 = (rotationMatrix2D (θ 0 0)).col 0 := by
    rw [hypersphericalRotation_def, algorithm1Rotation_col]
    let prev0 := algorithm1PartialFrame (orientedGramSchmidtBasis 2) θ
      (0 : Fin 2).1 (Nat.le_of_lt (0 : Fin 2).2)
    have hbasis := orientedGramSchmidtBasis_stdPrefix (N := 2) 0 prev0.1 prev0.2 (fun c ↦ c.elim0)
    dsimp only
    rw [hbasis]
    ext r
    fin_cases r <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hypersphericalUnitVec]
  obtain ⟨hH00, hH01, _⟩ :=
    Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp
      (hypersphericalRotation_mem_specialOrthogonalGroup θ)
  obtain ⟨hR00, hR01, _⟩ :=
    Matrix.mem_specialOrthogonalGroup_fin_two_iff.mp
      (rotationMatrix2D_mem_specialOrthogonalGroup (θ 0 0))
  have h00 : hypersphericalRotation θ 0 0 = rotationMatrix2D (θ 0 0) 0 0 := congr_fun hcol0 0
  have h10 : hypersphericalRotation θ 1 0 = rotationMatrix2D (θ 0 0) 1 0 := congr_fun hcol0 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one] <;> linarith

/-- Every special orthogonal matrix `Q ∈ SO(N)` is realized by `hypersphericalRotation θ` for some
angle array `θ` satisfying `AnglesInBox θ`. -/
theorem exists_hypersphericalRotation_eq_of_mem_specialOrthogonalGroup {N : ℕ}
    {Q : Matrix (Fin N) (Fin N) ℝ} (hQ : Q ∈ Matrix.specialOrthogonalGroup (Fin N) ℝ) :
    ∃ θ : HypersphericalAngles N, AnglesInBox θ ∧ hypersphericalRotation θ = Q := by
  obtain ⟨hQ_orth, hQ_det⟩ := Matrix.mem_specialOrthogonalGroup_iff.mp hQ
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact ⟨0, anglesInBox_zero, by ext i; exact i.elim0⟩
  · obtain ⟨θ, hθ_box, s, _, hcols⟩ :=
      exists_algorithm1Rotation_col_eq_up_to_last_sign (orientedGramSchmidtBasis N) hQ_orth
    let c_last : Fin N := ⟨N - 1, by omega⟩
    have hupd : hypersphericalRotation θ = Q.updateCol c_last (s • fun r ↦ Q r c_last) := by
      ext r j
      have hj := hcols j
      by_cases hlt : j.1 + 1 < N
      · have hj_ne : j ≠ c_last := by simp [c_last, Fin.ext_iff]; omega
        simp only [hlt, ↓reduceIte] at hj
        rw [Matrix.updateCol_ne hj_ne, hypersphericalRotation_def]
        exact congr_fun hj r
      · have hj_eq : j = c_last := Fin.ext (by simp [c_last]; omega)
        subst hj_eq
        simp only [hlt, ↓reduceIte] at hj
        rw [Matrix.updateCol_self, hypersphericalRotation_def]
        exact congr_fun hj r
    have hs_one : s = 1 := by
      have hdet := det_hypersphericalRotation θ
      rw [hupd, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self, hQ_det, mul_one] at hdet
      exact hdet
    refine ⟨θ, hθ_box, ?_⟩
    rw [hupd, hs_one, one_smul, Matrix.updateCol_eq_self]

end Papers.arxiv_2408_14412
