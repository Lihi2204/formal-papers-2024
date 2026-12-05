module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pedro Henrique Silva Coutinho, Iury Bessa,
   Victor Hugo Pereira Rodrigues, Tiago Roux Oliveira, "A Systematic LMI Approach to Design
   Multivariable Sliding Mode Controllers", arXiv:2411.10592, https://arxiv.org/abs/2411.10592v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_10592.UVCDesign

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Numerical Benchmark Systems and Non-Vacuity Witnesses

This module formalizes, under standard Lean axioms, the two polytopic benchmark control systems
from Section 4 of Coutinho et al. (`arXiv:2411.10592`) and verifies that the VSC and UVC synthesis
LMI conditions are jointly feasible on genuine domain instances.

## Main declarations

- **Example 1 (Robotics visual servo system)**:
  `rotMatrix2`, `rotMatrix2_zero`, `rotMatrix2_add`, `visualServoMatrix`,
  `visualServoVertices`, `visualServoMatrix_mem_polytopicSet`,
  `visualServo_vsc_feasible_and_stable`, `visualServo_uvc_feasible_and_stable`.
- **Example 2 (Over-actuated underwater ROV system)**:
  `rovMassMatrix`, `rovAllocationMatrix`, `rovActuatorGainMatrix`, `rovInputMatrix`,
  `rovVertices`, `rovInputMatrix_mem_polytopicSet`,
  `rov_vsc_feasible_and_stable`, `rov_uvc_feasible_and_stable`.

## Source correspondence

- `autosam.tex`:
  - Section 4.1 (`autosam.tex:561–626`): `rotMatrix2`, `rotMatrix2_add`, `visualServoMatrix`,
    `visualServoVertices`, `visualServoMatrix_mem_polytopicSet`,
    `visualServo_vsc_feasible_and_stable`, `visualServo_uvc_feasible_and_stable`.
  - Section 4.2 (`autosam.tex:671–722`): `rovMassMatrix`, `rovAllocationMatrix`,
    `rovActuatorGainMatrix`, `rovInputMatrix`, `rovVertices`, `rovInputMatrix_mem_polytopicSet`,
    `rov_vsc_feasible_and_stable`, `rov_uvc_feasible_and_stable`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory Metric Set
open scoped Matrix MatrixOrder InnerProductSpace NNReal Topology

namespace Papers.arxiv_2411_10592

noncomputable section

/-! ### 1. Example 1: Robotics Visual Servo System -/

/-- Planar `2 × 2` camera rotation matrix
$$B(\phi) = \begin{bmatrix} \cos \phi & \sin \phi \\ -\sin \phi & \cos \phi \end{bmatrix}$$
for the visual servo manipulator model. -/
def rotMatrix2 (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos φ
    | 0, 1 => Real.sin φ
    | 1, 0 => -Real.sin φ
    | 1, 1 => Real.cos φ

@[simp] theorem rotMatrix2_zero_zero (φ : ℝ) : rotMatrix2 φ 0 0 = Real.cos φ := rfl
@[simp] theorem rotMatrix2_zero_one (φ : ℝ) : rotMatrix2 φ 0 1 = Real.sin φ := rfl
@[simp] theorem rotMatrix2_one_zero (φ : ℝ) : rotMatrix2 φ 1 0 = -Real.sin φ := rfl
@[simp] theorem rotMatrix2_one_one (φ : ℝ) : rotMatrix2 φ 1 1 = Real.cos φ := rfl

/-- At angle `0`, `rotMatrix2 0` is the `2 × 2` identity matrix. -/
@[simp]
theorem rotMatrix2_zero : rotMatrix2 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Multiplicative factorization `B(Δφ + φ₀) = B(Δφ) B(φ₀)` for planar camera rotations. -/
theorem rotMatrix2_add (Δφ φ₀ : ℝ) :
    rotMatrix2 (Δφ + φ₀) = rotMatrix2 Δφ * rotMatrix2 φ₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Input matrix `B(φ)` of the planar robotics visual servo system. -/
def visualServoMatrix (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMatrix2 φ

/-- Four-vertex polytopic enclosure `B_0, …, B_3` of `B(φ) = B(Δφ) B(φ₀)` over
`|\Delta \phi| \le \bar{\Delta} \le \pi / 2`. -/
def visualServoVertices (φ₀ Δmax : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of (fun i j ↦ match i, j with
      | 0, 0 => Real.cos Δmax | 0, 1 => Real.sin Δmax
      | 1, 0 => -Real.sin Δmax | 1, 1 => Real.cos Δmax) * rotMatrix2 φ₀
  | 1 => Matrix.of (fun i j ↦ match i, j with
      | 0, 0 => Real.cos Δmax | 0, 1 => -Real.sin Δmax
      | 1, 0 => Real.sin Δmax | 1, 1 => Real.cos Δmax) * rotMatrix2 φ₀
  | 2 => Matrix.of (fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => Real.sin Δmax
      | 1, 0 => -Real.sin Δmax | 1, 1 => 1) * rotMatrix2 φ₀
  | 3 => Matrix.of (fun i j ↦ match i, j with
      | 0, 0 => 1 | 0, 1 => -Real.sin Δmax
      | 1, 0 => Real.sin Δmax | 1, 1 => 1) * rotMatrix2 φ₀

/-- Exact polytopic inclusion for the robotics visual servo system: for any nominal angle `φ₀`,
any bound `0 ≤ Δmax ≤ π / 2`, and any `φ` with `|φ - φ₀| ≤ Δmax`, the matrix
`visualServoMatrix φ` lies in `polytopicSet (visualServoVertices φ₀ Δmax)`. -/
theorem visualServoMatrix_mem_polytopicSet {φ₀ Δmax φ : ℝ}
    (hΔ0 : 0 ≤ Δmax) (hΔpi : Δmax ≤ Real.pi / 2) (hφ : |φ - φ₀| ≤ Δmax) :
    visualServoMatrix φ ∈ polytopicSet (visualServoVertices φ₀ Δmax) := by
  rcases hΔ0.eq_or_lt with rfl | hΔpos
  · have hdiff0 : φ - φ₀ = 0 := abs_nonpos_iff.mp hφ
    have hφeq : φ = φ₀ := sub_eq_zero.mp hdiff0
    have hv0 : visualServoMatrix φ = visualServoVertices φ₀ 0 0 := by
      rw [hφeq]
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [visualServoMatrix, visualServoVertices, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hv0]
    exact vertex_mem_polytopicSet (visualServoVertices φ₀ 0) 0
  · set Δφ := φ - φ₀
    have hΔφ_lower : -Δmax ≤ Δφ := (abs_le.mp hφ).1
    have hΔφ_upper : Δφ ≤ Δmax := (abs_le.mp hφ).2
    have hΔ_lt_pi : Δmax < Real.pi := by linarith [Real.pi_pos]
    have hcos_lt_one : Real.cos Δmax < 1 := by
      rw [← Real.cos_zero]
      exact Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hΔ_lt_pi.le hΔpos
    have hsin_pos : 0 < Real.sin Δmax := Real.sin_pos_of_pos_of_lt_pi hΔpos hΔ_lt_pi
    have hcos_ge : Real.cos Δmax ≤ Real.cos Δφ := by
      have habs : Real.cos |Δφ| = Real.cos Δφ := Real.cos_abs Δφ
      rw [← habs]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg Δφ) hΔ_lt_pi.le hφ
    have hcos_le : Real.cos Δφ ≤ 1 := Real.cos_le_one Δφ
    have hsin_ge : -Real.sin Δmax ≤ Real.sin Δφ := by
      rw [← Real.sin_neg]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (hΔφ_upper.trans hΔpi)
        hΔφ_lower
    have hsin_le : Real.sin Δφ ≤ Real.sin Δmax :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hΔpi hΔφ_upper
    let lc : ℝ := (1 - Real.cos Δφ) / (1 - Real.cos Δmax)
    let ls : ℝ := (Real.sin Δφ + Real.sin Δmax) / (2 * Real.sin Δmax)
    have hlc0 : 0 ≤ lc := div_nonneg (by linarith) (by linarith)
    have hlc1 : lc ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hls0 : 0 ≤ ls := div_nonneg (by linarith) (by linarith)
    have hls1 : ls ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let α : Fin 4 → ℝ
      | 0 => lc * ls
      | 1 => lc * (1 - ls)
      | 2 => (1 - lc) * ls
      | 3 => (1 - lc) * (1 - ls)
    refine mem_polytopicSet_iff.mpr ⟨α, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i <;> dsimp [α] <;> nlinarith
    · simp [Fin.sum_univ_four, α]; ring
    · have hcomb_c : α 0 * Real.cos Δmax + α 1 * Real.cos Δmax + α 2 * 1 + α 3 * 1 =
          Real.cos Δφ := by
        have hlc_id : lc * (1 - Real.cos Δmax) = 1 - Real.cos Δφ :=
          div_mul_cancel₀ _ (by linarith)
        dsimp [α]; linear_combination -hlc_id
      have hcomb_s : α 0 * Real.sin Δmax + α 1 * (-Real.sin Δmax) + α 2 * Real.sin Δmax +
          α 3 * (-Real.sin Δmax) = Real.sin Δφ := by
        have hls_id : ls * (2 * Real.sin Δmax) = Real.sin Δφ + Real.sin Δmax :=
          div_mul_cancel₀ _ (by linarith)
        dsimp [α]; linear_combination hls_id
      have hB_decomp : visualServoMatrix φ = rotMatrix2 Δφ * rotMatrix2 φ₀ := by
        have hsum : Δφ + φ₀ = φ := sub_add_cancel φ φ₀
        rw [visualServoMatrix, ← hsum, rotMatrix2_add]
      rw [hB_decomp]
      have hleft : (∑ i : Fin 4, α i • visualServoVertices φ₀ Δmax i) =
          (α 0 • Matrix.of (fun (i j : Fin 2) ↦ match i, j with
              | 0, 0 => Real.cos Δmax | 0, 1 => Real.sin Δmax
              | 1, 0 => -Real.sin Δmax | 1, 1 => Real.cos Δmax) +
            α 1 • Matrix.of (fun (i j : Fin 2) ↦ match i, j with
              | 0, 0 => Real.cos Δmax | 0, 1 => -Real.sin Δmax
              | 1, 0 => Real.sin Δmax | 1, 1 => Real.cos Δmax) +
            α 2 • Matrix.of (fun (i j : Fin 2) ↦ match i, j with
              | 0, 0 => 1 | 0, 1 => Real.sin Δmax
              | 1, 0 => -Real.sin Δmax | 1, 1 => 1) +
            α 3 • Matrix.of (fun (i j : Fin 2) ↦ match i, j with
              | 0, 0 => 1 | 0, 1 => -Real.sin Δmax
              | 1, 0 => Real.sin Δmax | 1, 1 => 1)) * rotMatrix2 φ₀ := by
        simp only [Fin.sum_univ_four, visualServoVertices, Matrix.smul_mul, Matrix.add_mul]
      rw [hleft]
      congr 1
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> linarith

private lemma rotMatrix2_mul_transpose (φ : ℝ) :
    rotMatrix2 φ * (rotMatrix2 φ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith [Real.sin_sq_add_cos_sq φ]

private lemma posDef_block_two_rot (a b d c s : ℝ) (hd : 0 < d)
    (hschur : 0 < a - b ^ 2 * (c ^ 2 + s ^ 2) / d) :
    (Matrix.fromBlocks
      (a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
      (b • (Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => c | 0, 1 => s | 1, 0 => -s | 1, 1 => c)ᵀ)
      (b • Matrix.of fun (i j : Fin 2) ↦ match i, j with
        | 0, 0 => c | 0, 1 => s | 1, 0 => -s | 1, 1 => c)
      (d • (1 : Matrix (Fin 2) (Fin 2) ℝ))).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (r | r) (c' | c') <;> fin_cases r <;> fin_cases c' <;> simp
  · set u0 := x (Sum.inl 0)
    set u1 := x (Sum.inl 1)
    set v0 := x (Sum.inr 0)
    set v1 := x (Sum.inr 1)
    have hquad : (star x ⬝ᵥ
        (Matrix.fromBlocks
          (a • (1 : Matrix (Fin 2) (Fin 2) ℝ))
          (b • (Matrix.of fun (i j : Fin 2) ↦ match i, j with
            | 0, 0 => c | 0, 1 => s | 1, 0 => -s | 1, 1 => c)ᵀ)
          (b • Matrix.of fun (i j : Fin 2) ↦ match i, j with
            | 0, 0 => c | 0, 1 => s | 1, 0 => -s | 1, 1 => c)
          (d • (1 : Matrix (Fin 2) (Fin 2) ℝ))) *ᵥ x) =
        d * ((v0 + b * (c * u0 + s * u1) / d) ^ 2 +
             (v1 + b * (-s * u0 + c * u1) / d) ^ 2) +
          (a - b ^ 2 * (c ^ 2 + s ^ 2) / d) * (u0 ^ 2 + u1 ^ 2) := by
      simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      field_simp [hd.ne']
      ring
    rw [hquad]
    have hnonneg1 : 0 ≤ d * ((v0 + b * (c * u0 + s * u1) / d) ^ 2 +
        (v1 + b * (-s * u0 + c * u1) / d) ^ 2) := by positivity
    by_cases hu : u0 = 0 ∧ u1 = 0
    · rcases hu with ⟨hu0, hu1⟩
      have hv : v0 ≠ 0 ∨ v1 ≠ 0 := by
        by_contra h
        push Not at h
        exact hx (funext fun idx ↦ by
          rcases idx with i | i <;> fin_cases i <;> simp [u0, u1, v0, v1, hu0, hu1, h.1, h.2])
      have hv_pos : 0 < d * ((v0 + b * (c * u0 + s * u1) / d) ^ 2 +
          (v1 + b * (-s * u0 + c * u1) / d) ^ 2) := by
        rw [hu0, hu1]
        rcases hv with hv0 | hv1
        · have : 0 < (v0 + b * (c * 0 + s * 0) / d) ^ 2 := by
            simp only [mul_zero, add_zero, zero_div]
            exact sq_pos_of_ne_zero hv0
          nlinarith [sq_nonneg (v1 + b * (-s * 0 + c * 0) / d)]
        · have : 0 < (v1 + b * (-s * 0 + c * 0) / d) ^ 2 := by
            simp only [mul_zero, add_zero, zero_div]
            exact sq_pos_of_ne_zero hv1
          nlinarith [sq_nonneg (v0 + b * (c * 0 + s * 0) / d)]
      linarith [mul_nonneg hschur.le (add_nonneg (sq_nonneg u0) (sq_nonneg u1))]
    · have hu_pos : 0 < u0 ^ 2 + u1 ^ 2 := by
        rw [not_and_or] at hu
        rcases hu with hu0 | hu1
        · nlinarith [sq_pos_of_ne_zero hu0, sq_nonneg u1]
        · nlinarith [sq_nonneg u0, sq_pos_of_ne_zero hu1]
      nlinarith

private lemma posDef_neg_vscSynthesisBlock_visualServo (i : Fin 4) :
    (-vscSynthesisBlock (1 / 16) (visualServoVertices (Real.pi / 6) (Real.pi / 4) i) 1 1 1
      ((-2 : ℝ) • (rotMatrix2 (Real.pi / 6))ᵀ)).PosDef := by
  have hortho := rotMatrix2_mul_transpose (Real.pi / 6)
  have hsq2_low : (7 / 5 : ℝ) < Real.sqrt 2 := by
    have : ((7 / 5 : ℝ)) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hRR : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      (M * rotMatrix2 (Real.pi / 6)) * (rotMatrix2 (Real.pi / 6))ᵀ = M := fun M ↦ by
    rw [Matrix.mul_assoc, hortho, Matrix.mul_one]
  have hRR' : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      rotMatrix2 (Real.pi / 6) * ((rotMatrix2 (Real.pi / 6))ᵀ * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, hortho, Matrix.one_mul]
  have hcs : (Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1 := by
    nlinarith [Real.sq_sqrt zero_le_two]
  fin_cases i
  · convert posDef_block_two_rot (4 * (Real.sqrt 2 / 2) - 1) (1 / 8) (1 / 8)
        (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) (by norm_num) (by nlinarith) using 1
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
      simp [visualServoVertices, vscSynthesisBlock_def, Matrix.transpose_smul, hRR, hRR',
        Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring
  · convert posDef_block_two_rot (4 * (Real.sqrt 2 / 2) - 1) (1 / 8) (1 / 8)
        (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2)) (by norm_num) (by nlinarith) using 1
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
      simp [visualServoVertices, vscSynthesisBlock_def, Matrix.transpose_smul, hRR, hRR',
        Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring
  · convert posDef_block_two_rot 3 (1 / 8) (1 / 8)
        1 (Real.sqrt 2 / 2) (by norm_num) (by nlinarith [Real.sq_sqrt zero_le_two]) using 1
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
      simp [visualServoVertices, vscSynthesisBlock_def, Matrix.transpose_smul, hRR, hRR',
        Real.sin_pi_div_four] <;> ring
  · convert posDef_block_two_rot 3 (1 / 8) (1 / 8)
        1 (-(Real.sqrt 2 / 2)) (by norm_num) (by nlinarith [Real.sq_sqrt zero_le_two]) using 1
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
      simp [visualServoVertices, vscSynthesisBlock_def, Matrix.transpose_smul, hRR, hRR',
        Real.sin_pi_div_four] <;> ring

private lemma posDef_neg_uvcSynthesisBlock_visualServo (i : Fin 4) :
    (-uvcSynthesisBlock 8 (visualServoVertices (Real.pi / 6) (Real.pi / 4) i) 1 1
      ((-3 : ℝ) • (rotMatrix2 (Real.pi / 6))ᵀ)).PosDef := by
  have hortho := rotMatrix2_mul_transpose (Real.pi / 6)
  have hsq2_low : (7 / 5 : ℝ) < Real.sqrt 2 := by
    have : ((7 / 5 : ℝ)) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hRR : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      (M * rotMatrix2 (Real.pi / 6)) * (rotMatrix2 (Real.pi / 6))ᵀ = M := fun M ↦ by
    rw [Matrix.mul_assoc, hortho, Matrix.mul_one]
  have hRR' : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
      rotMatrix2 (Real.pi / 6) * ((rotMatrix2 (Real.pi / 6))ᵀ * M) = M := fun M ↦ by
    rw [← Matrix.mul_assoc, hortho, Matrix.one_mul]
  have hcs : (Real.sqrt 2 / 2) ^ 2 + (Real.sqrt 2 / 2) ^ 2 = 1 := by
    nlinarith [Real.sq_sqrt zero_le_two]
  fin_cases i
  · convert posDef_block_two_rot (6 * (Real.sqrt 2 / 2) - 3) 3 8
        (Real.sqrt 2 / 2) (Real.sqrt 2 / 2) (by norm_num) (by norm_num [hcs]; linarith) using 1
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
      simp [visualServoVertices, uvcSynthesisBlock_def, Matrix.transpose_smul, hRR, hRR',
        Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring
  · convert posDef_block_two_rot (6 * (Real.sqrt 2 / 2) - 3) 3 8
        (Real.sqrt 2 / 2) (-(Real.sqrt 2 / 2)) (by norm_num) (by norm_num [hcs]; linarith) using 1
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
      simp [visualServoVertices, uvcSynthesisBlock_def, Matrix.transpose_smul, hRR, hRR',
        Real.cos_pi_div_four, Real.sin_pi_div_four] <;> ring
  · convert posDef_block_two_rot 3 3 8
        1 (Real.sqrt 2 / 2) (by norm_num) (by nlinarith [Real.sq_sqrt zero_le_two]) using 1
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
      simp [visualServoVertices, uvcSynthesisBlock_def, Matrix.transpose_smul, hRR, hRR',
        Real.sin_pi_div_four] <;> ring
  · convert posDef_block_two_rot 3 3 8
        1 (-(Real.sqrt 2 / 2)) (by norm_num) (by nlinarith [Real.sq_sqrt zero_le_two]) using 1
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
      simp [visualServoVertices, uvcSynthesisBlock_def, Matrix.transpose_smul, hRR, hRR',
        Real.sin_pi_div_four] <;> ring

private lemma posSemidef_vscMaximizeQBlock_one :
    (vscMaximizeQBlock 4 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;> simp [vscMaximizeQBlock_def]
  · simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, vscMaximizeQBlock_def]
    nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
      sq_nonneg (x (Sum.inl 1) + x (Sum.inr 1)),
      sq_nonneg (x (Sum.inr 0)), sq_nonneg (x (Sum.inr 1))]

private lemma posSemidef_vscMaximizeV0Block_one :
    (vscMaximizeV0Block 1 (1 : Matrix (Fin 2) (Fin 2) ℝ) 1).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
      simp [vscMaximizeV0Block_def, Matrix.ofNat_apply]
  · simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, vscMaximizeV0Block_def,
      Matrix.ofNat_apply]
    nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
      sq_nonneg (x (Sum.inl 1) + x (Sum.inr 1))]

private lemma posSemidef_uvcMaximizeU0Block_one :
    (uvcMaximizeU0Block 1 (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;> simp [uvcMaximizeU0Block_def]
  · simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, uvcMaximizeU0Block_def]
    nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
      sq_nonneg (x (Sum.inl 1) + x (Sum.inr 1))]

/-- Joint non-vacuity and closed-loop VSC stability witness on Example 1 (`φ₀ = π / 6`,
`Δmax = π / 4`): there exist explicit tuning and decision variables `(ξ, φ, ρ, R, W, X, Z)`
satisfying `IsVSCDesignFeasible` for `visualServoVertices (Real.pi / 6) (Real.pi / 4)`,
ensuring global finite-time stability of the closed-loop VSC system across the entire polytope. -/
theorem visualServo_vsc_feasible_and_stable :
    ∃ (ξ φ ρ : ℝ) (R W X Z : Matrix (Fin 2) (Fin 2) ℝ),
      0 < ξ ∧ 0 < φ ∧ 0 < ρ ∧
      IsVSCDesignFeasible ξ φ (visualServoVertices (Real.pi / 6) (Real.pi / 4)) ρ R W X Z ∧
      ∀ {B : Matrix (Fin 2) (Fin 2) ℝ},
        B ∈ polytopicSet (visualServoVertices (Real.pi / 6) (Real.pi / 4)) →
        IsGloballyFiniteTimeStable (vscClosedLoopField B (vscGain Z X)) := by
  refine ⟨1 / 16, 1, 4, 1, 1, 1, (-2 : ℝ) • (rotMatrix2 (Real.pi / 6))ᵀ,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact ⟨Matrix.isDiag_one, Matrix.isDiag_one, Matrix.PosDef.one, Matrix.PosDef.one,
      posDef_neg_vscSynthesisBlock_visualServo, posSemidef_vscMaximizeQBlock_one,
      posSemidef_vscMaximizeV0Block_one⟩
  · intro B hB
    exact vsc_isGloballyFiniteTimeStable_of_lmi (by norm_num) Matrix.isDiag_one Matrix.isDiag_one
      Matrix.PosDef.one Matrix.PosDef.one posDef_neg_vscSynthesisBlock_visualServo hB

/-- Joint non-vacuity and closed-loop UVC stability witness on Example 1 (`φ₀ = π / 6`,
`Δmax = π / 4`): there exist explicit tuning and decision variables `(μ, φ, ρ, R, X, Z)`
satisfying `IsUVCDesignFeasible` for `visualServoVertices (Real.pi / 6) (Real.pi / 4)`,
ensuring global finite-time stability of the closed-loop UVC system across the entire polytope. -/
theorem visualServo_uvc_feasible_and_stable :
    ∃ (μ φ ρ : ℝ) (R X Z : Matrix (Fin 2) (Fin 2) ℝ),
      0 < μ ∧ 0 < φ ∧ 0 < ρ ∧
      IsUVCDesignFeasible μ φ (visualServoVertices (Real.pi / 6) (Real.pi / 4)) ρ R X Z ∧
      ∀ {B : Matrix (Fin 2) (Fin 2) ℝ},
        B ∈ polytopicSet (visualServoVertices (Real.pi / 6) (Real.pi / 4)) →
        IsGloballyFiniteTimeStable (uvcClosedLoopField B (uvcGain Z X)) := by
  refine ⟨8, 1, 4, 1, 1, (-3 : ℝ) • (rotMatrix2 (Real.pi / 6))ᵀ,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact ⟨Matrix.PosDef.one, Matrix.PosDef.one, posDef_neg_uvcSynthesisBlock_visualServo,
      posSemidef_vscMaximizeQBlock_one, posSemidef_uvcMaximizeU0Block_one⟩
  · intro B hB
    exact uvc_isGloballyFiniteTimeStable_of_lmi (by norm_num) Matrix.PosDef.one Matrix.PosDef.one
      posDef_neg_uvcSynthesisBlock_visualServo hB

/-! ### 2. Example 2: Over-Actuated Underwater ROV System -/

/-- Inertia/mass diagonal matrix `M = diag(m₀, m₀, Iz)` of the planar underwater ROV model. -/
def rovMassMatrix (m₀ Iz : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![m₀, m₀, Iz]

/-- Thruster geometry allocation matrix
$$\Psi = \begin{bmatrix}
  \psi_1 & \psi_1 & \psi_1 & \psi_1 \\
  \psi_1 & -\psi_1 & -\psi_1 & \psi_1 \\
  -\psi_2 & \psi_2 & -\psi_2 & \psi_2
\end{bmatrix}$$
of the four-propeller over-actuated ROV. -/
def rovAllocationMatrix (ψ₁ ψ₂ : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, _ => ψ₁
    | 1, 0 => ψ₁
    | 1, 1 => -ψ₁
    | 1, 2 => -ψ₁
    | 1, 3 => ψ₁
    | 2, 0 => -ψ₂
    | 2, 1 => ψ₂
    | 2, 2 => -ψ₂
    | 2, 3 => ψ₂

@[simp] theorem rovAllocationMatrix_zero (ψ₁ ψ₂ : ℝ) (j : Fin 4) :
    rovAllocationMatrix ψ₁ ψ₂ 0 j = ψ₁ := rfl
@[simp] theorem rovAllocationMatrix_one_zero (ψ₁ ψ₂ : ℝ) :
    rovAllocationMatrix ψ₁ ψ₂ 1 0 = ψ₁ := rfl
@[simp] theorem rovAllocationMatrix_one_one (ψ₁ ψ₂ : ℝ) :
    rovAllocationMatrix ψ₁ ψ₂ 1 1 = -ψ₁ := rfl
@[simp] theorem rovAllocationMatrix_one_two (ψ₁ ψ₂ : ℝ) :
    rovAllocationMatrix ψ₁ ψ₂ 1 2 = -ψ₁ := rfl
@[simp] theorem rovAllocationMatrix_one_three (ψ₁ ψ₂ : ℝ) :
    rovAllocationMatrix ψ₁ ψ₂ 1 3 = ψ₁ := rfl
@[simp] theorem rovAllocationMatrix_two_zero (ψ₁ ψ₂ : ℝ) :
    rovAllocationMatrix ψ₁ ψ₂ 2 0 = -ψ₂ := rfl
@[simp] theorem rovAllocationMatrix_two_one (ψ₁ ψ₂ : ℝ) :
    rovAllocationMatrix ψ₁ ψ₂ 2 1 = ψ₂ := rfl
@[simp] theorem rovAllocationMatrix_two_two (ψ₁ ψ₂ : ℝ) :
    rovAllocationMatrix ψ₁ ψ₂ 2 2 = -ψ₂ := rfl
@[simp] theorem rovAllocationMatrix_two_three (ψ₁ ψ₂ : ℝ) :
    rovAllocationMatrix ψ₁ ψ₂ 2 3 = ψ₂ := rfl

/-- Uncertain actuator channel efficiency matrix `Π(g) = diag(g₁, 1, g₃, 1)`. -/
def rovActuatorGainMatrix (g₁ g₃ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![g₁, 1, g₃, 1]

/-- Uncertain input matrix `B(g) = M⁻¹ Ψ Π(g)` of the over-actuated underwater ROV system. -/
def rovInputMatrix (m₀ Iz ψ₁ ψ₂ g₁ g₃ : ℝ) : Matrix (Fin 3) (Fin 4) ℝ :=
  (rovMassMatrix m₀ Iz)⁻¹ * rovAllocationMatrix ψ₁ ψ₂ * rovActuatorGainMatrix g₁ g₃

/-- Four-vertex polytopic enclosure `B_0, …, B_3` of `B(g)` for `(g₁, g₃) ∈ [gMin, gMax]^2`. -/
def rovVertices (m₀ Iz ψ₁ ψ₂ gMin gMax : ℝ) : Fin 4 → Matrix (Fin 3) (Fin 4) ℝ
  | 0 => rovInputMatrix m₀ Iz ψ₁ ψ₂ gMin gMin
  | 1 => rovInputMatrix m₀ Iz ψ₁ ψ₂ gMin gMax
  | 2 => rovInputMatrix m₀ Iz ψ₁ ψ₂ gMax gMin
  | 3 => rovInputMatrix m₀ Iz ψ₁ ψ₂ gMax gMax

/-- Exact polytopic inclusion for the over-actuated underwater ROV system: whenever
`gMin ≤ g₁ ≤ gMax` and `gMin ≤ g₃ ≤ gMax`, `rovInputMatrix m₀ Iz ψ₁ ψ₂ g₁ g₃` belongs to
`polytopicSet (rovVertices m₀ Iz ψ₁ ψ₂ gMin gMax)`. -/
theorem rovInputMatrix_mem_polytopicSet {m₀ Iz ψ₁ ψ₂ gMin gMax g₁ g₃ : ℝ}
    (hg1_lo : gMin ≤ g₁) (hg1_hi : g₁ ≤ gMax)
    (hg3_lo : gMin ≤ g₃) (hg3_hi : g₃ ≤ gMax) :
    rovInputMatrix m₀ Iz ψ₁ ψ₂ g₁ g₃ ∈
      polytopicSet (rovVertices m₀ Iz ψ₁ ψ₂ gMin gMax) := by
  have hg_range : gMin ≤ gMax := hg1_lo.trans hg1_hi
  rcases hg_range.eq_or_lt with h_eq | hgt
  · have hg1_eq : g₁ = gMin := le_antisymm (hg1_hi.trans_eq h_eq.symm) hg1_lo
    have hg3_eq : g₃ = gMin := le_antisymm (hg3_hi.trans_eq h_eq.symm) hg3_lo
    rw [hg1_eq, hg3_eq]
    exact vertex_mem_polytopicSet (rovVertices m₀ Iz ψ₁ ψ₂ gMin gMax) 0
  · let l1 : ℝ := (gMax - g₁) / (gMax - gMin)
    let l3 : ℝ := (gMax - g₃) / (gMax - gMin)
    have hl1_0 : 0 ≤ l1 := div_nonneg (by linarith) (by linarith)
    have hl1_1 : l1 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    have hl3_0 : 0 ≤ l3 := div_nonneg (by linarith) (by linarith)
    have hl3_1 : l3 ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let α : Fin 4 → ℝ
      | 0 => l1 * l3
      | 1 => l1 * (1 - l3)
      | 2 => (1 - l1) * l3
      | 3 => (1 - l1) * (1 - l3)
    refine mem_polytopicSet_iff.mpr ⟨α, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · fin_cases i <;> dsimp [α] <;> nlinarith
    · simp [Fin.sum_univ_four, α]; ring
    · have hl1_id : l1 * (gMax - gMin) = gMax - g₁ := div_mul_cancel₀ _ (by linarith)
      have hl3_id : l3 * (gMax - gMin) = gMax - g₃ := div_mul_cancel₀ _ (by linarith)
      have hact : rovActuatorGainMatrix g₁ g₃ =
          α 0 • rovActuatorGainMatrix gMin gMin +
          α 1 • rovActuatorGainMatrix gMin gMax +
          α 2 • rovActuatorGainMatrix gMax gMin +
          α 3 • rovActuatorGainMatrix gMax gMax := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [rovActuatorGainMatrix]
        · dsimp [α]; linear_combination hl1_id
        · dsimp [α]; ring
        · dsimp [α]; linear_combination hl3_id
        · dsimp [α]; ring
      simp only [Fin.sum_univ_four, rovVertices, rovInputMatrix, hact, Matrix.mul_add,
        Matrix.mul_smul]

/-- Joint non-vacuity witness on Example 2 (`m₀ = 290`, `Iz = 290`, `ψ₁ = √2 / 2`,
`ψ₂ = 0.35`, `g₁, g₃ ∈ [1 / 2, 1]`): the benchmark ROV input matrix for every admissible channel
gain pair `(g₁, g₃) ∈ [1 / 2, 1]^2` lies in the 4-vertex ROV polytope. -/
theorem rov_benchmark_polytope_nonempty {g₁ g₃ : ℝ}
    (hg1_lo : (1 / 2 : ℝ) ≤ g₁) (hg1_hi : g₁ ≤ 1)
    (hg3_lo : (1 / 2 : ℝ) ≤ g₃) (hg3_hi : g₃ ≤ 1) :
    rovInputMatrix 290 290 (Real.sqrt 2 / 2) (7 / 20) g₁ g₃ ∈
      polytopicSet (rovVertices 290 290 (Real.sqrt 2 / 2) (7 / 20) (1 / 2) 1) :=
  rovInputMatrix_mem_polytopicSet hg1_lo hg1_hi hg3_lo hg3_hi

private lemma symm_entry_eq {M : Matrix (Fin 3) (Fin 3) ℝ} (hsymm : M.IsSymm) (i j : Fin 3) :
    M i j = M j i := by
  have := congrFun (congrFun hsymm.eq j) i
  simpa [Matrix.transpose_apply] using this

private lemma posDef_three_by_three_of_diag_dom {M : Matrix (Fin 3) (Fin 3) ℝ}
    (hsymm : M.IsSymm)
    (hd0 : |M 0 1| + |M 0 2| < M 0 0)
    (hd1 : |M 1 0| + |M 1 2| < M 1 1)
    (hd2 : |M 2 0| + |M 2 1| < M 2 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hsymm
  · have h10 := symm_entry_eq hsymm 1 0
    have h20 := symm_entry_eq hsymm 2 0
    have h21 := symm_entry_eq hsymm 2 1
    have hpair : ∀ a y z : ℝ, -(|a| * (y ^ 2 + z ^ 2)) ≤ 2 * a * y * z := fun a y z ↦ by
      have habs : |2 * a * y * z| ≤ |a| * (y ^ 2 + z ^ 2) := by
        calc |2 * a * y * z| = |a| * (2 * |y| * |z|) := by
              simp only [abs_mul, Nat.abs_ofNat]; ring
          _ ≤ |a| * (y ^ 2 + z ^ 2) := by
              gcongr
              nlinarith [sq_nonneg (|y| - |z|), sq_abs y, sq_abs z]
      exact (neg_le_neg habs).trans (neg_abs_le (2 * a * y * z))
    have hquad : star x ⬝ᵥ M *ᵥ x =
        M 0 0 * x 0 ^ 2 + M 1 1 * x 1 ^ 2 + M 2 2 * x 2 ^ 2 +
          2 * M 0 1 * x 0 * x 1 + 2 * M 0 2 * x 0 * x 2 + 2 * M 1 2 * x 1 * x 2 := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, h10, h20, h21]
      ring
    have hx012 : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext fun i ↦ by fin_cases i <;> simp [h.1, h.2.1, h.2.2])
    rw [hquad]
    have hp01 := hpair (M 0 1) (x 0) (x 1)
    have hp02 := hpair (M 0 2) (x 0) (x 2)
    have hp12 := hpair (M 1 2) (x 1) (x 2)
    rw [h10] at hd1
    rw [h20, h21] at hd2
    rcases hx012 with h0 | h1 | h2
    · nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 2)]
    · nlinarith [sq_nonneg (x 0), sq_pos_of_ne_zero h1, sq_nonneg (x 2)]
    · nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_pos_of_ne_zero h2]

private lemma posDef_block_schur_diag3 (S A : Matrix (Fin 3) (Fin 3) ℝ) (d : ℝ) (hd : 0 < d)
    (hS : S.IsSymm) (hschur : (S - d⁻¹ • (Aᵀ * A)).PosDef) :
    (Matrix.fromBlocks S (-Aᵀ) (-A) (d • (1 : Matrix (Fin 3) (Fin 3) ℝ))).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (r | r) (c | c)
    · have := congrFun (congrFun hS.eq r) c
      simpa using this
    · simp
    · simp
    · fin_cases r <;> fin_cases c <;> simp
  · let u : Fin 3 → ℝ := fun i ↦ x (Sum.inl i)
    let v : Fin 3 → ℝ := fun i ↦ x (Sum.inr i)
    have hx_split : x = u ⊕ᵥ v := by
      ext (i | i) <;> rfl
    have heval : star x ⬝ᵥ
        (Matrix.fromBlocks S (-Aᵀ) (-A) (d • (1 : Matrix (Fin 3) (Fin 3) ℝ))) *ᵥ x =
        d * (∑ i : Fin 3, (v i - d⁻¹ * (A *ᵥ u) i) ^ 2) +
          (u ⬝ᵥ (S - d⁻¹ • (Aᵀ * A)) *ᵥ u) := by
      simp [hx_split, star_trivial, dotProduct, Fintype.sum_sum_type, Matrix.mulVec,
        Matrix.mul_apply, Fin.sum_univ_three]
      field_simp [hd.ne']
      ring
    rw [heval]
    have hsq_nonneg : 0 ≤ d * ∑ i : Fin 3, (v i - d⁻¹ * (A *ᵥ u) i) ^ 2 := by positivity
    by_cases hu : u = 0
    · have hv : v ≠ 0 := fun hv0 ↦ hx (by rw [hx_split, hu, hv0]; ext (i | i) <;> rfl)
      have hv_pos : 0 < d * ∑ i : Fin 3, (v i - d⁻¹ * (A *ᵥ u) i) ^ 2 := by
        simp only [hu, Matrix.mulVec_zero, Pi.zero_apply, mul_zero, sub_zero]
        refine mul_pos hd ?_
        obtain ⟨i₀, hi₀⟩ : ∃ i₀, v i₀ ≠ 0 := by
          by_contra h
          push Not at h
          exact hv (funext h)
        exact Finset.sum_pos' (fun i _ ↦ sq_nonneg _)
          ⟨i₀, Finset.mem_univ i₀, sq_pos_of_ne_zero hi₀⟩
      have hu0 : u ⬝ᵥ (S - d⁻¹ • (Aᵀ * A)) *ᵥ u = 0 := by simp [hu]
      linarith
    · have hu_pos : 0 < u ⬝ᵥ (S - d⁻¹ • (Aᵀ * A)) *ᵥ u := by
        simpa only [star_trivial] using hschur.dotProduct_mulVec_pos hu
      linarith

private noncomputable def rovFeedbackZ : Matrix (Fin 4) (Fin 3) ℝ :=
  (-290 : ℝ) •
    ((rovAllocationMatrix (Real.sqrt 2 / 2) (7 / 20))ᵀ * Matrix.diagonal ![(1 : ℝ), 1, 3])

private noncomputable def rovClosedLoopA (g₁ g₃ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun (i j : Fin 3) ↦
    match i, j with
    | 0, 0 => (1 / 2 : ℝ) * (g₁ + g₃ + 2)
    | 0, 1 => (1 / 2 : ℝ) * (g₁ - g₃)
    | 0, 2 => 3 * (Real.sqrt 2 / 2) * (7 / 20) * (2 - g₁ - g₃)
    | 1, 0 => (1 / 2 : ℝ) * (g₁ - g₃)
    | 1, 1 => (1 / 2 : ℝ) * (g₁ + g₃ + 2)
    | 1, 2 => 3 * (Real.sqrt 2 / 2) * (7 / 20) * (g₃ - g₁)
    | 2, 0 => (Real.sqrt 2 / 2) * (7 / 20) * (2 - g₁ - g₃)
    | 2, 1 => (Real.sqrt 2 / 2) * (7 / 20) * (g₃ - g₁)
    | 2, 2 => 3 * (7 / 20) ^ 2 * (g₁ + g₃ + 2)

private lemma rovMassMatrix_290_inv :
    (rovMassMatrix 290 290)⁻¹ = ((1 / 290 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := by
  have hmul : rovMassMatrix 290 290 * ((1 / 290 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [rovMassMatrix]
  exact Matrix.inv_eq_right_inv hmul

private lemma rovInputMatrix_mul_rovFeedbackZ (g₁ g₃ : ℝ) :
    rovInputMatrix 290 290 (Real.sqrt 2 / 2) (7 / 20) g₁ g₃ * rovFeedbackZ =
      -rovClosedLoopA g₁ g₃ := by
  rw [rovInputMatrix, rovMassMatrix_290_inv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rovAllocationMatrix, rovActuatorGainMatrix, rovFeedbackZ, rovClosedLoopA,
      Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_four] <;>
    ring_nf <;> simp only [Real.sq_sqrt zero_le_two] <;> ring

private lemma posDef_vscSchur_rov (g₁ g₃ : ℝ)
    (hg1 : g₁ = 1 / 2 ∨ g₁ = 1) (hg3 : g₃ = 1 / 2 ∨ g₃ = 1) :
    (rovClosedLoopA g₁ g₃ + (rovClosedLoopA g₁ g₃)ᵀ - (1 / 2 : ℝ) • 1 -
      (1 / 50 : ℝ)⁻¹ •
        ((-((1 / 100 : ℝ) • rovClosedLoopA g₁ g₃))ᵀ *
          (-((1 / 100 : ℝ) • rovClosedLoopA g₁ g₃)))).PosDef := by
  have hsq2_low : (7 / 5 : ℝ) < Real.sqrt 2 := by
    have : ((7 / 5 : ℝ)) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hsq2_hi : Real.sqrt 2 < (3 / 2 : ℝ) := by
    have : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  set M := rovClosedLoopA g₁ g₃ + (rovClosedLoopA g₁ g₃)ᵀ - (1 / 2 : ℝ) • 1 -
    (1 / 50 : ℝ)⁻¹ •
      ((-((1 / 100 : ℝ) • rovClosedLoopA g₁ g₃))ᵀ *
        (-((1 / 100 : ℝ) • rovClosedLoopA g₁ g₃)))
  have hsymm : M.IsSymm := by
    ext r c
    simp only [M, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.neg_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul, eq_comm, add_comm,
      mul_comm]
  have h10 := symm_entry_eq hsymm 1 0
  have h20 := symm_entry_eq hsymm 2 0
  have h21 := symm_entry_eq hsymm 2 1
  have h01 : |M 0 1| ≤ 51 / 100 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul] <;>
      refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num <;>
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have h02 : |M 0 2| ≤ 11 / 10 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul] <;>
      refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num <;>
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have h12 : |M 1 2| ≤ 11 / 20 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul] <;>
      refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num <;>
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have h00 : (2 : ℝ) < M 0 0 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, ↓reduceIte, smul_eq_mul] <;>
      norm_num <;> nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have h11 : (2 : ℝ) < M 1 1 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, ↓reduceIte, smul_eq_mul] <;>
      norm_num <;> nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have h22 : (83 / 50 : ℝ) < M 2 2 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, ↓reduceIte, smul_eq_mul] <;>
      norm_num <;> nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  exact posDef_three_by_three_of_diag_dom hsymm
    (by linarith) (by rw [h10]; linarith) (by rw [h20, h21]; linarith)

private lemma posDef_neg_vscSynthesisBlock_rov (i : Fin 4) :
    (-vscSynthesisBlock (1 / 100)
      (rovVertices 290 290 (Real.sqrt 2 / 2) (7 / 20) (1 / 2) 1 i)
      1 1 ((1 / 2 : ℝ) • 1) rovFeedbackZ).PosDef := by
  have hvertex : ∀ g₁ g₃ : ℝ,
      -vscSynthesisBlock (1 / 100)
        (rovInputMatrix 290 290 (Real.sqrt 2 / 2) (7 / 20) g₁ g₃)
        1 1 ((1 / 2 : ℝ) • 1) rovFeedbackZ =
        Matrix.fromBlocks
          (rovClosedLoopA g₁ g₃ + (rovClosedLoopA g₁ g₃)ᵀ - (1 / 2 : ℝ) • 1)
          (-(-((1 / 100 : ℝ) • rovClosedLoopA g₁ g₃))ᵀ)
          (-(-((1 / 100 : ℝ) • rovClosedLoopA g₁ g₃)))
          ((1 / 50 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun g₁ g₃ ↦ by
    have hBZ := rovInputMatrix_mul_rovFeedbackZ g₁ g₃
    have hZB : rovFeedbackZᵀ * (rovInputMatrix 290 290 (Real.sqrt 2 / 2) (7 / 20) g₁ g₃)ᵀ =
        -(rovClosedLoopA g₁ g₃)ᵀ := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hBZ
    ext (r | r) (c | c)
    · simp [vscSynthesisBlock_def, hBZ, hZB]; ring
    · simp [vscSynthesisBlock_def, hZB, Matrix.transpose_smul]
    · simp [vscSynthesisBlock_def, hBZ]
    · fin_cases r <;> fin_cases c <;> simp [vscSynthesisBlock_def] <;> norm_num
  fin_cases i
  · rw [rovVertices.eq_def, hvertex]
    exact posDef_block_schur_diag3 _ _ (1 / 50) (by norm_num)
      (by ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring)
      (posDef_vscSchur_rov (1 / 2) (1 / 2) (Or.inl rfl) (Or.inl rfl))
  · rw [rovVertices.eq_def, hvertex]
    exact posDef_block_schur_diag3 _ _ (1 / 50) (by norm_num)
      (by ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring)
      (posDef_vscSchur_rov (1 / 2) 1 (Or.inl rfl) (Or.inr rfl))
  · rw [rovVertices.eq_def, hvertex]
    exact posDef_block_schur_diag3 _ _ (1 / 50) (by norm_num)
      (by ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring)
      (posDef_vscSchur_rov 1 (1 / 2) (Or.inr rfl) (Or.inl rfl))
  · rw [rovVertices.eq_def, hvertex]
    exact posDef_block_schur_diag3 _ _ (1 / 50) (by norm_num)
      (by ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring)
      (posDef_vscSchur_rov 1 1 (Or.inr rfl) (Or.inr rfl))

private lemma posDef_uvcSchur_rov (g₁ g₃ : ℝ)
    (hg1 : g₁ = 1 / 2 ∨ g₁ = 1) (hg3 : g₃ = 1 / 2 ∨ g₃ = 1) :
    (rovClosedLoopA g₁ g₃ + (rovClosedLoopA g₁ g₃)ᵀ - (9 / 16 : ℝ) • 1 -
      (2 : ℝ)⁻¹ • ((-rovClosedLoopA g₁ g₃)ᵀ * (-rovClosedLoopA g₁ g₃))).PosDef := by
  have hsq2_low : (7 / 5 : ℝ) < Real.sqrt 2 := by
    have : ((7 / 5 : ℝ)) ^ 2 < 2 := by norm_num
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have hsq2_hi : Real.sqrt 2 < (3 / 2 : ℝ) := by
    have : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  set M := rovClosedLoopA g₁ g₃ + (rovClosedLoopA g₁ g₃)ᵀ - (9 / 16 : ℝ) • 1 -
    (2 : ℝ)⁻¹ • ((-rovClosedLoopA g₁ g₃)ᵀ * (-rovClosedLoopA g₁ g₃))
  have hsymm : M.IsSymm := by
    ext r c
    simp only [M, Matrix.transpose_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.neg_apply, Matrix.mul_apply, Matrix.one_apply, smul_eq_mul, eq_comm, add_comm,
      mul_comm]
  have h10 := symm_entry_eq hsymm 1 0
  have h20 := symm_entry_eq hsymm 2 0
  have h21 := symm_entry_eq hsymm 2 1
  have h01 : |M 0 1| ≤ 1 / 10 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul] <;>
      refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num <;>
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have h02 : |M 0 2| ≤ 7 / 20 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul] <;>
      refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num <;>
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have h12 : |M 1 2| ≤ 1 / 5 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, smul_eq_mul] <;>
      refine abs_le.2 ⟨?_, ?_⟩ <;> norm_num <;>
      nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have h00 : (7 / 10 : ℝ) < M 0 0 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, ↓reduceIte, smul_eq_mul] <;>
      norm_num <;> nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have h11 : (7 / 10 : ℝ) < M 1 1 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, ↓reduceIte, smul_eq_mul] <;>
      norm_num <;> nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  have h22 : (7 / 10 : ℝ) < M 2 2 := by
    rcases hg1 with rfl | rfl <;> rcases hg3 with rfl | rfl <;>
      simp only [M, rovClosedLoopA, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.neg_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.mul_apply,
        Matrix.of_apply, Fin.sum_univ_three, ↓reduceIte, smul_eq_mul] <;>
      norm_num <;> nlinarith [Real.sq_sqrt zero_le_two, Real.sqrt_nonneg 2]
  exact posDef_three_by_three_of_diag_dom hsymm
    (by linarith) (by rw [h10]; linarith) (by rw [h20, h21]; linarith)

private lemma posDef_neg_uvcSynthesisBlock_rov (i : Fin 4) :
    (-uvcSynthesisBlock 2
      (rovVertices 290 290 (Real.sqrt 2 / 2) (7 / 20) (1 / 2) 1 i)
      1 ((1 / 16 : ℝ) • 1) rovFeedbackZ).PosDef := by
  have hvertex : ∀ g₁ g₃ : ℝ,
      -uvcSynthesisBlock 2
        (rovInputMatrix 290 290 (Real.sqrt 2 / 2) (7 / 20) g₁ g₃)
        1 ((1 / 16 : ℝ) • 1) rovFeedbackZ =
        Matrix.fromBlocks
          (rovClosedLoopA g₁ g₃ + (rovClosedLoopA g₁ g₃)ᵀ - (9 / 16 : ℝ) • 1)
          (-(-rovClosedLoopA g₁ g₃)ᵀ)
          (-(-rovClosedLoopA g₁ g₃))
          ((2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) := fun g₁ g₃ ↦ by
    have hBZ := rovInputMatrix_mul_rovFeedbackZ g₁ g₃
    have hZB : rovFeedbackZᵀ * (rovInputMatrix 290 290 (Real.sqrt 2 / 2) (7 / 20) g₁ g₃)ᵀ =
        -(rovClosedLoopA g₁ g₃)ᵀ := by
      simpa [Matrix.transpose_mul] using congrArg Matrix.transpose hBZ
    ext (r | r) (c | c) <;>
      simp [uvcSynthesisBlock_def, hBZ, hZB]; ring
  fin_cases i
  · rw [rovVertices.eq_def, hvertex]
    exact posDef_block_schur_diag3 _ _ 2 (by norm_num)
      (by ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring)
      (posDef_uvcSchur_rov (1 / 2) (1 / 2) (Or.inl rfl) (Or.inl rfl))
  · rw [rovVertices.eq_def, hvertex]
    exact posDef_block_schur_diag3 _ _ 2 (by norm_num)
      (by ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring)
      (posDef_uvcSchur_rov (1 / 2) 1 (Or.inl rfl) (Or.inr rfl))
  · rw [rovVertices.eq_def, hvertex]
    exact posDef_block_schur_diag3 _ _ 2 (by norm_num)
      (by ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring)
      (posDef_uvcSchur_rov 1 (1 / 2) (Or.inr rfl) (Or.inl rfl))
  · rw [rovVertices.eq_def, hvertex]
    exact posDef_block_schur_diag3 _ _ 2 (by norm_num)
      (by ext r c; fin_cases r <;> fin_cases c <;> simp <;> ring)
      (posDef_uvcSchur_rov 1 1 (Or.inr rfl) (Or.inr rfl))

private lemma posSemidef_vscMaximizeQBlock_rov :
    (vscMaximizeQBlock 16 ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;> simp [vscMaximizeQBlock_def]
  · simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, vscMaximizeQBlock_def]
    nlinarith [sq_nonneg ((1 / 2 : ℝ) * x (Sum.inl 0) + 2 * x (Sum.inr 0)),
      sq_nonneg ((1 / 2 : ℝ) * x (Sum.inl 1) + 2 * x (Sum.inr 1)),
      sq_nonneg ((1 / 2 : ℝ) * x (Sum.inl 2) + 2 * x (Sum.inr 2)),
      sq_nonneg (x (Sum.inl 0)), sq_nonneg (x (Sum.inl 1)), sq_nonneg (x (Sum.inl 2)),
      sq_nonneg (x (Sum.inr 0)), sq_nonneg (x (Sum.inr 1)), sq_nonneg (x (Sum.inr 2))]

private lemma posSemidef_vscMaximizeQBlock_rov_uvc :
    (vscMaximizeQBlock 16 ((1 / 16 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;> simp [vscMaximizeQBlock_def]
  · simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, vscMaximizeQBlock_def]
    nlinarith [sq_nonneg ((1 / 4 : ℝ) * x (Sum.inl 0) + 4 * x (Sum.inr 0)),
      sq_nonneg ((1 / 4 : ℝ) * x (Sum.inl 1) + 4 * x (Sum.inr 1)),
      sq_nonneg ((1 / 4 : ℝ) * x (Sum.inl 2) + 4 * x (Sum.inr 2))]

private lemma posSemidef_vscMaximizeV0Block_rov :
    (vscMaximizeV0Block 1 (1 : Matrix (Fin 3) (Fin 3) ℝ) 1).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;>
      simp [vscMaximizeV0Block_def, Matrix.ofNat_apply]
  · simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, vscMaximizeV0Block_def,
      Matrix.ofNat_apply]
    nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
      sq_nonneg (x (Sum.inl 1) + x (Sum.inr 1)),
      sq_nonneg (x (Sum.inl 2) + x (Sum.inr 2))]

private lemma posSemidef_uvcMaximizeU0Block_rov :
    (uvcMaximizeU0Block 1 (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    ext (r | r) (c | c) <;> fin_cases r <;> fin_cases c <;> simp [uvcMaximizeU0Block_def]
  · simp [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_three, uvcMaximizeU0Block_def]
    nlinarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
      sq_nonneg (x (Sum.inl 1) + x (Sum.inr 1)),
      sq_nonneg (x (Sum.inl 2) + x (Sum.inr 2))]

/-- Joint non-vacuity and closed-loop VSC stability witness on Example 2 (`m₀ = 290`, `Iz = 290`,
`ψ₁ = √2 / 2`, `ψ₂ = 0.35`, `g₁, g₃ ∈ [1 / 2, 1]`): there exist explicit tuning and decision
variables `(ξ, φ, ρ, R, W, X, Z)` satisfying `IsVSCDesignFeasible` for the rectangular `3 × 4`
ROV polytope `rovVertices 290 290 (Real.sqrt 2 / 2) (7 / 20) (1 / 2) 1`, ensuring global
finite-time stability of the closed-loop VSC system across the entire polytope. -/
theorem rov_vsc_feasible_and_stable :
    ∃ (ξ φ ρ : ℝ) (R W X : Matrix (Fin 3) (Fin 3) ℝ) (Z : Matrix (Fin 4) (Fin 3) ℝ),
      0 < ξ ∧ 0 < φ ∧ 0 < ρ ∧
      IsVSCDesignFeasible ξ φ
        (rovVertices 290 290 (Real.sqrt 2 / 2) (7 / 20) (1 / 2) 1) ρ R W X Z ∧
      ∀ {B : Matrix (Fin 3) (Fin 4) ℝ},
        B ∈ polytopicSet (rovVertices 290 290 (Real.sqrt 2 / 2) (7 / 20) (1 / 2) 1) →
        IsGloballyFiniteTimeStable (vscClosedLoopField B (vscGain Z X)) := by
  have hR_pos : ((1 / 2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  refine ⟨1 / 100, 1, 16, (1 / 2 : ℝ) • 1, 1, 1, rovFeedbackZ,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact ⟨Matrix.isDiag_one, Matrix.isDiag_one, Matrix.PosDef.one, hR_pos,
      posDef_neg_vscSynthesisBlock_rov, posSemidef_vscMaximizeQBlock_rov,
      posSemidef_vscMaximizeV0Block_rov⟩
  · intro B hB
    exact vsc_isGloballyFiniteTimeStable_of_lmi (by norm_num) Matrix.isDiag_one Matrix.isDiag_one
      Matrix.PosDef.one hR_pos posDef_neg_vscSynthesisBlock_rov hB

/-- Joint non-vacuity and closed-loop UVC stability witness on Example 2 (`m₀ = 290`, `Iz = 290`,
`ψ₁ = √2 / 2`, `ψ₂ = 0.35`, `g₁, g₃ ∈ [1 / 2, 1]`): there exist explicit tuning and decision
variables `(μ, φ, ρ, R, X, Z)` satisfying `IsUVCDesignFeasible` for the rectangular `3 × 4`
ROV polytope `rovVertices 290 290 (Real.sqrt 2 / 2) (7 / 20) (1 / 2) 1`, ensuring global
finite-time stability of the closed-loop UVC system across the entire polytope. -/
theorem rov_uvc_feasible_and_stable :
    ∃ (μ φ ρ : ℝ) (R X : Matrix (Fin 3) (Fin 3) ℝ) (Z : Matrix (Fin 4) (Fin 3) ℝ),
      0 < μ ∧ 0 < φ ∧ 0 < ρ ∧
      IsUVCDesignFeasible μ φ
        (rovVertices 290 290 (Real.sqrt 2 / 2) (7 / 20) (1 / 2) 1) ρ R X Z ∧
      ∀ {B : Matrix (Fin 3) (Fin 4) ℝ},
        B ∈ polytopicSet (rovVertices 290 290 (Real.sqrt 2 / 2) (7 / 20) (1 / 2) 1) →
        IsGloballyFiniteTimeStable (uvcClosedLoopField B (uvcGain Z X)) := by
  have hR_pos : ((1 / 16 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by norm_num)
  refine ⟨2, 1, 16, (1 / 16 : ℝ) • 1, 1, rovFeedbackZ,
    by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · exact ⟨Matrix.PosDef.one, hR_pos, posDef_neg_uvcSynthesisBlock_rov,
      posSemidef_vscMaximizeQBlock_rov_uvc, posSemidef_uvcMaximizeU0Block_rov⟩
  · intro B hB
    exact uvc_isGloballyFiniteTimeStable_of_lmi (by norm_num) Matrix.PosDef.one hR_pos
      posDef_neg_uvcSynthesisBlock_rov hB

end

end Papers.arxiv_2411_10592
