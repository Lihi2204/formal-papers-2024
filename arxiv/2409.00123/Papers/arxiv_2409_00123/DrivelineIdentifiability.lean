module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amin Rezaeizadeh and Silvia Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case
Study of Mechanical Drivelines", arXiv:2409.00123 (v1), https://arxiv.org/abs/2409.00123v1. Original
paper copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2409_00123/README.md. -/

public import Papers.arxiv_2409_00123.DrivelineModel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Three-Frequency Driveline Stacked Regressor and 6-Parameter Identifiability

This module formalizes three-frequency stacked identifiability for the Section II, Equation (13)
mechanical driveline linear regression model of Amin Rezaeizadeh and Silvia
Mastellone, "Fast and Efficient Estimation of Resonant Modes: A Case Study of Mechanical
Drivelines" (`arXiv:2409.00123v1`), building on `Papers.arxiv_2409_00123.DrivelineModel`
(`DrivelineModel.lean`).

Stacking the $2 \times 6$ regressor matrices $H(\omega_k)$ and measurement vectors
$z(\omega_k)$ across three angular frequencies $\omega_1, \omega_2, \omega_3$ yields the
$6 \times 6$ linear system $\bar{z} = \bar{H} x$ in the parameter vector
$x = [\alpha, \beta, c_{er}, c_{ei}, d_r, d_i]^T \in \mathbb{R}^6$. When $\det(\bar{H})$ is a
unit (equivalently nonzero over $\mathbb{R}$), the parameter vector $x$ is uniquely determined.

## Main definitions

- `Papers.arxiv_2409_00123.drivelineStackedRegressor`: the $6 \times 6$ stacked regressor
  matrix built from three frequency samples $(\omega_k, \Omega_k, \tau_{ek})$, $k = 1, 2, 3$.
- `Papers.arxiv_2409_00123.drivelineStackedMeasurement`: the 6-element stacked measurement
  vector $[z(\omega_1)^T, z(\omega_2)^T, z(\omega_3)^T]^T \in \mathbb{R}^6$.
- `Papers.arxiv_2409_00123.drivelineStackedRegressorExampleInv`: explicit rational right-inverse
  witness matrix for the unit-frequency non-degenerate stacked regressor sample.

## Main results

- `Papers.arxiv_2409_00123.drivelineStackedMeasurement_eq_mulVec_iff`: equivalence between the
  stacked system $\bar{z} = \bar{H}x$ and the three single-frequency regression equations
  $z(\omega_k) = H(\omega_k)x$ ($k = 1, 2, 3$).
- `Papers.arxiv_2409_00123.drivelineStackedRegressor_mulVec_injective`,
  `Papers.arxiv_2409_00123.eq_of_drivelineStackedMeasurement_eq_mulVec`: injectivity of
  `drivelineStackedRegressor` and uniqueness of the 6-parameter vector $x$ whenever the stacked
  determinant is a unit.
- `Papers.arxiv_2409_00123.drivelineStackedRegressor_mul_exampleInv`,
  `Papers.arxiv_2409_00123.isUnit_drivelineStackedRegressor_det_example`: concrete invertibility
  and nonzero determinant witness for a three-sample stacked regressor.
- `Papers.arxiv_2409_00123.driveline_underdamped_identifiable_example`: physically underdamped
  non-degenerate three-frequency witness ($0 < \alpha$, $\alpha^2 < \beta$, $\zeta = 1/2$,
  nonzero electrical and load torques, distinct $\omega_1 < \omega_2 < \omega_3$) satisfying all
  transfer-function, stacked-regression, Gram positive-definiteness, and identifiability
  conditions.

## Source correspondence

- Section II, Equation (13), `\label{eq:zHx2}` (`main.tex` lines 207–219):
  `drivelineStackedRegressor`, `drivelineStackedMeasurement`,
  `drivelineStackedMeasurement_eq_mulVec_iff`, `drivelineStackedRegressor_mulVec_injective`,
  `eq_of_drivelineStackedMeasurement_eq_mulVec`, `isUnit_drivelineStackedRegressor_det_example`,
  `driveline_underdamped_identifiable_example`.
- Single-frequency Equations (9)–(13), SISO reduction, and Gram matrix theory live in
  `DrivelineModel.lean` (`Papers.arxiv_2409_00123.DrivelineModel`).
- Section II-A and Section III live in `DrivelinePipeline.lean`
  (`Papers.arxiv_2409_00123.DrivelinePipeline`).
-/

public section

namespace Papers.arxiv_2409_00123

open Matrix

private theorem forall_fin_six {P : Fin 6 → Prop} :
    (∀ i : Fin 6, P i) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 ∧ P 5 := by
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_succ, Fin.forall_fin_two]
  rfl

/-! ### Three-Frequency Stacked Regressor and 6-Parameter Identifiability -/

/-- The $6 \times 6$ stacked driveline regressor matrix formed by vertically stacking the
$2 \times 6$ regressor blocks $H(\omega_1)$, $H(\omega_2)$, and $H(\omega_3)$ across three
frequency samples $\omega_1, \omega_2, \omega_3$. -/
@[expose]
def drivelineStackedRegressor
    (ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃ : ℝ) :
    Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![2 * ω₁ ^ 2 * Ωr₁, ω₁ * Ωi₁, τer₁, -τei₁, 1, 0],
      ![2 * ω₁ ^ 2 * Ωi₁, -ω₁ * Ωr₁, τei₁, τer₁, 0, 1],
      ![2 * ω₂ ^ 2 * Ωr₂, ω₂ * Ωi₂, τer₂, -τei₂, 1, 0],
      ![2 * ω₂ ^ 2 * Ωi₂, -ω₂ * Ωr₂, τei₂, τer₂, 0, 1],
      ![2 * ω₃ ^ 2 * Ωr₃, ω₃ * Ωi₃, τer₃, -τei₃, 1, 0],
      ![2 * ω₃ ^ 2 * Ωi₃, -ω₃ * Ωr₃, τei₃, τer₃, 0, 1]]

/-- The stacked measurement vector
$[z(\omega_1)^T, z(\omega_2)^T, z(\omega_3)^T]^T \in \mathbb{R}^6$ across three frequency samples
$\omega_1, \omega_2, \omega_3$. -/
@[expose]
def drivelineStackedMeasurement (ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ : ℝ) : Fin 6 → ℝ :=
  ![ω₁ ^ 3 * Ωi₁, -(ω₁ ^ 3 * Ωr₁),
    ω₂ ^ 3 * Ωi₂, -(ω₂ ^ 3 * Ωr₂),
    ω₃ ^ 3 * Ωi₃, -(ω₃ ^ 3 * Ωr₃)]

@[simp]
theorem drivelineStackedMeasurement_zero (ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ : ℝ) :
    drivelineStackedMeasurement ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ 0 = ω₁ ^ 3 * Ωi₁ :=
  rfl

@[simp]
theorem drivelineStackedMeasurement_one (ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ : ℝ) :
    drivelineStackedMeasurement ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ 1 = -(ω₁ ^ 3 * Ωr₁) :=
  rfl

@[simp]
theorem drivelineStackedMeasurement_two (ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ : ℝ) :
    drivelineStackedMeasurement ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ 2 = ω₂ ^ 3 * Ωi₂ :=
  rfl

@[simp]
theorem drivelineStackedMeasurement_three (ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ : ℝ) :
    drivelineStackedMeasurement ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ 3 = -(ω₂ ^ 3 * Ωr₂) :=
  rfl

@[simp]
theorem drivelineStackedMeasurement_four (ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ : ℝ) :
    drivelineStackedMeasurement ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ 4 = ω₃ ^ 3 * Ωi₃ :=
  rfl

@[simp]
theorem drivelineStackedMeasurement_five (ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ : ℝ) :
    drivelineStackedMeasurement ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ 5 = -(ω₃ ^ 3 * Ωr₃) :=
  rfl

@[simp]
theorem drivelineStackedRegressor_mulVec_zero
    (ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃ : ℝ)
    (x : Fin 6 → ℝ) :
    (drivelineStackedRegressor
      ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x 0 =
      (drivelineRegressorMatrix ω₁ Ωr₁ Ωi₁ τer₁ τei₁).mulVec x 0 :=
  rfl

@[simp]
theorem drivelineStackedRegressor_mulVec_one
    (ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃ : ℝ)
    (x : Fin 6 → ℝ) :
    (drivelineStackedRegressor
      ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x 1 =
      (drivelineRegressorMatrix ω₁ Ωr₁ Ωi₁ τer₁ τei₁).mulVec x 1 :=
  rfl

@[simp]
theorem drivelineStackedRegressor_mulVec_two
    (ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃ : ℝ)
    (x : Fin 6 → ℝ) :
    (drivelineStackedRegressor
      ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x 2 =
      (drivelineRegressorMatrix ω₂ Ωr₂ Ωi₂ τer₂ τei₂).mulVec x 0 :=
  rfl

@[simp]
theorem drivelineStackedRegressor_mulVec_three
    (ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃ : ℝ)
    (x : Fin 6 → ℝ) :
    (drivelineStackedRegressor
      ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x 3 =
      (drivelineRegressorMatrix ω₂ Ωr₂ Ωi₂ τer₂ τei₂).mulVec x 1 :=
  rfl

@[simp]
theorem drivelineStackedRegressor_mulVec_four
    (ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃ : ℝ)
    (x : Fin 6 → ℝ) :
    (drivelineStackedRegressor
      ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x 4 =
      (drivelineRegressorMatrix ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x 0 :=
  rfl

@[simp]
theorem drivelineStackedRegressor_mulVec_five
    (ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃ : ℝ)
    (x : Fin 6 → ℝ) :
    (drivelineStackedRegressor
      ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x 5 =
      (drivelineRegressorMatrix ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x 1 :=
  rfl

/-- A parameter vector $x \in \mathbb{R}^6$ satisfies the stacked three-frequency equation
$\bar{z} = \bar{H} x$ if and only if it simultaneously satisfies the single-frequency driveline
regression equations $z(\omega_k) = H(\omega_k) x$ for $k = 1, 2, 3$. -/
theorem drivelineStackedMeasurement_eq_mulVec_iff
    (ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃ : ℝ)
    (x : Fin 6 → ℝ) :
    drivelineStackedMeasurement ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ =
      (drivelineStackedRegressor
        ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x ↔
      drivelineMeasurementVec ω₁ Ωr₁ Ωi₁ =
          (drivelineRegressorMatrix ω₁ Ωr₁ Ωi₁ τer₁ τei₁).mulVec x ∧
        drivelineMeasurementVec ω₂ Ωr₂ Ωi₂ =
          (drivelineRegressorMatrix ω₂ Ωr₂ Ωi₂ τer₂ τei₂).mulVec x ∧
        drivelineMeasurementVec ω₃ Ωr₃ Ωi₃ =
          (drivelineRegressorMatrix ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x := by
  simp only [funext_iff, forall_fin_six, Fin.forall_fin_two, drivelineStackedMeasurement_zero,
    drivelineStackedMeasurement_one, drivelineStackedMeasurement_two,
    drivelineStackedMeasurement_three, drivelineStackedMeasurement_four,
    drivelineStackedMeasurement_five, drivelineStackedRegressor_mulVec_zero,
    drivelineStackedRegressor_mulVec_one, drivelineStackedRegressor_mulVec_two,
    drivelineStackedRegressor_mulVec_three, drivelineStackedRegressor_mulVec_four,
    drivelineStackedRegressor_mulVec_five, drivelineMeasurementVec_zero,
    drivelineMeasurementVec_one]
  tauto

/-- When the $6 \times 6$ stacked driveline regressor matrix has invertible determinant,
left-multiplication by `drivelineStackedRegressor` is injective on $\mathbb{R}^6$. -/
theorem drivelineStackedRegressor_mulVec_injective
    {ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃ : ℝ}
    (hDet : IsUnit (drivelineStackedRegressor
      ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).det) :
    Function.Injective (drivelineStackedRegressor
      ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr hDet)

/-- Three-frequency 6-parameter identifiability: if the $6 \times 6$ stacked driveline regressor
matrix at $(\omega_1, \omega_2, \omega_3)$ is nonsingular, the parameter vector
$x \in \mathbb{R}^6$ satisfying the three-frequency regression equations is unique. -/
theorem eq_of_drivelineStackedMeasurement_eq_mulVec
    {ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃ : ℝ}
    (hDet : IsUnit (drivelineStackedRegressor
      ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).det)
    {x₁ x₂ : Fin 6 → ℝ}
    (hx₁ : drivelineStackedMeasurement ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ =
      (drivelineStackedRegressor
        ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x₁)
    (hx₂ : drivelineStackedMeasurement ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ =
      (drivelineStackedRegressor
        ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec x₂) :
    x₁ = x₂ :=
  drivelineStackedRegressor_mulVec_injective hDet (hx₁.symm.trans hx₂)

private theorem ratCast_matrix_mul_eq_one
    (A B : Matrix (Fin 6) (Fin 6) ℚ) (h : A * B = 1) :
    A.map (Rat.castHom ℝ) * B.map (Rat.castHom ℝ) = 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_one (Rat.castHom ℝ) (map_zero _) (map_one _)]

/-- Explicit inverse matrix for the three-frequency witness
`drivelineStackedRegressor 1 (1 / 2) 0 0 0 1 0 0 1 0 1 0 0 0 0`. -/
@[expose]
def drivelineStackedRegressorExampleInv : Matrix (Fin 6) (Fin 6) ℝ :=
  Matrix.of
    ![![1, 0, 0, 0, -1, 0],
      ![0, -2, 0, 0, 0, 2],
      ![0, 0, 1, 0, -1, 0],
      ![0, 0, 0, 1, 0, -1],
      ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1]]

private def drivelineStackedRegressorExampleRat : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of
    ![![1, 0, 0, 0, 1, 0],
      ![0, -1 / 2, 0, 0, 0, 1],
      ![0, 0, 1, 0, 1, 0],
      ![0, 0, 0, 1, 0, 1],
      ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1]]

private def drivelineStackedRegressorExampleInvRat : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of
    ![![1, 0, 0, 0, -1, 0],
      ![0, -2, 0, 0, 0, 2],
      ![0, 0, 1, 0, -1, 0],
      ![0, 0, 0, 1, 0, -1],
      ![0, 0, 0, 0, 1, 0],
      ![0, 0, 0, 0, 0, 1]]

/-- Right-inverse witness identity verifying that the $6 \times 6$ stacked driveline regressor
`drivelineStackedRegressor 1 (1 / 2) 0 0 0 1 0 0 1 0 1 0 0 0 0` multiplied by
`drivelineStackedRegressorExampleInv` equals the $6 \times 6$ identity matrix. -/
theorem drivelineStackedRegressor_mul_exampleInv :
    drivelineStackedRegressor 1 (1 / 2) 0 0 0 1 0 0 1 0 1 0 0 0 0 *
      drivelineStackedRegressorExampleInv = 1 := by
  have hRat : drivelineStackedRegressorExampleRat * drivelineStackedRegressorExampleInvRat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [drivelineStackedRegressorExampleRat, drivelineStackedRegressorExampleInvRat,
        Matrix.mul_apply, Fin.sum_univ_six]
  have hMap := ratCast_matrix_mul_eq_one _ _ hRat
  have hL : drivelineStackedRegressor 1 (1 / 2) 0 0 0 1 0 0 1 0 1 0 0 0 0 =
      drivelineStackedRegressorExampleRat.map (Rat.castHom ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [drivelineStackedRegressor, drivelineStackedRegressorExampleRat]
    norm_num
  have hR : drivelineStackedRegressorExampleInv =
      drivelineStackedRegressorExampleInvRat.map (Rat.castHom ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [drivelineStackedRegressorExampleInv, drivelineStackedRegressorExampleInvRat]
  rw [hL, hR]
  exact hMap

/-- Concrete non-degenerate three-frequency witness: the $6 \times 6$ stacked driveline regressor
`drivelineStackedRegressor 1 (1 / 2) 0 0 0 1 0 0 1 0 1 0 0 0 0` has an invertible (nonzero)
determinant. -/
theorem isUnit_drivelineStackedRegressor_det_example :
    IsUnit (drivelineStackedRegressor 1 (1 / 2) 0 0 0 1 0 0 1 0 1 0 0 0 0).det := by
  rw [isUnit_iff_exists_inv]
  refine ⟨drivelineStackedRegressorExampleInv.det, ?_⟩
  rw [← Matrix.det_mul, drivelineStackedRegressor_mul_exampleInv, Matrix.det_one]

private def drivelineStackedRegressorUnderdampedRat : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of
    ![![0, -1, 2, -2, 1, 0],
      ![-2, 0, 2, 2, 0, 1],
      ![0, -2, -1, -8, 1, 0],
      ![-8, 0, 8, -1, 0, 1],
      ![18, 3, -4, 33, 1, 0],
      ![18, -3, -33, -4, 0, 1]]

private def drivelineStackedRegressorUnderdampedInvRat : Matrix (Fin 6) (Fin 6) ℚ :=
  Matrix.of
    ![![-1 / 12, 41 / 36, 1 / 6, -35 / 36, -1 / 12, -1 / 6],
      ![20, 25 / 3, -33 / 2, -53 / 6, -7 / 2, 1 / 2],
      ![-4 / 3, 2 / 9, 7 / 6, -1 / 18, 1 / 6, -1 / 6],
      ![-5 / 2, -3 / 2, 2, 3 / 2, 1 / 2, 0],
      ![56 / 3, 44 / 9, -89 / 6, -103 / 18, -17 / 6, 5 / 6],
      ![15 / 2, 35 / 6, -6, -29 / 6, -3 / 2, 0]]

private noncomputable def drivelineStackedRegressorUnderdampedInv : Matrix (Fin 6) (Fin 6) ℝ :=
  drivelineStackedRegressorUnderdampedInvRat.map (Rat.castHom ℝ)

private theorem drivelineStackedRegressor_underdamped_mul_inv :
    drivelineStackedRegressor 1 0 (-1) 2 2 2 0 (-1) (-1) 8 3 1 1 (-4) (-33) *
      drivelineStackedRegressorUnderdampedInv = 1 := by
  have hRat :
      drivelineStackedRegressorUnderdampedRat *
        drivelineStackedRegressorUnderdampedInvRat = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [drivelineStackedRegressorUnderdampedRat, drivelineStackedRegressorUnderdampedInvRat,
        Matrix.mul_apply, Fin.sum_univ_six] <;>
      norm_num
  have hMap := ratCast_matrix_mul_eq_one _ _ hRat
  have hL : drivelineStackedRegressor 1 0 (-1) 2 2 2 0 (-1) (-1) 8 3 1 1 (-4) (-33) =
      drivelineStackedRegressorUnderdampedRat.map (Rat.castHom ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [drivelineStackedRegressor, drivelineStackedRegressorUnderdampedRat] <;>
      norm_num
  rw [hL, drivelineStackedRegressorUnderdampedInv]
  exact hMap

/-- Physically underdamped non-degenerate three-frequency witness: for positive damping
$\alpha = 1 > 0$, stiffness $\beta = 4 > \alpha^2$ (giving $f_r > 0$ and $\zeta = 1/2 \in (0, 1)$),
nonzero electrical-torque gain $c_e = 1$, nonzero load-torque term $d = c_l \tau_l = 1$, and
three distinct positive angular frequencies $\omega_1 = 1$, $\omega_2 = 2$, $\omega_3 = 3$, all
three samples simultaneously satisfy the two-input rational transfer-function response, the
real linear regression equations `driveline_speed_eq_iff_measurementVec_eq_mulVec`, positive
definite single-frequency Gram matrices, and an invertible $6 \times 6$ stacked regressor
determinant. -/
theorem driveline_underdamped_identifiable_example :
    ∃ (α β cer cei clr cli dr di τlr τli
        ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃ : ℝ),
      0 < α ∧ α ^ 2 < β ∧
      0 < resonantFrequency α β ∧ 0 < dampingFactor α β ∧ dampingFactor α β < 1 ∧
      (cer, cei) ≠ (0, 0) ∧ (clr, cli) ≠ (0, 0) ∧ (dr, di) ≠ (0, 0) ∧
      0 < ω₁ ∧ 0 < ω₂ ∧ 0 < ω₃ ∧ ω₁ ≠ ω₂ ∧ ω₁ ≠ ω₃ ∧ ω₂ ≠ ω₃ ∧
      resonantDenominator α β ω₁ ≠ 0 ∧
      resonantDenominator α β ω₂ ≠ 0 ∧
      resonantDenominator α β ω₃ ≠ 0 ∧
      loadTorqueTerm clr cli τlr τli = (dr : ℂ) + Complex.I * (di : ℂ) ∧
      ((Ωr₁ : ℂ) + Complex.I * (Ωi₁ : ℂ)) =
        drivelineSpeedOutput
          (drivelineTransferFunction α β ((cer : ℂ) + Complex.I * (cei : ℂ)))
          (drivelineTransferFunction α β ((clr : ℂ) + Complex.I * (cli : ℂ)))
          (fun _ ↦ (τer₁ : ℂ) + Complex.I * (τei₁ : ℂ))
          (fun _ ↦ (τlr : ℂ) + Complex.I * (τli : ℂ)) ω₁ ∧
      ((Ωr₂ : ℂ) + Complex.I * (Ωi₂ : ℂ)) =
        drivelineSpeedOutput
          (drivelineTransferFunction α β ((cer : ℂ) + Complex.I * (cei : ℂ)))
          (drivelineTransferFunction α β ((clr : ℂ) + Complex.I * (cli : ℂ)))
          (fun _ ↦ (τer₂ : ℂ) + Complex.I * (τei₂ : ℂ))
          (fun _ ↦ (τlr : ℂ) + Complex.I * (τli : ℂ)) ω₂ ∧
      ((Ωr₃ : ℂ) + Complex.I * (Ωi₃ : ℂ)) =
        drivelineSpeedOutput
          (drivelineTransferFunction α β ((cer : ℂ) + Complex.I * (cei : ℂ)))
          (drivelineTransferFunction α β ((clr : ℂ) + Complex.I * (cli : ℂ)))
          (fun _ ↦ (τer₃ : ℂ) + Complex.I * (τei₃ : ℂ))
          (fun _ ↦ (τlr : ℂ) + Complex.I * (τli : ℂ)) ω₃ ∧
      drivelineStackedMeasurement ω₁ Ωr₁ Ωi₁ ω₂ Ωr₂ Ωi₂ ω₃ Ωr₃ Ωi₃ =
        (drivelineStackedRegressor
          ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).mulVec
          (drivelineParamVec α β cer cei dr di) ∧
      (drivelineGramMatrix ω₁ Ωr₁ Ωi₁ τer₁ τei₁).PosDef ∧
      (drivelineGramMatrix ω₂ Ωr₂ Ωi₂ τer₂ τei₂).PosDef ∧
      (drivelineGramMatrix ω₃ Ωr₃ Ωi₃ τer₃ τei₃).PosDef ∧
      IsUnit (drivelineStackedRegressor
        ω₁ Ωr₁ Ωi₁ τer₁ τei₁ ω₂ Ωr₂ Ωi₂ τer₂ τei₂ ω₃ Ωr₃ Ωi₃ τer₃ τei₃).det := by
  have hFr : 0 < resonantFrequency 1 4 :=
    (resonantFrequency_pos_iff 1 4).mpr (by norm_num)
  have hZeta : dampingFactor 1 4 = 1 / 2 := by
    have hZetaDef : dampingFactor 1 4 = 1 / Real.sqrt 4 := rfl
    rw [hZetaDef, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hDenom₁ : resonantDenominator 1 4 1 ≠ 0 :=
    resonantDenominator_ne_zero_of_pos_of_ne_zero (by norm_num) (by norm_num) 1
  have hDenom₂ : resonantDenominator 1 4 2 ≠ 0 :=
    resonantDenominator_ne_zero_of_pos_of_ne_zero (by norm_num) (by norm_num) 2
  have hDenom₃ : resonantDenominator 1 4 3 ≠ 0 :=
    resonantDenominator_ne_zero_of_pos_of_ne_zero (by norm_num) (by norm_num) 3
  have hLoad : loadTorqueTerm 1 0 1 0 = ((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ) := by
    rw [loadTorqueTerm_eq_iff]
    norm_num
  have hReg₁ :
      drivelineMeasurementVec 1 0 (-1) =
        (drivelineRegressorMatrix 1 0 (-1) 2 2).mulVec (drivelineParamVec 1 4 1 0 1 0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [drivelineMeasurementVec_zero, drivelineMeasurementVec_one,
      drivelineRegressorMatrix_mulVec_zero, drivelineRegressorMatrix_mulVec_one,
      drivelineParamVec_zero, drivelineParamVec_one, drivelineParamVec_two,
      drivelineParamVec_three, drivelineParamVec_four, drivelineParamVec_five]
    constructor <;> norm_num
  have hReg₂ :
      drivelineMeasurementVec 2 0 (-1) =
        (drivelineRegressorMatrix 2 0 (-1) (-1) 8).mulVec (drivelineParamVec 1 4 1 0 1 0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [drivelineMeasurementVec_zero, drivelineMeasurementVec_one,
      drivelineRegressorMatrix_mulVec_zero, drivelineRegressorMatrix_mulVec_one,
      drivelineParamVec_zero, drivelineParamVec_one, drivelineParamVec_two,
      drivelineParamVec_three, drivelineParamVec_four, drivelineParamVec_five]
    constructor <;> norm_num
  have hReg₃ :
      drivelineMeasurementVec 3 1 1 =
        (drivelineRegressorMatrix 3 1 1 (-4) (-33)).mulVec (drivelineParamVec 1 4 1 0 1 0) := by
    rw [funext_iff, Fin.forall_fin_two]
    simp only [drivelineMeasurementVec_zero, drivelineMeasurementVec_one,
      drivelineRegressorMatrix_mulVec_zero, drivelineRegressorMatrix_mulVec_one,
      drivelineParamVec_zero, drivelineParamVec_one, drivelineParamVec_two,
      drivelineParamVec_three, drivelineParamVec_four, drivelineParamVec_five]
    constructor <;> norm_num
  have hSpeed₁ :
      (((0 : ℝ) : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)) =
        drivelineSpeedOutput
          (drivelineTransferFunction 1 4 (((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)))
          (drivelineTransferFunction 1 4 (((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)))
          (fun _ ↦ ((2 : ℝ) : ℂ) + Complex.I * ((2 : ℝ) : ℂ))
          (fun _ ↦ ((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) 1 :=
    (driveline_speed_eq_iff_measurementVec_eq_mulVec
      1 1 4 1 0 1 0 1 0 0 (-1) 2 2 1 0 (by norm_num) hDenom₁ hLoad).mpr hReg₁
  have hSpeed₂ :
      (((0 : ℝ) : ℂ) + Complex.I * ((-1 : ℝ) : ℂ)) =
        drivelineSpeedOutput
          (drivelineTransferFunction 1 4 (((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)))
          (drivelineTransferFunction 1 4 (((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)))
          (fun _ ↦ ((-1 : ℝ) : ℂ) + Complex.I * ((8 : ℝ) : ℂ))
          (fun _ ↦ ((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) 2 :=
    (driveline_speed_eq_iff_measurementVec_eq_mulVec
      2 1 4 1 0 1 0 1 0 0 (-1) (-1) 8 1 0 (by norm_num) hDenom₂ hLoad).mpr hReg₂
  have hSpeed₃ :
      (((1 : ℝ) : ℂ) + Complex.I * ((1 : ℝ) : ℂ)) =
        drivelineSpeedOutput
          (drivelineTransferFunction 1 4 (((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)))
          (drivelineTransferFunction 1 4 (((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)))
          (fun _ ↦ ((-4 : ℝ) : ℂ) + Complex.I * ((-33 : ℝ) : ℂ))
          (fun _ ↦ ((1 : ℝ) : ℂ) + Complex.I * ((0 : ℝ) : ℂ)) 3 :=
    (driveline_speed_eq_iff_measurementVec_eq_mulVec
      3 1 4 1 0 1 0 1 0 1 1 (-4) (-33) 1 0 (by norm_num) hDenom₃ hLoad).mpr hReg₃
  have hStacked :
      drivelineStackedMeasurement 1 0 (-1) 2 0 (-1) 3 1 1 =
        (drivelineStackedRegressor 1 0 (-1) 2 2 2 0 (-1) (-1) 8 3 1 1 (-4) (-33)).mulVec
          (drivelineParamVec 1 4 1 0 1 0) :=
    (drivelineStackedMeasurement_eq_mulVec_iff
      1 0 (-1) 2 2 2 0 (-1) (-1) 8 3 1 1 (-4) (-33)
      (drivelineParamVec 1 4 1 0 1 0)).mpr ⟨hReg₁, hReg₂, hReg₃⟩
  have hDet :
      IsUnit (drivelineStackedRegressor
        1 0 (-1) 2 2 2 0 (-1) (-1) 8 3 1 1 (-4) (-33)).det := by
    rw [isUnit_iff_exists_inv]
    refine ⟨drivelineStackedRegressorUnderdampedInv.det, ?_⟩
    rw [← Matrix.det_mul, drivelineStackedRegressor_underdamped_mul_inv, Matrix.det_one]
  exact ⟨1, 4, 1, 0, 1, 0, 1, 0, 1, 0,
    1, 0, -1, 2, 2, 2, 0, -1, -1, 8, 3, 1, 1, -4, -33,
    by norm_num, by norm_num, hFr, by linarith, by linarith,
    by simp, by simp, by simp,
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    hDenom₁, hDenom₂, hDenom₃, hLoad, hSpeed₁, hSpeed₂, hSpeed₃, hStacked,
    drivelineGramMatrix_posDef 1 0 (-1) 2 2,
    drivelineGramMatrix_posDef 2 0 (-1) (-1) 8,
    drivelineGramMatrix_posDef 3 1 1 (-4) (-33), hDet⟩

end Papers.arxiv_2409_00123
end
