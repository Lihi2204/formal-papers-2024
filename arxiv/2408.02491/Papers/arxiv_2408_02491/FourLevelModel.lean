module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil,
   "Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products in Hilbert
   space", arXiv:2408.02491 (v1), https://arxiv.org/abs/2408.02491v1, DOI:
   https://doi.org/10.1016/j.physleta.2024.129782. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2408_02491.DysonMetrics
public import Papers.arxiv_2408_02491.TwoLevelModel
public import PaperLib.Algebra.Polynomial.QuarticDiscriminant
public import PaperLib.Analysis.Matrix.JordanBlock
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Topology.Order.IntermediateValue

/-!
# Four-Level Toy Model and Prolongation of Real Metric Spectra (Section 5)

Formalization of Section 5 of Miloslav
Znojil, *Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products in
Hilbert space*, `arXiv:2408.02491v1`.

## Main declarations

* Helpers: `mat4`, `vec4`, `sqrt3C` (`sqrt3C_sq : sqrt3C ^ 2 = 3`).
* Section `5.0` (`Eq. BMW`): `fourLevelH`, `fourLevelH_charpoly`, `fourLevelH_hasEigenvalue_iff`,
  `fourLevelH_spectrum_pos_iff`, `isHermitian_fourLevelH_iff`, `fourLevelH_zero_jordan_similarity`,
  `fourLevelH_zero_sub_smul_pow_four`, `not_isQuasiHermitian_fourLevelH_zero`.
* Section `5.1` (`Eq. miiafa`, `Figure zacal0`): `fourLevelMetric0`, `fourLevelMetric0_transpose`,
  `fourLevelH_transpose_mul_fourLevelMetric0`, `isHermitian_fourLevelMetric0_iff`,
  `fourLevelMetric0_charpoly`, `posDef_fourLevelMetric0_iff`, `fourLevelMetric0_one`,
  `fourLevelMetric0_zero_eq_vecMulVec`, `fourLevelMetric0_zero_spectrum`,
  `fourLevelMetric0_complex_eigenvalues_of_one_lt_abs`,
  `isQuasiHermitianWith_fourLevelH_fourLevelMetric0_iff`.
* Section `5.2` (`Figure sizacali`): `fourLevelMetric`,
  `isQuasiHermitianWith_fourLevelH_fourLevelMetric`, `fourLevelMetric_zero_eq_smul`,
  `fourLevelMetric_det`, `fourLevelRealCharpoly₁`..`₃`,
  `fourLevelRealCharpoly₁_def`, `fourLevelRealCharpoly₂_def`, `fourLevelRealCharpoly₃_def`,
  `fourLevelMetric_{one,two,three}_charpoly`,
  `not_isHermitian_fourLevelMetric_{one,two,three}_of_one_lt_abs`,
  `quartic_four_distinct_pos_roots_of_sign_alt`, `not_splits_of_quarticPolyDisc_neg`,
  `fourLevelRealCharpoly₁`..`₃_four_pos_roots_of_mem_Icc`, `exists_fourLevelCriticalThresholds`.

## Source correspondence (`13arev.tex`, `arXiv:2408.02491v1`, Section 5)

* Section `5.0` & Eq. `BMW`: `fourLevelH` .. `not_isQuasiHermitian_fourLevelH_zero`.
* Section `5.1`, Eq. `miiafa` & Figure `zacal0`: `fourLevelMetric0` ..
  `isQuasiHermitianWith_fourLevelH_fourLevelMetric0_iff`.
* Section `5.2` & Figure `sizacali`: `fourLevelMetric` .. `exists_fourLevelCriticalThresholds`.

## Formalization Notes

In Section `5.2` (`13arev.tex:1344-1370`), the paper states that $\Theta_\rho^{(4)}(t)$ remains
Hermitian on $(0, t_\rho)$ for $t_\rho > 1$ and loses Hermiticity only at $t > t_\rho$. Actually,
for $\rho \in \{1, 2, 3\}$ and every $|t| > 1$, the complex-symmetric matrix $\Theta_\rho^{(4)}(t)$
has a nonzero purely imaginary $(0, 3)$ entry (`not_isHermitian_fourLevelMetric_*`); what is
prolonged past $t = 1$ to $[1, t_\rho)$ is the reality and positivity of the four roots of the
real characteristic polynomial of $\Theta_\rho^{(4)}(t)$, while $H^{(4)}(t)$ is Hermitian for
$|t| \ge 1$.
-/

public section

namespace Papers.arxiv_2408_02491

open Matrix Polynomial PaperLib PaperLib.Matrix
open scoped ComplexOrder

/-! ### Part 1: Compact 4×4 Matrix Helpers, `sqrt3C`, and Determinant Algebra -/

section Helpers

/-- Explicit `4 × 4` matrix constructor avoiding literal vector notation. -/
def mat4 {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) :
    Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a₀₀ | 0, 1 => a₀₁ | 0, 2 => a₀₂ | 0, 3 => a₀₃
    | 1, 0 => a₁₀ | 1, 1 => a₁₁ | 1, 2 => a₁₂ | 1, 3 => a₁₃
    | 2, 0 => a₂₀ | 2, 1 => a₂₁ | 2, 2 => a₂₂ | 2, 3 => a₂₃
    | 3, 0 => a₃₀ | 3, 1 => a₃₁ | 3, 2 => a₃₂ | 3, 3 => a₃₃

/-- Definitional expansion of `mat4`. -/
theorem mat4_def {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ =
      Matrix.of fun i j ↦ match i, j with
        | 0, 0 => a₀₀ | 0, 1 => a₀₁ | 0, 2 => a₀₂ | 0, 3 => a₀₃
        | 1, 0 => a₁₀ | 1, 1 => a₁₁ | 1, 2 => a₁₂ | 1, 3 => a₁₃
        | 2, 0 => a₂₀ | 2, 1 => a₂₁ | 2, 2 => a₂₂ | 2, 3 => a₂₃
        | 3, 0 => a₃₀ | 3, 1 => a₃₁ | 3, 2 => a₃₂ | 3, 3 => a₃₃ := by rfl

section Mat4Entry
variable {R : Type*}
  (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R)
/-- `(0, 0)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_00 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 0 0 = a₀₀ := by rfl
/-- `(0, 1)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_01 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 0 1 = a₀₁ := by rfl
/-- `(0, 2)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_02 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 0 2 = a₀₂ := by rfl
/-- `(0, 3)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_03 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 0 3 = a₀₃ := by rfl
/-- `(1, 0)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_10 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 1 0 = a₁₀ := by rfl
/-- `(1, 1)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_11 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 1 1 = a₁₁ := by rfl
/-- `(1, 2)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_12 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 1 2 = a₁₂ := by rfl
/-- `(1, 3)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_13 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 1 3 = a₁₃ := by rfl
/-- `(2, 0)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_20 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 2 0 = a₂₀ := by rfl
/-- `(2, 1)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_21 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 2 1 = a₂₁ := by rfl
/-- `(2, 2)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_22 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 2 2 = a₂₂ := by rfl
/-- `(2, 3)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_23 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 2 3 = a₂₃ := by rfl
/-- `(3, 0)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_30 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 3 0 = a₃₀ := by rfl
/-- `(3, 1)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_31 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 3 1 = a₃₁ := by rfl
/-- `(3, 2)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_32 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 3 2 = a₃₂ := by rfl
/-- `(3, 3)` entry of `mat4`. -/ @[simp, grind =] theorem mat4_33 :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ 3 3 = a₃₃ := by rfl
end Mat4Entry

/-- Transpose of `mat4`. -/
theorem mat4_transpose {R : Type*}
    (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) :
    (mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃)ᵀ =
      mat4 a₀₀ a₁₀ a₂₀ a₃₀ a₀₁ a₁₁ a₂₁ a₃₁ a₀₂ a₁₂ a₂₂ a₃₂ a₀₃ a₁₃ a₂₃ a₃₃ := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Conjugate transpose of `mat4`. -/
theorem mat4_conjTranspose {R : Type*} [Star R]
    (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ : R) :
    (mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃)ᴴ =
      mat4 (star a₀₀) (star a₁₀) (star a₂₀) (star a₃₀) (star a₀₁) (star a₁₁) (star a₂₁)
        (star a₃₁) (star a₀₂) (star a₁₂) (star a₂₂) (star a₃₂) (star a₀₃) (star a₁₃) (star a₂₃)
        (star a₃₃) := by ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Identity matrix as `mat4`. -/
theorem mat4_one {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 4) (Fin 4) R) = mat4 1 0 0 0 0 1 0 0 0 0 1 0 0 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit 4-component column vector constructor. -/
def vec4 {R : Type*} (a₀ a₁ a₂ a₃ : R) : Fin 4 → R :=
  fun i ↦ match i with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃

/-- Definitional expansion of `vec4`. -/
theorem vec4_def {R : Type*} (a₀ a₁ a₂ a₃ : R) :
    vec4 a₀ a₁ a₂ a₃ = fun i ↦ match i with | 0 => a₀ | 1 => a₁ | 2 => a₂ | 3 => a₃ := by rfl

/-- Zeroth coordinate of `vec4`. -/ @[simp, grind =] theorem vec4_zero {R : Type*}
    (a₀ a₁ a₂ a₃ : R) : vec4 a₀ a₁ a₂ a₃ 0 = a₀ := by rfl
/-- First coordinate of `vec4`. -/ @[simp, grind =] theorem vec4_one {R : Type*}
    (a₀ a₁ a₂ a₃ : R) : vec4 a₀ a₁ a₂ a₃ 1 = a₁ := by rfl
/-- Second coordinate of `vec4`. -/ @[simp, grind =] theorem vec4_two {R : Type*}
    (a₀ a₁ a₂ a₃ : R) : vec4 a₀ a₁ a₂ a₃ 2 = a₂ := by rfl
/-- Third coordinate of `vec4`. -/ @[simp, grind =] theorem vec4_three {R : Type*}
    (a₀ a₁ a₂ a₃ : R) : vec4 a₀ a₁ a₂ a₃ 3 = a₃ := by rfl

/-- Equality criterion for `vec4`. -/
theorem vec4_eq_iff {R : Type*} {a₀ a₁ a₂ a₃ b₀ b₁ b₂ b₃ : R} :
    vec4 a₀ a₁ a₂ a₃ = vec4 b₀ b₁ b₂ b₃ ↔ a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ ∧ a₃ = b₃ := by
  refine ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1,
    by simpa using congrFun h 2, by simpa using congrFun h 3⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Matrix-vector product of `mat4` and `vec4`. -/
theorem mat4_mulVec {R : Type*} [Semiring R]
    (a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ x₀ x₁ x₂ x₃ : R) :
    mat4 a₀₀ a₀₁ a₀₂ a₀₃ a₁₀ a₁₁ a₁₂ a₁₃ a₂₀ a₂₁ a₂₂ a₂₃ a₃₀ a₃₁ a₃₂ a₃₃ *ᵥ
        vec4 x₀ x₁ x₂ x₃ =
      vec4 (a₀₀ * x₀ + a₀₁ * x₁ + a₀₂ * x₂ + a₀₃ * x₃)
           (a₁₀ * x₀ + a₁₁ * x₁ + a₁₂ * x₂ + a₁₃ * x₃)
           (a₂₀ * x₀ + a₂₁ * x₁ + a₂₂ * x₂ + a₂₃ * x₃)
           (a₃₀ * x₀ + a₃₁ * x₁ + a₃₂ * x₂ + a₃₃ * x₃) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, add_assoc]

/-- Complex embedding of $\sqrt{3} \in \mathbb{R}$. -/
noncomputable def sqrt3C : ℂ := (Real.sqrt 3 : ℂ)

/-- Definitional expansion of `sqrt3C`. -/
theorem sqrt3C_def : sqrt3C = (Real.sqrt 3 : ℂ) := by rfl

/-- Square identity `sqrt3C ^ 2 = 3`. -/
@[simp] theorem sqrt3C_sq : sqrt3C ^ 2 = 3 := by
  rw [sqrt3C_def]; norm_cast; exact Real.sq_sqrt (by norm_num)

/-- Conjugation invariance of `sqrt3C`. -/
@[simp] theorem star_sqrt3C : star sqrt3C = sqrt3C := by
  rw [sqrt3C_def, Complex.star_def, Complex.conj_ofReal]

/-- Nonvanishing of `sqrt3C`. -/
theorem sqrt3C_ne_zero : sqrt3C ≠ 0 := fun h ↦ by
  have hsq : sqrt3C ^ 2 = 0 := by rw [h, zero_pow two_ne_zero]
  rw [sqrt3C_sq] at hsq; norm_num at hsq

private lemma det_fin_four {R : Type*} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R) :
    A.det =
      A 0 0 * (A 1 1 * A 2 2 * A 3 3 - A 1 1 * A 2 3 * A 3 2 - A 1 2 * A 2 1 * A 3 3 +
        A 1 2 * A 2 3 * A 3 1 + A 1 3 * A 2 1 * A 3 2 - A 1 3 * A 2 2 * A 3 1) -
      A 0 1 * (A 1 0 * A 2 2 * A 3 3 - A 1 0 * A 2 3 * A 3 2 - A 1 2 * A 2 0 * A 3 3 +
        A 1 2 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 2 - A 1 3 * A 2 2 * A 3 0) +
      A 0 2 * (A 1 0 * A 2 1 * A 3 3 - A 1 0 * A 2 3 * A 3 1 - A 1 1 * A 2 0 * A 3 3 +
        A 1 1 * A 2 3 * A 3 0 + A 1 3 * A 2 0 * A 3 1 - A 1 3 * A 2 1 * A 3 0) -
      A 0 3 * (A 1 0 * A 2 1 * A 3 2 - A 1 0 * A 2 2 * A 3 1 - A 1 1 * A 2 0 * A 3 2 +
        A 1 1 * A 2 2 * A 3 0 + A 1 2 * A 2 0 * A 3 1 - A 1 2 * A 2 1 * A 3 0) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, show (0 : Fin 3).succ = 1 from rfl,
    show (1 : Fin 3).succ = 2 from rfl, show (2 : Fin 3).succ = 3 from rfl,
    show (0 : Fin 4).succAbove 0 = 1 from rfl, show (0 : Fin 4).succAbove 1 = 2 from rfl,
    show (0 : Fin 4).succAbove 2 = 3 from rfl, show (1 : Fin 4).succAbove 0 = 0 from rfl,
    show (1 : Fin 4).succAbove 1 = 2 from rfl, show (1 : Fin 4).succAbove 2 = 3 from rfl,
    show (2 : Fin 4).succAbove 0 = 0 from rfl, show (2 : Fin 4).succAbove 1 = 1 from rfl,
    show (2 : Fin 4).succAbove 2 = 3 from rfl, show (3 : Fin 4).succAbove 0 = 0 from rfl,
    show (3 : Fin 4).succAbove 1 = 1 from rfl, show (3 : Fin 4).succAbove 2 = 2 from rfl]
  ring

private lemma skewTridiag4_charpoly {R : Type*} [CommRing R] (d₀ d₁ d₂ d₃ b₀ b₁ b₂ : R) :
    (mat4 d₀ b₀ 0 0 (-b₀) d₁ b₁ 0 0 (-b₁) d₂ b₂ 0 0 (-b₂) d₃).charpoly =
      (X - C d₀) * (X - C d₁) * (X - C d₂) * (X - C d₃) +
        C (b₀ ^ 2) * (X - C d₂) * (X - C d₃) + C (b₁ ^ 2) * (X - C d₀) * (X - C d₃) +
        C (b₂ ^ 2) * (X - C d₀) * (X - C d₁) + C (b₀ ^ 2 * b₂ ^ 2) := by
  rw [Matrix.charpoly, det_fin_four]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, mat4_00, mat4_01, mat4_02, mat4_03, mat4_10, mat4_11, mat4_12, mat4_13,
    mat4_20, mat4_21, mat4_22, mat4_23, mat4_30, mat4_31, mat4_32, mat4_33,
    map_neg, map_zero, map_pow, map_mul, neg_zero, zero_mul, sub_zero, add_zero]; ring

private def symmParityMat {R : Type*} [Mul R]
    (s q d₀ d₁ d₂ d₃ a₀₁ a₀₂ a₀₃ a₁₂ a₁₃ a₂₃ : R) : Matrix (Fin 4) (Fin 4) R :=
  mat4 d₀ (q * s * a₀₁) (q * a₀₂) (s * a₀₃) (q * s * a₀₁) d₁ (s * a₁₂) (q * a₁₃)
       (q * a₀₂) (s * a₁₂) d₂ (q * s * a₂₃) (s * a₀₃) (q * a₁₃) (q * s * a₂₃) d₃

private lemma symmParityMat_charpoly {R : Type*} [CommRing R]
    {s q u v : R} (hs : s ^ 2 = u) (hq : q ^ 2 = v)
    (d₀ d₁ d₂ d₃ a₀₁ a₀₂ a₀₃ a₁₂ a₁₃ a₂₃ : R) :
    (symmParityMat s q d₀ d₁ d₂ d₃ a₀₁ a₀₂ a₀₃ a₁₂ a₁₃ a₂₃).charpoly =
      quarticPoly 1 (-(d₀ + d₁ + d₂ + d₃))
        (d₀ * d₁ + d₀ * d₂ + d₀ * d₃ + d₁ * d₂ + d₁ * d₃ + d₂ * d₃ - a₀₁ ^ 2 * u * v -
          a₀₂ ^ 2 * v - a₀₃ ^ 2 * u - a₁₂ ^ 2 * u - a₁₃ ^ 2 * v - a₂₃ ^ 2 * u * v)
        (a₀₁ ^ 2 * d₂ * u * v + a₀₁ ^ 2 * d₃ * u * v - 2 * a₀₁ * a₀₂ * a₁₂ * u * v -
          2 * a₀₁ * a₀₃ * a₁₃ * u * v + a₀₂ ^ 2 * d₁ * v + a₀₂ ^ 2 * d₃ * v -
          2 * a₀₂ * a₀₃ * a₂₃ * u * v + a₀₃ ^ 2 * d₁ * u + a₀₃ ^ 2 * d₂ * u +
          a₁₂ ^ 2 * d₀ * u + a₁₂ ^ 2 * d₃ * u - 2 * a₁₂ * a₁₃ * a₂₃ * u * v +
          a₁₃ ^ 2 * d₀ * v + a₁₃ ^ 2 * d₂ * v + a₂₃ ^ 2 * d₀ * u * v + a₂₃ ^ 2 * d₁ * u * v -
          d₀ * d₁ * d₂ - d₀ * d₁ * d₃ - d₀ * d₂ * d₃ - d₁ * d₂ * d₃)
        (a₀₁ ^ 2 * a₂₃ ^ 2 * u ^ 2 * v ^ 2 - a₀₁ ^ 2 * d₂ * d₃ * u * v +
          2 * a₀₁ * a₀₂ * a₁₂ * d₃ * u * v - 2 * a₀₁ * a₀₂ * a₁₃ * a₂₃ * u * v ^ 2 -
          2 * a₀₁ * a₀₃ * a₁₂ * a₂₃ * u ^ 2 * v + 2 * a₀₁ * a₀₃ * a₁₃ * d₂ * u * v +
          a₀₂ ^ 2 * a₁₃ ^ 2 * v ^ 2 - a₀₂ ^ 2 * d₁ * d₃ * v - 2 * a₀₂ * a₀₃ * a₁₂ * a₁₃ * u * v +
          2 * a₀₂ * a₀₃ * a₂₃ * d₁ * u * v + a₀₃ ^ 2 * a₁₂ ^ 2 * u ^ 2 - a₀₃ ^ 2 * d₁ * d₂ * u -
          a₁₂ ^ 2 * d₀ * d₃ * u + 2 * a₁₂ * a₁₃ * a₂₃ * d₀ * u * v - a₁₃ ^ 2 * d₀ * d₂ * v -
          a₂₃ ^ 2 * d₀ * d₁ * u * v + d₀ * d₁ * d₂ * d₃) := by
  have hCs : C s ^ 2 = C u := by rw [← map_pow, hs]
  have hCq : C q ^ 2 = C v := by rw [← map_pow, hq]
  have hCs4 : C s ^ 4 = C u ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hCs]
  have hCq4 : C q ^ 4 = C v ^ 2 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hCq]
  rw [symmParityMat, Matrix.charpoly, det_fin_four, quarticPoly_def]
  simp only [Matrix.charmatrix_apply_eq, Matrix.charmatrix_apply_ne, ne_eq, Fin.reduceEq,
    not_false_eq_true, mat4_00, mat4_01, mat4_02, mat4_03, mat4_10, mat4_11, mat4_12, mat4_13,
    mat4_20, mat4_21, mat4_22, mat4_23, mat4_30, mat4_31, mat4_32, mat4_33,
    map_one, map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]
  ring_nf; simp only [hCs, hCq, hCs4, hCq4]; ring

private lemma map_quarticPoly {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (a₄ a₃ a₂ a₁ a₀ : R) :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).map f = quarticPoly (f a₄) (f a₃) (f a₂) (f a₁) (f a₀) := by
  simp only [quarticPoly_def, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]

end Helpers

/-! ### Part 2: Four-Level Hamiltonian `fourLevelH` (`Eq. BMW`) and Exceptional Point -/

section Section5_0

/-- The four-state quasi-Hermitian Hamiltonian matrix $H^{(4)}(t)$ (`Eq. BMW`) with diagonal
entries $(1, 3, 5, 7)$, superdiagonal $(\sqrt{3}s, 2s, \sqrt{3}s)$, and subdiagonal
$(-\sqrt{3}s, -2s, -\sqrt{3}s)$, where $s = \sqrt{1 - t^2}$. -/
noncomputable def fourLevelH (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let s : ℂ := twoLevelSqrt t
  mat4 1 (sqrt3C * s) 0 0 (-sqrt3C * s) 3 (2 * s) 0
       0 (-2 * s) 5 (sqrt3C * s) 0 0 (-sqrt3C * s) 7

/-- Definitional expansion of `fourLevelH`. -/
theorem fourLevelH_def (t : ℝ) :
    fourLevelH t =
      let s : ℂ := twoLevelSqrt t
      mat4 1 (sqrt3C * s) 0 0 (-sqrt3C * s) 3 (2 * s) 0
           0 (-2 * s) 5 (sqrt3C * s) 0 0 (-sqrt3C * s) 7 := by rfl

/-- Entrywise evaluation of `fourLevelH`. -/
@[simp, grind =] theorem fourLevelH_apply (t : ℝ) (i j : Fin 4) :
    fourLevelH t i j = (let s := twoLevelSqrt t
      mat4 1 (sqrt3C * s) 0 0 (-sqrt3C * s) 3 (2 * s) 0
        0 (-2 * s) 5 (sqrt3C * s) 0 0 (-sqrt3C * s) 7) i j := by
  fin_cases i <;> fin_cases j <;> rfl

/-- Trace of `fourLevelH t`: $\mathrm{tr}(H^{(4)}(t)) = 16$. -/
@[simp] theorem fourLevelH_trace (t : ℝ) : (fourLevelH t).trace = 16 := by
  rw [fourLevelH_def]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, mat4_00, mat4_11, mat4_22, mat4_33]
  norm_num

/-- Characteristic polynomial of `fourLevelH t`:
$(X - (4 - 3t))(X - (4 - t))(X - (4 + t))(X - (4 + 3t))$. -/
theorem fourLevelH_charpoly (t : ℝ) :
    (fourLevelH t).charpoly =
      (X - C ((4 - 3 * t : ℝ) : ℂ)) * (X - C ((4 - t : ℝ) : ℂ)) *
        (X - C ((4 + t : ℝ) : ℂ)) * (X - C ((4 + 3 * t : ℝ) : ℂ)) := by
  rw [fourLevelH_def]; dsimp only; simp only [neg_mul]; rw [skewTridiag4_charpoly]
  have hb₀ : (sqrt3C * twoLevelSqrt t) ^ 2 = 3 * (1 - (t : ℂ) ^ 2) := by
    rw [mul_pow, sqrt3C_sq, twoLevelSqrt_sq]
  have hb₁ : (2 * twoLevelSqrt t) ^ 2 = 4 * (1 - (t : ℂ) ^ 2) := by
    rw [mul_pow, twoLevelSqrt_sq]; ring
  rw [hb₀, hb₁]; push_cast
  simp only [map_sub, map_add, map_mul, map_pow, map_one, map_ofNat]; ring

/-- Determinant of `fourLevelH t`: $\det(H^{(4)}(t)) = (16 - 9t^2)(16 - t^2)$. -/
@[simp] theorem fourLevelH_det (t : ℝ) :
    (fourLevelH t).det = (16 - 9 * (t : ℂ) ^ 2) * (16 - (t : ℂ) ^ 2) := by
  have hc : ((fourLevelH t).charpoly).coeff 0 = (fourLevelH t).det := by
    rw [(fourLevelH t).det_eq_sign_charpoly_coeff, Fintype.card_fin]; norm_num
  rw [← hc, fourLevelH_charpoly]
  simp only [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_X, eval_C]; push_cast; ring

/-- Complete eigenvalue characterization for `fourLevelH t`: the eigenvalues are precisely
$\{4 - 3t, 4 - t, 4 + t, 4 + 3t\}$. -/
theorem fourLevelH_hasEigenvalue_iff (t : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (fourLevelH t).toLin' μ ↔
      μ = ((4 - 3 * t : ℝ) : ℂ) ∨ μ = ((4 - t : ℝ) : ℂ) ∨
        μ = ((4 + t : ℝ) : ℂ) ∨ μ = ((4 + 3 * t : ℝ) : ℂ) := by
  have hsc : ∀ v, (Matrix.scalar (Fin 4) μ - fourLevelH t) *ᵥ v = μ • v - fourLevelH t *ᵥ v :=
    fun v ↦ by
      rw [sub_mulVec]
      ext i
      simp [Matrix.mulVec, dotProduct, Matrix.scalar_apply]
  constructor
  · intro hμ; obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hzero : (Matrix.scalar (Fin 4) μ - fourLevelH t) *ᵥ v = 0 := by
      rw [hsc, show fourLevelH t *ᵥ v = μ • v from by
        simpa [Matrix.toLin'_apply] using hv.apply_eq_smul, sub_self]
    have hroot : (fourLevelH t).charpoly.IsRoot μ := by
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]
      exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv.2, hzero⟩
    simp only [fourLevelH_charpoly, Polynomial.IsRoot.def, eval_mul, eval_sub, eval_X, eval_C,
      mul_eq_zero, sub_eq_zero] at hroot; tauto
  · intro hmem
    have hdet : (Matrix.scalar (Fin 4) μ - fourLevelH t).det = 0 := by
      rw [← Matrix.eval_charpoly, fourLevelH_charpoly]
      rcases hmem with rfl | rfl | rfl | rfl <;> simp
    obtain ⟨v, hv_ne, hv_zero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    rw [hsc, sub_eq_zero] at hv_zero
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr
      (by simpa [Matrix.toLin'_apply] using hv_zero.symm), hv_ne⟩

/-- Positivity of all eigenvalues of `fourLevelH t`: real and strictly positive iff $|t| < 4/3$.
-/
theorem fourLevelH_spectrum_pos_iff (t : ℝ) :
    (∀ μ : ℂ, Module.End.HasEigenvalue (fourLevelH t).toLin' μ →
      ∃ r : ℝ, 0 < r ∧ μ = (r : ℂ)) ↔ |t| < 4 / 3 := by
  rw [abs_lt]; constructor
  · intro h
    obtain ⟨_, _, h₁⟩ := h _ ((fourLevelH_hasEigenvalue_iff t _).mpr (Or.inl rfl))
    obtain ⟨_, _, h₄⟩ :=
      h _ ((fourLevelH_hasEigenvalue_iff t _).mpr (Or.inr (Or.inr (Or.inr rfl))))
    have := Complex.ofReal_injective h₁; have := Complex.ofReal_injective h₄
    constructor <;> linarith
  · rintro ⟨_, _⟩ μ hμ
    rcases (fourLevelH_hasEigenvalue_iff t μ).mp hμ with rfl | rfl | rfl | rfl <;>
      refine ⟨_, ?_, rfl⟩ <;> linarith

/-- Hermiticity threshold for `fourLevelH t`: $H^{(4)}(t)$ is Hermitian iff $1 \le |t|$. -/
theorem isHermitian_fourLevelH_iff (t : ℝ) : (fourLevelH t).IsHermitian ↔ 1 ≤ |t| := by
  rw [IsHermitian, fourLevelH_def, mat4_conjTranspose]; constructor
  · intro h; have h01 := congrFun (congrFun h 0) 1
    simp only [mat4_01, star_neg, star_mul, star_sqrt3C] at h01
    by_contra hlt; rw [not_le] at hlt; rw [star_twoLevelSqrt_of_abs_le_one hlt.le] at h01
    have hzs : twoLevelSqrt t = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h01 :
        sqrt3C * (2 * twoLevelSqrt t) = 0)).resolve_left sqrt3C_ne_zero)).resolve_left
        (by norm_num)
    linarith [twoLevelSqrt_eq_zero_iff.mp hzs]
  · intro ht
    have hstar : star (twoLevelSqrt t) = -twoLevelSqrt t := by
      rcases eq_or_lt_of_le ht with h1 | h1
      · rw [twoLevelSqrt_eq_zero_iff.mpr h1.symm, star_zero, neg_zero]
      · exact star_twoLevelSqrt_of_one_lt_abs h1
    ext i j; fin_cases i <;> fin_cases j <;> simp [hstar]

/-- Canonical $4 \times 4$ Jordan similarity at the exceptional point $t = 0$: $H^{(4)}(0)$ is
similar to $J_4(4)$. -/
theorem fourLevelH_zero_jordan_similarity :
    ∃ P : Matrix (Fin 4) (Fin 4) ℂ,
      IsUnit P ∧ P⁻¹ * fourLevelH 0 * P = Matrix.jordanBlock (4 : ℂ) 4 := by
  let P : Matrix (Fin 4) (Fin 4) ℂ :=
    mat4 (-6) 6 (-3) 1 (-6 * sqrt3C) (4 * sqrt3C) (-sqrt3C) 0
         (-6 * sqrt3C) (2 * sqrt3C) 0 0 (-6) 0 0 0
  have hdet : P.det = 36 := by
    rw [det_fin_four]
    simp only [P, mat4_00, mat4_01, mat4_02, mat4_03, mat4_10, mat4_11, mat4_12, mat4_13,
      mat4_20, mat4_21, mat4_22, mat4_23, mat4_30, mat4_31, mat4_32, mat4_33]
    ring_nf; simp only [sqrt3C_sq]; ring
  have hunit : IsUnit P.det := by rw [hdet]; norm_num
  have hmul : fourLevelH 0 * P = P * Matrix.jordanBlock (4 : ℂ) 4 := by
    have hJ : Matrix.jordanBlock (4 : ℂ) 4 = mat4 4 1 0 0 0 4 1 0 0 0 4 1 0 0 0 4 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.jordanBlock_apply]
    rw [fourLevelH_def, twoLevelSqrt_zero, hJ]; ext i j; fin_cases i <;> fin_cases j
    all_goals simp only [P, Matrix.mul_apply, Fin.sum_univ_four, mat4_def, Matrix.of_apply]
    all_goals ring_nf
    all_goals simp only [sqrt3C_sq]
    all_goals ring
  refine ⟨P, (Matrix.isUnit_iff_isUnit_det P).mpr hunit, ?_⟩
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hunit, Matrix.one_mul]

/-- Nilpotency of order $4$ at the exceptional point: $(H^{(4)}(0) - 4I)^4 = 0$. -/
theorem fourLevelH_zero_sub_smul_pow_four : (fourLevelH 0 - (4 : ℂ) • 1) ^ 4 = 0 := by
  have hN : fourLevelH 0 - (4 : ℂ) • 1 =
      mat4 (-3) sqrt3C 0 0 (-sqrt3C) (-1) 2 0 0 (-2) 1 sqrt3C 0 0 (-sqrt3C) 3 := by
    rw [fourLevelH_def, twoLevelSqrt_zero, mat4_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
  have hN2 : (fourLevelH 0 - (4 : ℂ) • 1) ^ 2 =
      mat4 6 (-4 * sqrt3C) (2 * sqrt3C) 0 (4 * sqrt3C) (-6) 0 (2 * sqrt3C)
           (2 * sqrt3C) 0 (-6) (4 * sqrt3C) 0 (2 * sqrt3C) (-4 * sqrt3C) 6 := by
    rw [pow_two, hN]; ext i j; fin_cases i <;> fin_cases j
    all_goals simp only [Matrix.mul_apply, Fin.sum_univ_four, mat4_def, Matrix.of_apply]
    all_goals ring_nf
    all_goals simp only [sqrt3C_sq]
    all_goals ring
  have hpow : (fourLevelH 0 - (4 : ℂ) • 1) ^ 4 =
      (fourLevelH 0 - (4 : ℂ) • 1) ^ 2 * (fourLevelH 0 - (4 : ℂ) • 1) ^ 2 := by rw [← pow_add]
  rw [hpow, hN2]; ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_four, Matrix.zero_apply, mat4_def,
    Matrix.of_apply]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq]
  all_goals ring

/-- At the exceptional point $t = 0$, $H^{(4)}(0)$ fails to be quasi-Hermitian for any
positive-definite metric. -/
theorem not_isQuasiHermitian_fourLevelH_zero : ¬ (fourLevelH 0).IsQuasiHermitian := by
  rintro ⟨η, hη⟩; let v : Fin 4 → ℂ := vec4 1 0 0 0
  have hv4 : (fourLevelH 0 - (4 : ℂ) • 1) ^ 4 *ᵥ v = 0 := by
    rw [fourLevelH_zero_sub_smul_pow_four, zero_mulVec]
  have hv1 := hη.sub_smul_one_mulVec_eq_zero_of_pow (by norm_num : star (4 : ℂ) = 4)
    (by norm_num) hv4
  have h0 := congrFun hv1 0
  simp [v, fourLevelH_def, mat4_one, Matrix.sub_apply, Matrix.smul_apply, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four] at h0; norm_num at h0

end Section5_0

/-! ### Part 3: Minimal Metric `fourLevelMetric0` (`Eq. miiafa`, Figure `zacal0`) -/

section Section5_1

/-- The minimally anisotropic inner-product metric $\Theta_0^{(4)}(t)$ (`Eq. miiafa`) at
$\rho = 0$. -/
noncomputable def fourLevelMetric0 (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let s : ℂ := twoLevelSqrt t; let u : ℂ := 1 - (t : ℂ) ^ 2
  let d : ℂ := 3 - 2 * (t : ℂ) ^ 2; let m : ℂ := -2 * s - s ^ 3
  mat4 1 (-sqrt3C * s) (sqrt3C * u) (-(s ^ 3)) (-sqrt3C * s) d m (sqrt3C * u)
       (sqrt3C * u) m d (-sqrt3C * s) (-(s ^ 3)) (sqrt3C * u) (-sqrt3C * s) 1

/-- Definitional expansion of `fourLevelMetric0`. -/
theorem fourLevelMetric0_def (t : ℝ) :
    fourLevelMetric0 t =
      let s : ℂ := twoLevelSqrt t; let u : ℂ := 1 - (t : ℂ) ^ 2
      let d : ℂ := 3 - 2 * (t : ℂ) ^ 2; let m : ℂ := -2 * s - s ^ 3
      mat4 1 (-sqrt3C * s) (sqrt3C * u) (-(s ^ 3)) (-sqrt3C * s) d m (sqrt3C * u)
           (sqrt3C * u) m d (-sqrt3C * s) (-(s ^ 3)) (sqrt3C * u) (-sqrt3C * s) 1 := by rfl

private lemma fourLevelMetric0_eq_symmParity (t : ℝ) :
    fourLevelMetric0 t =
      symmParityMat (twoLevelSqrt t) sqrt3C 1 (3 - 2 * (t : ℂ) ^ 2) (3 - 2 * (t : ℂ) ^ 2) 1
        (-1) (1 - (t : ℂ) ^ 2) ((t : ℂ) ^ 2 - 1) ((t : ℂ) ^ 2 - 3) (1 - (t : ℂ) ^ 2) (-1) := by
  have hs3 : twoLevelSqrt t ^ 3 = twoLevelSqrt t * (1 - (t : ℂ) ^ 2) := by
    rw [pow_succ, twoLevelSqrt_sq]; ring
  rw [fourLevelMetric0_def, symmParityMat]; ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [mat4_def, Matrix.of_apply, hs3]
  all_goals ring

/-- Transpose symmetry of `fourLevelMetric0 t` for all $t \in \mathbb{R}$. -/
@[simp] theorem fourLevelMetric0_transpose (t : ℝ) :
    (fourLevelMetric0 t)ᵀ = fourLevelMetric0 t := by rw [fourLevelMetric0_def, mat4_transpose]

/-- Global transpose intertwining $H^{(4)}(t)^{\mathsf{T}} \Theta_0^{(4)}(t) =
\Theta_0^{(4)}(t) H^{(4)}(t)$ for all $t \in \mathbb{R}$. -/
theorem fourLevelH_transpose_mul_fourLevelMetric0 (t : ℝ) :
    (fourLevelH t)ᵀ * fourLevelMetric0 t = fourLevelMetric0 t * fourLevelH t := by
  have hs3 : twoLevelSqrt t ^ 3 = twoLevelSqrt t * (1 - (t : ℂ) ^ 2) := by
    rw [pow_succ, twoLevelSqrt_sq]; ring
  rw [fourLevelH_def, fourLevelMetric0_def, mat4_transpose]; ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_four, hs3, mat4_def, Matrix.of_apply]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq, twoLevelSqrt_sq]
  all_goals ring

/-- Hermiticity criterion for `fourLevelMetric0 t`: $\Theta_0^{(4)}(t)$ is Hermitian iff
$|t| \le 1$. -/
theorem isHermitian_fourLevelMetric0_iff (t : ℝ) :
    (fourLevelMetric0 t).IsHermitian ↔ |t| ≤ 1 := by
  rw [IsHermitian, fourLevelMetric0_def, mat4_conjTranspose]; constructor
  · intro h; have h01 := congrFun (congrFun h 0) 1
    simp only [mat4_01, star_neg, star_mul, star_sqrt3C] at h01
    by_contra hlt; rw [not_le] at hlt; rw [star_twoLevelSqrt_of_one_lt_abs hlt] at h01
    have hzs : twoLevelSqrt t = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp (by linear_combination h01 :
        sqrt3C * (2 * twoLevelSqrt t) = 0)).resolve_left sqrt3C_ne_zero)).resolve_left
        (by norm_num)
    linarith [twoLevelSqrt_eq_zero_iff.mp hzs]
  · intro ht; have hstar := star_twoLevelSqrt_of_abs_le_one ht
    have hstar3 : star (twoLevelSqrt t ^ 3) = twoLevelSqrt t ^ 3 := by rw [star_pow, hstar]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hstar, hstar3]

/-- Characteristic polynomial of `fourLevelMetric0 t`:
$(X^2 - 2 t^2 X + t^6)(X^2 + (6t^2 - 8) X + t^6)$. -/
theorem fourLevelMetric0_charpoly (t : ℝ) :
    (fourLevelMetric0 t).charpoly =
      (X ^ 2 - C (2 * (t : ℂ) ^ 2) * X + C ((t : ℂ) ^ 6)) *
        (X ^ 2 + C ((6 * (t : ℂ) ^ 2 - 8 : ℂ)) * X + C ((t : ℂ) ^ 6)) := by
  rw [fourLevelMetric0_eq_symmParity, symmParityMat_charpoly (twoLevelSqrt_sq t) sqrt3C_sq,
    quarticPoly_def]
  simp only [map_one, map_neg, map_add, map_sub, map_mul, map_pow, map_ofNat]; ring

/-- Determinant of `fourLevelMetric0 t`: $\det(\Theta_0^{(4)}(t)) = t^{12}$. -/
@[simp] theorem fourLevelMetric0_det (t : ℝ) : (fourLevelMetric0 t).det = (t : ℂ) ^ 12 := by
  have hc : ((fourLevelMetric0 t).charpoly).coeff 0 = (fourLevelMetric0 t).det := by
    rw [(fourLevelMetric0 t).det_eq_sign_charpoly_coeff, Fintype.card_fin]; norm_num
  rw [← hc, fourLevelMetric0_charpoly]
  simp only [coeff_zero_eq_eval_zero, eval_mul, eval_add, eval_sub, eval_pow, eval_X, eval_C]
  ring

/-- Trace of `fourLevelMetric0 t`: $\mathrm{tr}(\Theta_0^{(4)}(t)) = 8 - 4 t^2$. -/
@[simp] theorem fourLevelMetric0_trace (t : ℝ) :
    (fourLevelMetric0 t).trace = 8 - 4 * (t : ℂ) ^ 2 := by
  rw [fourLevelMetric0_def]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_four, mat4_00, mat4_11, mat4_22, mat4_33]
  ring

/-- Positive-definiteness domain of `fourLevelMetric0 t` (`Section 5.1`, `Figure zacal0`):
$\Theta_0^{(4)}(t) > 0$ iff $t \in [-1, 0) \cup (0, 1]$. -/
theorem posDef_fourLevelMetric0_iff (t : ℝ) : (fourLevelMetric0 t).PosDef ↔ |t| ≤ 1 ∧ t ≠ 0 := by
  constructor
  · intro hpos; refine ⟨(isHermitian_fourLevelMetric0_iff t).mp hpos.isHermitian, ?_⟩
    intro ht0; subst ht0; let v : Fin 4 → ℂ := vec4 sqrt3C 1 0 0
    have hv : v ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congrFun h 1)
    have hmul : fourLevelMetric0 0 *ᵥ v = 0 := by
      rw [fourLevelMetric0_def, twoLevelSqrt_zero, show (0 : Fin 4 → ℂ) = vec4 0 0 0 0 from
        by ext i; fin_cases i <;> rfl]
      simp only [v, mat4_mulVec, vec4_eq_iff]
      exact ⟨by simp, by simp; linear_combination -sqrt3C_sq,
        by simp; linear_combination sqrt3C_sq, by simp⟩
    have hlt := hpos.dotProduct_mulVec_pos hv; rw [hmul, dotProduct_zero] at hlt
    exact (lt_irrefl (0 : ℂ)) hlt
  · rintro ⟨ht1, ht0⟩
    have hHerm := (isHermitian_fourLevelMetric0_iff t).mpr ht1
    rw [hHerm.posDef_iff_eigenvalues_pos]; intro i; let μ : ℝ := hHerm.eigenvalues i
    have hrootC : (fourLevelMetric0 t).charpoly.IsRoot (μ : ℂ) := by
      rw [hHerm.charpoly_eq, Polynomial.IsRoot.def, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [μ])
    rw [fourLevelMetric0_charpoly, Polynomial.IsRoot.def, eval_mul] at hrootC
    have ht2_pos : 0 < t ^ 2 := sq_pos_iff.mpr ht0
    have ht2_le : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    have ht6_pos : 0 < t ^ 6 := by rw [show t ^ 6 = (t ^ 2) ^ 3 by ring]; exact pow_pos ht2_pos 3
    rcases mul_eq_zero.mp hrootC with hq₁ | hq₂
    · have : μ ^ 2 - 2 * t ^ 2 * μ + t ^ 6 = 0 := Complex.ofReal_injective (by
        simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] using hq₁)
      nlinarith [sq_nonneg μ]
    · have : μ ^ 2 + (6 * t ^ 2 - 8) * μ + t ^ 6 = 0 := Complex.ofReal_injective (by
        simpa [eval_add, eval_sub, eval_pow, eval_mul, eval_X, eval_C] using hq₂)
      nlinarith [sq_nonneg μ]

/-- Strict isotropy at $t = \pm 1$: $\Theta_0^{(4)}(1) = I$ and $\Theta_0^{(4)}(-1) = I$. -/
theorem fourLevelMetric0_one : fourLevelMetric0 1 = 1 ∧ fourLevelMetric0 (-1) = 1 := by
  have hs1 : twoLevelSqrt 1 = 0 := twoLevelSqrt_eq_zero_iff.mpr (by norm_num)
  have hsm1 : twoLevelSqrt (-1) = 0 := twoLevelSqrt_eq_zero_iff.mpr (by norm_num)
  constructor <;>
  · rw [fourLevelMetric0_def, mat4_one]
    first | rw [hs1] | rw [hsm1]
    ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num

/-- Rank-$1$ outer-product factorization of $\Theta_0^{(4)}(0)$:
$\Theta_0^{(4)}(0) = |v\rangle \langle v|$ for $v = (1, -\sqrt{3}, \sqrt{3}, -1)^{\mathsf{T}}$. -/
theorem fourLevelMetric0_zero_eq_vecMulVec :
    fourLevelMetric0 0 =
      Matrix.vecMulVec (vec4 1 (-sqrt3C) sqrt3C (-1)) (star (vec4 1 (-sqrt3C) sqrt3C (-1))) := by
  rw [fourLevelMetric0_def, twoLevelSqrt_zero]; ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.vecMulVec_apply, Pi.star_apply, star_neg, star_one, star_sqrt3C,
    mat4_def, Matrix.of_apply, vec4_def, Complex.ofReal_zero]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq]

/-- Spectrum and rank-$1$ degeneration at the exceptional point $t = 0$ (`Section 5.1`,
`Figure zacal0`): characteristic polynomial $X^3 (X - 8)$, maximal eigenvalue $8$, and
rank $1$. -/
theorem fourLevelMetric0_zero_spectrum :
    (fourLevelMetric0 0).charpoly = X ^ 3 * (X - C (8 : ℂ)) ∧
      Module.End.HasEigenvalue (fourLevelMetric0 0).toLin' 8 ∧
      (∀ r : ℝ, (fourLevelMetric0 0).charpoly.IsRoot (r : ℂ) → r ≤ 8) ∧
      (fourLevelMetric0 0).rank = 1 ∧
      fourLevelMetric0 0 * fourLevelH 0 = (4 : ℂ) • fourLevelMetric0 0 := by
  have hcp : (fourLevelMetric0 0).charpoly = X ^ 3 * (X - C (8 : ℂ)) := by
    rw [fourLevelMetric0_charpoly]; push_cast; simp; ring
  refine ⟨hcp, ?_, ?_, ?_, ?_⟩
  · let v : Fin 4 → ℂ := vec4 1 (-sqrt3C) sqrt3C (-1)
    have hv : v ≠ 0 := fun h ↦ (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [v] using congrFun h 0)
    have heig : fourLevelMetric0 0 *ᵥ v = (8 : ℂ) • v := by
      rw [fourLevelMetric0_def, twoLevelSqrt_zero]; simp only [v, mat4_mulVec]
      ext i; fin_cases i
      all_goals simp only [Pi.smul_apply, smul_eq_mul, vec4_def, Complex.ofReal_zero]
      all_goals ring_nf
      all_goals simp only [sqrt3C_sq]
      all_goals ring
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr
      (by simpa [Matrix.toLin'_apply] using heig), hv⟩
  · intro r hr
    rw [hcp, Polynomial.IsRoot.def, eval_mul, eval_pow, eval_X, eval_sub, eval_C] at hr
    rcases mul_eq_zero.mp hr with hr0 | hr8
    · linarith [Complex.ofReal_injective (show (r : ℂ) = (0 : ℝ) by
        simpa using eq_zero_of_pow_eq_zero hr0)]
    · linarith [Complex.ofReal_injective (show (r : ℂ) = (8 : ℝ) by
        simpa using sub_eq_zero.mp hr8)]
  · have hle : (fourLevelMetric0 0).rank ≤ 1 := by
      rw [fourLevelMetric0_zero_eq_vecMulVec]; exact Matrix.rank_vecMulVec_le _ _
    have hpos : 0 < (fourLevelMetric0 0).rank := by
      by_contra h0; have hr0 := Nat.eq_zero_of_le_zero (not_lt.mp h0)
      rw [Matrix.rank, Submodule.finrank_eq_zero] at hr0
      have hcol : (fourLevelMetric0 0).mulVecLin (Pi.single 0 1) = 0 := by
        rw [← Submodule.mem_bot (R := ℂ), ← hr0]; exact LinearMap.mem_range_self _ _
      simpa [fourLevelMetric0_def] using congrFun hcol 0
    exact le_antisymm hle hpos
  · rw [fourLevelMetric0_def, fourLevelH_def, twoLevelSqrt_zero]
    ext i j; fin_cases i <;> fin_cases j
    all_goals simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four,
      mat4_def, Matrix.of_apply, Complex.ofReal_zero]
    all_goals ring_nf
    all_goals simp only [sqrt3C_sq]
    all_goals ring

/-- Spectral complexification of $\Theta_0^{(4)}(t)$ for $|t| > 1$ (`Section 5.1`,
`Figure zacal0`): the quadratic factor $X^2 - 2 t^2 X + t^6$ has negative discriminant
$4 t^4 (1 - t^2) < 0$ and no real roots, and `(fourLevelMetric0 t).charpoly` admits a non-real
complex eigenvalue. -/
theorem fourLevelMetric0_complex_eigenvalues_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) :
    4 * t ^ 4 * (1 - t ^ 2) < 0 ∧
      (∀ r : ℝ, ¬ (X ^ 2 - C (2 * t ^ 2) * X + C (t ^ 6)).IsRoot r) ∧
      ∃ μ : ℂ, (fourLevelMetric0 t).charpoly.IsRoot μ ∧ μ.im ≠ 0 := by
  have ht2 : 1 < t ^ 2 := by nlinarith [sq_abs t]
  have hdisc : (2 * t ^ 2) ^ 2 - 4 * t ^ 6 < 0 := by
    nlinarith [sq_pos_of_pos (zero_lt_one.trans ht2)]
  refine ⟨by linarith, fun r ↦ quad_no_real_root_of_disc_neg hdisc r, ?_⟩
  let μ : ℂ := ((t ^ 2 : ℝ) : ℂ) + Complex.I * ((t ^ 2 * Real.sqrt (t ^ 2 - 1) : ℝ) : ℂ)
  refine ⟨μ, ?_, ?_⟩
  · rw [fourLevelMetric0_charpoly, Polynomial.IsRoot.def, eval_mul]
    have hsq : (Real.sqrt (t ^ 2 - 1) : ℂ) ^ 2 = ((t ^ 2 - 1 : ℝ) : ℂ) := by
      norm_cast; exact Real.sq_sqrt (sub_pos.mpr ht2).le
    have hq : (X ^ 2 - C (2 * (t : ℂ) ^ 2) * X + C ((t : ℂ) ^ 6)).eval μ = 0 := by
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
      calc μ ^ 2 - 2 * (t : ℂ) ^ 2 * μ + (t : ℂ) ^ 6
          = ((t : ℂ) ^ 4 * ((Real.sqrt (t ^ 2 - 1) : ℂ) ^ 2 -
              ((t ^ 2 - 1 : ℝ) : ℂ))) * (-1) := by
            simp only [μ]; push_cast; ring_nf; rw [Complex.I_sq]; ring
        _ = 0 := by rw [hsq, sub_self, mul_zero, zero_mul]
    rw [hq, zero_mul]
  · simp only [μ, Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, zero_add, zero_mul, one_mul]
    exact (mul_pos (zero_lt_one.trans ht2) (Real.sqrt_pos.mpr (sub_pos.mpr ht2))).ne'

/-- Quasi-Hermiticity domain of $H^{(4)}(t)$ with respect to $\Theta_0^{(4)}(t)$:
`(fourLevelH t).IsQuasiHermitianWith (fourLevelMetric0 t)` iff $t \in [-1, 0) \cup (0, 1]$. -/
theorem isQuasiHermitianWith_fourLevelH_fourLevelMetric0_iff (t : ℝ) :
    (fourLevelH t).IsQuasiHermitianWith (fourLevelMetric0 t) ↔ |t| ≤ 1 ∧ t ≠ 0 := by
  rw [Matrix.isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq,
    posDef_fourLevelMetric0_iff]
  refine ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, ?_⟩⟩
  have hH_eq : (fourLevelH t)ᴴ = (fourLevelH t)ᵀ := by
    rw [fourLevelH_def, mat4_conjTranspose, mat4_transpose]
    have hstar := star_twoLevelSqrt_of_abs_le_one h.1
    ext i j; fin_cases i <;> fin_cases j <;> simp [hstar]
  rw [hH_eq]; exact fourLevelH_transpose_mul_fourLevelMetric0 t

end Section5_1

/-! ### Part 4: Hamiltonian-Generated Metrics `fourLevelMetric ρ t` and Prolongation (`§5.2`) -/

section Section5_2

/-- The $\rho$-th Hamiltonian-generated four-level metric
$\Theta_\rho^{(4)}(t) = \Theta_0^{(4)}(t) (H^{(4)}(t))^\rho$. -/
noncomputable def fourLevelMetric (ρ : ℕ) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  hamiltonianMetric (fourLevelMetric0 t) (fourLevelH t) ρ

/-- Definitional expansion of `fourLevelMetric`. -/
theorem fourLevelMetric_def (ρ : ℕ) (t : ℝ) :
    fourLevelMetric ρ t = hamiltonianMetric (fourLevelMetric0 t) (fourLevelH t) ρ := by rfl

/-- Zero-exponent evaluation: $\Theta_0^{(4)}(t)$. -/
@[simp, grind =] theorem fourLevelMetric_zero (t : ℝ) :
    fourLevelMetric 0 t = fourLevelMetric0 t := by simp [fourLevelMetric_def]

/-- Successor recurrence: $\Theta_{\rho+1}^{(4)}(t) = \Theta_\rho^{(4)}(t) H^{(4)}(t)$. -/
@[simp] theorem fourLevelMetric_succ (ρ : ℕ) (t : ℝ) :
    fourLevelMetric (ρ + 1) t = fourLevelMetric ρ t * fourLevelH t := by
  simp [fourLevelMetric_def]

/-- Transpose intertwining $(H^{(4)}(t))^{\mathsf{T}} \Theta_\rho^{(4)}(t) =
\Theta_\rho^{(4)}(t) H^{(4)}(t)$ for all $\rho \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
theorem fourLevelH_transpose_mul_fourLevelMetric (ρ : ℕ) (t : ℝ) :
    (fourLevelH t)ᵀ * fourLevelMetric ρ t = fourLevelMetric ρ t * fourLevelH t := by
  induction ρ with
  | zero => simpa using fourLevelH_transpose_mul_fourLevelMetric0 t
  | succ ρ ih => rw [fourLevelMetric_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc]

/-- Complex symmetry $(\Theta_\rho^{(4)}(t))^{\mathsf{T}} = \Theta_\rho^{(4)}(t)$ for all
$\rho \in \mathbb{N}$ and $t \in \mathbb{R}$. -/
@[simp] theorem fourLevelMetric_transpose (ρ : ℕ) (t : ℝ) :
    (fourLevelMetric ρ t)ᵀ = fourLevelMetric ρ t := by
  induction ρ with
  | zero => simp
  | succ ρ ih =>
    rw [fourLevelMetric_succ, Matrix.transpose_mul, ih, fourLevelH_transpose_mul_fourLevelMetric]

/-- For every $\rho \in \mathbb{N}$ and $t \in [-1, 0) \cup (0, 1]$, $H^{(4)}(t)$ is
quasi-Hermitian with respect to $\Theta_\rho^{(4)}(t)$. -/
theorem isQuasiHermitianWith_fourLevelH_fourLevelMetric {ρ : ℕ} {t : ℝ}
    (ht1 : |t| ≤ 1) (ht0 : t ≠ 0) :
    (fourLevelH t).IsQuasiHermitianWith (fourLevelMetric ρ t) := by
  let E : Fin 4 → ℝ := vec4 (4 - 3 * t) (4 - t) (4 + t) (4 + 3 * t)
  have hE_inj : Function.Injective E := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [E, vec4_def] at hij ⊢ <;>
      exact absurd (by linarith : t = 0) ht0
  have hE_pos : ∀ j : Fin 4, 0 < E j := fun j ↦ by
    obtain ⟨_, _⟩ := abs_le.mp ht1; fin_cases j <;> simp only [E, vec4_def] <;> linarith
  have hroot : ∀ j : Fin 4, (fourLevelH t).charpoly.IsRoot (E j : ℂ) := fun j ↦ by
    rw [fourLevelH_charpoly, Polynomial.IsRoot.def]; fin_cases j <;> simp [E]
  exact isQuasiHermitianWith_hamiltonianMetric_of_distinct_pos_charpoly
    ((isQuasiHermitianWith_fourLevelH_fourLevelMetric0_iff t).mpr ⟨ht1, ht0⟩)
    hE_inj hE_pos hroot ρ

/-- Exceptional-point rescaling (`Section 5.2`):
$\Theta_\rho^{(4)}(0) = 4^\rho \Theta_0^{(4)}(0)$. -/
theorem fourLevelMetric_zero_eq_smul (ρ : ℕ) :
    fourLevelMetric ρ 0 = ((4 : ℂ) ^ ρ) • fourLevelMetric0 0 := by
  induction ρ with
  | zero => simp
  | succ ρ ih =>
    rw [fourLevelMetric_succ, ih, Matrix.smul_mul, fourLevelMetric0_zero_spectrum.2.2.2.2,
      smul_smul, pow_succ]

/-- Hermiticity of $\Theta_\rho^{(4)}(t)$ for all $\rho \in \mathbb{N}$ when $|t| \le 1$. -/
theorem isHermitian_fourLevelMetric_of_abs_le_one {ρ : ℕ} {t : ℝ} (ht : |t| ≤ 1) :
    (fourLevelMetric ρ t).IsHermitian := by
  by_cases ht0 : t = 0
  · subst ht0; rw [fourLevelMetric_zero_eq_smul, IsHermitian, Matrix.conjTranspose_smul,
      show star ((4 : ℂ) ^ ρ) = (4 : ℂ) ^ ρ by rw [star_pow]; simp,
      (isHermitian_fourLevelMetric0_iff 0).mpr (by norm_num)]
  · exact (isQuasiHermitianWith_fourLevelH_fourLevelMetric ht ht0).1.isHermitian

/-- Exact determinant: $\det(\Theta_\rho^{(4)}(t)) = t^{12}((16 - 9t^2)(16 - t^2))^\rho$. -/
theorem fourLevelMetric_det (ρ : ℕ) (t : ℝ) :
    (fourLevelMetric ρ t).det =
      ((t : ℂ) ^ 12) * (((16 - 9 * (t : ℂ) ^ 2) * (16 - (t : ℂ) ^ 2)) ^ ρ) := by
  rw [fourLevelMetric_def, hamiltonianMetric_def, Matrix.det_mul, Matrix.det_pow,
    fourLevelMetric0_det, fourLevelH_det]

/-- Explicit real quartic characteristic polynomial of $\Theta_1^{(4)}(t)$. -/
noncomputable def fourLevelRealCharpoly₁ (t : ℝ) : ℝ[X] :=
  quarticPoly 1 (16 * t ^ 2 - 32) (-10 * t ^ 8 + 80 * t ^ 6 - 240 * t ^ 4 + 256 * t ^ 2)
    (-144 * t ^ 10 + 480 * t ^ 8 - 512 * t ^ 6) (9 * t ^ 16 - 160 * t ^ 14 + 256 * t ^ 12)

/-- Definitional expansion of `fourLevelRealCharpoly₁`. -/
theorem fourLevelRealCharpoly₁_def (t : ℝ) :
    fourLevelRealCharpoly₁ t =
      quarticPoly 1 (16 * t ^ 2 - 32) (-10 * t ^ 8 + 80 * t ^ 6 - 240 * t ^ 4 + 256 * t ^ 2)
        (-144 * t ^ 10 + 480 * t ^ 8 - 512 * t ^ 6) (9 * t ^ 16 - 160 * t ^ 14 + 256 * t ^ 12) :=
  by rfl

/-- Explicit real quartic characteristic polynomial of $\Theta_2^{(4)}(t)$. -/
noncomputable def fourLevelRealCharpoly₂ (t : ℝ) : ℝ[X] :=
  quarticPoly 1 (4 * t ^ 4 + 40 * t ^ 2 - 128)
    (82 * t ^ 10 - 620 * t ^ 8 + 2000 * t ^ 6 - 3584 * t ^ 4 + 4096 * t ^ 2)
    (324 * t ^ 14 + 3528 * t ^ 12 - 22912 * t ^ 10 + 38912 * t ^ 8 - 32768 * t ^ 6)
    (81 * t ^ 20 - 2880 * t ^ 18 + 30208 * t ^ 16 - 81920 * t ^ 14 + 65536 * t ^ 12)

/-- Definitional expansion of `fourLevelRealCharpoly₂`. -/
theorem fourLevelRealCharpoly₂_def (t : ℝ) :
    fourLevelRealCharpoly₂ t =
      quarticPoly 1 (4 * t ^ 4 + 40 * t ^ 2 - 128)
        (82 * t ^ 10 - 620 * t ^ 8 + 2000 * t ^ 6 - 3584 * t ^ 4 + 4096 * t ^ 2)
        (324 * t ^ 14 + 3528 * t ^ 12 - 22912 * t ^ 10 + 38912 * t ^ 8 - 32768 * t ^ 6)
        (81 * t ^ 20 - 2880 * t ^ 18 + 30208 * t ^ 16 - 81920 * t ^ 14 + 65536 * t ^ 12) := by rfl

/-- Explicit real quartic characteristic polynomial of $\Theta_3^{(4)}(t)$. -/
noncomputable def fourLevelRealCharpoly₃ (t : ℝ) : ℝ[X] :=
  quarticPoly 1 (48 * t ^ 4 - 32 * t ^ 2 - 512)
    (-730 * t ^ 12 + 6288 * t ^ 10 - 20976 * t ^ 8 + 42752 * t ^ 6 - 36864 * t ^ 4 +
      65536 * t ^ 2)
    (-34992 * t ^ 16 + 52704 * t ^ 14 + 653312 * t ^ 12 - 2408448 * t ^ 10 +
      2621440 * t ^ 8 - 2097152 * t ^ 6)
    (729 * t ^ 24 - 38880 * t ^ 22 + 753408 * t ^ 20 - 6307840 * t ^ 18 +
      21430272 * t ^ 16 - 31457280 * t ^ 14 + 16777216 * t ^ 12)

/-- Definitional expansion of `fourLevelRealCharpoly₃`. -/
theorem fourLevelRealCharpoly₃_def (t : ℝ) :
    fourLevelRealCharpoly₃ t =
      quarticPoly 1 (48 * t ^ 4 - 32 * t ^ 2 - 512)
        (-730 * t ^ 12 + 6288 * t ^ 10 - 20976 * t ^ 8 + 42752 * t ^ 6 - 36864 * t ^ 4 +
          65536 * t ^ 2)
        (-34992 * t ^ 16 + 52704 * t ^ 14 + 653312 * t ^ 12 - 2408448 * t ^ 10 +
          2621440 * t ^ 8 - 2097152 * t ^ 6)
        (729 * t ^ 24 - 38880 * t ^ 22 + 753408 * t ^ 20 - 6307840 * t ^ 18 +
          21430272 * t ^ 16 - 31457280 * t ^ 14 + 16777216 * t ^ 12) := by rfl

private lemma fourLevelMetric_one_eq (t : ℝ) :
    fourLevelMetric 1 t =
      symmParityMat (twoLevelSqrt t) sqrt3C
        (4 - 3 * (t : ℂ) ^ 2) (12 - 11 * (t : ℂ) ^ 2 + 2 * (t : ℂ) ^ 4)
        (12 - 5 * (t : ℂ) ^ 2 - 2 * (t : ℂ) ^ 4) (4 + 3 * (t : ℂ) ^ 2)
        (-4 + 2 * (t : ℂ) ^ 2) (4 - 5 * (t : ℂ) ^ 2 + (t : ℂ) ^ 4) (-4 + 4 * (t : ℂ) ^ 2)
        (-12 + 4 * (t : ℂ) ^ 2) (4 - 3 * (t : ℂ) ^ 2 - (t : ℂ) ^ 4) (-4 - 2 * (t : ℂ) ^ 2) := by
  have hs3 : twoLevelSqrt t ^ 3 = twoLevelSqrt t * (1 - (t : ℂ) ^ 2) := by
    rw [pow_succ, twoLevelSqrt_sq]; ring
  rw [fourLevelMetric_succ, fourLevelMetric_zero, fourLevelMetric0_def, fourLevelH_def]
  simp only [symmParityMat]; ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_four, hs3, mat4_def, Matrix.of_apply]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq, twoLevelSqrt_sq]
  all_goals ring

private lemma fourLevelMetric_two_eq (t : ℝ) :
    fourLevelMetric 2 t =
      symmParityMat (twoLevelSqrt t) sqrt3C
        (16 - 21 * (t : ℂ) ^ 2 + 6 * (t : ℂ) ^ 4) (48 - 47 * (t : ℂ) ^ 2 + 8 * (t : ℂ) ^ 4)
        (48 + (t : ℂ) ^ 2 - 24 * (t : ℂ) ^ 4) (16 + 27 * (t : ℂ) ^ 2 + 6 * (t : ℂ) ^ 4)
        (-16 + 13 * (t : ℂ) ^ 2 - 2 * (t : ℂ) ^ 4) (16 - 21 * (t : ℂ) ^ 2 + 5 * (t : ℂ) ^ 4)
        (-16 + 13 * (t : ℂ) ^ 2 + 3 * (t : ℂ) ^ 4) (-48 + 7 * (t : ℂ) ^ 2 + 7 * (t : ℂ) ^ 4)
        (16 - 5 * (t : ℂ) ^ 2 - 11 * (t : ℂ) ^ 4) (-16 - 19 * (t : ℂ) ^ 2 - 2 * (t : ℂ) ^ 4) := by
  rw [fourLevelMetric_succ, fourLevelMetric_one_eq, fourLevelH_def]
  simp only [symmParityMat]; ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_four, mat4_def, Matrix.of_apply]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq, twoLevelSqrt_sq]
  all_goals ring

private lemma fourLevelMetric_three_eq (t : ℝ) :
    fourLevelMetric 3 t =
      symmParityMat (twoLevelSqrt t) sqrt3C
        (64 - 108 * (t : ℂ) ^ 2 + 51 * (t : ℂ) ^ 4 - 6 * (t : ℂ) ^ 6)
        (192 - 164 * (t : ℂ) ^ 2 - 21 * (t : ℂ) ^ 4 + 20 * (t : ℂ) ^ 6)
        (192 + 124 * (t : ℂ) ^ 2 - 171 * (t : ℂ) ^ 4 - 20 * (t : ℂ) ^ 6)
        (64 + 180 * (t : ℂ) ^ 2 + 93 * (t : ℂ) ^ 4 + 6 * (t : ℂ) ^ 6)
        (-64 + 60 * (t : ℂ) ^ 2 - 10 * (t : ℂ) ^ 4)
        (64 - 76 * (t : ℂ) ^ 2 + 5 * (t : ℂ) ^ 4 + 7 * (t : ℂ) ^ 6)
        (-64 + 28 * (t : ℂ) ^ 2 + 36 * (t : ℂ) ^ 4) (-192 - 44 * (t : ℂ) ^ 2 + 84 * (t : ℂ) ^ 4)
        (64 + 20 * (t : ℂ) ^ 2 - 77 * (t : ℂ) ^ 4 - 7 * (t : ℂ) ^ 6)
        (-64 - 132 * (t : ℂ) ^ 2 - 38 * (t : ℂ) ^ 4) := by
  rw [fourLevelMetric_succ, fourLevelMetric_two_eq, fourLevelH_def]
  simp only [symmParityMat]; ext i j; fin_cases i <;> fin_cases j
  all_goals simp only [Matrix.mul_apply, Fin.sum_univ_four, mat4_def, Matrix.of_apply]
  all_goals ring_nf
  all_goals simp only [sqrt3C_sq, twoLevelSqrt_sq]
  all_goals ring

/-- Real characteristic polynomial identity for $\rho = 1$. -/
theorem fourLevelMetric_one_charpoly (t : ℝ) :
    (fourLevelMetric 1 t).charpoly = (fourLevelRealCharpoly₁ t).map Complex.ofRealHom := by
  rw [fourLevelMetric_one_eq, symmParityMat_charpoly (twoLevelSqrt_sq t) sqrt3C_sq,
    fourLevelRealCharpoly₁_def, map_quarticPoly]
  congr 1 <;> (simp only [Complex.ofRealHom_eq_coe]; push_cast; ring)

/-- Real characteristic polynomial identity for $\rho = 2$. -/
theorem fourLevelMetric_two_charpoly (t : ℝ) :
    (fourLevelMetric 2 t).charpoly = (fourLevelRealCharpoly₂ t).map Complex.ofRealHom := by
  rw [fourLevelMetric_two_eq, symmParityMat_charpoly (twoLevelSqrt_sq t) sqrt3C_sq,
    fourLevelRealCharpoly₂_def, map_quarticPoly]
  congr 1 <;> (simp only [Complex.ofRealHom_eq_coe]; push_cast; ring)

/-- Real characteristic polynomial identity for $\rho = 3$. -/
theorem fourLevelMetric_three_charpoly (t : ℝ) :
    (fourLevelMetric 3 t).charpoly = (fourLevelRealCharpoly₃ t).map Complex.ofRealHom := by
  rw [fourLevelMetric_three_eq, symmParityMat_charpoly (twoLevelSqrt_sq t) sqrt3C_sq,
    fourLevelRealCharpoly₃_def, map_quarticPoly]
  congr 1 <;> (simp only [Complex.ofRealHom_eq_coe]; push_cast; ring)

/-- Explicit `(0, 3)` entry of $\Theta_1^{(4)}(t)$: $4\sqrt{1 - t^2}(t^2 - 1)$. -/
theorem fourLevelMetric_one_apply_0_3 (t : ℝ) :
    fourLevelMetric 1 t 0 3 = 4 * twoLevelSqrt t * ((t : ℂ) ^ 2 - 1) := by
  rw [fourLevelMetric_one_eq, symmParityMat, mat4_03]; ring

/-- Explicit `(0, 3)` entry of $\Theta_2^{(4)}(t)$: $\sqrt{1 - t^2}(t^2 - 1)(3t^2 + 16)$. -/
theorem fourLevelMetric_two_apply_0_3 (t : ℝ) :
    fourLevelMetric 2 t 0 3 = twoLevelSqrt t * ((t : ℂ) ^ 2 - 1) * (3 * (t : ℂ) ^ 2 + 16) := by
  rw [fourLevelMetric_two_eq, symmParityMat, mat4_03]; ring

/-- Explicit `(0, 3)` entry of $\Theta_3^{(4)}(t)$: $4\sqrt{1 - t^2}(t^2 - 1)(9t^2 + 16)$. -/
theorem fourLevelMetric_three_apply_0_3 (t : ℝ) :
    fourLevelMetric 3 t 0 3 =
      4 * twoLevelSqrt t * ((t : ℂ) ^ 2 - 1) * (9 * (t : ℂ) ^ 2 + 16) := by
  rw [fourLevelMetric_three_eq, symmParityMat, mat4_03]; ring

private lemma not_isHermitian_of_symm_03_factor {t : ℝ} (c : ℝ) {M : Matrix (Fin 4) (Fin 4) ℂ}
    (hT : Mᵀ = M) (hc : 0 < c) (h03 : M 0 3 = (c : ℂ) * twoLevelSqrt t) (ht : 1 < |t|) :
    ¬ M.IsHermitian := fun hH ↦ by
  have hm := congrFun (congrFun hH.eq 0) 3
  rw [Matrix.conjTranspose_apply, ← Matrix.transpose_apply M, hT] at hm
  have him : (M 0 3).im = 0 := Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using hm)
  rw [h03, Complex.im_ofReal_mul] at him
  exact (mul_pos hc (twoLevelSqrt_im_pos_of_one_lt_abs ht)).ne' him

/-- Non-Hermiticity of $\Theta_1^{(4)}(t)$ for all $|t| > 1$ (even when eigenvalues are real). -/
theorem not_isHermitian_fourLevelMetric_one_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) :
    ¬ (fourLevelMetric 1 t).IsHermitian :=
  have ht2 : 1 < t ^ 2 := by nlinarith [sq_abs t]
  not_isHermitian_of_symm_03_factor (4 * (t ^ 2 - 1)) (fourLevelMetric_transpose 1 t)
    (by linarith) (by rw [fourLevelMetric_one_apply_0_3]; push_cast; ring) ht

/-- Non-Hermiticity of $\Theta_2^{(4)}(t)$ for all $|t| > 1$ (even when eigenvalues are real). -/
theorem not_isHermitian_fourLevelMetric_two_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) :
    ¬ (fourLevelMetric 2 t).IsHermitian :=
  have ht2 : 1 < t ^ 2 := by nlinarith [sq_abs t]
  not_isHermitian_of_symm_03_factor ((t ^ 2 - 1) * (3 * t ^ 2 + 16))
    (fourLevelMetric_transpose 2 t) (mul_pos (by linarith) (by linarith))
    (by rw [fourLevelMetric_two_apply_0_3]; push_cast; ring) ht

/-- Non-Hermiticity of $\Theta_3^{(4)}(t)$ for all $|t| > 1$ (even when eigenvalues are real). -/
theorem not_isHermitian_fourLevelMetric_three_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) :
    ¬ (fourLevelMetric 3 t).IsHermitian :=
  have ht2 : 1 < t ^ 2 := by nlinarith [sq_abs t]
  not_isHermitian_of_symm_03_factor (4 * (t ^ 2 - 1) * (9 * t ^ 2 + 16))
    (fourLevelMetric_transpose 3 t) (mul_pos (by linarith) (by linarith))
    (by rw [fourLevelMetric_three_apply_0_3]; push_cast; ring) ht

private lemma isQuasiHermitian_fourLevelMetric_iff_of_not_herm {ρ : ℕ} {t : ℝ}
    (hnot : 1 < |t| → ¬ (fourLevelMetric ρ t).IsHermitian) :
    ((fourLevelMetric ρ t).IsHermitian ↔ |t| ≤ 1) ∧
      ((fourLevelH t).IsQuasiHermitianWith (fourLevelMetric ρ t) ↔ |t| ≤ 1 ∧ t ≠ 0) :=
  ⟨⟨fun h ↦ by_contra fun hlt ↦ hnot (not_le.mp hlt) h,
      isHermitian_fourLevelMetric_of_abs_le_one⟩,
   ⟨fun h ↦ ⟨by_contra fun hlt ↦ hnot (not_le.mp hlt) h.1.isHermitian,
       fun ht0 ↦ not_isQuasiHermitian_fourLevelH_zero ⟨fourLevelMetric ρ 0, ht0 ▸ h⟩⟩,
     fun ⟨ht1, ht0⟩ ↦ isQuasiHermitianWith_fourLevelH_fourLevelMetric ht1 ht0⟩⟩

/-- Exact Hermiticity characterization for $\Theta_1^{(4)}(t)$: Hermitian iff $|t| \le 1$. -/
theorem isHermitian_fourLevelMetric_one_iff (t : ℝ) :
    (fourLevelMetric 1 t).IsHermitian ↔ |t| ≤ 1 :=
  (isQuasiHermitian_fourLevelMetric_iff_of_not_herm
    not_isHermitian_fourLevelMetric_one_of_one_lt_abs).1

/-- Exact Hermiticity characterization for $\Theta_2^{(4)}(t)$: Hermitian iff $|t| \le 1$. -/
theorem isHermitian_fourLevelMetric_two_iff (t : ℝ) :
    (fourLevelMetric 2 t).IsHermitian ↔ |t| ≤ 1 :=
  (isQuasiHermitian_fourLevelMetric_iff_of_not_herm
    not_isHermitian_fourLevelMetric_two_of_one_lt_abs).1

/-- Exact Hermiticity characterization for $\Theta_3^{(4)}(t)$: Hermitian iff $|t| \le 1$. -/
theorem isHermitian_fourLevelMetric_three_iff (t : ℝ) :
    (fourLevelMetric 3 t).IsHermitian ↔ |t| ≤ 1 :=
  (isQuasiHermitian_fourLevelMetric_iff_of_not_herm
    not_isHermitian_fourLevelMetric_three_of_one_lt_abs).1

/-- Quasi-Hermiticity domain for $\Theta_1^{(4)}(t)$: iff $t \in [-1, 0) \cup (0, 1]$. -/
theorem isQuasiHermitianWith_fourLevelH_fourLevelMetric_one_iff (t : ℝ) :
    (fourLevelH t).IsQuasiHermitianWith (fourLevelMetric 1 t) ↔ |t| ≤ 1 ∧ t ≠ 0 :=
  (isQuasiHermitian_fourLevelMetric_iff_of_not_herm
    not_isHermitian_fourLevelMetric_one_of_one_lt_abs).2

/-- Quasi-Hermiticity domain for $\Theta_2^{(4)}(t)$: iff $t \in [-1, 0) \cup (0, 1]$. -/
theorem isQuasiHermitianWith_fourLevelH_fourLevelMetric_two_iff (t : ℝ) :
    (fourLevelH t).IsQuasiHermitianWith (fourLevelMetric 2 t) ↔ |t| ≤ 1 ∧ t ≠ 0 :=
  (isQuasiHermitian_fourLevelMetric_iff_of_not_herm
    not_isHermitian_fourLevelMetric_two_of_one_lt_abs).2

/-- Quasi-Hermiticity domain for $\Theta_3^{(4)}(t)$: iff $t \in [-1, 0) \cup (0, 1]$. -/
theorem isQuasiHermitianWith_fourLevelH_fourLevelMetric_three_iff (t : ℝ) :
    (fourLevelH t).IsQuasiHermitianWith (fourLevelMetric 3 t) ↔ |t| ≤ 1 ∧ t ≠ 0 :=
  (isQuasiHermitian_fourLevelMetric_iff_of_not_herm
    not_isHermitian_fourLevelMetric_three_of_one_lt_abs).2

/-! #### Sign-Alternation IVT, Discriminant Complexification, and Prolongation Thresholds -/

private def evalPolyRat : List ℚ → ℕ → ℝ → ℝ
  | [], _, _ => 0
  | c :: rest, k, v => (c : ℝ) * v ^ k + evalPolyRat rest (k + 1) v

private def shiftBoundRat (hi : Bool) : List ℚ → ℕ → ℚ → ℚ
  | [], _, _ => 0
  | c :: rest, 0, δ => c + shiftBoundRat hi rest 1 δ
  | c :: rest, k + 1, δ =>
    (if hi then max 0 c else min 0 c) * δ ^ (k + 1) + shiftBoundRat hi rest (k + 2) δ

private lemma evalPolyRat_mem_shiftBounds (cs : List ℚ) (k : ℕ) {δ : ℚ} {v : ℝ}
    (hv0 : 0 ≤ v) (hvd : v ≤ δ) :
    (shiftBoundRat false cs k δ : ℝ) ≤ evalPolyRat cs k v ∧
      evalPolyRat cs k v ≤ (shiftBoundRat true cs k δ : ℝ) := by
  induction cs generalizing k with
  | nil => simp [shiftBoundRat, evalPolyRat]
  | cons c rest ih =>
    cases k with
    | zero =>
      have ⟨hlo, hhi⟩ := ih 1
      simp only [shiftBoundRat, evalPolyRat, pow_zero, mul_one, Rat.cast_add]
      exact ⟨by linarith, by linarith⟩
    | succ k =>
      have ⟨hlo, hhi⟩ := ih (k + 2)
      simp only [shiftBoundRat, evalPolyRat, Bool.false_eq_true, ↓reduceIte, Rat.cast_add,
        Rat.cast_mul, Rat.cast_min, Rat.cast_max, Rat.cast_zero, Rat.cast_pow]
      have hpow0 : 0 ≤ v ^ (k + 1) := pow_nonneg hv0 _
      have hpow_le : v ^ (k + 1) ≤ (δ : ℝ) ^ (k + 1) := pow_le_pow_left₀ hv0 hvd _
      by_cases hc : (0 : ℝ) ≤ c
      · rw [min_eq_left hc, max_eq_right hc, zero_mul]
        exact ⟨add_le_add (mul_nonneg hc hpow0) hlo,
          add_le_add (mul_le_mul_of_nonneg_left hpow_le hc) hhi⟩
      · have hc' : (c : ℝ) ≤ 0 := (not_le.mp hc).le
        rw [min_eq_right hc', max_eq_left hc', zero_mul]
        exact ⟨add_le_add (mul_le_mul_of_nonpos_left hpow_le hc') hlo,
          add_le_add (mul_nonpos_of_nonpos_of_nonneg hc' hpow0) hhi⟩

private lemma root_Ioo_of_pos_neg {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : 0 < p.eval a) (hb : p.eval b < 0) : ∃ r, a < r ∧ r < b ∧ p.IsRoot r := by
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc' hab.le p.continuous.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨r, lt_of_le_of_ne hr.1 fun h ↦ by linarith [h ▸ hreq],
    lt_of_le_of_ne hr.2 fun h ↦ by linarith [h ▸ hreq], hreq⟩

private lemma root_Ioo_of_neg_pos {p : ℝ[X]} {a b : ℝ} (hab : a < b)
    (ha : p.eval a < 0) (hb : 0 < p.eval b) : ∃ r, a < r ∧ r < b ∧ p.IsRoot r := by
  obtain ⟨r, hr, hreq⟩ := intermediate_value_Icc hab.le p.continuous.continuousOn ⟨ha.le, hb.le⟩
  exact ⟨r, lt_of_le_of_ne hr.1 fun h ↦ by linarith [h ▸ hreq],
    lt_of_le_of_ne hr.2 fun h ↦ by linarith [h ▸ hreq], hreq⟩

private lemma quarticPolyDisc_nonneg_of_splits {p : ℝ[X]} (hp : p.natDegree = 4)
    (hs : p.Splits) : 0 ≤ p.quarticPolyDisc := by
  obtain ⟨_, _, _, _, _, hfac⟩ := Polynomial.exists_eq_C_mul_prod_four_roots_of_splits hp hs
  conv_rhs => rw [hfac]
  rw [Polynomial.quarticPolyDisc_C_mul_prod_X_sub_C, show (6 : ℕ) = 3 * 2 by rfl, pow_mul]
  exact mul_nonneg (sq_nonneg _) (sq_nonneg _)

/-- Reusable sign-alternation IVT lemma for quartic polynomials: five alternating evaluations at
$0 \le a_0 < a_1 < a_2 < a_3 < a_4$ force four distinct strictly positive real roots, real
splitting, and strict positivity of `Polynomial.quarticPolyDisc`. -/
theorem quartic_four_distinct_pos_roots_of_sign_alt {p : ℝ[X]} (hp : p.natDegree = 4)
    {a₀ a₁ a₂ a₃ a₄ : ℝ} (ha₀ : 0 ≤ a₀) (h₀₁ : a₀ < a₁) (h₁₂ : a₁ < a₂)
    (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) (hp₀ : 0 < p.eval a₀) (hp₁ : p.eval a₁ < 0)
    (hp₂ : 0 < p.eval a₂) (hp₃ : p.eval a₃ < 0) (hp₄ : 0 < p.eval a₄) :
    ∃ r₁ r₂ r₃ r₄ : ℝ,
      0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      p.IsRoot r₁ ∧ p.IsRoot r₂ ∧ p.IsRoot r₃ ∧ p.IsRoot r₄ ∧
      p.Splits ∧ 0 < p.quarticPolyDisc := by
  have hp_ne : p ≠ 0 := fun h ↦ by simp [h] at hp
  obtain ⟨r₁, hr₁a, hr₁b, hroot₁⟩ := root_Ioo_of_pos_neg h₀₁ hp₀ hp₁
  obtain ⟨r₂, hr₂a, hr₂b, hroot₂⟩ := root_Ioo_of_neg_pos h₁₂ hp₁ hp₂
  obtain ⟨r₃, hr₃a, hr₃b, hroot₃⟩ := root_Ioo_of_pos_neg h₂₃ hp₂ hp₃
  obtain ⟨r₄, hr₄a, _, hroot₄⟩ := root_Ioo_of_neg_pos h₃₄ hp₃ hp₄
  let f : Fin 4 → ℝ := vec4 r₁ r₂ r₃ r₄
  have hf_inj : Function.Injective f := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp only [f, vec4_def] at hij ⊢ <;>
      exact absurd hij (by linarith)
  have hS_sub : Finset.univ.image f ⊆ p.roots.toFinset := fun x hx ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    rw [Multiset.mem_toFinset, mem_roots hp_ne]
    fin_cases i <;> simp only [f, vec4_def] <;> assumption
  have h4 : 4 ≤ p.roots.toFinset.card := by
    simpa [Finset.card_image_of_injective _ hf_inj] using Finset.card_le_card hS_sub
  have hcard_le : p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le p.roots
  have hcard_deg : p.roots.card ≤ p.natDegree := Polynomial.card_roots' p
  have hsplits : p.Splits := Polynomial.splits_iff_card_roots.mpr (by linarith)
  have hdisc_ne := (Polynomial.quarticPolyDisc_ne_zero_iff_card_roots_toFinset_of_splits hp
    hsplits).mpr (by linarith)
  exact ⟨r₁, r₂, r₃, r₄, ha₀.trans_lt hr₁a, hr₁b.trans hr₂a, hr₂b.trans hr₃a, hr₃b.trans hr₄a,
    hroot₁, hroot₂, hroot₃, hroot₄, hsplits,
    lt_of_le_of_ne (quarticPolyDisc_nonneg_of_splits hp hsplits) hdisc_ne.symm⟩

/-- Negative quartic discriminant forces failure of real splitting and existence of a non-real
complex eigenvalue. -/
theorem not_splits_of_quarticPolyDisc_neg {p : ℝ[X]} (hp : p.natDegree = 4)
    (hdisc : p.quarticPolyDisc < 0) :
    ¬ p.Splits ∧ ∃ μ : ℂ, (p.map Complex.ofRealHom).IsRoot μ ∧ μ.im ≠ 0 := by
  have hns : ¬ p.Splits := fun hs ↦ by linarith [quarticPolyDisc_nonneg_of_splits hp hs]
  refine ⟨hns, ?_⟩
  by_contra hall; push Not at hall
  have hmem : ∀ a ∈ (p.map Complex.ofRealHom).roots, a ∈ Complex.ofRealHom.range := fun a ha ↦ by
    have hp_ne : p.map Complex.ofRealHom ≠ 0 := fun h0 ↦ by
      have hp0 : p = 0 := by simpa using h0
      simp [hp0] at hp
    exact ⟨a.re, Complex.ext rfl (by simp [hall a ((mem_roots hp_ne).mp ha)])⟩
  exact hns (Polynomial.Splits.of_splits_map_of_injective Complex.ofReal_injective
    (IsAlgClosed.splits (p.map Complex.ofRealHom)) hmem)

private lemma eval_quarticPoly_eq {a₄ a₃ a₂ a₁ a₀ x : ℝ} :
    (quarticPoly a₄ a₃ a₂ a₁ a₀).eval x =
      a₄ * x ^ 4 + a₃ * x ^ 3 + a₂ * x ^ 2 + a₁ * x + a₀ := by
  simp only [quarticPoly_def, eval_add, eval_mul, eval_pow, eval_C, eval_X]

private lemma quartic_pos_roots_of_shiftBounds {p : ℝ[X]} (hp : p.natDegree = 4)
    {t hi : ℝ} {d : ℚ} (ht : t ∈ Set.Icc (1 : ℝ) hi) (hhi : hi ^ 2 - 1 ≤ (d : ℝ))
    {a₀ a₁ a₂ a₃ a₄ : ℝ} (ha₀ : 0 ≤ a₀) (h₀₁ : a₀ < a₁) (h₁₂ : a₁ < a₂)
    (h₂₃ : a₂ < a₃) (h₃₄ : a₃ < a₄) (cs₀ cs₁ cs₂ cs₃ cs₄ : List ℚ)
    (he₀ : p.eval a₀ = evalPolyRat cs₀ 0 (t ^ 2 - 1))
    (he₁ : p.eval a₁ = evalPolyRat cs₁ 0 (t ^ 2 - 1))
    (he₂ : p.eval a₂ = evalPolyRat cs₂ 0 (t ^ 2 - 1))
    (he₃ : p.eval a₃ = evalPolyRat cs₃ 0 (t ^ 2 - 1))
    (he₄ : p.eval a₄ = evalPolyRat cs₄ 0 (t ^ 2 - 1))
    (hs₀ : 0 < shiftBoundRat false cs₀ 0 d) (hs₁ : shiftBoundRat true cs₁ 0 d < 0)
    (hs₂ : 0 < shiftBoundRat false cs₂ 0 d) (hs₃ : shiftBoundRat true cs₃ 0 d < 0)
    (hs₄ : 0 < shiftBoundRat false cs₄ 0 d) :
    ∃ r₁ r₂ r₃ r₄ : ℝ, 0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      p.IsRoot r₁ ∧ p.IsRoot r₂ ∧ p.IsRoot r₃ ∧ p.IsRoot r₄ ∧
      p.Splits ∧ 0 < p.quarticPolyDisc := by
  have hv0 : 0 ≤ t ^ 2 - 1 := by nlinarith [ht.1]
  have hvd : t ^ 2 - 1 ≤ (d : ℝ) := by nlinarith [ht.1, ht.2]
  have pos_of : ∀ (x : ℝ) (cs : List ℚ), p.eval x = evalPolyRat cs 0 (t ^ 2 - 1) →
      0 < shiftBoundRat false cs 0 d → 0 < p.eval x := fun x cs he hs ↦ by
    have := (evalPolyRat_mem_shiftBounds cs 0 hv0 hvd).1
    have : (0 : ℝ) < (shiftBoundRat false cs 0 d : ℝ) := by exact_mod_cast hs
    linarith
  have neg_of : ∀ (x : ℝ) (cs : List ℚ), p.eval x = evalPolyRat cs 0 (t ^ 2 - 1) →
      shiftBoundRat true cs 0 d < 0 → p.eval x < 0 := fun x cs he hs ↦ by
    have := (evalPolyRat_mem_shiftBounds cs 0 hv0 hvd).2
    have : (shiftBoundRat true cs 0 d : ℝ) < 0 := by exact_mod_cast hs
    linarith
  exact quartic_four_distinct_pos_roots_of_sign_alt hp ha₀ h₀₁ h₁₂ h₂₃ h₃₄
    (pos_of a₀ cs₀ he₀ hs₀) (neg_of a₁ cs₁ he₁ hs₁) (pos_of a₂ cs₂ he₂ hs₂)
    (neg_of a₃ cs₃ he₃ hs₃) (pos_of a₄ cs₄ he₄ hs₄)

/-- Prolongation of four distinct positive real roots of `fourLevelRealCharpoly₁ t` throughout
$t \in [1, 201 / 200] = [1, 1.005]$ (`Figure sizacali`). -/
theorem fourLevelRealCharpoly₁_four_pos_roots_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (1 : ℝ) (201 / 200)) :
    ∃ r₁ r₂ r₃ r₄ : ℝ,
      0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      (fourLevelRealCharpoly₁ t).IsRoot r₁ ∧ (fourLevelRealCharpoly₁ t).IsRoot r₂ ∧
      (fourLevelRealCharpoly₁ t).IsRoot r₃ ∧ (fourLevelRealCharpoly₁ t).IsRoot r₄ ∧
      (fourLevelRealCharpoly₁ t).Splits ∧ 0 < (fourLevelRealCharpoly₁ t).quarticPolyDisc := by
  refine quartic_pos_roots_of_shiftBounds (d := 401 / 40000) (fourLevelRealCharpoly₁_def t ▸
      Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _)
    ht ?_ (a₀ := 0) (a₁ := 2) (a₂ := 4) (a₃ := 6) (a₄ := 8) ?_ ?_ ?_ ?_ ?_
    [105, 488, 732, 24, -1130, -1320, -612, -88, 9]
    [-15, -152, 300, 120, -1650, -1608, -612, -88, 9]
    [9, -216, -612, 536, -2250, -1896, -612, -88, 9]
    [-15, 1064, -2004, 1272, -2930, -2184, -612, -88, 9]
    [105, 4456, -3876, 2328, -3690, -2472, -612, -88, 9]
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (norm_num; done)
    | (simp only [fourLevelRealCharpoly₁_def, eval_quarticPoly_eq, evalPolyRat]; ring)
    | (simp only [shiftBoundRat]; norm_num)

/-- Prolongation of four distinct positive real roots of `fourLevelRealCharpoly₂ t` throughout
$t \in [1, 103 / 100] = [1, 1.03]$ (`Figure sizacali`). -/
theorem fourLevelRealCharpoly₂_four_pos_roots_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (1 : ℝ) (103 / 100)) :
    ∃ r₁ r₂ r₃ r₄ : ℝ,
      0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      (fourLevelRealCharpoly₂ t).IsRoot r₁ ∧ (fourLevelRealCharpoly₂ t).IsRoot r₂ ∧
      (fourLevelRealCharpoly₂ t).IsRoot r₃ ∧ (fourLevelRealCharpoly₂ t).IsRoot r₄ ∧
      (fourLevelRealCharpoly₂ t).Splits ∧ 0 < (fourLevelRealCharpoly₂ t).quarticPolyDisc := by
  refine quartic_pos_roots_of_shiftBounds (d := 609 / 10000) (fourLevelRealCharpoly₂_def t ▸
      Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _)
    ht ?_ (a₀ := 0) (a₁ := 4) (a₂ := 20) (a₃ := 35) (a₄ := 55) ?_ ?_ ?_ ?_ ?_
    [11025, 36330, 8509, -97032, -115470, 22076, 113010, 65784, 7933, -2070, 81]
    [-14175, -81990, -135891, -188952, -164382, 43628, 136194, 67080, 7933, -2070, 81]
    [30305, 87930, -837651, -447832, -427230, 156076, 228930, 72264, 7933, -2070, 81]
    [-123760, 1963080, -1610871, -532432, -771300, 299626, 315870, 77124, 7933, -2070, 81]
    [447120, 8759880, -2672631, -407232, -1377060, 548426, 431790, 83604, 7933, -2070, 81]
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (norm_num; done)
    | (simp only [fourLevelRealCharpoly₂_def, eval_quarticPoly_eq, evalPolyRat]; ring)
    | (simp only [shiftBoundRat]; norm_num)

/-- Prolongation of four distinct positive real roots of `fourLevelRealCharpoly₃ t` throughout
$t \in [1, 27 / 25] = [1, 1.08]$ (`Figure sizacali`). -/
theorem fourLevelRealCharpoly₃_four_pos_roots_of_mem_Icc {t : ℝ}
    (ht : t ∈ Set.Icc (1 : ℝ) (27 / 25)) :
    ∃ r₁ r₂ r₃ r₄ : ℝ,
      0 < r₁ ∧ r₁ < r₂ ∧ r₂ < r₃ ∧ r₃ < r₄ ∧
      (fourLevelRealCharpoly₃ t).IsRoot r₁ ∧ (fourLevelRealCharpoly₃ t).IsRoot r₂ ∧
      (fourLevelRealCharpoly₃ t).IsRoot r₃ ∧ (fourLevelRealCharpoly₃ t).IsRoot r₄ ∧
      (fourLevelRealCharpoly₃ t).Splits ∧ 0 < (fourLevelRealCharpoly₃ t).quarticPolyDisc := by
  refine quartic_pos_roots_of_shiftBounds (d := 104 / 625) (fourLevelRealCharpoly₃_def t ▸
      Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _)
    ht ?_ (a₀ := 0) (a₁ := 10) (a₂ := 100) (a₃ := 222) (a₄ := 350) ?_ ?_ ?_ ?_ ?_
    [1157625, 2249100, -4166190, -11069668, 1730775, 17841432, 7692028,
      -8941416, -7491273, -751780, 373842, -30132, 729]
    [-5859135, -29755620, -49577670, -37802308, -577025, 24618792, 8043668,
      -11213736, -7841193, -751780, 373842, -30132, 729]
    [43904025, 314541900, -253566990, -214244068, -25721225, 102787032, 4638428,
      -31664616, -10990473, -751780, 373842, -30132, 729]
    [-505806015, 2965936668, 333823482, -269062084, -72375489, 258096936,
      -18858284, -59386920, -15259497, -751780, 373842, -30132, 729]
    [177545025, 9147023900, 2541206010, -98480068, -136876225, 482101032,
      -66870572, -88472616, -19738473, -751780, 373842, -30132, 729]
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  all_goals first
    | (norm_num; done)
    | (simp only [fourLevelRealCharpoly₃_def, eval_quarticPoly_eq, evalPolyRat]; ring)
    | (simp only [shiftBoundRat]; norm_num)

private lemma complex_of_quarticPoly_disc_neg {k : ℕ} {p : ℝ → ℝ[X]} {t : ℝ}
    (hcp : (fourLevelMetric k t).charpoly = (p t).map Complex.ofRealHom)
    {a₃ a₂ a₁ a₀ : ℝ} (hp : p t = quarticPoly 1 a₃ a₂ a₁ a₀)
    (hdisc : Polynomial.quarticDisc 1 a₃ a₂ a₁ a₀ < 0) :
    (p t).quarticPolyDisc < 0 ∧ ¬ (p t).Splits ∧
      ∃ μ : ℂ, (fourLevelMetric k t).charpoly.IsRoot μ ∧ μ.im ≠ 0 := by
  have hd : (p t).quarticPolyDisc < 0 := by rwa [hp, Polynomial.quarticPolyDisc_quarticPoly]
  obtain ⟨hns, μ, hroot, him⟩ := not_splits_of_quarticPolyDisc_neg
    (hp ▸ Polynomial.natDegree_quarticPoly_of_ne_zero one_ne_zero _ _ _ _) hd
  exact ⟨hd, hns, μ, by rwa [hcp], him⟩

/-- Complexification of the spectrum of $\Theta_1^{(4)}(t)$ at $t = 101 / 100 = 1.01$. -/
theorem fourLevelRealCharpoly₁_complex_of_101 :
    (fourLevelRealCharpoly₁ (101 / 100)).quarticPolyDisc < 0 ∧
      ¬ (fourLevelRealCharpoly₁ (101 / 100)).Splits ∧
      ∃ μ : ℂ, (fourLevelMetric 1 (101 / 100)).charpoly.IsRoot μ ∧ μ.im ≠ 0 :=
  complex_of_quarticPoly_disc_neg (fourLevelMetric_one_charpoly _) (fourLevelRealCharpoly₁_def _)
    (by rw [Polynomial.quarticDisc_def]; norm_num)

/-- Complexification of the spectrum of $\Theta_2^{(4)}(t)$ at $t = 1035 / 1000 = 1.035$. -/
theorem fourLevelRealCharpoly₂_complex_of_1035 :
    (fourLevelRealCharpoly₂ (1035 / 1000)).quarticPolyDisc < 0 ∧
      ¬ (fourLevelRealCharpoly₂ (1035 / 1000)).Splits ∧
      ∃ μ : ℂ, (fourLevelMetric 2 (1035 / 1000)).charpoly.IsRoot μ ∧ μ.im ≠ 0 :=
  complex_of_quarticPoly_disc_neg (fourLevelMetric_two_charpoly _) (fourLevelRealCharpoly₂_def _)
    (by rw [Polynomial.quarticDisc_def]; norm_num)

/-- Complexification of the spectrum of $\Theta_3^{(4)}(t)$ at $t = 1085 / 1000 = 1.085$. -/
theorem fourLevelRealCharpoly₃_complex_of_1085 :
    (fourLevelRealCharpoly₃ (1085 / 1000)).quarticPolyDisc < 0 ∧
      ¬ (fourLevelRealCharpoly₃ (1085 / 1000)).Splits ∧
      ∃ μ : ℂ, (fourLevelMetric 3 (1085 / 1000)).charpoly.IsRoot μ ∧ μ.im ≠ 0 :=
  complex_of_quarticPoly_disc_neg (fourLevelMetric_three_charpoly _)
    (fourLevelRealCharpoly₃_def _) (by rw [Polynomial.quarticDisc_def]; norm_num)

private lemma exists_disc_zero {p : ℝ → ℝ[X]} (hc : Continuous fun t ↦ (p t).quarticPolyDisc)
    {a b : ℝ} (hab : a ≤ b) (ha : 0 < (p a).quarticPolyDisc)
    (hb : (p b).quarticPolyDisc < 0) : ∃ c ∈ Set.Ioo a b, (p c).quarticPolyDisc = 0 := by
  obtain ⟨c, hmem, hceq⟩ := intermediate_value_Icc' hab hc.continuousOn ⟨hb.le, ha.le⟩
  exact ⟨c, ⟨lt_of_le_of_ne hmem.1 fun h ↦ by linarith [h ▸ hceq],
    lt_of_le_of_ne hmem.2 fun h ↦ by linarith [h ▸ hceq]⟩, hceq⟩

/-- Strict prolongation hierarchy of the critical complexification boundaries (`Figure sizacali`):
there exist discriminant-vanishing boundaries $t_1 \in (1.005, 1.01)$, $t_2 \in (1.03, 1.035)$,
and $t_3 \in (1.08, 1.085)$ satisfying $1 < t_1 < t_2 < t_3 < 4/3$. -/
theorem exists_fourLevelCriticalThresholds :
    ∃ t₁ t₂ t₃ : ℝ,
      1 < t₁ ∧ t₁ < t₂ ∧ t₂ < t₃ ∧ t₃ < 4 / 3 ∧
      t₁ ∈ Set.Ioo (201 / 200 : ℝ) (101 / 100) ∧
      t₂ ∈ Set.Ioo (103 / 100 : ℝ) (1035 / 1000) ∧
      t₃ ∈ Set.Ioo (27 / 25 : ℝ) (1085 / 1000) ∧
      (fourLevelRealCharpoly₁ t₁).quarticPolyDisc = 0 ∧
      (fourLevelRealCharpoly₂ t₂).quarticPolyDisc = 0 ∧
      (fourLevelRealCharpoly₃ t₃).quarticPolyDisc = 0 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd₁⟩ :=
    fourLevelRealCharpoly₁_four_pos_roots_of_mem_Icc ⟨by norm_num, le_rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd₂⟩ :=
    fourLevelRealCharpoly₂_four_pos_roots_of_mem_Icc ⟨by norm_num, le_rfl⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hd₃⟩ :=
    fourLevelRealCharpoly₃_four_pos_roots_of_mem_Icc ⟨by norm_num, le_rfl⟩
  obtain ⟨t₁, ht₁, h₁⟩ := exists_disc_zero (by
      simp only [fourLevelRealCharpoly₁_def, Polynomial.quarticPolyDisc_quarticPoly,
        Polynomial.quarticDisc_def]; fun_prop)
    (by norm_num) hd₁ fourLevelRealCharpoly₁_complex_of_101.1
  obtain ⟨t₂, ht₂, h₂⟩ := exists_disc_zero (by
      simp only [fourLevelRealCharpoly₂_def, Polynomial.quarticPolyDisc_quarticPoly,
        Polynomial.quarticDisc_def]; fun_prop)
    (by norm_num) hd₂ fourLevelRealCharpoly₂_complex_of_1035.1
  obtain ⟨t₃, ht₃, h₃⟩ := exists_disc_zero (by
      simp only [fourLevelRealCharpoly₃_def, Polynomial.quarticPolyDisc_quarticPoly,
        Polynomial.quarticDisc_def]; fun_prop)
    (by norm_num) hd₃ fourLevelRealCharpoly₃_complex_of_1085.1
  exact ⟨t₁, t₂, t₃, by linarith [ht₁.1], by linarith [ht₁.2, ht₂.1],
    by linarith [ht₂.2, ht₃.1], by linarith [ht₃.2], ht₁, ht₂, ht₃, h₁, h₂, h₃⟩

end Section5_2

end Papers.arxiv_2408_02491
