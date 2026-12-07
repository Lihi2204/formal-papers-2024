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

public import PaperLib.LinearAlgebra.Matrix.PseudoHermitian
public import PaperLib.Analysis.Matrix.JordanBlock
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2408_02491.DysonMetrics

/-!
# Two-Level Toy Model, Minimal Metric, and Exceptional Point (Section 3)

Formalization of Section 3 of Miloslav Znojil,
*Non-Hermitian-Hamiltonian-induced unitarity and optional physical inner products in Hilbert
space*, `arXiv:2408.02491v1`. Higher-exponent unfoldings (Section 4) live in
`Papers.arxiv_2408_02491.TwoLevelUnfoldings`.

## Main declarations

* `mat2`, `vec2`, `posDef_mat2_real_of_pos`, `quad_factor_of_disc_nonneg`,
  `quad_no_real_root_of_disc_neg`, `quad_lower_root_pos_iff`, `quad_lower_root_neg_iff`:
  `2 × 2` helpers, Sylvester criterion, and quadratic discriminant lemmas.
* `twoLevelSqrt`, `twoLevelH`, `twoLevelH_charpoly`, `twoLevelH_hasEigenvalue_add`,
  `twoLevelH_hasEigenvalue_sub`, `isHermitian_twoLevelH_iff`: two-level Hamiltonian $H(t)$
  (`Eq. ta2`), spectrum $E_\pm(t) = 2 \pm t$, and Hermiticity threshold $1 \le |t|$.
* `twoLevelMetric0`, `twoLevelH_transpose_mul_twoLevelMetric0`, `twoLevelMetric0_charpoly`,
  `isHermitian_twoLevelMetric0_iff`, `twoLevelMetric0_conjTranspose_mul_eq_iff`,
  `twoLevelMetric0_exists_real_root_iff`, `posDef_twoLevelMetric0_iff`,
  `isQuasiHermitianWith_twoLevelH_twoLevelMetric0_iff`, `twoLevel_eligible_metric_eq`,
  `twoLevelMetric0_minimal_anisotropy`: minimal metric $\Theta_0(t)$ (`Eq. thema`),
  quasi-Hermiticity on $[-1, 0) \cup (0, 1]$, and minimal-anisotropy uniqueness.
* `isExceptionalPoint2_twoLevelH_iff`, `twoLevelH_zero_jordan_similarity`,
  `twoLevelH_diagonalization`, `not_isQuasiHermitian_twoLevelH_zero`,
  `isQuasiHermitian_twoLevelH_iff`: exceptional point at $t = 0$, Jordan block $J_2(2)$,
  diagonalization `Eq. Diana` for $t \neq 0$, and quasi-Hermiticity obstruction.

## Source correspondence (`13arev.tex`, `arXiv:2408.02491v1`, Section 3)

* Eq. `ta2`: `twoLevelSqrt`, `twoLevelH`, `twoLevelH_charpoly`, `twoLevelH_hasEigenvalue_add`,
  `twoLevelH_hasEigenvalue_sub`, `isHermitian_twoLevelH_iff`.
* Section `3.1` & Eq. `thema`: `twoLevelMetric0`, `twoLevelH_transpose_mul_twoLevelMetric0`,
  `twoLevelMetric0_charpoly`, `isHermitian_twoLevelMetric0_iff`,
  `twoLevelMetric0_conjTranspose_mul_eq_iff`, `twoLevelMetric0_charpoly_factor_of_abs_le_one`,
  `twoLevelMetric0_no_real_root_of_one_lt_abs`, `twoLevelMetric0_exists_real_root_iff`,
  `posDef_twoLevelMetric0_iff`, `isQuasiHermitianWith_twoLevelH_twoLevelMetric0_iff`,
  `twoLevel_eligible_metric_eq`, `twoLevelMetric0_minimal_anisotropy`.
* Section `3.2` & Eq. `Diana`: `isExceptionalPoint2_twoLevelH_iff`,
  `twoLevelH_zero_jordan_similarity`, `twoLevelH_diagonalization`,
  `not_isQuasiHermitian_twoLevelH_zero`, `isQuasiHermitian_twoLevelH_iff`.

## Formalization Notes

None for Section 3 (hermiticity boundary $|t| \le 1$ vs. global transpose intertwining
$H(t)^{\mathsf{T}} \Theta_0(t) = \Theta_0(t) H(t)$ and punctured domain $[-1, 0) \cup (0, 1]$
verified sharply).
-/

public section

namespace Papers.arxiv_2408_02491

open Matrix Polynomial PaperLib PaperLib.Matrix
open scoped ComplexOrder

/-! ### Part 1: Compact 2×2 Matrix, Vector, and Quadratic Helpers -/

section Helpers

/-- Explicit `2 × 2` matrix constructor avoiding literal vector notation. -/
def mat2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d

/-- Definitional expansion of `mat2`. -/
theorem mat2_def {R : Type*} (a b c d : R) :
    mat2 a b c d = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => a | 0, 1 => b | 1, 0 => c | 1, 1 => d := by rfl

/-- `(0, 0)` entry of `mat2`. -/
@[simp, grind =] theorem mat2_00 {R : Type*} (a b c d : R) : mat2 a b c d 0 0 = a := by rfl
/-- `(0, 1)` entry of `mat2`. -/
@[simp, grind =] theorem mat2_01 {R : Type*} (a b c d : R) : mat2 a b c d 0 1 = b := by rfl
/-- `(1, 0)` entry of `mat2`. -/
@[simp, grind =] theorem mat2_10 {R : Type*} (a b c d : R) : mat2 a b c d 1 0 = c := by rfl
/-- `(1, 1)` entry of `mat2`. -/
@[simp, grind =] theorem mat2_11 {R : Type*} (a b c d : R) : mat2 a b c d 1 1 = d := by rfl

/-- Equality criterion for `mat2`. -/
theorem mat2_eq_iff {R : Type*} {a b c d a' b' c' d' : R} :
    mat2 a b c d = mat2 a' b' c' d' ↔ a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  refine ⟨fun h ↦ ⟨by simpa using congrFun (congrFun h 0) 0,
    by simpa using congrFun (congrFun h 0) 1, by simpa using congrFun (congrFun h 1) 0,
    by simpa using congrFun (congrFun h 1) 1⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩; rfl

/-- Multiplication of two `mat2` matrices. -/
theorem mat2_mul {R : Type*} [Semiring R] (a b c d a' b' c' d' : R) :
    mat2 a b c d * mat2 a' b' c' d' =
      mat2 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Trace of `mat2`. -/
theorem mat2_trace {R : Type*} [AddCommMonoid R] (a b c d : R) :
    (mat2 a b c d).trace = a + d := by simp [Matrix.trace, Fin.sum_univ_two]

/-- Determinant of `mat2`. -/
theorem mat2_det {R : Type*} [CommRing R] (a b c d : R) :
    (mat2 a b c d).det = a * d - b * c := by simp [Matrix.det_fin_two]

/-- Transpose of `mat2`. -/
theorem mat2_transpose {R : Type*} (a b c d : R) : (mat2 a b c d)ᵀ = mat2 a c b d := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Conjugate transpose of `mat2`. -/
theorem mat2_conjTranspose {R : Type*} [Star R] (a b c d : R) :
    (mat2 a b c d)ᴴ = mat2 (star a) (star c) (star b) (star d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Addition of `mat2` matrices. -/
theorem mat2_add {R : Type*} [Add R] (a b c d a' b' c' d' : R) :
    mat2 a b c d + mat2 a' b' c' d' = mat2 (a + a') (b + b') (c + c') (d + d') := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Subtraction of `mat2` matrices. -/
theorem mat2_sub {R : Type*} [Sub R] (a b c d a' b' c' d' : R) :
    mat2 a b c d - mat2 a' b' c' d' = mat2 (a - a') (b - b') (c - c') (d - d') := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Scalar multiplication on `mat2`. -/
theorem mat2_smul {R S : Type*} [SMul R S] (r : R) (a b c d : S) :
    r • mat2 a b c d = mat2 (r • a) (r • b) (r • c) (r • d) := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Identity matrix as `mat2`. -/
theorem mat2_one {R : Type*} [Zero R] [One R] :
    (1 : Matrix (Fin 2) (Fin 2) R) = mat2 1 0 0 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

/-- Explicit 2-component column vector constructor. -/
def vec2 {R : Type*} (a b : R) : Fin 2 → R :=
  fun i ↦ match i with | 0 => a | 1 => b

/-- Definitional expansion of `vec2`. -/
theorem vec2_def {R : Type*} (a b : R) :
    vec2 a b = fun i ↦ match i with | 0 => a | 1 => b := by rfl

/-- Zeroth coordinate of `vec2`. -/
@[simp, grind =] theorem vec2_zero {R : Type*} (a b : R) : vec2 a b 0 = a := by rfl
/-- First coordinate of `vec2`. -/
@[simp, grind =] theorem vec2_one {R : Type*} (a b : R) : vec2 a b 1 = b := by rfl

/-- Equality criterion for `vec2`. -/
theorem vec2_eq_iff {R : Type*} {a b a' b' : R} :
    vec2 a b = vec2 a' b' ↔ a = a' ∧ b = b' := by
  refine ⟨fun h ↦ ⟨by simpa using congrFun h 0, by simpa using congrFun h 1⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

/-- Scalar multiplication on `vec2`. -/
theorem vec2_smul {R S : Type*} [SMul R S] (r : R) (a b : S) :
    r • vec2 a b = vec2 (r • a) (r • b) := by ext i; fin_cases i <;> rfl

/-- Matrix-vector product of `mat2` and `vec2`. -/
theorem mat2_mulVec {R : Type*} [Semiring R] (a b c d x y : R) :
    mat2 a b c d *ᵥ vec2 x y = vec2 (a * x + b * y) (c * x + d * y) := by
  ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Diagonal `2 × 2` matrix constructed from a `vec2` vector. -/
theorem diagonal_vec2 {R : Type*} [Zero R] (a b : R) :
    Matrix.diagonal (vec2 a b) = mat2 a 0 0 b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Nonzero left coordinate implies `vec2 a b ≠ 0`. -/
theorem vec2_ne_zero_of_left {R : Type*} [Zero R] {a b : R} (ha : a ≠ 0) :
    vec2 a b ≠ 0 := fun h ↦ ha (by simpa using congrFun h 0)

/-- Nonzero right coordinate implies `vec2 a b ≠ 0`. -/
theorem vec2_ne_zero_of_right {R : Type*} [Zero R] {a b : R} (hb : b ≠ 0) :
    vec2 a b ≠ 0 := fun h ↦ hb (by simpa using congrFun h 1)

/-- Sylvester criterion for a real symmetric `2 × 2` complexified matrix: if $a > 0$ and
$ad - b^2 > 0$, then `mat2 (a : ℂ) (b : ℂ) (b : ℂ) (d : ℂ)` is positive definite. -/
theorem posDef_mat2_real_of_pos {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (mat2 (a : ℂ) (b : ℂ) (b : ℂ) (d : ℂ)).PosDef := by
  let M : Matrix (Fin 2) (Fin 2) ℂ := mat2 (a : ℂ) (b : ℂ) (b : ℂ) (d : ℂ)
  have hHerm : M.IsHermitian := by rw [IsHermitian, mat2_conjTranspose]; simp [M]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  have hdot : star x ⬝ᵥ (M *ᵥ x) =
      (a : ℂ) * (star (x 0 + ((b / a : ℝ) : ℂ) * x 1) * (x 0 + ((b / a : ℝ) : ℂ) * x 1)) +
        (((a * d - b ^ 2) / a : ℝ) : ℂ) * (star (x 1) * x 1) := by
    have ha0 : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
    simp only [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mat2_00, mat2_01, mat2_10,
      mat2_11, Pi.star_apply, RCLike.star_def, map_add, map_mul, Complex.conj_ofReal]
    push_cast; field_simp [ha0]; ring
  have hnorm0 : star (x 0 + ((b / a : ℝ) : ℂ) * x 1) * (x 0 + ((b / a : ℝ) : ℂ) * x 1) =
      ((‖x 0 + ((b / a : ℝ) : ℂ) * x 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, RCLike.conj_mul]; norm_cast
  have hnorm1 : star (x 1) * x 1 = ((‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, RCLike.conj_mul]; norm_cast
  have hreal : star x ⬝ᵥ (M *ᵥ x) = ((a * ‖x 0 + ((b / a : ℝ) : ℂ) * x 1‖ ^ 2 +
      ((a * d - b ^ 2) / a) * ‖x 1‖ ^ 2 : ℝ) : ℂ) := by
    rw [hdot, hnorm0, hnorm1]; push_cast; ring
  have hx01 : x 0 + ((b / a : ℝ) : ℂ) * x 1 ≠ 0 ∨ x 1 ≠ 0 := by
    by_contra hzero; rw [not_or, not_ne_iff, not_ne_iff] at hzero
    apply hx; ext i; fin_cases i <;> [simpa [hzero.2] using hzero.1; exact hzero.2]
  have hpos : 0 < a * ‖x 0 + ((b / a : ℝ) : ℂ) * x 1‖ ^ 2 +
      ((a * d - b ^ 2) / a) * ‖x 1‖ ^ 2 := by
    rcases hx01 with h0 | h1
    · have ht1 : 0 < a * ‖x 0 + ((b / a : ℝ) : ℂ) * x 1‖ ^ 2 :=
        mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr h0))
      have ht2 : 0 ≤ ((a * d - b ^ 2) / a) * ‖x 1‖ ^ 2 := by positivity
      linarith
    · have ht1 : 0 ≤ a * ‖x 0 + ((b / a : ℝ) : ℂ) * x 1‖ ^ 2 := by positivity
      have ht2 : 0 < ((a * d - b ^ 2) / a) * ‖x 1‖ ^ 2 :=
        mul_pos (div_pos hdet ha) (sq_pos_of_pos (norm_pos_iff.mpr h1))
      linarith
  rw [hreal, RCLike.lt_iff_re_im]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, map_zero, Complex.ofReal_re,
    Complex.ofReal_im]
  exact ⟨hpos, trivial⟩

/-- Factorization of a monic real quadratic polynomial with nonnegative discriminant. -/
theorem quad_factor_of_disc_nonneg {tr det : ℝ} (h : 0 ≤ tr ^ 2 - 4 * det) :
    X ^ 2 - C tr * X + C det =
      (X - C ((tr + √(tr ^ 2 - 4 * det)) / 2)) *
        (X - C ((tr - √(tr ^ 2 - 4 * det)) / 2)) := by
  have hsq : (√(tr ^ 2 - 4 * det)) ^ 2 = tr ^ 2 - 4 * det := Real.sq_sqrt h
  have hsum : (tr + √(tr ^ 2 - 4 * det)) / 2 + (tr - √(tr ^ 2 - 4 * det)) / 2 = tr := by ring
  have hprod : ((tr + √(tr ^ 2 - 4 * det)) / 2) * ((tr - √(tr ^ 2 - 4 * det)) / 2) = det := by
    calc ((tr + √(tr ^ 2 - 4 * det)) / 2) * ((tr - √(tr ^ 2 - 4 * det)) / 2)
        = (tr ^ 2 - (√(tr ^ 2 - 4 * det)) ^ 2) / 4 := by ring
      _ = det := by rw [hsq]; ring
  calc X ^ 2 - C tr * X + C det
      = X ^ 2 - C ((tr + √(tr ^ 2 - 4 * det)) / 2 + (tr - √(tr ^ 2 - 4 * det)) / 2) * X +
          C (((tr + √(tr ^ 2 - 4 * det)) / 2) * ((tr - √(tr ^ 2 - 4 * det)) / 2)) := by
        rw [hsum, hprod]
    _ = (X - C ((tr + √(tr ^ 2 - 4 * det)) / 2)) *
          (X - C ((tr - √(tr ^ 2 - 4 * det)) / 2)) := by
        simp only [map_add, map_mul]; ring

/-- A real monic quadratic with negative discriminant has no real roots. -/
theorem quad_no_real_root_of_disc_neg {tr det : ℝ} (h : tr ^ 2 - 4 * det < 0) (r : ℝ) :
    ¬ (X ^ 2 - C tr * X + C det).IsRoot r := by
  rw [Polynomial.IsRoot.def]
  simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
  have hpos : 0 < (r - tr / 2) ^ 2 + (4 * det - tr ^ 2) / 4 := by
    nlinarith [sq_nonneg (r - tr / 2)]
  rw [show r ^ 2 - tr * r + det = (r - tr / 2) ^ 2 + (4 * det - tr ^ 2) / 4 by ring]
  exact hpos.ne'

/-- Positivity criterion for `(tr - √(tr ^ 2 - 4 * det)) / 2` when `0 < tr` and
`0 ≤ tr ^ 2 - 4 * det`. -/
theorem quad_lower_root_pos_iff {tr det : ℝ} (htr : 0 < tr)
    (_hdisc : 0 ≤ tr ^ 2 - 4 * det) :
    0 < (tr - √(tr ^ 2 - 4 * det)) / 2 ↔ 0 < det := by
  have hlt : 0 < (tr - √(tr ^ 2 - 4 * det)) / 2 ↔ √(tr ^ 2 - 4 * det) < tr := by
    constructor <;> intro hx <;> linarith
  rw [hlt, Real.sqrt_lt' htr]
  constructor <;> intro hx <;> linarith

/-- Negativity criterion for `(tr - √(tr ^ 2 - 4 * det)) / 2` when `0 < tr` and
`0 ≤ tr ^ 2 - 4 * det`. -/
theorem quad_lower_root_neg_iff {tr det : ℝ} (htr : 0 < tr)
    (_hdisc : 0 ≤ tr ^ 2 - 4 * det) :
    (tr - √(tr ^ 2 - 4 * det)) / 2 < 0 ↔ det < 0 := by
  have hgt : (tr - √(tr ^ 2 - 4 * det)) / 2 < 0 ↔ tr < √(tr ^ 2 - 4 * det) := by
    constructor <;> intro hx <;> linarith
  rw [hgt, Real.lt_sqrt htr.le]
  constructor <;> intro hx <;> linarith

end Helpers

/-! ### Part 2: Section 3 — Two-Level Hamiltonian, Minimal Metric, and Exceptional Point -/

section Section3

/-- The complex square-root branch $\sqrt{1 - t^2}$ used in the two-level model (`Eq. ta2`),
taken nonnegative real for $t^2 \le 1$ and positive imaginary $i\sqrt{t^2 - 1}$ for $t^2 > 1$. -/
noncomputable def twoLevelSqrt (t : ℝ) : ℂ :=
  if t ^ 2 ≤ 1 then (Real.sqrt (1 - t ^ 2) : ℂ) else Complex.I * (Real.sqrt (t ^ 2 - 1) : ℂ)

/-- Definitional expansion of `twoLevelSqrt`. -/
theorem twoLevelSqrt_def (t : ℝ) :
    twoLevelSqrt t =
      if t ^ 2 ≤ 1 then (Real.sqrt (1 - t ^ 2) : ℂ)
      else Complex.I * (Real.sqrt (t ^ 2 - 1) : ℂ) := by rfl

/-- Evaluation of `twoLevelSqrt` in the unbroken regime $t^2 \le 1$. -/
theorem twoLevelSqrt_of_sq_le_one {t : ℝ} (ht : t ^ 2 ≤ 1) :
    twoLevelSqrt t = (Real.sqrt (1 - t ^ 2) : ℂ) := by
  rw [twoLevelSqrt_def, ite_eq_left_iff]; intro h; exact absurd ht h

/-- Evaluation of `twoLevelSqrt` in the regime $t^2 > 1$. -/
theorem twoLevelSqrt_of_one_lt_sq {t : ℝ} (ht : 1 < t ^ 2) :
    twoLevelSqrt t = Complex.I * (Real.sqrt (t ^ 2 - 1) : ℂ) := by
  rw [twoLevelSqrt_def, ite_eq_right_iff]; intro h; exact absurd h (not_le.mpr ht)

/-- Fundamental square identity $(\sqrt{1 - t^2})^2 = 1 - t^2$ for all $t \in \mathbb{R}$. -/
@[simp]
theorem twoLevelSqrt_sq (t : ℝ) : twoLevelSqrt t ^ 2 = 1 - (t : ℂ) ^ 2 := by
  by_cases ht : t ^ 2 ≤ 1
  · rw [twoLevelSqrt_of_sq_le_one ht]; norm_cast; rw [Real.sq_sqrt (sub_nonneg.mpr ht)]
  · rw [twoLevelSqrt_of_one_lt_sq (lt_of_not_ge ht), mul_pow, Complex.I_sq]
    have hsq : (Real.sqrt (t ^ 2 - 1) : ℂ) ^ 2 = ((t ^ 2 - 1 : ℝ) : ℂ) := by
      norm_cast; exact Real.sq_sqrt (sub_nonneg.mpr (le_of_lt (lt_of_not_ge ht)))
    rw [hsq]; push_cast; ring

/-- Complex conjugation of `twoLevelSqrt`. -/
theorem star_twoLevelSqrt (t : ℝ) :
    star (twoLevelSqrt t) = if t ^ 2 ≤ 1 then twoLevelSqrt t else -twoLevelSqrt t := by
  by_cases ht : t ^ 2 ≤ 1
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ht h, twoLevelSqrt_of_sq_le_one ht,
      Complex.star_def, Complex.conj_ofReal]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h ht, twoLevelSqrt_of_one_lt_sq (lt_of_not_ge ht),
      Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]; ring

/-- Conjugation invariance of `twoLevelSqrt` for $|t| \le 1$. -/
theorem star_twoLevelSqrt_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    star (twoLevelSqrt t) = twoLevelSqrt t := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  rw [star_twoLevelSqrt, ite_eq_left_iff.mpr fun h ↦ absurd hsq h]

/-- Sign reversal under conjugation of `twoLevelSqrt` for $|t| > 1$. -/
theorem star_twoLevelSqrt_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) :
    star (twoLevelSqrt t) = -twoLevelSqrt t := by
  have hsq : ¬ t ^ 2 ≤ 1 := by nlinarith [sq_abs t]
  rw [star_twoLevelSqrt, ite_eq_right_iff.mpr fun h ↦ absurd h hsq]

/-- Evaluation of `twoLevelSqrt` at $t = 0$. -/
@[simp]
theorem twoLevelSqrt_zero : twoLevelSqrt 0 = 1 := by
  rw [twoLevelSqrt_of_sq_le_one (by norm_num)]; simp

/-- Vanishing characterization: `twoLevelSqrt t = 0` iff $|t| = 1$. -/
theorem twoLevelSqrt_eq_zero_iff {t : ℝ} : twoLevelSqrt t = 0 ↔ |t| = 1 := by
  constructor
  · intro h
    have hsq : twoLevelSqrt t ^ 2 = 0 := by rw [h, zero_pow two_ne_zero]
    rw [twoLevelSqrt_sq, sub_eq_zero] at hsq
    have h1 : t ^ 2 = 1 := by exact_mod_cast hsq.symm
    rw [← sq_abs] at h1; nlinarith [abs_nonneg t]
  · intro h
    have hsq : t ^ 2 = 1 := by rw [← sq_abs, h, one_pow]
    rw [twoLevelSqrt_of_sq_le_one hsq.le, hsq, sub_self, Real.sqrt_zero, Complex.ofReal_zero]

/-- Nonvanishing of `twoLevelSqrt t` on the open interval $|t| < 1$. -/
theorem twoLevelSqrt_ne_zero_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : twoLevelSqrt t ≠ 0 :=
  mt twoLevelSqrt_eq_zero_iff.mp ht.ne

/-- Strict positivity of `(twoLevelSqrt t).re` for $|t| < 1$. -/
theorem twoLevelSqrt_re_pos_of_abs_lt_one {t : ℝ} (ht : |t| < 1) : 0 < (twoLevelSqrt t).re := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hpos : 0 < 1 - t ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  rw [twoLevelSqrt_of_sq_le_one hsq, Complex.ofReal_re]; exact Real.sqrt_pos.mpr hpos

/-- Strict positivity of `(twoLevelSqrt t).im` for $|t| > 1$. -/
theorem twoLevelSqrt_im_pos_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) : 0 < (twoLevelSqrt t).im := by
  have hsq : 1 < t ^ 2 := by nlinarith [sq_abs t]
  rw [twoLevelSqrt_of_one_lt_sq hsq]
  simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  nlinarith [Real.sqrt_pos.mpr (sub_pos.mpr hsq)]

/-- The two-state quasi-Hermitian Hamiltonian matrix (`Eq. ta2`):
$H(t) = \begin{pmatrix} 1 & \sqrt{1 - t^2} \\ -\sqrt{1 - t^2} & 3 \end{pmatrix}$. -/
noncomputable def twoLevelH (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 1 (twoLevelSqrt t) (-twoLevelSqrt t) 3

/-- Definitional expansion of `twoLevelH`. -/
theorem twoLevelH_def (t : ℝ) :
    twoLevelH t = mat2 1 (twoLevelSqrt t) (-twoLevelSqrt t) 3 := by rfl

/-- Entrywise evaluation of `twoLevelH`. -/
@[simp, grind =]
theorem twoLevelH_apply (t : ℝ) (i j : Fin 2) :
    twoLevelH t i j = mat2 1 (twoLevelSqrt t) (-twoLevelSqrt t) 3 i j := by rfl

/-- Trace of `twoLevelH t`: $\mathrm{tr}(H(t)) = 4$. -/
@[simp] theorem twoLevelH_trace (t : ℝ) : (twoLevelH t).trace = 4 := by
  rw [twoLevelH_def, mat2_trace]; norm_num

/-- Determinant of `twoLevelH t`: $\det(H(t)) = 4 - t^2$. -/
@[simp] theorem twoLevelH_det (t : ℝ) : (twoLevelH t).det = 4 - (t : ℂ) ^ 2 := by
  rw [twoLevelH_def, mat2_det]
  have hsq := twoLevelSqrt_sq t
  linear_combination hsq

/-- Characteristic polynomial of `twoLevelH t`: $(X - (2 + t))(X - (2 - t))$. -/
theorem twoLevelH_charpoly (t : ℝ) :
    (twoLevelH t).charpoly = (X - C ((2 + t : ℝ) : ℂ)) * (X - C ((2 - t : ℝ) : ℂ)) := by
  rw [charpoly_fin_two (twoLevelH t), twoLevelH_trace, twoLevelH_det]
  push_cast
  simp only [map_sub, map_add, map_pow, map_ofNat]
  ring

/-- Right-eigenvector witness for `twoLevelH t` at eigenvalue $E_+(t) = 2 + t$. -/
theorem twoLevelH_exists_eigenvector_add (t : ℝ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ twoLevelH t *ᵥ v = ((2 + t : ℝ) : ℂ) • v := by
  by_cases ht : t = -1
  · refine ⟨vec2 1 0, vec2_ne_zero_of_left one_ne_zero, ?_⟩
    subst ht
    have hs : twoLevelSqrt (-1) = 0 := twoLevelSqrt_eq_zero_iff.mpr (by norm_num)
    rw [twoLevelH_def, hs, neg_zero, mat2_mulVec, vec2_smul, vec2_eq_iff]; push_cast; norm_num
  · refine ⟨vec2 (twoLevelSqrt t) (1 + (t : ℂ)), vec2_ne_zero_of_right ?_, ?_⟩
    · intro h0
      have h1 : (1 + t : ℝ) = 0 := by exact_mod_cast h0
      apply ht; linarith
    · rw [twoLevelH_def, mat2_mulVec, vec2_smul, vec2_eq_iff]
      have hsq := twoLevelSqrt_sq t
      push_cast; exact ⟨by ring, by linear_combination -hsq⟩

/-- Right-eigenvector witness for `twoLevelH t` at eigenvalue $E_-(t) = 2 - t$. -/
theorem twoLevelH_exists_eigenvector_sub (t : ℝ) :
    ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ twoLevelH t *ᵥ v = ((2 - t : ℝ) : ℂ) • v := by
  by_cases ht : t = 1
  · refine ⟨vec2 1 0, vec2_ne_zero_of_left one_ne_zero, ?_⟩
    subst ht
    have hs : twoLevelSqrt 1 = 0 := twoLevelSqrt_eq_zero_iff.mpr (by norm_num)
    rw [twoLevelH_def, hs, neg_zero, mat2_mulVec, vec2_smul, vec2_eq_iff]; push_cast; norm_num
  · refine ⟨vec2 (twoLevelSqrt t) (1 - (t : ℂ)), vec2_ne_zero_of_right ?_, ?_⟩
    · intro h0
      have h1 : (1 - t : ℝ) = 0 := by exact_mod_cast h0
      apply ht; linarith
    · rw [twoLevelH_def, mat2_mulVec, vec2_smul, vec2_eq_iff]
      have hsq := twoLevelSqrt_sq t
      push_cast; exact ⟨by ring, by linear_combination -hsq⟩

/-- For every $t \in \mathbb{R}$, $E_+(t) = 2 + t$ is an eigenvalue of `twoLevelH t`. -/
theorem twoLevelH_hasEigenvalue_add (t : ℝ) :
    Module.End.HasEigenvalue (twoLevelH t).toLin' ((2 + t : ℝ) : ℂ) := by
  obtain ⟨v, hv_ne, hv_eq⟩ := twoLevelH_exists_eigenvector_add t
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
  simpa [Matrix.toLin'_apply] using hv_eq

/-- For every $t \in \mathbb{R}$, $E_-(t) = 2 - t$ is an eigenvalue of `twoLevelH t`. -/
theorem twoLevelH_hasEigenvalue_sub (t : ℝ) :
    Module.End.HasEigenvalue (twoLevelH t).toLin' ((2 - t : ℝ) : ℂ) := by
  obtain ⟨v, hv_ne, hv_eq⟩ := twoLevelH_exists_eigenvector_sub t
  refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr ?_, hv_ne⟩
  simpa [Matrix.toLin'_apply] using hv_eq

/-- Complete eigenvalue characterization for `twoLevelH t`: the eigenvalues are precisely
$2 + t$ and $2 - t$. -/
theorem twoLevelH_hasEigenvalue_iff (t : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue (twoLevelH t).toLin' μ ↔
      μ = ((2 + t : ℝ) : ℂ) ∨ μ = ((2 - t : ℝ) : ℂ) := by
  constructor
  · intro hμ
    obtain ⟨v, hv⟩ := hμ.exists_hasEigenvector
    have hv_mul : twoLevelH t *ᵥ v = μ • v := by
      simpa [Matrix.toLin'_apply] using hv.apply_eq_smul
    have hzero : (Matrix.scalar (Fin 2) μ - twoLevelH t) *ᵥ v = 0 := by
      have hsc : Matrix.scalar (Fin 2) μ = μ • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext i j; by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
      rw [hsc, sub_mulVec, smul_mulVec, one_mulVec, hv_mul, sub_self]
    have hdet : (Matrix.scalar (Fin 2) μ - twoLevelH t).det = 0 :=
      Matrix.exists_mulVec_eq_zero_iff.mp ⟨v, hv.2, hzero⟩
    have hroot : (twoLevelH t).charpoly.IsRoot μ := by
      rw [Polynomial.IsRoot.def, Matrix.eval_charpoly]; exact hdet
    rw [twoLevelH_charpoly, Polynomial.IsRoot.def, eval_mul, eval_sub, eval_sub, eval_X,
      eval_C, eval_C, mul_eq_zero, sub_eq_zero, sub_eq_zero] at hroot
    exact hroot
  · rintro (rfl | rfl)
    · exact twoLevelH_hasEigenvalue_add t
    · exact twoLevelH_hasEigenvalue_sub t

/-- Hermiticity threshold for `twoLevelH t`: $H(t)$ is Hermitian iff $1 \le |t|$. -/
theorem isHermitian_twoLevelH_iff (t : ℝ) : (twoLevelH t).IsHermitian ↔ 1 ≤ |t| := by
  rw [IsHermitian, twoLevelH_def, mat2_conjTranspose, mat2_eq_iff]
  simp only [star_one, star_neg, true_and]
  constructor
  · rintro ⟨h01, _, _⟩
    by_contra hlt; rw [not_le] at hlt
    have hstar := star_twoLevelSqrt_of_abs_le_one hlt.le
    have heq : -twoLevelSqrt t = twoLevelSqrt t := by
      calc -twoLevelSqrt t = -star (twoLevelSqrt t) := by rw [hstar]
        _ = twoLevelSqrt t := h01
    have h1 : |t| = 1 := twoLevelSqrt_eq_zero_iff.mp (by linear_combination -heq / 2)
    linarith
  · intro ht
    have hstar : star (twoLevelSqrt t) = -twoLevelSqrt t := by
      rcases eq_or_lt_of_le ht with h1 | h1
      · rw [twoLevelSqrt_eq_zero_iff.mpr h1.symm, star_zero, neg_zero]
      · exact star_twoLevelSqrt_of_one_lt_abs h1
    exact ⟨by rw [hstar, neg_neg], hstar, by norm_num⟩

/-- The minimally anisotropic physical inner-product metric (`Eq. thema`):
$\Theta_0(t) = \begin{pmatrix} 1 & -\sqrt{1 - t^2} \\ -\sqrt{1 - t^2} & 1 \end{pmatrix}$. -/
noncomputable def twoLevelMetric0 (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  mat2 1 (-twoLevelSqrt t) (-twoLevelSqrt t) 1

/-- Definitional expansion of `twoLevelMetric0`. -/
theorem twoLevelMetric0_def (t : ℝ) :
    twoLevelMetric0 t = mat2 1 (-twoLevelSqrt t) (-twoLevelSqrt t) 1 := by rfl

/-- Entrywise evaluation of `twoLevelMetric0`. -/
@[simp, grind =]
theorem twoLevelMetric0_apply (t : ℝ) (i j : Fin 2) :
    twoLevelMetric0 t i j = mat2 1 (-twoLevelSqrt t) (-twoLevelSqrt t) 1 i j := by rfl

/-- Symmetry of `twoLevelMetric0 t` under transpose for all $t \in \mathbb{R}$. -/
@[simp] theorem twoLevelMetric0_transpose (t : ℝ) :
    (twoLevelMetric0 t)ᵀ = twoLevelMetric0 t := by rw [twoLevelMetric0_def, mat2_transpose]

/-- Global transpose intertwining $H(t)^{\mathsf{T}} \Theta_0(t) = \Theta_0(t) H(t)$ for all
$t \in \mathbb{R}$. -/
theorem twoLevelH_transpose_mul_twoLevelMetric0 (t : ℝ) :
    (twoLevelH t)ᵀ * twoLevelMetric0 t = twoLevelMetric0 t * twoLevelH t := by
  rw [twoLevelH_def, twoLevelMetric0_def, mat2_transpose, mat2_mul, mat2_mul, mat2_eq_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

/-- Trace of `twoLevelMetric0 t`: $\mathrm{tr}(\Theta_0(t)) = 2$. -/
@[simp] theorem twoLevelMetric0_trace (t : ℝ) : (twoLevelMetric0 t).trace = 2 := by
  rw [twoLevelMetric0_def, mat2_trace]; norm_num

/-- Determinant of `twoLevelMetric0 t`: $\det(\Theta_0(t)) = t^2$. -/
@[simp] theorem twoLevelMetric0_det (t : ℝ) : (twoLevelMetric0 t).det = (t : ℂ) ^ 2 := by
  rw [twoLevelMetric0_def, mat2_det]
  have hsq := twoLevelSqrt_sq t
  linear_combination -hsq

/-- Characteristic polynomial of `twoLevelMetric0 t`: $X^2 - 2X + t^2$. -/
theorem twoLevelMetric0_charpoly (t : ℝ) :
    (twoLevelMetric0 t).charpoly = X ^ 2 - C (2 : ℂ) * X + C ((t : ℂ) ^ 2) := by
  rw [charpoly_fin_two (twoLevelMetric0 t), twoLevelMetric0_trace, twoLevelMetric0_det]

/-- Complex factorization of `(twoLevelMetric0 t).charpoly` into
$(X - (1 + \sqrt{1 - t^2}))(X - (1 - \sqrt{1 - t^2}))$. -/
theorem twoLevelMetric0_charpoly_factor (t : ℝ) :
    (twoLevelMetric0 t).charpoly =
      (X - C (1 + twoLevelSqrt t)) * (X - C (1 - twoLevelSqrt t)) := by
  have hsq := twoLevelSqrt_sq t
  rw [twoLevelMetric0_charpoly, show (t : ℂ) ^ 2 = 1 - twoLevelSqrt t ^ 2 by
    linear_combination hsq]
  simp only [map_add, map_sub, map_pow, map_one, map_ofNat]
  ring

/-- Hermiticity criterion for `twoLevelMetric0 t`: $\Theta_0(t)$ is Hermitian iff $|t| \le 1$. -/
theorem isHermitian_twoLevelMetric0_iff (t : ℝ) :
    (twoLevelMetric0 t).IsHermitian ↔ |t| ≤ 1 := by
  rw [IsHermitian, twoLevelMetric0_def, mat2_conjTranspose, mat2_eq_iff]
  simp only [star_one, star_neg, true_and, and_true, neg_inj]
  constructor
  · rintro ⟨h, _⟩
    by_contra hlt; rw [not_le] at hlt
    have hstar := star_twoLevelSqrt_of_one_lt_abs hlt
    have heq : -twoLevelSqrt t = twoLevelSqrt t := hstar.symm.trans h
    have h1 : |t| = 1 := twoLevelSqrt_eq_zero_iff.mp (by linear_combination -heq / 2)
    linarith
  · intro ht; have hstar := star_twoLevelSqrt_of_abs_le_one ht; exact ⟨hstar, hstar⟩

/-- Conjugate-transpose intertwining characterization for `twoLevelH t` and `twoLevelMetric0 t`:
$H(t)^* \Theta_0(t) = \Theta_0(t) H(t)$ iff $|t| \le 1$. -/
theorem twoLevelMetric0_conjTranspose_mul_eq_iff (t : ℝ) :
    (twoLevelH t)ᴴ * twoLevelMetric0 t = twoLevelMetric0 t * twoLevelH t ↔ |t| ≤ 1 := by
  constructor
  · intro h
    by_contra hlt; rw [not_le] at hlt
    rw [((isHermitian_twoLevelH_iff t).mpr hlt.le).eq] at h
    have h00 := congrFun (congrFun h 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_two, twoLevelH_apply, twoLevelMetric0_apply,
      mat2_00, mat2_01, mat2_10, mul_one] at h00
    have hsq := twoLevelSqrt_sq t
    have ht2 : (t : ℂ) ^ 2 = 1 := by linear_combination hsq + h00 / 2
    have ht2r : t ^ 2 = 1 := by exact_mod_cast ht2
    nlinarith [sq_abs t]
  · intro ht
    have hH_eq : (twoLevelH t)ᴴ = (twoLevelH t)ᵀ := by
      rw [twoLevelH_def, mat2_conjTranspose, mat2_transpose, mat2_eq_iff]
      have hstar := star_twoLevelSqrt_of_abs_le_one ht
      exact ⟨star_one _, by rw [star_neg, hstar], hstar, by norm_num⟩
    rw [hH_eq]; exact twoLevelH_transpose_mul_twoLevelMetric0 t

/-- For $|t| \le 1$, the real quadratic $X^2 - 2X + t^2$ factors into real linear factors
with roots $1 \pm \sqrt{1 - t^2}$. -/
theorem twoLevelMetric0_real_charpoly_factor_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    (X ^ 2 - C (2 : ℝ) * X + C (t ^ 2) : ℝ[X]) =
      (X - C (1 + Real.sqrt (1 - t ^ 2))) * (X - C (1 - Real.sqrt (1 - t ^ 2))) := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hdisc : 0 ≤ (2 : ℝ) ^ 2 - 4 * t ^ 2 := by linarith
  have hsqrt : Real.sqrt ((2 : ℝ) ^ 2 - 4 * t ^ 2) = 2 * Real.sqrt (1 - t ^ 2) := by
    rw [show (2 : ℝ) ^ 2 - 4 * t ^ 2 = 2 ^ 2 * (1 - t ^ 2) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hf := quad_factor_of_disc_nonneg hdisc
  rw [hsqrt] at hf
  have hp : (2 + 2 * Real.sqrt (1 - t ^ 2)) / 2 = 1 + Real.sqrt (1 - t ^ 2) := by ring
  have hm : (2 - 2 * Real.sqrt (1 - t ^ 2)) / 2 = 1 - Real.sqrt (1 - t ^ 2) := by ring
  rwa [hp, hm] at hf

/-- For $|t| \le 1$, `(twoLevelMetric0 t).charpoly` factors into the real eigenvalues
$\theta_\pm = 1 \pm \sqrt{1 - t^2}$. -/
theorem twoLevelMetric0_charpoly_factor_of_abs_le_one {t : ℝ} (ht : |t| ≤ 1) :
    (twoLevelMetric0 t).charpoly =
      (X - C ((1 + Real.sqrt (1 - t ^ 2) : ℝ) : ℂ)) *
        (X - C ((1 - Real.sqrt (1 - t ^ 2) : ℝ) : ℂ)) := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  rw [twoLevelMetric0_charpoly_factor, twoLevelSqrt_of_sq_le_one hsq]; push_cast; rfl

/-- For $|t| > 1$, the real quadratic $X^2 - 2X + t^2$ has no real roots. -/
theorem twoLevelMetric0_no_real_root_of_one_lt_abs {t : ℝ} (ht : 1 < |t|) (r : ℝ) :
    ¬ (X ^ 2 - C (2 : ℝ) * X + C (t ^ 2)).IsRoot r :=
  quad_no_real_root_of_disc_neg (by nlinarith [sq_abs t]) r

/-- Reality of eigenvalues of `twoLevelMetric0 t` (`Section 3.1`): `(twoLevelMetric0 t).charpoly`
admits a real root iff $|t| \le 1$. -/
theorem twoLevelMetric0_exists_real_root_iff (t : ℝ) :
    (∃ r : ℝ, (twoLevelMetric0 t).charpoly.IsRoot (r : ℂ)) ↔ |t| ≤ 1 := by
  constructor
  · rintro ⟨r, hr⟩
    by_contra hlt; rw [not_le] at hlt
    apply twoLevelMetric0_no_real_root_of_one_lt_abs hlt r
    rw [Polynomial.IsRoot.def, twoLevelMetric0_charpoly] at hr
    rw [Polynomial.IsRoot.def]
    simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at hr ⊢
    exact Complex.ofReal_eq_zero.mp (by push_cast; exact hr)
  · intro ht
    refine ⟨1 + Real.sqrt (1 - t ^ 2), ?_⟩
    rw [twoLevelMetric0_charpoly_factor_of_abs_le_one ht, Polynomial.IsRoot.def, eval_mul,
      eval_sub, eval_X, eval_C, sub_self, zero_mul]

/-- Positive-definiteness domain of `twoLevelMetric0 t` (`Section 3.1`): $\Theta_0(t) > 0$ iff
$t \in [-1, 0) \cup (0, 1]$. -/
theorem posDef_twoLevelMetric0_iff (t : ℝ) :
    (twoLevelMetric0 t).PosDef ↔ |t| ≤ 1 ∧ t ≠ 0 := by
  constructor
  · intro hpos
    refine ⟨(isHermitian_twoLevelMetric0_iff t).mp hpos.isHermitian, ?_⟩
    intro ht0; subst ht0
    have hdot : star (vec2 (1 : ℂ) 1) ⬝ᵥ (twoLevelMetric0 0 *ᵥ vec2 1 1) = 0 := by
      rw [twoLevelMetric0_def, twoLevelSqrt_zero, mat2_mulVec]
      simp [dotProduct, Fin.sum_univ_two]
    have hlt := hpos.dotProduct_mulVec_pos (vec2_ne_zero_of_left (b := (1 : ℂ)) one_ne_zero)
    rw [hdot] at hlt; exact (lt_irrefl (0 : ℂ)) hlt
  · rintro ⟨ht, ht0⟩
    have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
    have hmat : twoLevelMetric0 t =
        mat2 ((1 : ℝ) : ℂ) ((-Real.sqrt (1 - t ^ 2) : ℝ) : ℂ)
          ((-Real.sqrt (1 - t ^ 2) : ℝ) : ℂ) ((1 : ℝ) : ℂ) := by
      rw [twoLevelMetric0_def, twoLevelSqrt_of_sq_le_one hsq]; push_cast; rfl
    rw [hmat]
    refine posDef_mat2_real_of_pos one_pos ?_
    rw [neg_sq, Real.sq_sqrt (sub_nonneg.mpr hsq)]
    have ht2_pos : 0 < t ^ 2 := sq_pos_iff.mpr ht0
    linarith

/-- Quasi-Hermiticity of `twoLevelH t` with respect to `twoLevelMetric0 t`:
`H(t).IsQuasiHermitianWith (Θ₀(t))` iff $t \in [-1, 0) \cup (0, 1]$. -/
theorem isQuasiHermitianWith_twoLevelH_twoLevelMetric0_iff (t : ℝ) :
    (twoLevelH t).IsQuasiHermitianWith (twoLevelMetric0 t) ↔ |t| ≤ 1 ∧ t ≠ 0 := by
  rw [Matrix.isQuasiHermitianWith_iff_posDef_and_conjTranspose_mul_eq,
    posDef_twoLevelMetric0_iff, twoLevelMetric0_conjTranspose_mul_eq_iff]
  exact ⟨fun ⟨h, _⟩ ↦ h, fun h ↦ ⟨h, h.1⟩⟩

/-- Exceptional-point characterization (`Section 3.2`): `twoLevelH t` is an exceptional point iff
$t = 0$. -/
theorem isExceptionalPoint2_twoLevelH_iff (t : ℝ) :
    (twoLevelH t).IsExceptionalPoint2 ↔ t = 0 := by
  rw [Matrix.isExceptionalPoint2_iff_trace_sq_eq_four_mul_det (by norm_num : (2 : ℂ) ≠ 0)]
  have hnotscal : ¬ ∃ c : ℂ, twoLevelH t = Matrix.scalar (Fin 2) c := by
    rintro ⟨c, hc⟩
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    simp [Matrix.scalar_apply] at h00 h11
    norm_num [← h00] at h11
  rw [twoLevelH_trace, twoLevelH_det]
  refine ⟨fun ⟨heq, _⟩ ↦ ?_, fun ht0 ↦ ⟨?_, hnotscal⟩⟩
  · have ht2 : (t : ℂ) ^ 2 = 0 := by linear_combination heq / 4
    exact Complex.ofReal_eq_zero.mp (sq_eq_zero_iff.mp ht2)
  · subst ht0; norm_num

/-- Non-diagonal canonical Jordan representation (`Section 3.2`): at $t = 0$, $H(0)$ is similar
to the $2 \times 2$ upper-triangular Jordan block $J_2(2)$. -/
theorem twoLevelH_zero_jordan_similarity :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ,
      IsUnit P ∧ P⁻¹ * twoLevelH 0 * P = Matrix.jordanBlock (2 : ℂ) 2 := by
  let P : Matrix (Fin 2) (Fin 2) ℂ := mat2 1 0 1 1
  have hdet : IsUnit P.det := by rw [mat2_det]; norm_num
  have hmul : twoLevelH 0 * P = P * Matrix.jordanBlock (2 : ℂ) 2 := by
    have hJ : Matrix.jordanBlock (2 : ℂ) 2 = mat2 2 1 0 2 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.jordanBlock_apply]
    rw [twoLevelH_def, twoLevelSqrt_zero, hJ]; simp only [P, mat2_mul]; norm_num
  refine ⟨P, (Matrix.isUnit_iff_isUnit_det P).mpr hdet, ?_⟩
  rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]

/-- Diagonalization away from the exceptional point (`Eq. Diana`): for every $t \neq 0$, $H(t)$
is similar to $\mathrm{diag}(2 + t, 2 - t)$. -/
theorem twoLevelH_diagonalization {t : ℝ} (ht : t ≠ 0) :
    ∃ P : Matrix (Fin 2) (Fin 2) ℂ, IsUnit P ∧
      P⁻¹ * twoLevelH t * P = Matrix.diagonal (vec2 ((2 + t : ℝ) : ℂ) ((2 - t : ℝ) : ℂ)) := by
  by_cases ht1 : t = 1
  · subst ht1
    let P : Matrix (Fin 2) (Fin 2) ℂ := mat2 0 1 1 0
    have hdet : IsUnit P.det := by rw [mat2_det]; norm_num
    have hmul : twoLevelH 1 * P =
        P * Matrix.diagonal (vec2 ((2 + (1 : ℝ) : ℝ) : ℂ) ((2 - (1 : ℝ) : ℝ) : ℂ)) := by
      have hs : twoLevelSqrt 1 = 0 := twoLevelSqrt_eq_zero_iff.mpr (by norm_num)
      rw [twoLevelH_def, hs, neg_zero, diagonal_vec2]; simp only [P, mat2_mul]; norm_num
    refine ⟨P, (Matrix.isUnit_iff_isUnit_det P).mpr hdet, ?_⟩
    rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdet, Matrix.one_mul]
  · by_cases htm1 : t = -1
    · subst htm1; refine ⟨1, isUnit_one, ?_⟩
      have hs : twoLevelSqrt (-1) = 0 := twoLevelSqrt_eq_zero_iff.mpr (by norm_num)
      rw [inv_one, Matrix.one_mul, Matrix.mul_one, twoLevelH_def, hs, neg_zero, diagonal_vec2]
      norm_num
    · let s : ℂ := twoLevelSqrt t
      let P : Matrix (Fin 2) (Fin 2) ℂ := mat2 s s (1 + (t : ℂ)) (1 - (t : ℂ))
      have hs_ne : s ≠ 0 := by
        intro h0
        rcases (abs_eq zero_le_one).mp (twoLevelSqrt_eq_zero_iff.mp h0) with rfl | rfl
        · exact ht1 rfl
        · exact htm1 rfl
      have hdet_ne : P.det ≠ 0 := by
        rw [show P.det = -2 * (t : ℂ) * s by rw [mat2_det]; ring]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr ht)) hs_ne
      have hdet : IsUnit P.det := hdet_ne.isUnit
      have hmul : twoLevelH t * P =
          P * Matrix.diagonal (vec2 ((2 + t : ℝ) : ℂ) ((2 - t : ℝ) : ℂ)) := by
        rw [twoLevelH_def, diagonal_vec2, mat2_mul, mat2_mul, mat2_eq_iff]
        have hsq := twoLevelSqrt_sq t
        push_cast; refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [s]; ring
        · simp only [s]; ring
        · simp only [s]; linear_combination -hsq
        · simp only [s]; linear_combination -hsq
      refine ⟨P, (Matrix.isUnit_iff_isUnit_det P).mpr hdet, ?_⟩
      rw [Matrix.mul_assoc, hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul P hdet,
        Matrix.one_mul]

/-- At the exceptional point $t = 0$, $H(0)$ fails to be quasi-Hermitian for any
positive-definite metric (`Section 3.2`). -/
theorem not_isQuasiHermitian_twoLevelH_zero : ¬ (twoLevelH 0).IsQuasiHermitian := fun h ↦
  h.not_isExceptionalPoint2_complex ((isExceptionalPoint2_twoLevelH_iff 0).mpr rfl)

/-- Complete quasi-Hermiticity characterization for `twoLevelH t`: $H(t)$ admits a
positive-definite metric iff $t \neq 0$ (via `twoLevelMetric0 t` for $0 < |t| \le 1$ and the
identity metric $1$ for $|t| \ge 1$). -/
theorem isQuasiHermitian_twoLevelH_iff (t : ℝ) : (twoLevelH t).IsQuasiHermitian ↔ t ≠ 0 := by
  constructor
  · intro h h0; subst h0; exact not_isQuasiHermitian_twoLevelH_zero h
  · intro ht
    rcases le_total |t| 1 with hle | hge
    · exact ((isQuasiHermitianWith_twoLevelH_twoLevelMetric0_iff t).mpr
        ⟨hle, ht⟩).isQuasiHermitian
    · exact ((isHermitian_twoLevelH_iff t).mpr hge).isQuasiHermitianWith_one.isQuasiHermitian

/-- Classification of all eligible physical inner-product metrics for `twoLevelH t` on
$[-1, 0) \cup (0, 1]$ (`Section 3.1`): every positive-definite $\Theta$ making `twoLevelH t`
quasi-Hermitian has the form $u\,\Theta_0(t) + v\,\mathrm{diag}(1, -1)$ with $u > 0$ and
$v^2 < t^2 u^2$. -/
theorem twoLevel_eligible_metric_eq {t : ℝ} (ht1 : |t| ≤ 1)
    {Θ : Matrix (Fin 2) (Fin 2) ℂ} (hΘ : (twoLevelH t).IsQuasiHermitianWith Θ) :
    ∃ u v : ℝ, 0 < u ∧ v ^ 2 < t ^ 2 * u ^ 2 ∧
      Θ = (u : ℂ) • twoLevelMetric0 t + (v : ℂ) • mat2 1 0 0 (-1) := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hs : twoLevelSqrt t = (Real.sqrt (1 - t ^ 2) : ℂ) := twoLevelSqrt_of_sq_le_one hsq
  let s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsq)
  have hHerm : Θ.IsHermitian := hΘ.posDef_metric.isHermitian
  have h00_im : (Θ 0 0).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using congrFun (congrFun hHerm.eq 0) 0)
  have h11_im : (Θ 1 1).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa [Complex.star_def] using congrFun (congrFun hHerm.eq 1) 1)
  let a : ℝ := (Θ 0 0).re
  let d : ℝ := (Θ 1 1).re
  have haC : Θ 0 0 = (a : ℂ) := Complex.ext rfl h00_im
  have hdC : Θ 1 1 = (d : ℂ) := Complex.ext rfl h11_im
  have hint := hΘ.conjTranspose_mul_eq
  have hH_conj : (twoLevelH t)ᴴ = mat2 1 (-(s : ℂ)) (s : ℂ) 3 := by
    rw [twoLevelH_def, hs, mat2_conjTranspose]
    simp; rfl
  have h01 := congrFun (congrFun hint 0) 1
  rw [hH_conj, twoLevelH_def, hs] at h01
  simp only [Matrix.mul_apply, Fin.sum_univ_two, mat2_00, mat2_01, mat2_11,
    one_mul, haC, hdC] at h01
  have hb : Θ 0 1 = (-(((a + d) / 2 * s : ℝ) : ℂ)) := by
    have h01' : 2 * Θ 0 1 = -(((a + d) * s : ℝ) : ℂ) := by
      push_cast; linear_combination -h01
    have := congrArg (· / 2) h01'
    push_cast at this ⊢; linear_combination this
  have hb10 : Θ 1 0 = (-(((a + d) / 2 * s : ℝ) : ℂ)) := by
    have h10 := congrFun (congrFun hHerm.eq 1) 0
    rw [Matrix.conjTranspose_apply, hb] at h10
    simpa [Complex.star_def] using h10.symm
  let u : ℝ := (a + d) / 2
  let v : ℝ := (a - d) / 2
  have ha_pos : 0 < a := by
    have hpos := hΘ.posDef_metric.dotProduct_mulVec_pos
      (vec2_ne_zero_of_left (b := (0 : ℂ)) one_ne_zero)
    have hval : star (vec2 (1 : ℂ) 0) ⬝ᵥ (Θ *ᵥ vec2 1 0) = (a : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, haC]
    rw [hval, RCLike.lt_iff_re_im] at hpos
    simpa using hpos.1
  have hd_pos : 0 < d := by
    have hpos := hΘ.posDef_metric.dotProduct_mulVec_pos
      (vec2_ne_zero_of_right (a := (0 : ℂ)) one_ne_zero)
    have hval : star (vec2 (0 : ℂ) 1) ⬝ᵥ (Θ *ᵥ vec2 0 1) = (d : ℂ) := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, hdC]
    rw [hval, RCLike.lt_iff_re_im] at hpos
    simpa using hpos.1
  have hu_pos : 0 < u := by dsimp [u]; linarith
  have hΘ_eq : Θ = (u : ℂ) • twoLevelMetric0 t + (v : ℂ) • mat2 1 0 0 (-1) := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [twoLevelMetric0_def, hs, haC, hdC, hb, hb10, u, v, s] <;> ring
  have hdet_pos : 0 < t ^ 2 * u ^ 2 - v ^ 2 := by
    let x : Fin 2 → ℂ := vec2 ((u * s : ℝ) : ℂ) (a : ℂ)
    have hx : x ≠ 0 := vec2_ne_zero_of_right (Complex.ofReal_ne_zero.mpr ha_pos.ne')
    have hpos := hΘ.posDef_metric.dotProduct_mulVec_pos hx
    have hval : star x ⬝ᵥ (Θ *ᵥ x) = ((a * (t ^ 2 * u ^ 2 - v ^ 2) : ℝ) : ℂ) := by
      rw [hΘ_eq, twoLevelMetric0_def, hs, mat2_smul, mat2_smul, mat2_add]
      simp only [x, dotProduct, Matrix.mulVec, Fin.sum_univ_two, vec2_zero, vec2_one,
        Pi.star_apply, Complex.star_def, Complex.conj_ofReal, mat2_00, mat2_01, mat2_10, mat2_11]
      have hsC : (s : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast hs_sq
      have ha_eq : (a : ℂ) = (u : ℂ) + (v : ℂ) := by dsimp [u, v]; push_cast; ring
      push_cast; rw [ha_eq]
      linear_combination -((u : ℂ) + (v : ℂ)) * (u : ℂ) ^ 2 * hsC
    rw [hval, RCLike.lt_iff_re_im] at hpos
    simp only [map_zero, RCLike.re_to_complex, Complex.ofReal_re] at hpos
    nlinarith [ha_pos]
  exact ⟨u, v, hu_pos, by linarith, hΘ_eq⟩

/-- Minimal-anisotropy theorem (`Section 3.1`, Krejčiřík–Lotoreichik–Znojil uniqueness):
among all positive-definite metrics $\Theta$ making `twoLevelH t` ($0 < |t| \le 1$) quasi-Hermitian,
with ordered eigenvalues $0 < \mu_1 \le \mu_2$, the spectral condition number $\mu_2 / \mu_1$ is
bounded below by $\frac{1 + \sqrt{1 - t^2}}{1 - \sqrt{1 - t^2}}$, with equality if and only if
$\Theta = c\,\Theta_0(t)$ for some $c > 0$. Moreover, `twoLevelMetric0 t` achieves this bound. -/
theorem twoLevelMetric0_minimal_anisotropy {t : ℝ} (ht1 : |t| ≤ 1) (ht0 : t ≠ 0) :
    (∀ {Θ : Matrix (Fin 2) (Fin 2) ℂ}, (twoLevelH t).IsQuasiHermitianWith Θ →
      ∀ {μ₁ μ₂ : ℝ}, 0 < μ₁ → μ₁ ≤ μ₂ →
        Θ.charpoly = (X - C (μ₁ : ℂ)) * (X - C (μ₂ : ℂ)) →
        (1 + Real.sqrt (1 - t ^ 2)) / (1 - Real.sqrt (1 - t ^ 2)) ≤ μ₂ / μ₁ ∧
          (μ₂ / μ₁ = (1 + Real.sqrt (1 - t ^ 2)) / (1 - Real.sqrt (1 - t ^ 2)) ↔
            ∃ c : ℝ, 0 < c ∧ Θ = (c : ℂ) • twoLevelMetric0 t)) ∧
      (0 < 1 - Real.sqrt (1 - t ^ 2) ∧
        1 - Real.sqrt (1 - t ^ 2) ≤ 1 + Real.sqrt (1 - t ^ 2) ∧
        (twoLevelMetric0 t).charpoly =
          (X - C ((1 - Real.sqrt (1 - t ^ 2) : ℝ) : ℂ)) *
            (X - C ((1 + Real.sqrt (1 - t ^ 2) : ℝ) : ℂ))) := by
  have hsq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have ht2_pos : 0 < t ^ 2 := sq_pos_iff.mpr ht0
  let s : ℝ := Real.sqrt (1 - t ^ 2)
  have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - t ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hsq)
  have hs_lt : s < 1 := by nlinarith [hs_nn, hs_sq, ht2_pos]
  have h1ms_pos : 0 < 1 - s := by linarith
  let R₀ : ℝ := (1 + s) / (1 - s)
  have hR₀_ge : 1 ≤ R₀ := by rw [le_div_iff₀ h1ms_pos]; linarith
  have hR₀_sym : R₀ + 1 / R₀ + 2 = 4 / t ^ 2 := by
    have h1ps_ne : 1 + s ≠ 0 := by linarith
    have h1ms_ne : 1 - s ≠ 0 := h1ms_pos.ne'
    have h_id : (1 + s) / (1 - s) + 1 / ((1 + s) / (1 - s)) + 2 = 4 / (1 - s ^ 2) := by
      have h1ms2_ne : 1 - s ^ 2 ≠ 0 := by nlinarith [hs_sq, ht2_pos]
      field_simp [h1ms_ne, h1ps_ne, h1ms2_ne]; ring
    dsimp [R₀]; rw [h_id, hs_sq, sub_sub_cancel]
  refine ⟨?_, h1ms_pos, by linarith, ?_⟩
  · intro Θ hΘ μ₁ μ₂ hμ₁ hμ₁₂ hcp
    obtain ⟨u, v, hu_pos, hv_lt, hΘ_eq⟩ := twoLevel_eligible_metric_eq ht1 hΘ
    have htrC : Θ.trace = ((2 * u : ℝ) : ℂ) := by
      rw [hΘ_eq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, twoLevelMetric0_trace,
        mat2_trace]
      push_cast; ring
    have hdetC : Θ.det = ((t ^ 2 * u ^ 2 - v ^ 2 : ℝ) : ℂ) := by
      have hs' : twoLevelSqrt t = (s : ℂ) := twoLevelSqrt_of_sq_le_one hsq
      have hsC : (s : ℂ) ^ 2 = 1 - (t : ℂ) ^ 2 := by exact_mod_cast hs_sq
      rw [hΘ_eq, twoLevelMetric0_def, hs', mat2_smul, mat2_smul, mat2_add, mat2_det]
      push_cast; linear_combination -(u : ℂ) ^ 2 * hsC
    have heq_cp : X ^ 2 - C Θ.trace * X + C Θ.det =
        (X - C (μ₁ : ℂ)) * (X - C (μ₂ : ℂ)) :=
      (charpoly_fin_two Θ).symm.trans hcp
    have hdet_eq : μ₁ * μ₂ = t ^ 2 * u ^ 2 - v ^ 2 := by
      have h0 := congrArg (fun p : ℂ[X] ↦ p.eval 0) heq_cp
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at h0
      rw [hdetC] at h0
      exact (Complex.ofReal_injective (by simpa using h0)).symm
    have htr_eq : μ₁ + μ₂ = 2 * u := by
      have h1 := congrArg (fun p : ℂ[X] ↦ p.eval 1) heq_cp
      simp only [eval_add, eval_sub, eval_pow, eval_X, eval_mul, eval_C] at h1
      rw [htrC, hdetC] at h1
      have h1C : ((1 - 2 * u + (t ^ 2 * u ^ 2 - v ^ 2) : ℝ) : ℂ) =
          (((1 - μ₁) * (1 - μ₂) : ℝ) : ℂ) := by
        push_cast at h1 ⊢; linear_combination h1
      have h1r := Complex.ofReal_injective h1C
      linarith [hdet_eq]
    have hdet_pos : 0 < t ^ 2 * u ^ 2 - v ^ 2 := by linarith
    let R : ℝ := μ₂ / μ₁
    have hR_ge : 1 ≤ R := (one_le_div hμ₁).mpr hμ₁₂
    have hR_sym : R + 1 / R + 2 = (2 * u) ^ 2 / (t ^ 2 * u ^ 2 - v ^ 2) := by
      have hμ₁_ne : μ₁ ≠ 0 := hμ₁.ne'
      have hμ₂_ne : μ₂ ≠ 0 := (lt_of_lt_of_le hμ₁ hμ₁₂).ne'
      dsimp [R]; rw [← htr_eq, ← hdet_eq]; field_simp [hμ₁_ne, hμ₂_ne]; ring
    have hdiff_sym : (R + 1 / R + 2) - (R₀ + 1 / R₀ + 2) =
        4 * v ^ 2 / (t ^ 2 * (t ^ 2 * u ^ 2 - v ^ 2)) := by
      rw [hR_sym, hR₀_sym]
      have ht2_ne : t ^ 2 ≠ 0 := ht2_pos.ne'
      have hdet_ne : t ^ 2 * u ^ 2 - v ^ 2 ≠ 0 := hdet_pos.ne'
      rw [div_sub_div _ _ hdet_ne ht2_ne, div_eq_div_iff (mul_ne_zero hdet_ne ht2_ne)
        (mul_ne_zero ht2_ne hdet_ne)]
      ring
    have hprod_eq : (R - R₀) * (R * R₀ - 1) =
        R * R₀ * (4 * v ^ 2 / (t ^ 2 * (t ^ 2 * u ^ 2 - v ^ 2))) := by
      rw [← hdiff_sym]
      have hR_ne : R ≠ 0 := (zero_lt_one.trans_le hR_ge).ne'
      have hR₀_ne : R₀ ≠ 0 := (zero_lt_one.trans_le hR₀_ge).ne'
      field_simp [hR_ne, hR₀_ne]; ring
    have hRR₀_pos : 0 < R * R₀ :=
      mul_pos (zero_lt_one.trans_le hR_ge) (zero_lt_one.trans_le hR₀_ge)
    have hnonneg : 0 ≤ (R - R₀) * (R * R₀ - 1) := by
      rw [hprod_eq]
      exact mul_nonneg hRR₀_pos.le (div_nonneg (mul_nonneg (by norm_num) (sq_nonneg v))
        (mul_pos ht2_pos hdet_pos).le)
    have hR_ge_R₀ : R₀ ≤ R := by
      rcases eq_or_lt_of_le hR₀_ge with hR₀1 | hR₀_gt
      · rw [← hR₀1]; exact hR_ge
      · have hfac : 0 < R * R₀ - 1 := by nlinarith [hR_ge, hR₀_gt]
        by_contra hlt; rw [not_le] at hlt
        linarith [mul_neg_of_neg_of_pos (sub_neg.mpr hlt) hfac]
    refine ⟨hR_ge_R₀, ?_⟩
    constructor
    · intro hReq
      change R = R₀ at hReq
      have hv0 : v = 0 := by
        have hzero : R * R₀ * (4 * v ^ 2 / (t ^ 2 * (t ^ 2 * u ^ 2 - v ^ 2))) = 0 := by
          rw [← hprod_eq, hReq, sub_self, zero_mul]
        rcases mul_eq_zero.mp hzero with h0 | h0
        · exact absurd h0 hRR₀_pos.ne'
        · have hnum : 4 * v ^ 2 = 0 :=
            (div_eq_zero_iff.mp h0).resolve_right (mul_pos ht2_pos hdet_pos).ne'
          exact sq_eq_zero_iff.mp (by linarith)
      refine ⟨u, hu_pos, ?_⟩
      rw [hΘ_eq, hv0, Complex.ofReal_zero, zero_smul, add_zero]
    · rintro ⟨c, hc_pos, rfl⟩
      have htr_c : ((c : ℂ) • twoLevelMetric0 t).trace = ((2 * c : ℝ) : ℂ) := by
        rw [Matrix.trace_smul, twoLevelMetric0_trace]; push_cast; ring
      have hdet_c : ((c : ℂ) • twoLevelMetric0 t).det = ((c ^ 2 * t ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.det_smul, Fintype.card_fin, twoLevelMetric0_det]; push_cast; ring
      have hc_eq_u : c = u := by
        have htr_cu : ((2 * c : ℝ) : ℂ) = ((2 * u : ℝ) : ℂ) := htr_c.symm.trans htrC
        linarith [Complex.ofReal_injective htr_cu]
      have hv_zero : v = 0 := by
        have hdet_cu : ((c ^ 2 * t ^ 2 : ℝ) : ℂ) = ((t ^ 2 * u ^ 2 - v ^ 2 : ℝ) : ℂ) :=
          hdet_c.symm.trans hdetC
        have hdet_r := Complex.ofReal_injective hdet_cu
        rw [hc_eq_u] at hdet_r
        exact sq_eq_zero_iff.mp (by linarith)
      have hzero : (R - R₀) * (R * R₀ - 1) = 0 := by
        rw [hprod_eq, hv_zero]; simp
      change R = R₀
      rcases mul_eq_zero.mp hzero with h1 | h2
      · exact sub_eq_zero.mp h1
      · have hR1 : R = 1 := by nlinarith [hR_ge, hR₀_ge]
        have hR₀1 : R₀ = 1 := by nlinarith [hR_ge, hR₀_ge]
        rw [hR1, hR₀1]
  · rw [twoLevelMetric0_charpoly_factor_of_abs_le_one ht1, mul_comm]

end Section3

end Papers.arxiv_2408_02491
