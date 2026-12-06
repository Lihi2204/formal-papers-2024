module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Prosper Kaggwa, "Perrin
   numbers that are palindromic concatenations of two repdigits", arXiv:2408.10712,
   https://arxiv.org/abs/2408.10712, DOI: https://doi.org/10.5281/zenodo.13886753. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.FieldTheory.Minpoly.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Real.Irrational
public import PaperLib.NumberTheory.Analytic.FareyArcs.Defs
public import Mathlib.NumberTheory.DiophantineApproximation.Basic
public import Papers.arxiv_2408_10712.Defs

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Analysis.Complex.Norm
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.PowerBasis
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.FieldTheory.Minpoly.Primitive
import TauCeti.NumberTheory.Height.Absolute
import TauCeti.NumberTheory.Height.MahlerMeasure

/-!
# Algebraic, Analytic, and Diophantine Preliminaries for `arXiv:2408.10712`

Establishes properties of the plastic constant $\alpha$, the complex conjugate roots $\beta$ and
$\gamma$ of $X^3 - X - 1$, the Binet formula and error bound for the Perrin sequence, growth and
digit-length bounds, algebraic number theory for $\mathbb{Q}(\alpha)$ including its degree,
logarithmic height, Galois embedding into $\mathbb{C}$, and irrationality of nonzero powers of
$\alpha$, as well as explicit witnesses for two minor errata in the source text.
-/

namespace Papers.arxiv_2408_10712

open Polynomial

public section

/-! ### 1. Properties of the Plastic Constant -/

/-- The plastic constant satisfies $\alpha^3 = \alpha + 1$. -/
theorem plasticAlpha_cube_eq : plasticAlpha ^ 3 = plasticAlpha + 1 := by
  have hsq : 12 * Real.sqrt 69 < 108 := by
    have h69 : Real.sqrt 69 < 9 := by
      rw [Real.sqrt_lt' (by norm_num)]
      norm_num
    linarith
  have hpos1 : (0 : ℝ) < 108 + 12 * Real.sqrt 69 := by positivity
  have hpos2 : (0 : ℝ) < 108 - 12 * Real.sqrt 69 := by linarith
  set a : ℝ := (108 + 12 * Real.sqrt 69 : ℝ) ^ ((1 : ℝ) / 3)
  set b : ℝ := (108 - 12 * Real.sqrt 69 : ℝ) ^ ((1 : ℝ) / 3)
  have ha3 : a ^ 3 = 108 + 12 * Real.sqrt 69 := by
    rw [← Real.rpow_natCast a 3, ← Real.rpow_mul hpos1.le]
    norm_num
  have hb3 : b ^ 3 = 108 - 12 * Real.sqrt 69 := by
    rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hpos2.le]
    norm_num
  have hab : a * b = 12 := by
    have hmul : (108 + 12 * Real.sqrt 69) * (108 - 12 * Real.sqrt 69) = (12 : ℝ) ^ 3 := by
      have h69sq : Real.sqrt 69 ^ 2 = 69 := Real.sq_sqrt (by norm_num)
      nlinarith
    rw [← Real.mul_rpow hpos1.le hpos2.le, hmul, ← Real.rpow_natCast (12 : ℝ) 3,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12)]
    norm_num
  rw [plasticAlpha_def]
  change ((a + b) / 6) ^ 3 = (a + b) / 6 + 1
  calc
    ((a + b) / 6) ^ 3 = (a ^ 3 + b ^ 3 + 3 * (a * b) * (a + b)) / 216 := by ring
    _ = ((108 + 12 * Real.sqrt 69) + (108 - 12 * Real.sqrt 69) + 3 * 12 * (a + b)) / 216 := by
      rw [ha3, hb3, hab]
    _ = (a + b) / 6 + 1 := by ring

private theorem cubic_neg_of_le_one {x : ℝ} (hx : x ≤ 1) : x ^ 3 - x - 1 < 0 := by
  by_cases h : x < -1
  · nlinarith [sq_nonneg x]
  · push Not at h
    have h1 : 0 ≤ 1 - x := by linarith
    have h2 : 1 - x ≤ 2 := by linarith
    have h3 : -(1 / 4 : ℝ) ≤ x ^ 2 + x := by nlinarith [sq_nonneg (x + 1 / 2)]
    have h4 : (1 - x) * (x ^ 2 + x) ≥ (1 - x) * (-(1 / 4 : ℝ)) := by nlinarith
    have h5 : (1 - x) * (-(1 / 4 : ℝ)) ≥ -(1 / 2 : ℝ) := by linarith
    nlinarith

private theorem cubic_strictMono_on_ge_one {x y : ℝ} (hx : 1 ≤ x) (hxy : x < y) :
    x ^ 3 - x - 1 < y ^ 3 - y - 1 := by
  have hfac : (y ^ 3 - y - 1) - (x ^ 3 - x - 1) = (y - x) * (y ^ 2 + y * x + x ^ 2 - 1) := by
    ring
  have hpos : 0 < y ^ 2 + y * x + x ^ 2 - 1 := by nlinarith
  nlinarith

/-- The plastic constant satisfies $1 < \alpha$. -/
theorem one_lt_plasticAlpha : 1 < plasticAlpha := by
  by_contra h
  push Not at h
  have hlt := cubic_neg_of_le_one h
  linarith [plasticAlpha_cube_eq]

/-- The plastic constant is positive. -/
theorem plasticAlpha_pos : 0 < plasticAlpha := by
  linarith [one_lt_plasticAlpha]

/-- The plastic constant is the unique real root of $X^3 - X - 1$. -/
theorem plasticAlpha_unique_real_root {x : ℝ} (hx : x ^ 3 - x - 1 = 0) : x = plasticAlpha := by
  have hx1 : 1 < x := by
    by_contra h
    push Not at h
    linarith [cubic_neg_of_le_one h]
  have ha0 : plasticAlpha ^ 3 - plasticAlpha - 1 = 0 := by linarith [plasticAlpha_cube_eq]
  rcases lt_trichotomy x plasticAlpha with hlt | heq | hgt
  · linarith [cubic_strictMono_on_ge_one hx1.le hlt]
  · exact heq
  · linarith [cubic_strictMono_on_ge_one one_lt_plasticAlpha.le hgt]

private theorem plasticAlpha_gt_1324 : (1.324 : ℝ) < plasticAlpha := by
  by_contra h
  push Not at h
  have ha0 : plasticAlpha ^ 3 - plasticAlpha - 1 = 0 := by linarith [plasticAlpha_cube_eq]
  rcases lt_or_eq_of_le h with hlt | heq
  · have hmono := cubic_strictMono_on_ge_one one_lt_plasticAlpha.le hlt
    norm_num at hmono
    linarith
  · rw [heq] at ha0
    norm_num at ha0

/-- Lower numerical bound $1.32 < \alpha$. -/
theorem plasticAlpha_gt_132 : (1.32 : ℝ) < plasticAlpha := by
  linarith [plasticAlpha_gt_1324]

/-- Upper numerical bound $\alpha < 1.33$. -/
theorem plasticAlpha_lt_133 : plasticAlpha < 1.33 := by
  by_contra h
  push Not at h
  have ha0 : plasticAlpha ^ 3 - plasticAlpha - 1 = 0 := by linarith [plasticAlpha_cube_eq]
  rcases lt_or_eq_of_le h with hlt | heq
  · have hmono := cubic_strictMono_on_ge_one (by norm_num : (1 : ℝ) ≤ 1.33) hlt
    norm_num at hmono
    linarith
  · rw [← heq] at ha0
    norm_num at ha0

/-- The plastic constant is a root of the Perrin characteristic polynomial. -/
theorem aeval_plasticAlpha_perrinCharPoly :
    Polynomial.aeval plasticAlpha perrinCharPoly = 0 := by
  rw [perrinCharPoly_def]
  simp only [map_sub, map_pow, map_one, aeval_X]
  linarith [plasticAlpha_cube_eq]

/-! ### 2. Complex Roots and Binet Formula -/

private theorem three_mul_plasticAlpha_sq_sub_four_pos :
    (0 : ℝ) < 3 * plasticAlpha ^ 2 - 4 := by
  nlinarith [plasticAlpha_gt_132]

/-- The sum of the two complex conjugate roots is $\beta + \gamma = -\alpha$. -/
theorem plasticBeta_add_plasticGamma : plasticBeta + plasticGamma = -(plasticAlpha : ℂ) := by
  rw [plasticGamma_def, plasticBeta_def]
  apply Complex.ext
  · simp
    ring
  · simp

/-- The product of the two complex conjugate roots is $\beta \gamma = \alpha^2 - 1$. -/
theorem plasticBeta_mul_plasticGamma :
    plasticBeta * plasticGamma = ((plasticAlpha ^ 2 - 1 : ℝ) : ℂ) := by
  have hsq : Real.sqrt (3 * plasticAlpha ^ 2 - 4) ^ 2 = 3 * plasticAlpha ^ 2 - 4 :=
    Real.sq_sqrt three_mul_plasticAlpha_sq_sub_four_pos.le
  rw [plasticGamma_def, plasticBeta_def]
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re]
    nlinarith
  · simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_im]
    ring

/-- The complex root $\beta$ satisfies $\beta^3 = \beta + 1$. -/
theorem plasticBeta_cube_eq : plasticBeta ^ 3 = plasticBeta + 1 := by
  have hquad : plasticBeta ^ 2 + (plasticAlpha : ℂ) * plasticBeta +
      ((plasticAlpha ^ 2 - 1 : ℝ) : ℂ) = 0 := by
    have hsum := plasticBeta_add_plasticGamma
    have hmul := plasticBeta_mul_plasticGamma
    linear_combination plasticBeta * hsum - hmul
  have halpha : (plasticAlpha : ℂ) ^ 3 - (plasticAlpha : ℂ) - 1 = 0 := by
    exact_mod_cast show plasticAlpha ^ 3 - plasticAlpha - 1 = 0 by linarith [plasticAlpha_cube_eq]
  have hid : plasticBeta ^ 3 - plasticBeta - 1 =
      (plasticBeta - (plasticAlpha : ℂ)) *
        (plasticBeta ^ 2 + (plasticAlpha : ℂ) * plasticBeta +
          ((plasticAlpha ^ 2 - 1 : ℝ) : ℂ)) +
      ((plasticAlpha : ℂ) ^ 3 - (plasticAlpha : ℂ) - 1) := by
    push_cast
    ring
  rw [hquad, halpha, mul_zero, add_zero] at hid
  linear_combination hid

/-- The complex root $\gamma$ satisfies $\gamma^3 = \gamma + 1$. -/
theorem plasticGamma_cube_eq : plasticGamma ^ 3 = plasticGamma + 1 := by
  rw [plasticGamma_def, ← map_pow, plasticBeta_cube_eq, map_add, map_one]

/-- The complex root $\beta$ is a root of the Perrin characteristic polynomial. -/
theorem aeval_plasticBeta_perrinCharPoly :
    Polynomial.aeval plasticBeta perrinCharPoly = 0 := by
  rw [perrinCharPoly_def]
  simp only [map_sub, map_pow, map_one, aeval_X]
  linear_combination plasticBeta_cube_eq

private theorem norm_plasticBeta_sq : ‖plasticBeta‖ ^ 2 = plasticAlpha⁻¹ := by
  have hsq : ‖plasticBeta‖ ^ 2 = plasticAlpha ^ 2 - 1 := by
    have h := plasticBeta_mul_plasticGamma
    rw [plasticGamma_def, Complex.mul_conj'] at h
    exact Complex.ofReal_injective (by simpa using h)
  have hinv : plasticAlpha ^ 2 - 1 = plasticAlpha⁻¹ := by
    have ha0 : plasticAlpha ≠ 0 := plasticAlpha_pos.ne'
    field_simp [ha0]
    linarith [plasticAlpha_cube_eq]
  rw [hsq, hinv]

/-- Exact modulus of $\beta$: $\|\beta\| = \alpha^{-1/2}$. -/
theorem norm_plasticBeta : ‖plasticBeta‖ = plasticAlpha ^ (-(1 / 2 : ℝ)) := by
  have hpos : 0 ≤ plasticAlpha ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg plasticAlpha_pos.le _
  have hrhs_sq : (plasticAlpha ^ (-(1 / 2 : ℝ))) ^ 2 = plasticAlpha⁻¹ := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul plasticAlpha_pos.le]
    norm_num
    exact Real.rpow_neg_one plasticAlpha
  nlinarith [norm_nonneg plasticBeta, norm_plasticBeta_sq]

/-- Exact modulus of $\gamma$: $\|\gamma\| = \alpha^{-1/2}$. -/
theorem norm_plasticGamma : ‖plasticGamma‖ = plasticAlpha ^ (-(1 / 2 : ℝ)) := by
  rw [plasticGamma_def, Complex.norm_conj, norm_plasticBeta]

/-- Numerical bounds $0.86 < \|\beta\| < 0.87$. -/
theorem norm_plasticBeta_bounds : (0.86 : ℝ) < ‖plasticBeta‖ ∧ ‖plasticBeta‖ < 0.87 := by
  have hsq := norm_plasticBeta_sq
  have hpos := plasticAlpha_pos
  have hlow : (0.86 : ℝ) ^ 2 < ‖plasticBeta‖ ^ 2 := by
    rw [hsq]
    have hlt : plasticAlpha < 1.33 := plasticAlpha_lt_133
    rw [lt_inv_comm₀ (by norm_num) hpos]
    linarith [show (1.33 : ℝ) < ((0.86 : ℝ) ^ 2)⁻¹ by norm_num]
  have hhigh : ‖plasticBeta‖ ^ 2 < (0.87 : ℝ) ^ 2 := by
    rw [hsq]
    have hgt : (1.324 : ℝ) < plasticAlpha := plasticAlpha_gt_1324
    rw [inv_lt_comm₀ hpos (by norm_num)]
    linarith [show ((0.87 : ℝ) ^ 2)⁻¹ < (1.324 : ℝ) by norm_num]
  constructor <;> nlinarith [norm_nonneg plasticBeta]

/-- The complex root $\beta$ lies strictly inside the unit disk: $\|\beta\| < 1$. -/
theorem norm_plasticBeta_lt_one : ‖plasticBeta‖ < 1 := by
  linarith [norm_plasticBeta_bounds.2]

/-- Binet formula for the Perrin sequence: $P_n = \alpha^n + \beta^n + \gamma^n$. -/
theorem perrin_binet (n : ℕ) :
    (perrin n : ℂ) = (plasticAlpha : ℂ) ^ n + plasticBeta ^ n + plasticGamma ^ n := by
  suffices h : ∀ k : ℕ,
      (perrin k : ℂ) = (plasticAlpha : ℂ) ^ k + plasticBeta ^ k + plasticGamma ^ k ∧
      (perrin (k + 1) : ℂ) =
        (plasticAlpha : ℂ) ^ (k + 1) + plasticBeta ^ (k + 1) + plasticGamma ^ (k + 1) ∧
      (perrin (k + 2) : ℂ) =
        (plasticAlpha : ℂ) ^ (k + 2) + plasticBeta ^ (k + 2) + plasticGamma ^ (k + 2) from
    (h n).1
  intro k
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · rw [perrin_zero]
      norm_num
    · simp only [zero_add, perrin_one, Nat.cast_zero, pow_one]
      linear_combination -plasticBeta_add_plasticGamma
    · rw [perrin_two]
      have hsum := plasticBeta_add_plasticGamma
      have hmul := plasticBeta_mul_plasticGamma
      have h2 : plasticBeta ^ 2 + plasticGamma ^ 2 =
          (plasticBeta + plasticGamma) ^ 2 - 2 * (plasticBeta * plasticGamma) := by ring
      rw [add_assoc, h2, hsum, hmul]
      push_cast
      ring
  | succ k ih =>
    rcases ih with ⟨ih0, ih1, ih2⟩
    refine ⟨ih1, ih2, ?_⟩
    rw [show k + 1 + 2 = k + 3 by omega, perrin_add_three, Nat.cast_add, ih1, ih0]
    have ha3 : (plasticAlpha : ℂ) ^ 3 = (plasticAlpha : ℂ) + 1 := by
      exact_mod_cast plasticAlpha_cube_eq
    have hb3 := plasticBeta_cube_eq
    have hc3 := plasticGamma_cube_eq
    have hstep : ∀ z : ℂ, z ^ 3 = z + 1 → z ^ (k + 3) = z ^ (k + 1) + z ^ k := by
      intro z hz
      calc
        z ^ (k + 3) = z ^ k * z ^ 3 := by rw [pow_add]
        _ = z ^ k * (z + 1) := by rw [hz]
        _ = z ^ (k + 1) + z ^ k := by rw [pow_succ]; ring
    rw [hstep _ ha3, hstep _ hb3, hstep _ hc3]
    ring

/-- Exponential decay bound on the Binet error term: $|P_n - \alpha^n| < 3 / \alpha^{n/2}$. -/
theorem abs_perrinError_lt (n : ℕ) : |perrinError n| < 3 / plasticAlpha ^ ((n : ℝ) / 2) := by
  have hc : ((perrinError n : ℝ) : ℂ) = plasticBeta ^ n + plasticGamma ^ n := by
    rw [perrinError_def]
    push_cast
    rw [perrin_binet n]
    ring
  have habs : |perrinError n| = ‖plasticBeta ^ n + plasticGamma ^ n‖ := by
    rw [← hc, Complex.norm_real, Real.norm_eq_abs]
  have hle : |perrinError n| ≤ 2 * (plasticAlpha ^ (-(1 / 2 : ℝ))) ^ n := by
    rw [habs]
    calc
      ‖plasticBeta ^ n + plasticGamma ^ n‖
        ≤ ‖plasticBeta ^ n‖ + ‖plasticGamma ^ n‖ := norm_add_le _ _
      _ = ‖plasticBeta‖ ^ n + ‖plasticGamma‖ ^ n := by rw [norm_pow, norm_pow]
      _ = 2 * (plasticAlpha ^ (-(1 / 2 : ℝ))) ^ n := by
        rw [norm_plasticBeta, norm_plasticGamma]; ring
  have hrpow : (plasticAlpha ^ (-(1 / 2 : ℝ))) ^ n = (plasticAlpha ^ ((n : ℝ) / 2))⁻¹ := by
    rw [← Real.rpow_natCast _ n, ← Real.rpow_mul plasticAlpha_pos.le,
      ← Real.rpow_neg plasticAlpha_pos.le]
    congr 1
    ring
  have hden_pos : 0 < plasticAlpha ^ ((n : ℝ) / 2) := Real.rpow_pos_of_pos plasticAlpha_pos _
  rw [hrpow, ← div_eq_mul_inv] at hle
  have hlt : 2 / plasticAlpha ^ ((n : ℝ) / 2) < 3 / plasticAlpha ^ ((n : ℝ) / 2) :=
    div_lt_div_of_pos_right (by norm_num) hden_pos
  exact lt_of_le_of_lt hle hlt

/-! ### 3. Growth and Digit-Length Bounds -/

/-- Exponential growth bounds for the Perrin sequence: for all $n \ge 2$,
$\alpha^{n - 2} \le P_n \le \alpha^{n + 1}$. -/
theorem perrin_bounds_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    plasticAlpha ^ (n - 2) ≤ (perrin n : ℝ) ∧ (perrin n : ℝ) ≤ plasticAlpha ^ (n + 1) := by
  suffices h : ∀ k : ℕ,
      (plasticAlpha ^ k ≤ (perrin (k + 2) : ℝ) ∧
        (perrin (k + 2) : ℝ) ≤ plasticAlpha ^ (k + 3)) ∧
      (plasticAlpha ^ (k + 1) ≤ (perrin (k + 3) : ℝ) ∧
        (perrin (k + 3) : ℝ) ≤ plasticAlpha ^ (k + 4)) ∧
      (plasticAlpha ^ (k + 2) ≤ (perrin (k + 4) : ℝ) ∧
        (perrin (k + 4) : ℝ) ≤ plasticAlpha ^ (k + 5)) by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    simpa [Nat.add_sub_cancel, show m + 2 + 1 = m + 3 by omega] using (h m).1
  intro k
  induction k with
  | zero =>
    have ha3 := plasticAlpha_cube_eq
    have ha_gt := plasticAlpha_gt_132
    have ha_lt := plasticAlpha_lt_133
    have hp2 : (perrin 2 : ℝ) = 2 := by norm_num [perrin_two]
    have hp3 : (perrin 3 : ℝ) = 3 := by
      have : perrin 3 = 3 := by
        rw [show (3 : ℕ) = 0 + 3 by rfl, perrin_add_three, perrin_one, perrin_zero]
      exact_mod_cast this
    have hp4 : (perrin 4 : ℝ) = 2 := by
      have : perrin 4 = 2 := by
        rw [show (4 : ℕ) = 1 + 3 by rfl, perrin_add_three, perrin_two, perrin_one]
      exact_mod_cast this
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · simp only [zero_add, pow_zero, hp2]; norm_num
    · simp only [zero_add, hp2]; linarith
    · simp only [zero_add, pow_one, hp3]; linarith
    · simp only [zero_add, hp3]
      have ha4 : plasticAlpha ^ 4 = plasticAlpha ^ 2 + plasticAlpha := by
        calc
          plasticAlpha ^ 4 = plasticAlpha * plasticAlpha ^ 3 := by ring
          _ = plasticAlpha * (plasticAlpha + 1) := by rw [ha3]
          _ = plasticAlpha ^ 2 + plasticAlpha := by ring
      nlinarith
    · simp only [zero_add, hp4]; nlinarith
    · simp only [zero_add, hp4]
      have hge : plasticAlpha ^ 3 ≤ plasticAlpha ^ 5 :=
        pow_le_pow_right₀ one_lt_plasticAlpha.le (by decide)
      linarith
  | succ k ih =>
    rcases ih with ⟨⟨h0l, h0u⟩, ⟨h1l, h1u⟩, ⟨h2l, h2u⟩⟩
    refine ⟨⟨h1l, h1u⟩, ⟨h2l, h2u⟩, ?_⟩
    rw [show k + 1 + 4 = (k + 2) + 3 by omega, perrin_add_three, Nat.cast_add]
    have hlow : plasticAlpha ^ (k + 1 + 2) = plasticAlpha ^ (k + 1) + plasticAlpha ^ k := by
      calc
        plasticAlpha ^ (k + 1 + 2) = plasticAlpha ^ k * plasticAlpha ^ 3 := by ring
        _ = plasticAlpha ^ k * (plasticAlpha + 1) := by rw [plasticAlpha_cube_eq]
        _ = plasticAlpha ^ (k + 1) + plasticAlpha ^ k := by ring
    have hhigh : plasticAlpha ^ (k + 1 + 5) = plasticAlpha ^ (k + 4) + plasticAlpha ^ (k + 3) := by
      calc
        plasticAlpha ^ (k + 1 + 5) = plasticAlpha ^ (k + 3) * plasticAlpha ^ 3 := by ring
        _ = plasticAlpha ^ (k + 3) * (plasticAlpha + 1) := by rw [plasticAlpha_cube_eq]
        _ = plasticAlpha ^ (k + 4) + plasticAlpha ^ (k + 3) := by ring
    constructor <;> linarith

/-- Any Perrin number equal to a palindromic concatenation of two repdigits has index $n \ge 2$. -/
theorem two_le_of_perrin_eq_palindromic {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l)
    (heq : perrin n = palindromicRepdigitConcat d₁ d₂ l m) : 2 ≤ n := by
  have hge := (pow_le_palindromicRepdigitConcat_lt (m := m) hd₁ hd₁9 hd₂9 hl).1
  have h10 : 10 ≤ 10 ^ (2 * l + m - 1) := by
    calc
      10 = 10 ^ 1 := (pow_one 10).symm
      _ ≤ 10 ^ (2 * l + m - 1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hpn : 10 ≤ perrin n := by omega
  by_contra hlt
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · simp [perrin_zero] at hpn
  · simp [perrin_one] at hpn

/-- Digit-length bound: if $P_n$ equals a palindromic concatenation of two repdigits of lengths
$\ell, m, \ell$, then $2\ell + m - 2 < n$. -/
theorem two_mul_add_sub_two_lt_of_eq {n d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l)
    (heq : perrin n = palindromicRepdigitConcat d₁ d₂ l m) : 2 * l + m - 2 < n := by
  have hn2 : 2 ≤ n := two_le_of_perrin_eq_palindromic hd₁ hd₁9 hd₂9 hl heq
  have hlow_nat : 10 ^ (2 * l + m - 1) ≤ perrin n := by
    rw [heq]
    exact (pow_le_palindromicRepdigitConcat_lt hd₁ hd₁9 hd₂9 hl).1
  have hlow : (10 : ℝ) ^ (2 * l + m - 1) ≤ (perrin n : ℝ) := by
    exact_mod_cast hlow_nat
  have hup : (perrin n : ℝ) ≤ plasticAlpha ^ (n + 1) := (perrin_bounds_of_two_le hn2).2
  by_contra hge
  have hle_exp : n + 1 ≤ 2 * l + m - 1 := by omega
  have hpow1 : plasticAlpha ^ (n + 1) ≤ plasticAlpha ^ (2 * l + m - 1) :=
    pow_le_pow_right₀ one_lt_plasticAlpha.le hle_exp
  have hpow2 : plasticAlpha ^ (2 * l + m - 1) < (10 : ℝ) ^ (2 * l + m - 1) :=
    pow_lt_pow_left₀ (by linarith [plasticAlpha_lt_133]) plasticAlpha_pos.le (by omega)
  linarith

/-! ### 4. Algebraic Number Theory, Height, and Galois Embedding -/

/-- The Perrin characteristic polynomial $X^3 - X - 1$ is monic. -/
theorem perrinCharPoly_monic : perrinCharPoly.Monic := by
  rw [perrinCharPoly_def, sub_sub]
  exact (monic_X_pow 3).sub_of_left (by compute_degree!)

private theorem natDegree_perrinCharPoly : perrinCharPoly.natDegree = 3 := by
  rw [perrinCharPoly_def]
  compute_degree!

/-- The Perrin characteristic polynomial $X^3 - X - 1 \in \mathbb{Q}[X]$ is irreducible. -/
theorem perrinCharPoly_irreducible : Irreducible perrinCharPoly := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ ?_
  · rw [natDegree_perrinCharPoly]
    decide
  · intro q hq
    rw [Polynomial.IsRoot, perrinCharPoly_def] at hq
    simp only [eval_sub, eval_pow, eval_X, eval_one] at hq
    set a : ℤ := q.num
    set b : ℕ := q.den
    have hbpos : (0 : ℚ) < b := Nat.cast_pos.mpr q.pos
    have hqeq : q = (a : ℚ) / (b : ℚ) := (Rat.num_div_den q).symm
    have hclear : (a : ℚ) ^ 3 - (a : ℚ) * (b : ℚ) ^ 2 - (b : ℚ) ^ 3 = 0 := by
      rw [hqeq] at hq
      have hne : (b : ℚ) ≠ 0 := hbpos.ne'
      field_simp [hne] at hq
      linarith
    have hint : a ^ 3 - a * (b : ℤ) ^ 2 - (b : ℤ) ^ 3 = 0 := by
      exact_mod_cast hclear
    have hcop : Nat.Coprime a.natAbs b := q.reduced
    set k : ℤ := a / 2
    set m : ℤ := (b : ℤ) / 2
    have ha_mod : a = 2 * k ∨ a = 2 * k + 1 := by omega
    have hb_mod : (b : ℤ) = 2 * m ∨ (b : ℤ) = 2 * m + 1 := by omega
    rcases ha_mod with ha0 | ha1 <;> rcases hb_mod with hb0 | hb1
    · have h2a : 2 ∣ a.natAbs := by omega
      have h2b : 2 ∣ b := by omega
      have h2g : 2 ∣ Nat.gcd a.natAbs b := Nat.dvd_gcd h2a h2b
      rw [hcop.gcd_eq_one] at h2g
      norm_num at h2g
    · have hodd : a ^ 3 - a * (b : ℤ) ^ 2 - (b : ℤ) ^ 3 =
          2 * (4 * k ^ 3 - k * (2 * m + 1) ^ 2 - 4 * m ^ 3 - 6 * m ^ 2 - 3 * m) - 1 := by
        rw [ha0, hb1]; ring
      omega
    · have hodd : a ^ 3 - a * (b : ℤ) ^ 2 - (b : ℤ) ^ 3 =
          2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k - (2 * k + 1) * (2 * m ^ 2) - 4 * m ^ 3) + 1 := by
        rw [ha1, hb0]; ring
      omega
    · have hodd : a ^ 3 - a * (b : ℤ) ^ 2 - (b : ℤ) ^ 3 =
          2 * (4 * k ^ 3 + 6 * k ^ 2 + 3 * k - 4 * k * m ^ 2 - 4 * k * m - k -
            2 * m ^ 2 - 2 * m - 4 * m ^ 3 - 6 * m ^ 2 - 3 * m) - 1 := by
        rw [ha1, hb1]; ring
      omega

/-- The minimal polynomial of $\alpha$ over $\mathbb{Q}$ is $X^3 - X - 1$. -/
theorem minpoly_plasticAlpha : minpoly ℚ plasticAlpha = perrinCharPoly :=
  (minpoly.eq_of_irreducible_of_monic perrinCharPoly_irreducible
    aeval_plasticAlpha_perrinCharPoly perrinCharPoly_monic).symm

private theorem isIntegral_rat_plasticAlpha : IsIntegral ℚ plasticAlpha :=
  ⟨perrinCharPoly, perrinCharPoly_monic, aeval_plasticAlpha_perrinCharPoly⟩

/-- The cubic number field $\mathbb{Q}(\alpha)$ is finite-dimensional over $\mathbb{Q}$. -/
instance instFiniteDimensionalPlasticField : FiniteDimensional ℚ plasticField := by
  rw [plasticField_def]
  exact IntermediateField.adjoin.finiteDimensional isIntegral_rat_plasticAlpha

/-- The degree of $\mathbb{Q}(\alpha)$ over $\mathbb{Q}$ is $3$. -/
theorem finrank_plasticField : Module.finrank ℚ plasticField = 3 := by
  rw [plasticField_def, IntermediateField.adjoin.finrank isIntegral_rat_plasticAlpha,
    minpoly_plasticAlpha, natDegree_perrinCharPoly]

private theorem isIntegral_int_plasticAlpha : IsIntegral ℤ plasticAlpha := by
  refine ⟨X ^ 3 - X - 1, ?_, ?_⟩
  · rw [sub_sub]
    exact (monic_X_pow 3).sub_of_left (by compute_degree!)
  · simp only [eval₂_sub, eval₂_X_pow, eval₂_X, eval₂_one]
    linarith [plasticAlpha_cube_eq]

private theorem perrinCharPoly_map_complex :
    perrinCharPoly.map (algebraMap ℚ ℂ) =
      (X - C (plasticAlpha : ℂ)) * (X - C plasticBeta) * (X - C plasticGamma) := by
  rw [perrinCharPoly_def]
  simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  have hsum : (plasticAlpha : ℂ) + plasticBeta + plasticGamma = 0 := by
    linear_combination plasticBeta_add_plasticGamma
  have hpair : (plasticAlpha : ℂ) * plasticBeta + (plasticAlpha : ℂ) * plasticGamma +
      plasticBeta * plasticGamma = -1 := by
    have h1 := plasticBeta_add_plasticGamma
    have h2 := plasticBeta_mul_plasticGamma
    have h3 : (plasticAlpha : ℂ) * (plasticBeta + plasticGamma) +
        plasticBeta * plasticGamma = -1 := by
      rw [h1, h2]
      push_cast
      ring
    linear_combination h3
  have hprod : (plasticAlpha : ℂ) * plasticBeta * plasticGamma = 1 := by
    have h2 := plasticBeta_mul_plasticGamma
    have ha3 : (plasticAlpha : ℂ) ^ 3 = (plasticAlpha : ℂ) + 1 := by
      exact_mod_cast plasticAlpha_cube_eq
    calc
      (plasticAlpha : ℂ) * plasticBeta * plasticGamma
        = (plasticAlpha : ℂ) * (plasticBeta * plasticGamma) := by ring
      _ = (plasticAlpha : ℂ) * ((plasticAlpha ^ 2 - 1 : ℝ) : ℂ) := by rw [h2]
      _ = (plasticAlpha : ℂ) ^ 3 - (plasticAlpha : ℂ) := by push_cast; ring
      _ = 1 := by linear_combination ha3
  have hexp :
      (X - C (plasticAlpha : ℂ)) * (X - C plasticBeta) * (X - C plasticGamma) =
        X ^ 3 - C ((plasticAlpha : ℂ) + plasticBeta + plasticGamma) * X ^ 2 +
          C ((plasticAlpha : ℂ) * plasticBeta + (plasticAlpha : ℂ) * plasticGamma +
            plasticBeta * plasticGamma) * X -
          C ((plasticAlpha : ℂ) * plasticBeta * plasticGamma) := by
    simp only [map_add, map_mul]
    ring
  rw [hexp, hsum, hpair, hprod]
  simp [sub_eq_add_neg]

/-- The absolute logarithmic height of the plastic constant is $h(\alpha) = \frac{\log \alpha}{3}$.
-/
theorem absLogHeight₁_plasticAlpha :
    NumberField.absLogHeight₁ plasticAlpha = Real.log plasticAlpha / 3 := by
  have hlog := TauCeti.log_mahlerMeasure_eq_mul_absLogHeight₁ plasticAlpha
  rw [minpoly_plasticAlpha, natDegree_perrinCharPoly] at hlog
  have hmahler : TauCeti.mahlerMeasure plasticAlpha = plasticAlpha := by
    rw [TauCeti.mahlerMeasure_eq_leadingCoeff_mul_prod plasticAlpha]
    have hlc : (TauCeti.primitiveMinpoly plasticAlpha).leadingCoeff = 1 := by
      rw [TauCeti.primitiveMinpoly_eq_minpoly_int isIntegral_int_plasticAlpha]
      exact (minpoly.monic isIntegral_int_plasticAlpha).leadingCoeff
    rw [hlc, Int.cast_one, one_mul, minpoly_plasticAlpha]
    have hroots :
        perrinCharPoly.aroots ℂ =
          (plasticAlpha : ℂ) ::ₘ plasticBeta ::ₘ plasticGamma ::ₘ 0 := by
      rw [Polynomial.aroots_def, perrinCharPoly_map_complex]
      have hne1 : (X - C (plasticAlpha : ℂ)) * (X - C plasticBeta) ≠ 0 :=
        mul_ne_zero (X_sub_C_ne_zero _) (X_sub_C_ne_zero _)
      have hne2 : (X - C (plasticAlpha : ℂ)) * (X - C plasticBeta) *
          (X - C plasticGamma) ≠ 0 :=
        mul_ne_zero hne1 (X_sub_C_ne_zero _)
      rw [Polynomial.roots_mul hne2, Polynomial.roots_mul hne1,
        Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C]
      rfl
    rw [hroots]
    simp only [Multiset.map_cons, Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero,
      mul_one]
    have hna : max 1 ‖(plasticAlpha : ℂ)‖ = plasticAlpha := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos plasticAlpha_pos]
      exact max_eq_right one_lt_plasticAlpha.le
    have hnb : max 1 ‖plasticBeta‖ = 1 := max_eq_left norm_plasticBeta_lt_one.le
    have hng : max 1 ‖plasticGamma‖ = 1 := by
      rw [norm_plasticGamma, ← norm_plasticBeta]
      exact max_eq_left norm_plasticBeta_lt_one.le
    rw [hna, hnb, hng, mul_one, mul_one]
  rw [hmahler] at hlog
  push_cast at hlog
  linarith

/-- There exists a $\mathbb{Q}$-algebra embedding $\sigma : \mathbb{Q}(\alpha) \hookrightarrow
\mathbb{C}$ mapping $\alpha$ to the complex conjugate root $\beta$. -/
theorem exists_algHom_plasticField_to_complex :
    ∃ σ : plasticField →ₐ[ℚ] ℂ, σ ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩ = plasticBeta := by
  have haux : ∀ (K : IntermediateField ℚ ℝ)
      (_ : K = IntermediateField.adjoin ℚ ({plasticAlpha} : Set ℝ))
      (hmem : plasticAlpha ∈ K),
      ∃ σ : K →ₐ[ℚ] ℂ, σ ⟨plasticAlpha, hmem⟩ = plasticBeta := by
    rintro K rfl hmem
    let pb : PowerBasis ℚ (IntermediateField.adjoin ℚ ({plasticAlpha} : Set ℝ)) :=
      IntermediateField.adjoin.powerBasis isIntegral_rat_plasticAlpha
    have hgen : pb.gen = ⟨plasticAlpha, hmem⟩ := rfl
    have hmin : minpoly ℚ pb.gen = perrinCharPoly := by
      have hcoe : (pb.gen : ℝ) = plasticAlpha := rfl
      rw [IntermediateField.minpoly_eq pb.gen, hcoe, minpoly_plasticAlpha]
    have hroot : Polynomial.aeval plasticBeta (minpoly ℚ pb.gen) = 0 := by
      rw [hmin]
      exact aeval_plasticBeta_perrinCharPoly
    exact ⟨pb.lift plasticBeta hroot, by rw [← hgen]; exact pb.lift_gen plasticBeta hroot⟩
  exact haux plasticField plasticField_def plasticAlpha_mem_plasticField

/-- No positive integer power $\alpha^n$ ($n \ge 1$) of the plastic constant is rational. -/
theorem plasticAlpha_pow_ne_rat {n : ℕ} (hn : 1 ≤ n) (r : ℚ) :
    plasticAlpha ^ n ≠ (r : ℝ) := by
  intro heq
  obtain ⟨σ, hσ⟩ := exists_algHom_plasticField_to_complex
  let a : plasticField := ⟨plasticAlpha, plasticAlpha_mem_plasticField⟩
  have ha_pow : a ^ n = algebraMap ℚ plasticField r := by
    apply Subtype.ext
    change plasticAlpha ^ n = (r : ℝ)
    exact heq
  have hmap := congrArg σ ha_pow
  rw [map_pow, hσ, AlgHom.commutes] at hmap
  have hnorm_eq : ‖plasticBeta‖ ^ n = plasticAlpha ^ n := by
    calc
      ‖plasticBeta‖ ^ n = ‖plasticBeta ^ n‖ := (norm_pow _ _).symm
      _ = ‖(r : ℂ)‖ := by simpa using congrArg norm hmap
      _ = |(r : ℝ)| := by
        rw [show (r : ℂ) = ((r : ℝ) : ℂ) by norm_cast, Complex.norm_real, Real.norm_eq_abs]
      _ = |plasticAlpha ^ n| := by rw [heq]
      _ = plasticAlpha ^ n := abs_of_pos (pow_pos plasticAlpha_pos n)
  have hlt1 : ‖plasticBeta‖ ^ n < 1 :=
    pow_lt_one₀ (norm_nonneg _) norm_plasticBeta_lt_one (by omega)
  have hgt1 : 1 < plasticAlpha ^ n := one_lt_pow₀ one_lt_plasticAlpha (by omega)
  linarith

/-- No nonzero integer power $\alpha^k$ ($k \ne 0$) of the plastic constant is rational. -/
theorem plasticAlpha_zpow_ne_rat {k : ℤ} (hk : k ≠ 0) (r : ℚ) :
    plasticAlpha ^ k ≠ (r : ℝ) := by
  rcases Int.lt_or_gt_of_ne hk with hneg | hpos
  · set n : ℕ := (-k).toNat
    have hn : 1 ≤ n := by omega
    have hkn : k = -(n : ℤ) := by omega
    intro heq
    have hinv : plasticAlpha ^ n = ((r⁻¹ : ℚ) : ℝ) := by
      rw [Rat.cast_inv, ← heq, hkn, zpow_neg, zpow_natCast, inv_inv]
    exact plasticAlpha_pow_ne_rat hn r⁻¹ hinv
  · set n : ℕ := k.toNat
    have hn : 1 ≤ n := by omega
    have hkn : k = (n : ℤ) := by omega
    rw [hkn, zpow_natCast]
    exact plasticAlpha_pow_ne_rat hn r

/-! ### 5. Errata Counterexample Witnesses -/

/-- The fraction $31/24$ is neither a root of $X^3 - X - 1$ nor greater than $1.32$. -/
theorem cardano_typo_not_root :
    ((31 / 24 : ℝ) ^ 3 - (31 / 24 : ℝ) - 1 ≠ 0) ∧ (31 / 24 : ℝ) < 1.32 := by
  constructor <;> norm_num

/-- Explicit counterexample showing that the reversed inequality on $k$ in the printed
Baker–Davenport reduction statement fails, using the irrational $\tau = \sqrt{2}$ and its fourth
continued-fraction convergent $p_4 / q_4 = 41 / 29$ ($q_4 = 29 > 6 \cdot 2$). -/
theorem dujellaPetho_reversed_ineq_counterexample :
    ∃ (τ A B μ : ℝ) (M j m n k : ℕ),
      τ ≠ 0 ∧ Irrational τ ∧ 0 < A ∧ 1 < B ∧ 1 < M ∧ 6 * M < (τ.convergent j).den ∧
      0 < Real.distInt (μ * (τ.convergent j).den) -
        (M : ℝ) * Real.distInt (τ * (τ.convergent j).den) ∧
      0 < m ∧ m < M ∧ 0 < n ∧ 0 < k ∧
      (k : ℝ) ≤ Real.log (A * (τ.convergent j).den /
        (Real.distInt (μ * (τ.convergent j).den) -
          (M : ℝ) * Real.distInt (τ * (τ.convergent j).den))) / Real.log B ∧
      0 < |(m : ℝ) * τ - (n : ℝ) + μ| ∧
      |(m : ℝ) * τ - (n : ℝ) + μ| < A * B ^ (-(k : ℝ)) := by
  refine ⟨Real.sqrt 2, 1, 2, 1 / 2, 2, 4, 1, 2, 1, ?_⟩
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < 3 / 2 := by
    have hsq : (2 : ℝ) < (3 / 2 : ℝ) ^ 2 := by norm_num
    calc
      Real.sqrt 2 < Real.sqrt ((3 / 2 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (by norm_num) hsq
      _ = 3 / 2 := Real.sqrt_sq (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hfl1 : ⌊Real.sqrt 2⌋ = 1 :=
    Int.floor_eq_iff.mpr ⟨by norm_num, by norm_num⟩
  have hfl2 : ⌊Real.sqrt 2 + 1⌋ = 2 :=
    Int.floor_eq_iff.mpr ⟨by norm_num; linarith, by norm_num; linarith⟩
  have hinv_sub : (Real.sqrt 2 - 1)⁻¹ = Real.sqrt 2 + 1 :=
    inv_eq_of_mul_eq_one_right (by nlinarith)
  have hfr1 : (Int.fract (Real.sqrt 2))⁻¹ = Real.sqrt 2 + 1 := by
    rw [Int.fract, hfl1, Int.cast_one, hinv_sub]
  have hfr2 : (Int.fract (Real.sqrt 2 + 1))⁻¹ = Real.sqrt 2 + 1 := by
    rw [Int.fract, hfl2, Int.cast_ofNat, show Real.sqrt 2 + 1 - 2 = Real.sqrt 2 - 1 by ring,
      hinv_sub]
  have hconv4 : (Real.sqrt 2).convergent 4 = 41 / 29 := by
    simp only [Real.convergent_succ, Real.convergent_zero, hfl1, hfr1, hfl2, hfr2]
    norm_num
  have hden : ((Real.sqrt 2).convergent 4).den = 29 := by
    rw [hconv4]
    norm_num
  have hdt_lt : Real.distInt (Real.sqrt 2 * ((Real.sqrt 2).convergent 4).den) < 1 / 29 := by
    rw [hden]
    have hpos : 0 < Real.sqrt 2 * (29 : ℕ) - ((41 : ℤ) : ℝ) := by push_cast; nlinarith
    have hlt : Real.sqrt 2 * (29 : ℕ) - ((41 : ℤ) : ℝ) < 1 / 29 := by push_cast; nlinarith
    calc Real.distInt (Real.sqrt 2 * (29 : ℕ))
        ≤ |Real.sqrt 2 * (29 : ℕ) - ((41 : ℤ) : ℝ)| := Real.distInt_le_abs_sub_int _ 41
      _ = Real.sqrt 2 * (29 : ℕ) - ((41 : ℤ) : ℝ) := abs_of_pos hpos
      _ < 1 / 29 := hlt
  have hdt_nonneg : 0 ≤ Real.distInt (Real.sqrt 2 * ((Real.sqrt 2).convergent 4).den) :=
    Real.distInt_nonneg _
  have hdm : Real.distInt ((1 / 2 : ℝ) * ((Real.sqrt 2).convergent 4).den) = 1 / 2 := by
    rw [hden]
    have hsplit : (1 / 2 : ℝ) * (29 : ℕ) = (1 / 2 : ℝ) + (14 : ℤ) := by norm_num
    rw [hsplit, Real.distInt_add_intCast, Real.distInt_def]
    have hround : round (1 / 2 : ℝ) = 1 := by
      rw [round_eq]
      norm_num
    rw [hround]
    norm_num
  set ε : ℝ := Real.distInt ((1 / 2 : ℝ) * ((Real.sqrt 2).convergent 4).den) -
    (2 : ℝ) * Real.distInt (Real.sqrt 2 * ((Real.sqrt 2).convergent 4).den) with hε_def
  have hε_pos : 0 < ε := by
    rw [hε_def, hdm]
    linarith
  have hε_le : ε ≤ 1 / 2 := by
    rw [hε_def, hdm]
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨by linarith, irrational_sqrt_two, by norm_num, by norm_num, by decide,
    by rw [hden]; decide, hε_pos, by decide, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · push_cast
    rw [le_div_iff₀ hlog2_pos, one_mul]
    have hq_ge : (2 : ℝ) ≤ (1 : ℝ) * (((Real.sqrt 2).convergent 4).den : ℝ) / ε := by
      rw [hden, le_div_iff₀ hε_pos]
      norm_num
      linarith
    exact Real.log_le_log (by norm_num) hq_ge
  · push_cast
    have hneg : (1 : ℝ) * Real.sqrt 2 - 2 + 1 / 2 < 0 := by linarith
    rw [abs_of_neg hneg]
    linarith
  · push_cast
    have hneg : (1 : ℝ) * Real.sqrt 2 - 2 + 1 / 2 < 0 := by linarith
    rw [abs_of_neg hneg]
    have hrpow : (2 : ℝ) ^ (-(1 : ℝ)) = 1 / 2 := by norm_num
    rw [hrpow]
    linarith

end

end Papers.arxiv_2408_10712
