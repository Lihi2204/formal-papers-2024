module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Stability of stationary states for mean field models with
   multichromatic interaction potentials", arXiv:2406.04884 (v1),
   https://arxiv.org/abs/2406.04884v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Trigonometric Orthogonality Integrals on `[0, 2π]`

Exact elementary trigonometric integrals over `[0, 2π]` used throughout the stability and
perturbation calculations for multichromatic McKean–Vlasov models on the torus.

## Main declarations

- `integral_cos_nat_mul`, `integral_sin_nat_mul`, `integral_cos_int_mul`, `integral_sin_int_mul`
- `integral_cos_mul_cos`, `integral_sin_mul_sin`, `integral_cos_mul_sin`
- `integral_cos_sq_nat_mul`, `integral_sin_sq_nat_mul`
- `integral_cos_sq_mul_cos`, `integral_cos_cos_sin_sin`,
  `integral_cos_sq_mul_cos_sq`, `integral_cos_sq_mul_sin_sq`, `integral_cos_mul_cos_mul_sin`
- `integral_cos_cube_nat_mul`

## Source correspondence

- `main.tex` (`arXiv:2406.04884v1`):
  Sections 2, 3, and 4 trigonometric integral evaluations on `[0, 2π]`.

## Formalization Notes

None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2406_04884

open Real MeasureTheory

/-- `∫_0^{2π} cos(k x) dx = 0` for `k ≥ 1`. -/
theorem integral_cos_nat_mul {k : ℕ} (hk : k ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((k : ℝ) * x) = 0 := by
  have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
  have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * π)
    (fun y ↦ Real.cos y) hk'
  simp only [mul_zero, integral_cos, smul_eq_mul] at h
  have hsin : Real.sin ((k : ℝ) * (2 * π)) = 0 := by
    have : (k : ℝ) * (2 * π) = ((2 * k : ℕ) : ℝ) * π := by push_cast; ring
    rw [this, Real.sin_nat_mul_pi]
  rw [h, hsin, Real.sin_zero, sub_self, mul_zero]

/-- `∫_0^{2π} sin(k x) dx = 0` for all `k : ℕ`. -/
theorem integral_sin_nat_mul (k : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin ((k : ℝ) * x) = 0 := by
  by_cases hk : k = 0
  · subst hk; simp
  · have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk
    have h := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := 2 * π)
      (fun y ↦ Real.sin y) hk'
    simp only [mul_zero, integral_sin, smul_eq_mul] at h
    have hcos : Real.cos ((k : ℝ) * (2 * π)) = 1 := by
      simpa [mul_comm] using Real.cos_nat_mul_two_pi k
    rw [h, hcos, Real.cos_zero, sub_self, mul_zero]

/-- `∫_0^{2π} cos(z x) dx = 0` for any nonzero integer `z`. -/
theorem integral_cos_int_mul {z : ℤ} (hz : z ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((z : ℝ) * x) = 0 := by
  cases z with
  | ofNat n =>
    exact integral_cos_nat_mul (fun h ↦ hz (by simp [h]))
  | negSucc n =>
    have h : (fun x : ℝ ↦ Real.cos (((Int.negSucc n : ℤ) : ℝ) * x)) =
        fun x ↦ Real.cos (((n + 1 : ℕ) : ℝ) * x) := by
      ext x
      have : ((Int.negSucc n : ℤ) : ℝ) * x = -(((n + 1 : ℕ) : ℝ) * x) := by push_cast; ring
      rw [this, Real.cos_neg]
    rw [h]
    exact integral_cos_nat_mul (Nat.succ_ne_zero n)

/-- `∫_0^{2π} sin(z x) dx = 0` for any integer `z`. -/
theorem integral_sin_int_mul (z : ℤ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin ((z : ℝ) * x) = 0 := by
  cases z with
  | ofNat n =>
    exact integral_sin_nat_mul n
  | negSucc n =>
    have h : (fun x : ℝ ↦ Real.sin (((Int.negSucc n : ℤ) : ℝ) * x)) =
        fun x ↦ -Real.sin (((n + 1 : ℕ) : ℝ) * x) := by
      ext x
      have : ((Int.negSucc n : ℤ) : ℝ) * x = -(((n + 1 : ℕ) : ℝ) * x) := by push_cast; ring
      rw [this, Real.sin_neg]
    rw [h, intervalIntegral.integral_neg, integral_sin_nat_mul, neg_zero]

/-- `∫_0^{2π} cos(m x) cos(n x) dx`: equals `2π` if `m = n = 0`, `π` if `m = n ≥ 1`,
and `0` if `m ≠ n`. -/
theorem integral_cos_mul_cos (m n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) =
      if m = n then (if m = 0 then 2 * π else π) else 0 := by
  have hEq : (fun x : ℝ ↦ Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x)) =
      fun x ↦ (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * x) +
        Real.cos (((m + n : ℕ) : ℝ) * x)) / 2 := by
    ext x
    have h1 := Real.two_mul_cos_mul_cos ((m : ℝ) * x) ((n : ℝ) * x)
    have hsub : (m : ℝ) * x - (n : ℝ) * x = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x := by
      push_cast; ring
    have hadd : (m : ℝ) * x + (n : ℝ) * x = ((m + n : ℕ) : ℝ) * x := by push_cast; ring
    rw [hsub, hadd] at h1
    linarith
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * x))
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (((m + n : ℕ) : ℝ) * x))
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hEq, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2]
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, Int.cast_zero, zero_mul, Real.cos_zero,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ↓reduceIte]
      rw [integral_cos_nat_mul (by omega), add_zero]
      ring
  · simp only [hmn, ↓reduceIte]
    rw [integral_cos_int_mul (by omega), integral_cos_nat_mul (by omega), add_zero, zero_div]

/-- `∫_0^{2π} sin(m x) sin(n x) dx`: equals `π` if `m = n ≥ 1` and `0` otherwise. -/
theorem integral_sin_mul_sin (m n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
      if m = n ∧ m ≠ 0 then π else 0 := by
  have hEq : (fun x : ℝ ↦ Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) =
      fun x ↦ (Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * x) -
        Real.cos (((m + n : ℕ) : ℝ) * x)) / 2 := by
    ext x
    have h1 := Real.two_mul_sin_mul_sin ((m : ℝ) * x) ((n : ℝ) * x)
    have hsub : (m : ℝ) * x - (n : ℝ) * x = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x := by
      push_cast; ring
    have hadd : (m : ℝ) * x + (n : ℝ) * x = ((m + n : ℕ) : ℝ) * x := by push_cast; ring
    rw [hsub, hadd] at h1
    linarith
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (((m : ℤ) - (n : ℤ) : ℤ) * x))
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ Real.cos (((m + n : ℕ) : ℝ) * x))
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hEq, intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2]
  by_cases hmn : m = n
  · subst hmn
    by_cases hm : m = 0
    · subst hm; simp
    · simp only [hm, ne_eq, not_false_eq_true, and_self, ↓reduceIte, sub_self, Int.cast_zero,
        zero_mul, Real.cos_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one]
      rw [integral_cos_nat_mul (by omega), sub_zero]
      ring
  · have hcond : ¬(m = n ∧ m ≠ 0) := fun h ↦ hmn h.1
    simp only [hcond, ↓reduceIte]
    rw [integral_cos_int_mul (by omega), integral_cos_nat_mul (by omega), sub_zero, zero_div]

/-- `∫_0^{2π} cos(m x) sin(n x) dx = 0` for all `m, n : ℕ`. -/
theorem integral_cos_mul_sin (m n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) = 0 := by
  have hEq : (fun x : ℝ ↦ Real.cos ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) =
      fun x ↦ (Real.sin (((m + n : ℕ) : ℝ) * x) -
        Real.sin (((m : ℤ) - (n : ℤ) : ℤ) * x)) / 2 := by
    ext x
    have h1 := Real.sin_add ((m : ℝ) * x) ((n : ℝ) * x)
    have h2 := Real.sin_sub ((m : ℝ) * x) ((n : ℝ) * x)
    have hsub : (m : ℝ) * x - (n : ℝ) * x = (((m : ℤ) - (n : ℤ) : ℤ) : ℝ) * x := by
      push_cast; ring
    have hadd : (m : ℝ) * x + (n : ℝ) * x = ((m + n : ℕ) : ℝ) * x := by push_cast; ring
    rw [hadd] at h1
    rw [hsub] at h2
    linarith
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ Real.sin (((m + n : ℕ) : ℝ) * x))
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable (fun x : ℝ ↦ Real.sin (((m : ℤ) - (n : ℤ) : ℤ) * x))
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hEq, intervalIntegral.integral_div, intervalIntegral.integral_sub hi1 hi2,
    integral_sin_nat_mul, integral_sin_int_mul, sub_self, zero_div]

/-- `∫_0^{2π} cos(m x)^2 dx = π` for `m ≥ 1`. -/
theorem integral_cos_sq_nat_mul {m : ℕ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * x) ^ 2 = π := by
  simp_rw [sq]
  simpa [hm] using integral_cos_mul_cos m m

/-- `∫_0^{2π} sin(m x)^2 dx = π` for `m ≥ 1`. -/
theorem integral_sin_sq_nat_mul {m : ℕ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), Real.sin ((m : ℝ) * x) ^ 2 = π := by
  simp_rw [sq]
  simpa [hm] using integral_sin_mul_sin m m

/-- `∫_0^{2π} cos(m x)^2 cos(n x) dx`: for `n ≥ 1`, equals `π / 2` if `2 * m = n` and
`0` otherwise. -/
theorem integral_cos_sq_mul_cos {m n : ℕ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x) =
      if 2 * m = n then π / 2 else 0 := by
  have hEq : (fun x : ℝ ↦ Real.cos ((m : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x)) =
      fun x ↦ (Real.cos ((n : ℝ) * x) +
        Real.cos (((2 * m : ℕ) : ℝ) * x) * Real.cos ((n : ℝ) * x)) / 2 := by
    ext x
    have h2 := Real.cos_two_mul ((m : ℝ) * x)
    have hmul : 2 * ((m : ℝ) * x) = ((2 * m : ℕ) : ℝ) * x := by push_cast; ring
    rw [hmul] at h2
    rw [h2]; ring
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ Real.cos ((n : ℝ) * x)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (((2 * m : ℕ) : ℝ) * x) * Real.cos ((n : ℝ) * x))
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hEq, intervalIntegral.integral_div, intervalIntegral.integral_add hi1 hi2,
    integral_cos_nat_mul hn, zero_add, integral_cos_mul_cos (2 * m) n]
  split_ifs with h1 h2
  · omega
  · rfl
  · simp

/-- `∫_0^{2π} cos(m x) cos(n x) sin(m x) sin(n x) dx`: for `m ≥ 1, n ≥ 1`, equals `π / 4` if
`m = n` and `0` otherwise. -/
theorem integral_cos_cos_sin_sin {m n : ℕ} (hm : m ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π),
      Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) *
        Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x) =
      if m = n then π / 4 else 0 := by
  have hEq : (fun x : ℝ ↦ Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) *
      Real.sin ((m : ℝ) * x) * Real.sin ((n : ℝ) * x)) =
      fun x ↦ (Real.sin (((2 * m : ℕ) : ℝ) * x) * Real.sin (((2 * n : ℕ) : ℝ) * x)) / 4 := by
    ext x
    have h1 := Real.sin_two_mul ((m : ℝ) * x)
    have h2 := Real.sin_two_mul ((n : ℝ) * x)
    have hm' : 2 * ((m : ℝ) * x) = ((2 * m : ℕ) : ℝ) * x := by push_cast; ring
    have hn' : 2 * ((n : ℝ) * x) = ((2 * n : ℕ) : ℝ) * x := by push_cast; ring
    rw [hm'] at h1
    rw [hn'] at h2
    rw [h1, h2]; ring
  rw [hEq, intervalIntegral.integral_div, integral_sin_mul_sin (2 * m) (2 * n)]
  by_cases hmn : m = n
  · subst hmn
    simp [hm]
  · simp [hmn]

/-- `∫_0^{2π} cos(m x)^2 cos(n x)^2 dx`: for `m ≥ 1, n ≥ 1`, equals `3π / 4` if `m = n` and
`π / 2` otherwise. -/
theorem integral_cos_sq_mul_cos_sq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x) ^ 2 =
      if m = n then 3 * π / 4 else π / 2 := by
  have hEq : (fun x : ℝ ↦ Real.cos ((m : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x) ^ 2) =
      fun x ↦ (1 + Real.cos (((2 * m : ℕ) : ℝ) * x) + Real.cos (((2 * n : ℕ) : ℝ) * x) +
        Real.cos (((2 * m : ℕ) : ℝ) * x) * Real.cos (((2 * n : ℕ) : ℝ) * x)) / 4 := by
    ext x
    have h1 := Real.cos_two_mul ((m : ℝ) * x)
    have h2 := Real.cos_two_mul ((n : ℝ) * x)
    have hm' : 2 * ((m : ℝ) * x) = ((2 * m : ℕ) : ℝ) * x := by push_cast; ring
    have hn' : 2 * ((n : ℝ) * x) = ((2 * n : ℕ) : ℝ) * x := by push_cast; ring
    rw [hm'] at h1
    rw [hn'] at h2
    rw [h1, h2]; ring
  rw [hEq, intervalIntegral.integral_div]
  have hc1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hcm : IntervalIntegrable (fun x : ℝ ↦ Real.cos (((2 * m : ℕ) : ℝ) * x)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hcn : IntervalIntegrable (fun x : ℝ ↦ Real.cos (((2 * n : ℕ) : ℝ) * x)) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hcmn : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos (((2 * m : ℕ) : ℝ) * x) * Real.cos (((2 * n : ℕ) : ℝ) * x))
      volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [intervalIntegral.integral_add ((hc1.add hcm).add hcn) hcmn,
    intervalIntegral.integral_add (hc1.add hcm) hcn,
    intervalIntegral.integral_add hc1 hcm]
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
    integral_cos_nat_mul (by omega), integral_cos_nat_mul (by omega),
    integral_cos_mul_cos (2 * m) (2 * n)]
  by_cases hmn : m = n
  · subst hmn
    have h2m : 2 * m ≠ 0 := by omega
    simp only [↓reduceIte, h2m]
    ring
  · have h2 : 2 * m ≠ 2 * n := by omega
    simp only [hmn, h2, ↓reduceIte]
    ring

/-- `∫_0^{2π} cos(m x)^2 sin(n x)^2 dx`: for `m ≥ 1, n ≥ 1`, equals `π / 4` if `m = n` and
`π / 2` otherwise. -/
theorem integral_cos_sq_mul_sin_sq {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((m : ℝ) * x) ^ 2 * Real.sin ((n : ℝ) * x) ^ 2 =
      if m = n then π / 4 else π / 2 := by
  have hEq : (fun x : ℝ ↦ Real.cos ((m : ℝ) * x) ^ 2 * Real.sin ((n : ℝ) * x) ^ 2) =
      fun x ↦ Real.cos ((m : ℝ) * x) ^ 2 -
        Real.cos ((m : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x) ^ 2 := by
    ext x
    have := Real.sin_sq_add_cos_sq ((n : ℝ) * x)
    nlinarith
  have hi1 : IntervalIntegrable (fun x : ℝ ↦ Real.cos ((m : ℝ) * x) ^ 2) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  have hi2 : IntervalIntegrable
      (fun x : ℝ ↦ Real.cos ((m : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x) ^ 2) volume 0 (2 * π) :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  rw [hEq, intervalIntegral.integral_sub hi1 hi2,
    integral_cos_sq_nat_mul hm, integral_cos_sq_mul_cos_sq hm hn]
  split_ifs <;> ring

/-- `∫_0^{2π} cos(m x) cos(n x) sin(m x) dx = 0` for all `m, n : ℕ`. -/
theorem integral_cos_mul_cos_mul_sin (m n : ℕ) :
    ∫ x in (0 : ℝ)..(2 * π),
      Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) * Real.sin ((m : ℝ) * x) = 0 := by
  have hEq : (fun x : ℝ ↦ Real.cos ((m : ℝ) * x) * Real.cos ((n : ℝ) * x) *
      Real.sin ((m : ℝ) * x)) =
      fun x ↦ (Real.cos ((n : ℝ) * x) * Real.sin (((2 * m : ℕ) : ℝ) * x)) / 2 := by
    ext x
    have h1 := Real.sin_two_mul ((m : ℝ) * x)
    have hm' : 2 * ((m : ℝ) * x) = ((2 * m : ℕ) : ℝ) * x := by push_cast; ring
    rw [hm'] at h1
    rw [h1]; ring
  rw [hEq, intervalIntegral.integral_div, integral_cos_mul_sin n (2 * m), zero_div]

/-- `∫_0^{2π} cos(n x)^3 dx = 0` for `n ≥ 1`. -/
theorem integral_cos_cube_nat_mul {n : ℕ} (hn : n ≠ 0) :
    ∫ x in (0 : ℝ)..(2 * π), Real.cos ((n : ℝ) * x) ^ 3 = 0 := by
  have h : (fun x : ℝ ↦ Real.cos ((n : ℝ) * x) ^ 3) =
      fun x ↦ Real.cos ((n : ℝ) * x) ^ 2 * Real.cos ((n : ℝ) * x) := by
    ext x; ring
  rw [h, integral_cos_sq_mul_cos hn]
  simp [show 2 * n ≠ n by omega]

end Papers.arxiv_2406_04884
