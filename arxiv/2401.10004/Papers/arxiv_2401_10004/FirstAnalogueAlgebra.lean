module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael Díaz, "Continuous Analogues for the
   Pochhammer Symbol", arXiv:2401.10004, https://arxiv.org/abs/2401.10004. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_10004.Defs

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-!
# Section 3: Algebraic Properties, Differential Recurrences, and Gaussian Integral

This module formalizes the polynomial continuity, truncated-exponential evaluation, algebraic
specializations, exponential limit laws, differential recurrences, and standard normal expectation
representation for the first continuous analogue `\widetilde{r}(x, y, n)` from Section 3 of
Rafael Díaz, *Continuous Analogues for the Pochhammer Symbol* (`arXiv:2401.10004`):

## Main declarations

* `Papers.«arxiv-2401.10004».continuous_rTilde`, `Papers.«arxiv-2401.10004».rTilde_zero`,
  `Papers.«arxiv-2401.10004».rTilde_one`, `Papers.«arxiv-2401.10004».rTilde_zero_right`,
  `Papers.«arxiv-2401.10004».rTilde_zero_left`,
  `Papers.«arxiv-2401.10004».rTilde_eq_mul_truncExp`: continuity, boundary evaluations, and
  truncated exponential representation (Theorem `\label{r4}`).
* `Papers.«arxiv-2401.10004».rTilde_one_one`, `Papers.«arxiv-2401.10004».rTilde_one_two`,
  `Papers.«arxiv-2401.10004».rTilde_x_one`, `Papers.«arxiv-2401.10004».rTilde_x_neg_one`,
  `Papers.«arxiv-2401.10004».rTilde_sq_two_mul`,
  `Papers.«arxiv-2401.10004».rTilde_x_two_mul_inv_sq`, `Papers.«arxiv-2401.10004».rTilde_smul`,
  `Papers.«arxiv-2401.10004».rTilde_homog_y`: algebraic specializations and homogeneity
  (Example `\label{1812b}`).
* `Papers.«arxiv-2401.10004».tendsto_rTilde_div_pow`,
  `Papers.«arxiv-2401.10004».tendsto_pow_mul_rTilde_inv`: exponential limit laws
  (Corollary `\label{80124d}`).
* `Papers.«arxiv-2401.10004».pochhammerSymbol_succ_recurrence`,
  `Papers.«arxiv-2401.10004».deriv_pochhammerSymbol_left`,
  `Papers.«arxiv-2401.10004».deriv_pochhammerSymbol_right`,
  `Papers.«arxiv-2401.10004».prop_1812a_a`, `Papers.«arxiv-2401.10004».prop_1812a_b`,
  `Papers.«arxiv-2401.10004».prop_1812a_c`: discrete recurrence and partial derivative relations
  (Proposition `\label{1812a}`).
* `Papers.«arxiv-2401.10004».rTilde_one_eq_gaussian_integral`: standard Gaussian expectation
  identity for `\widetilde{r}(1, y, n)` (Theorem, lines 326–331).

## Source correspondence

* Formalizes Section 3 (Theorem 7 through Theorem 11) of `main.tex` (`arXiv:2401.10004v2`).
-/

@[expose] public section

namespace Papers.arxiv_2401_10004

open Filter MeasureTheory Set
open scoped Nat Topology

/-! ### Theorem `\label{r4}`: Continuity, Boundary Evaluations, and Truncated Exponential Form -/

/-- For each `n : ℕ`, `(x, y) ↦ \widetilde{r}(x, y, n)` is a polynomial and hence continuous on
`ℝ × ℝ`. -/
theorem continuous_rTilde (n : ℕ) : Continuous (fun p : ℝ × ℝ ↦ rTilde p.1 p.2 n) := by
  simp only [rTilde_def]
  fun_prop

/-- Boundary value `\widetilde{r}(x, y, 0) = 1`. -/
@[simp, grind =]
theorem rTilde_zero {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R) : rTilde x y 0 = 1 := by
  simp [rTilde_def]

/-- Boundary value `\widetilde{r}(x, y, 1) = x`. -/
@[simp, grind =]
theorem rTilde_one {R : Type*} [CommRing R] [Algebra ℚ R] (x y : R) : rTilde x y 1 = x := by
  simp [rTilde_def, Finset.sum_range_succ]

/-- For `0 < n`, `\widetilde{r}(x, 0, n) = x ^ n`. -/
theorem rTilde_zero_right {R : Type*} [CommRing R] [Algebra ℚ R] (x : R) {n : ℕ} (hn : 0 < n) :
    rTilde x 0 n = x ^ n := by
  let _ := hn
  rw [rTilde_def, Finset.sum_eq_single n]
  · simp
  · intro k hk hkn
    have hlt : k < n := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkn
    simp [zero_pow (Nat.sub_ne_zero_of_lt hlt)]
  · intro hnmem; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self n)) hnmem

/-- For `0 < n`, `\widetilde{r}(0, y, n) = 0`. -/
theorem rTilde_zero_left {R : Type*} [CommRing R] [Algebra ℚ R] (y : R) {n : ℕ} (hn : 0 < n) :
    rTilde 0 y n = 0 := by
  rw [rTilde_def]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'; simp
  · simp [zero_pow hk.ne']

/-- Truncated exponential representation `\widetilde{r}(x, y, n) = x^n e_{n-1}(y(n-1)^2/(2x))` for
`0 < n` and `x ≠ 0`. -/
theorem rTilde_eq_mul_truncExp (x y : ℝ) {n : ℕ} (hn : 0 < n) (hx : x ≠ 0) :
    rTilde x y n = x ^ n * truncExp (n - 1) (y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [rTilde_def, Finset.sum_range_succ', rTildeCoeff_succ_zero, map_zero, zero_mul, zero_mul,
    add_zero, ← Finset.sum_range_reflect]
  simp only [Nat.succ_sub_one, truncExp_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hkle : m - j + 1 ≤ m + 1 := Nat.succ_le_succ (Nat.sub_le m j)
  have hsub : m + 1 - (m - j + 1) = j := by omega
  have hcast : (((m + 1 : ℕ) : ℚ) - 1) = (m : ℚ) := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  rw [rTildeCoeff_def, ite_eq_right (by omega), ite_eq_left ⟨Nat.succ_pos _, hkle⟩, hsub, hcast]
  simp only [map_div₀, map_pow, map_natCast, map_mul, map_ofNat]
  have hxpow : x ^ (m - j + 1) = x ^ (m + 1) * (x⁻¹) ^ j := by
    calc x ^ (m - j + 1) = x ^ (m - j + 1) * (x ^ j * (x⁻¹) ^ j) := by
          rw [← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
      _ = (x ^ (m - j + 1) * x ^ j) * (x⁻¹) ^ j := by ring
      _ = x ^ (m + 1) * (x⁻¹) ^ j := by rw [← pow_add, show m - j + 1 + j = m + 1 by omega]
  rw [hxpow, div_pow, mul_pow, mul_pow, ← pow_mul, inv_pow]; field_simp [hx]

/-! ### Example `\label{1812b}` and Corollary `\label{80124d}` -/

/-- Specialization `\widetilde{r}(1, 1, n) = e_{n-1}((n-1)^2 / 2)` for `0 < n`. -/
theorem rTilde_one_one {n : ℕ} (hn : 0 < n) :
    rTilde (1 : ℝ) 1 n = truncExp (n - 1) (((n - 1 : ℕ) : ℝ) ^ 2 / 2) := by
  rw [rTilde_eq_mul_truncExp 1 1 hn one_ne_zero]; ring_nf

/-- Specialization `\widetilde{r}(1, 2, n) = e_{n-1}((n-1)^2)` for `0 < n`. -/
theorem rTilde_one_two {n : ℕ} (hn : 0 < n) :
    rTilde (1 : ℝ) 2 n = truncExp (n - 1) (((n - 1 : ℕ) : ℝ) ^ 2) := by
  rw [rTilde_eq_mul_truncExp 1 2 hn one_ne_zero]; ring_nf

/-- Specialization `\widetilde{r}(x, 1, n) = x^n e_{n-1}((n-1)^2 / (2x))` for `x ≠ 0` and
`0 < n`. -/
theorem rTilde_x_one {x : ℝ} (hx : x ≠ 0) {n : ℕ} (hn : 0 < n) :
    rTilde x 1 n = x ^ n * truncExp (n - 1) (((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x)) := by
  rw [rTilde_eq_mul_truncExp x 1 hn hx, one_mul]

/-- Specialization `\widetilde{r}(x, -1, n) = x^n e_{n-1}(-(n-1)^2 / (2x))` for `x ≠ 0` and
`0 < n`. -/
theorem rTilde_x_neg_one {x : ℝ} (hx : x ≠ 0) {n : ℕ} (hn : 0 < n) :
    rTilde x (-1) n = x ^ n * truncExp (n - 1) (-(((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x))) := by
  rw [rTilde_eq_mul_truncExp x (-1) hn hx]; congr 2; ring

/-- Specialization `\widetilde{r}((n-1)^2, 2y, n) = (n-1)^{2n} e_{n-1}(y)` for all `n : ℕ`. -/
theorem rTilde_sq_two_mul (y : ℝ) (n : ℕ) :
    rTilde (((n - 1 : ℕ) : ℝ) ^ 2) (2 * y) n =
      ((n - 1 : ℕ) : ℝ) ^ (2 * n) * truncExp (n - 1) y := by
  rcases eq_or_ne n 0 with rfl | hn0
  · simp [truncExp_def]
  rcases eq_or_ne n 1 with rfl | hn1
  · simp
  have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rTilde_eq_mul_truncExp _ _ (by omega) (pow_ne_zero 2 hne1), ← pow_mul]; congr 2
  field_simp [hne1]

/-- Specialization `\widetilde{r}(x, 2(n-1)^{-2}, n) = x^n e_{n-1}(x^{-1})` for `x ≠ 0` and
`2 ≤ n`. -/
theorem rTilde_x_two_mul_inv_sq {x : ℝ} (hx : x ≠ 0) {n : ℕ} (hn : 2 ≤ n) :
    rTilde x (2 * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹) n = x ^ n * truncExp (n - 1) x⁻¹ := by
  have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rTilde_eq_mul_truncExp x _ (by omega) hx]; congr 2; field_simp [hx, hne1]

/-- Homogeneity `\widetilde{r}(a x, a y, n) = a^n \widetilde{r}(x, y, n)` over any commutative
`ℚ`-algebra `R`. -/
theorem rTilde_smul {R : Type*} [CommRing R] [Algebra ℚ R] (a x y : R) (n : ℕ) :
    rTilde (a * x) (a * y) n = a ^ n * rTilde x y n := by
  rw [rTilde_def, rTilde_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [mul_pow, mul_pow]
  calc algebraMap ℚ R (rTildeCoeff n k) * (a ^ k * x ^ k) * (a ^ (n - k) * y ^ (n - k))
      = (a ^ k * a ^ (n - k)) * (algebraMap ℚ R (rTildeCoeff n k) * x ^ k * y ^ (n - k)) := by
        ring
    _ = a ^ n * (algebraMap ℚ R (rTildeCoeff n k) * x ^ k * y ^ (n - k)) := by
        rw [← pow_add, Nat.add_sub_of_le hkn]

/-- Scaling in the second variable `\widetilde{r}(x, y, n) = y^n \widetilde{r}(x/y, 1, n)` for
`y ≠ 0`. -/
theorem rTilde_homog_y (x : ℝ) {y : ℝ} (hy : y ≠ 0) (n : ℕ) :
    rTilde x y n = y ^ n * rTilde (x / y) 1 n := by
  have h := rTilde_smul y (x / y) 1 n; rwa [mul_div_cancel₀ x hy, mul_one] at h

private lemma tendsto_truncExp_sub_one (y : ℝ) :
    Tendsto (fun n : ℕ ↦ truncExp (n - 1) y) atTop (𝓝 (Real.exp y)) := by
  have hsum : Tendsto (fun m : ℕ ↦ ∑ k ∈ Finset.range m, y ^ k / (k.factorial : ℝ)) atTop
      (𝓝 (Real.exp y)) := by
    rw [Real.exp_eq_exp_ℝ]; exact (NormedSpace.expSeries_div_hasSum_exp y).tendsto_sum_nat
  have hidx : Tendsto (fun n : ℕ ↦ (n - 1) + 1) atTop atTop :=
    Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨b + 1, fun _ hn ↦ by omega⟩
  simpa only [Function.comp_def, truncExp_def] using hsum.comp hidx

/-- Exponential limit `\lim_{n \to \infty} \widetilde{r}((n-1)^2, 2y, n) / (n-1)^{2n} = e^y`. -/
theorem tendsto_rTilde_div_pow (y : ℝ) :
    Tendsto (fun n : ℕ ↦ rTilde (((n - 1 : ℕ) : ℝ) ^ 2) (2 * y) n /
      (((n - 1 : ℕ) : ℝ) ^ (2 * n))) atTop (𝓝 (Real.exp y)) := by
  refine (tendsto_truncExp_sub_one y).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hne : ((n - 1 : ℕ) : ℝ) ^ (2 * n) ≠ 0 := by
    have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega); positivity
  rw [rTilde_sq_two_mul y n, mul_div_cancel_left₀ _ hne]

/-- Exponential limit `\lim_{n \to \infty} x^n \widetilde{r}(x^{-1}, 2(n-1)^{-2}, n) = e^x` for
`x ≠ 0`. -/
theorem tendsto_pow_mul_rTilde_inv {x : ℝ} (hx : x ≠ 0) :
    Tendsto (fun n : ℕ ↦ x ^ n * rTilde x⁻¹ (2 * (((n - 1 : ℕ) : ℝ) ^ 2)⁻¹) n) atTop
      (𝓝 (Real.exp x)) := by
  refine (tendsto_truncExp_sub_one x).congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  rw [rTilde_x_two_mul_inv_sq (inv_ne_zero hx) hn, inv_inv, ← mul_assoc, ← mul_pow,
    mul_inv_cancel₀ hx, one_pow, one_mul]

/-! ### Discrete Recurrence, Partial Derivatives, and Proposition `\label{1812a}` -/

/-- Left-factored recurrence `r(x, y, n + 1) = (x + n y) r(x, y, n)`. -/
theorem pochhammerSymbol_succ_recurrence {R : Type*} [CommRing R] (x y : R) (n : ℕ) :
    pochhammerSymbol x y (n + 1) = (x + (n : R) * y) * pochhammerSymbol x y n := by
  rw [pochhammerSymbol_succ_right, mul_comm]

private lemma hasDerivAt_pochhammerSymbol_left (x y : ℝ) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ pochhammerSymbol t y n)
      (∑ i ∈ Finset.range n,
        pochhammerSymbol x y i * pochhammerSymbol (x + (i + 1 : ℕ) * y) y (n - i - 1)) x := by
  induction n with
  | zero => simpa [pochhammerSymbol_zero] using (hasDerivAt_const x (1 : ℝ))
  | succ n ih =>
    have hlin : HasDerivAt (fun t : ℝ ↦ t + (n : ℝ) * y) 1 x := by
      simpa using (hasDerivAt_id x).add_const ((n : ℝ) * y)
    have hprod := ih.mul hlin
    have hfun : ((fun t : ℝ ↦ pochhammerSymbol t y n) * fun t : ℝ ↦ t + (n : ℝ) * y) =
        (fun t : ℝ ↦ pochhammerSymbol t y (n + 1)) :=
      funext fun t ↦ (pochhammerSymbol_succ_right t y n).symm
    rw [hfun] at hprod; convert hprod using 1
    rw [Finset.sum_range_succ, show n + 1 - n - 1 = 0 by omega, pochhammerSymbol_zero, mul_one,
      Finset.sum_mul]
    congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hin : i < n := Finset.mem_range.mp hi
    rw [show n + 1 - i - 1 = (n - i - 1) + 1 by omega, pochhammerSymbol_succ_right, ← mul_assoc]
    congr 1
    have hcast : ((i + 1 : ℕ) : ℝ) + ((n - i - 1 : ℕ) : ℝ) = (n : ℝ) := by
      exact_mod_cast (by omega : (i + 1) + (n - i - 1) = n)
    calc x + (i + 1 : ℕ) * y + ((n - i - 1 : ℕ) : ℝ) * y
        = x + (((i + 1 : ℕ) : ℝ) + ((n - i - 1 : ℕ) : ℝ)) * y := by ring
      _ = x + (n : ℝ) * y := by rw [hcast]

/-- Partial derivative `\partial r / \partial x (x, y, n)`. -/
theorem deriv_pochhammerSymbol_left (x y : ℝ) (n : ℕ) :
    deriv (fun t : ℝ ↦ pochhammerSymbol t y n) x =
      ∑ i ∈ Finset.range n,
        pochhammerSymbol x y i * pochhammerSymbol (x + (i + 1 : ℕ) * y) y (n - i - 1) :=
  (hasDerivAt_pochhammerSymbol_left x y n).deriv

private lemma hasDerivAt_pochhammerSymbol_right (x y : ℝ) (n : ℕ) :
    HasDerivAt (fun t : ℝ ↦ pochhammerSymbol x t n)
      (∑ i ∈ Finset.Ico 1 n, (i : ℝ) * pochhammerSymbol x y i *
        pochhammerSymbol (x + (i + 1 : ℕ) * y) y (n - i - 1)) y := by
  induction n with
  | zero => simpa [pochhammerSymbol_zero] using (hasDerivAt_const y (1 : ℝ))
  | succ n ih =>
    have hlin : HasDerivAt (fun t : ℝ ↦ x + (n : ℝ) * t) (n : ℝ) y := by
      simpa using ((hasDerivAt_id y).const_mul (n : ℝ)).const_add x
    have hprod := ih.mul hlin
    have hfun : ((fun t : ℝ ↦ pochhammerSymbol x t n) * fun t : ℝ ↦ x + (n : ℝ) * t) =
        (fun t : ℝ ↦ pochhammerSymbol x t (n + 1)) :=
      funext fun t ↦ (pochhammerSymbol_succ_right x t n).symm
    rw [hfun] at hprod; convert hprod using 1
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Finset.sum_Ico_succ_top hn, show n + 1 - n - 1 = 0 by omega, pochhammerSymbol_zero,
        mul_one, Finset.sum_mul]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hin : i < n := (Finset.mem_Ico.mp hi).2
        rw [show n + 1 - i - 1 = (n - i - 1) + 1 by omega, pochhammerSymbol_succ_right, ← mul_assoc]
        congr 1
        have hcast : ((i + 1 : ℕ) : ℝ) + ((n - i - 1 : ℕ) : ℝ) = (n : ℝ) := by
          exact_mod_cast (by omega : (i + 1) + (n - i - 1) = n)
        calc x + (i + 1 : ℕ) * y + ((n - i - 1 : ℕ) : ℝ) * y
            = x + (((i + 1 : ℕ) : ℝ) + ((n - i - 1 : ℕ) : ℝ)) * y := by ring
          _ = x + (n : ℝ) * y := by rw [hcast]
      · exact mul_comm _ _

/-- Partial derivative `\partial r / \partial y (x, y, n)`. -/
theorem deriv_pochhammerSymbol_right (x y : ℝ) (n : ℕ) :
    deriv (fun t : ℝ ↦ pochhammerSymbol x t n) y =
      ∑ i ∈ Finset.Ico 1 n, (i : ℝ) * pochhammerSymbol x y i *
        pochhammerSymbol (x + (i + 1 : ℕ) * y) y (n - i - 1) :=
  (hasDerivAt_pochhammerSymbol_right x y n).deriv

/-- Step recursion for `\widetilde{r}(x, y, n + 1)` when `2 ≤ n`. -/
theorem prop_1812a_a (x y : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    rTilde x y (n + 1) =
      x * rTilde x (((n : ℝ) ^ 2 / (((n - 1 : ℕ) : ℝ) ^ 2)) * y) n +
        (n : ℝ) ^ (2 * n) * x * y ^ n / (2 ^ n * (n.factorial : ℝ)) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [rTilde_zero_left]
  have hne1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [rTilde_eq_mul_truncExp x y (Nat.succ_pos n) hx,
    rTilde_eq_mul_truncExp x _ (by omega) hx]
  have harg : (((n : ℝ) ^ 2 / (((n - 1 : ℕ) : ℝ) ^ 2)) * y) * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * x) =
      y * (n : ℝ) ^ 2 / (2 * x) := by field_simp [hx, hne1]
  rw [Nat.succ_sub_one, truncExp_def, Finset.sum_range_succ, mul_add, harg]
  congr 1
  · rw [truncExp_def, show n - 1 + 1 = n by omega, pow_succ']; ring
  · rw [pow_succ', div_pow, mul_pow, mul_pow, ← pow_mul]; field_simp [hx]

private lemma rTildeCoeff_step_identity {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n - 1) :
    ((n - k : ℕ) : ℝ) * algebraMap ℚ ℝ (rTildeCoeff n k) =
      (((n - 1 : ℕ) : ℝ) ^ 2 / 2) * algebraMap ℚ ℝ (rTildeCoeff (n - 1) k) *
        (((n - 1 : ℕ) : ℝ) ^ 2 / (((n - 2 : ℕ) : ℝ) ^ 2)) ^ (n - 1 - k) := by
  have hk_pos : 0 < k := by omega
  have hsub_eq : n - k = (n - 1 - k) + 1 := by omega
  have hn2_ne : ((n - 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hcast1 : ((n : ℚ) - 1) = ((n - 1 : ℕ) : ℚ) := by rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hcast2 : (((n - 1 : ℕ) : ℚ) - 1) = ((n - 2 : ℕ) : ℚ) := by
    have haux : ((n - 2 : ℕ) : ℚ) + 1 = ((n - 1 : ℕ) : ℚ) := by
      exact_mod_cast (by omega : (n - 2) + 1 = n - 1)
    linarith
  rw [rTildeCoeff_def, ite_eq_right (by omega), ite_eq_left ⟨hk_pos, by omega⟩,
    rTildeCoeff_def, ite_eq_right (by omega), ite_eq_left ⟨hk_pos, hkn⟩, hsub_eq, hcast1, hcast2]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, map_div₀, map_pow,
    map_natCast, map_mul, map_add, map_one, map_ofNat]
  rw [show 2 * ((n - 1 - k) + 1) = 2 + 2 * (n - 1 - k) by ring, pow_add, pow_succ', div_pow,
    ← pow_mul]
  have hfac_ne : (((n - 1 - k).factorial : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnk_ne : ((n - 1 - k : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn2_ne, hfac_ne, hnk_ne]
  rw [← pow_mul, pow_succ']; ring

/-- Euler-type partial differential relation in `x` for `3 ≤ n`. -/
theorem prop_1812a_b (x y : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    x * deriv (fun t ↦ rTilde t y n) x =
      (n : ℝ) * rTilde x y n -
        (((n - 1 : ℕ) : ℝ) ^ 2 * y / 2) *
          rTilde x ((((n - 1 : ℕ) : ℝ) ^ 2 / (((n - 2 : ℕ) : ℝ) ^ 2)) * y) (n - 1) := by
  have hd : HasDerivAt (fun t : ℝ ↦ rTilde t y n)
      (∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ ℝ (rTildeCoeff n k) * ((k : ℝ) * x ^ (k - 1)) * y ^ (n - k)) x := by
    simp only [rTilde_def]
    refine HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun k _ ↦ ?_
    exact ((hasDerivAt_pow k x).const_mul (algebraMap ℚ ℝ (rTildeCoeff n k))).mul_const _
  rw [hd.deriv, Finset.mul_sum]
  have hsplit : ∑ k ∈ Finset.range (n + 1),
      x * (algebraMap ℚ ℝ (rTildeCoeff n k) * ((k : ℝ) * x ^ (k - 1)) * y ^ (n - k)) =
      ∑ k ∈ Finset.range (n + 1),
        ((n : ℝ) - ((n - k : ℕ) : ℝ)) *
          (algebraMap ℚ ℝ (rTildeCoeff n k) * x ^ k * y ^ (n - k)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hcast : (n : ℝ) - ((n - k : ℕ) : ℝ) = (k : ℝ) := by
      have : (k : ℝ) + ((n - k : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.add_sub_of_le hkn
      linarith
    rw [hcast]
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · simp
    · calc x * (algebraMap ℚ ℝ (rTildeCoeff n k) * ((k : ℝ) * x ^ (k - 1)) * y ^ (n - k))
          = (k : ℝ) * (algebraMap ℚ ℝ (rTildeCoeff n k) * (x ^ (k - 1) * x) * y ^ (n - k)) := by
            ring
        _ = (k : ℝ) * (algebraMap ℚ ℝ (rTildeCoeff n k) * x ^ k * y ^ (n - k)) := by
            rw [← pow_succ, Nat.sub_add_cancel hkpos]
  rw [hsplit]
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, ← rTilde_def]
  congr 1
  rw [Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
  have hR : rTilde x ((((n - 1 : ℕ) : ℝ) ^ 2 / (((n - 2 : ℕ) : ℝ) ^ 2)) * y) (n - 1) =
      ∑ k ∈ Finset.range n, algebraMap ℚ ℝ (rTildeCoeff (n - 1) k) * x ^ k *
        ((((n - 1 : ℕ) : ℝ) ^ 2 / (((n - 2 : ℕ) : ℝ) ^ 2)) * y) ^ (n - 1 - k) := by
    rw [rTilde_def, show (n - 1) + 1 = n by omega]
  rw [hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hc1 : rTildeCoeff n 0 = 0 := by rw [rTildeCoeff_def]; simp; omega
    have hc2 : rTildeCoeff (n - 1) 0 = 0 := by rw [rTildeCoeff_def]; simp; omega
    simp [hc1, hc2]
  · calc ((n - k : ℕ) : ℝ) * (algebraMap ℚ ℝ (rTildeCoeff n k) * x ^ k * y ^ (n - k))
        = (((n - k : ℕ) : ℝ) * algebraMap ℚ ℝ (rTildeCoeff n k)) * x ^ k *
            (y ^ (n - 1 - k) * y) := by
          rw [show n - k = (n - 1 - k) + 1 by omega, pow_succ]; ring
      _ = ((((n - 1 : ℕ) : ℝ) ^ 2 / 2) * algebraMap ℚ ℝ (rTildeCoeff (n - 1) k) *
            (((n - 1 : ℕ) : ℝ) ^ 2 / (((n - 2 : ℕ) : ℝ) ^ 2)) ^ (n - 1 - k)) * x ^ k *
            (y ^ (n - 1 - k) * y) := by
          rw [rTildeCoeff_step_identity hn hkpos hkn]
      _ = (((n - 1 : ℕ) : ℝ) ^ 2 * y / 2) *
            (algebraMap ℚ ℝ (rTildeCoeff (n - 1) k) * x ^ k *
              ((((n - 1 : ℕ) : ℝ) ^ 2 / (((n - 2 : ℕ) : ℝ) ^ 2)) * y) ^ (n - 1 - k)) := by
          rw [mul_pow]; ring

/-- Partial derivative relation in `y` for `3 ≤ n`. -/
theorem prop_1812a_c (x y : ℝ) {n : ℕ} (hn : 3 ≤ n) :
    deriv (fun t ↦ rTilde x t n) y =
      (((n - 1 : ℕ) : ℝ) ^ 2 / 2) *
        rTilde x ((((n - 1 : ℕ) : ℝ) ^ 2 / (((n - 2 : ℕ) : ℝ) ^ 2)) * y) (n - 1) := by
  have hd : HasDerivAt (fun t : ℝ ↦ rTilde x t n)
      (∑ k ∈ Finset.range (n + 1),
        algebraMap ℚ ℝ (rTildeCoeff n k) * x ^ k * (((n - k : ℕ) : ℝ) * y ^ (n - k - 1))) y := by
    simp only [rTilde_def]
    refine HasDerivAt.fun_sum (u := Finset.range (n + 1)) fun k _ ↦ ?_
    exact (hasDerivAt_pow (n - k) y).const_mul _
  rw [hd.deriv, Finset.sum_range_succ, Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
  have hR : rTilde x ((((n - 1 : ℕ) : ℝ) ^ 2 / (((n - 2 : ℕ) : ℝ) ^ 2)) * y) (n - 1) =
      ∑ k ∈ Finset.range n, algebraMap ℚ ℝ (rTildeCoeff (n - 1) k) * x ^ k *
        ((((n - 1 : ℕ) : ℝ) ^ 2 / (((n - 2 : ℕ) : ℝ) ^ 2)) * y) ^ (n - 1 - k) := by
    rw [rTilde_def, show (n - 1) + 1 = n by omega]
  rw [hR, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n - 1 := by have := Finset.mem_range.mp hk; omega
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hc1 : rTildeCoeff n 0 = 0 := by rw [rTildeCoeff_def]; simp; omega
    have hc2 : rTildeCoeff (n - 1) 0 = 0 := by rw [rTildeCoeff_def]; simp; omega
    simp [hc1, hc2]
  · rw [show n - k - 1 = n - 1 - k by omega, mul_pow,
      show algebraMap ℚ ℝ (rTildeCoeff n k) * x ^ k * (((n - k : ℕ) : ℝ) * y ^ (n - 1 - k)) =
        (((n - k : ℕ) : ℝ) * algebraMap ℚ ℝ (rTildeCoeff n k)) * x ^ k * y ^ (n - 1 - k) by ring,
      rTildeCoeff_step_identity hn hkpos hkn]; ring

/-! ### Gaussian Expectation Representation -/

private lemma doubleFactorial_two_mul_sub_one_div_factorial (k : ℕ) :
    ((2 * k - 1 : ℕ)‼ : ℝ) / ((2 * k).factorial : ℝ) =
      1 / ((2 : ℝ) ^ k * (k.factorial : ℝ)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h3 : (2 * k + 1)‼ = (2 * k + 1) * (2 * k - 1)‼ := by
      simpa using Nat.doubleFactorial_add_one (2 * k)
    rw [show 2 * (k + 1) - 1 = 2 * k + 1 by omega, h3,
      show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ k]
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hne1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hne2 : ((k : ℝ) + 1) ≠ 0 := by positivity
    have hne3 : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hne4 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [div_eq_iff (by positivity)] at ih
    rw [div_eq_iff (by positivity), ih, pow_succ']; field_simp [hne1, hne2, hne3, hne4]; ring

private lemma integrable_pow_mul_exp_neg_half_sq (m : ℕ) :
    Integrable (fun t : ℝ ↦ t ^ m * Real.exp (-(t ^ 2 / 2))) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1 / 2 : ℝ)) (by norm_num) (s := (m : ℝ))
    (by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  refine h.congr (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only; rw [Real.rpow_natCast]; congr 2; ring

private lemma integral_even_pow_mul_exp_neg_half_sq (k : ℕ) :
    ∫ t : ℝ, t ^ (2 * k) * Real.exp (-(t ^ 2 / 2)) =
      Real.sqrt (2 * Real.pi) * ((2 * k - 1 : ℕ)‼ : ℝ) := by
  have hint := integrable_pow_mul_exp_neg_half_sq (2 * k)
  have hsplit := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hint
  have heven : ∫ t in (Ioi (0 : ℝ))ᶜ, t ^ (2 * k) * Real.exp (-(t ^ 2 / 2)) =
      ∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-(t ^ 2 / 2)) := by
    rw [compl_Ioi]
    have hneg := integral_comp_neg_Ioi (0 : ℝ) (fun t : ℝ ↦ t ^ (2 * k) * Real.exp (-(t ^ 2 / 2)))
    simp only [neg_zero] at hneg; rw [← hneg]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_; simp [pow_mul]
  rw [heven, ← two_mul] at hsplit
  have hsub := integral_comp_rpow_Ioi_of_pos
    (g := fun u : ℝ ↦ u ^ ((k : ℝ) + 1 / 2 - 1) * Real.exp (-((1 / 2 : ℝ) * u))) zero_lt_two
  simp only [smul_eq_mul] at hsub
  have hcongr : ∫ t in Ioi (0 : ℝ), t ^ (2 * k) * Real.exp (-(t ^ 2 / 2)) =
      (1 / 2 : ℝ) * ∫ t in Ioi (0 : ℝ),
        (2 * t ^ ((2 : ℝ) - 1)) *
          ((t ^ (2 : ℝ)) ^ ((k : ℝ) + 1 / 2 - 1) * Real.exp (-((1 / 2 : ℝ) * t ^ (2 : ℝ)))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
    have hpow : t ^ (2 * k) = t ^ ((2 : ℝ) * ((k : ℝ) + 1 / 2 - 1) + 1) := by
      rw [← Real.rpow_natCast]; congr 1; push_cast; ring
    have ht1 : t ^ ((2 : ℝ) - 1) = t := by norm_num
    calc t ^ (2 * k) * Real.exp (-(t ^ 2 / 2))
        = (t ^ ((2 : ℝ) * ((k : ℝ) + 1 / 2 - 1)) * t) * Real.exp (-((1 / 2 : ℝ) * t ^ 2)) := by
          rw [hpow, Real.rpow_add ht, Real.rpow_one]; congr 2; ring
      _ = (1 / 2 : ℝ) * ((2 * t ^ ((2 : ℝ) - 1)) *
            ((t ^ (2 : ℝ)) ^ ((k : ℝ) + 1 / 2 - 1) * Real.exp (-((1 / 2 : ℝ) * t ^ (2 : ℝ))))) := by
          rw [← Real.rpow_mul ht.le]; simp_rw [Real.rpow_two t]; rw [ht1]; ring
  rw [← hsplit, hcongr, hsub,
    Real.integral_Ioi_zero_rpow_mul_exp_neg_mul (by positivity) (by norm_num),
    Real.Gamma_nat_add_half k]
  have hhalf_pow : ((1 / 2 : ℝ)) ^ (-((k : ℝ) + 1 / 2)) = (2 : ℝ) ^ k * Real.sqrt 2 := by
    rw [one_div, Real.inv_rpow zero_le_two, Real.rpow_neg zero_le_two, inv_inv,
      Real.rpow_add zero_lt_two, Real.rpow_natCast, ← one_div, ← Real.sqrt_eq_rpow]
  rw [hhalf_pow, Real.sqrt_mul zero_le_two]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  field_simp [h2k]

/-- Standard normal expectation identity
`\widetilde{r}(1, y, n) = (2π)^{-1/2} \int_{-\infty}^\infty 2\cosh_{2(n-1)}((n-1)\sqrt{y} t)`
`e^{-t^2/2} dt` for `0 < y` and `1 ≤ n`. -/
theorem rTilde_one_eq_gaussian_integral {y : ℝ} (hy : 0 < y) {n : ℕ} (hn : 1 ≤ n) :
    rTilde 1 y n = (Real.sqrt (2 * Real.pi))⁻¹ *
      ∫ t : ℝ, twoCoshTrunc (n - 1) (((n - 1 : ℕ) : ℝ) * Real.sqrt y * t) *
        Real.exp (-(t ^ 2 / 2)) := by
  have hcongr : (fun t : ℝ ↦ twoCoshTrunc (n - 1) (((n - 1 : ℕ) : ℝ) * Real.sqrt y * t) *
      Real.exp (-(t ^ 2 / 2))) =
      fun t : ℝ ↦ ∑ k ∈ Finset.range n,
        ((((n - 1 : ℕ) : ℝ) * Real.sqrt y) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
          (t ^ (2 * k) * Real.exp (-(t ^ 2 / 2))) := by
    ext t; rw [twoCoshTrunc_def, Nat.sub_add_cancel hn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [mul_pow]; ring
  rw [hcongr, MeasureTheory.integral_finsetSum _ fun k _ ↦
    (integrable_pow_mul_exp_neg_half_sq (2 * k)).const_mul _]
  have hpi : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  have h2k_ne : ∀ k : ℕ, (2 : ℝ) ^ k ≠ 0 := fun _ ↦ by positivity
  rw [rTilde_eq_mul_truncExp 1 y hn one_ne_zero, one_pow, one_mul, truncExp_def,
    Nat.sub_add_cancel hn, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [integral_const_mul, integral_even_pow_mul_exp_neg_half_sq k]
  have h1 : (((n - 1 : ℕ) : ℝ) * Real.sqrt y) ^ (2 * k) =
      (y * ((n - 1 : ℕ) : ℝ) ^ 2 / 2) ^ k * (2 : ℝ) ^ k := by
    rw [mul_pow, pow_mul ((n - 1 : ℕ) : ℝ), pow_mul (Real.sqrt y), Real.sq_sqrt hy.le, div_pow]
    field_simp [h2k_ne k]; ring
  refine (calc (Real.sqrt (2 * Real.pi))⁻¹ *
        (((((n - 1 : ℕ) : ℝ) * Real.sqrt y) ^ (2 * k) / ((2 * k).factorial : ℝ)) *
          (Real.sqrt (2 * Real.pi) * ((2 * k - 1 : ℕ)‼ : ℝ)))
      = (((n - 1 : ℕ) : ℝ) * Real.sqrt y) ^ (2 * k) *
          (((2 * k - 1 : ℕ)‼ : ℝ) / ((2 * k).factorial : ℝ)) := by field_simp [hpi]
    _ = ((y * ((n - 1 : ℕ) : ℝ) ^ 2 / 2) ^ k * (2 : ℝ) ^ k) *
          (1 / ((2 : ℝ) ^ k * (k.factorial : ℝ))) := by
        rw [h1, doubleFactorial_two_mul_sub_one_div_factorial]
    _ = (y * ((n - 1 : ℕ) : ℝ) ^ 2 / (2 * 1)) ^ k / (k.factorial : ℝ) := by
        field_simp [h2k_ne k]).symm

end Papers.arxiv_2401_10004

end
