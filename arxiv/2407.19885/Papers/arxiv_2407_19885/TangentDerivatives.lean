module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Explicit
   formulas related to Euler's product expansion for cosine function", arXiv:2407.19885 (v1),
   https://arxiv.org/abs/2407.19885. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19885.EulerTangent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.NumberTheory.LSeries.HurwitzZeta

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Higher Derivatives of Tangent, Hurwitz Zeta Identities, and Secant Series

This module formalizes Theorems 2.2, 2.3, and 2.4, Corollary 2.5, and the intermediate derivative
identities of Section 2 from Taekyun Kim and Dae San Kim, *Explicit formulas related to Euler's
product expansion for cosine function* (`arXiv:2407.19885v1`), under standard Lean axioms.

## Main declarations

- `scaledDerivOp`: the iterated scaled differential operator
  `D_{n+1} f x = (1 / (8 * (n + 1) * x)) * deriv (D_n f) x`.
- `hasSum_scaledDerivOp_tan`, `theorem_2_2`, `theorem_2_2_at_pi_div_four`: Theorem 2.2 and its
  `x = π / 4` specialization.
- `eq_27_tan_partialFrac_diff`, `iteratedDeriv_inv_sub_inv_add`, `iteratedDeriv_tan_eq_tsum`,
  `eq_28_iteratedDeriv_tan`, `leibniz_pi_div_four`, `eq_31_iteratedDeriv_tan_at_pi_div_four`:
  higher derivatives of `tan x` via term-by-term differentiation of the partial fraction series.
- `theorem_2_3_tsum`, `theorem_2_3_hurwitzZeta`, `theorem_2_3_hurwitzZeta_re`: Theorem 2.3
  expressing even-order derivatives of `tan` at `π / 4` via Hurwitz zeta values.
- `eq_32_deriv_tan`, `eq_33_sec_sq_div_eight`, `cos_pi_div_two_mul_add_one_ne_zero`,
  `theorem_2_4`, `corollary_2_5`: the `sec^2 x` series expansion, Theorem 2.4, and Corollary 2.5.

## Source correspondence (`arXiv:2407.19885v1`, `main.tex`)

- Equation `(26)` and Theorem 2.2 (`main.tex` lines 250–276): `scaledDerivOp`,
  `hasSum_scaledDerivOp_tan`, `theorem_2_2`, `theorem_2_2_at_pi_div_four`.
- Equations `(27)`–`(28)`, Leibniz specialization, and `(31)` (`main.tex` lines 277–296):
  `eq_27_tan_partialFrac_diff`, `iteratedDeriv_tan_eq_tsum`, `eq_28_iteratedDeriv_tan`,
  `leibniz_pi_div_four`, `eq_31_iteratedDeriv_tan_at_pi_div_four`.
- Theorem 2.3 (`main.tex` lines 297–308): `theorem_2_3_tsum`, `theorem_2_3_hurwitzZeta`,
  `theorem_2_3_hurwitzZeta_re`.
- Equations `(32)`–`(34)`, Theorem 2.4, and Corollary 2.5 (`main.tex` lines 309–339):
  `eq_32_deriv_tan`, `eq_33_sec_sq_div_eight`, `theorem_2_4`, `corollary_2_5`.
-/

public section

namespace Papers.arxiv_2407_19885

open Filter Topology
open scoped Real Nat

/-! ### Uniform denominator bounds and elementary derivative lemmas -/

private lemma summable_inv_nat_add_one_sq :
    Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) := by
  have hbase : Summable (fun k : ℕ ↦ ((k : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr one_lt_two
  refine ((summable_nat_add_iff 1).mpr hbase).congr fun k ↦ ?_
  simp [one_div]

private lemma summable_inv_pnat_add_one_sq :
    Summable (fun k : ℕ+ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ 2) :=
  summable_inv_nat_add_one_sq.comp_injective PNat.coe_injective

private lemma exists_interval_oddPi_bound {x : ℝ} (hcos : Real.cos x ≠ 0) :
    ∃ r > 0, ∃ c > 0,
      (∀ y ∈ Set.Ioo (x - r) (x + r), Real.cos y ≠ 0) ∧
      ∀ (k : ℕ) (y : ℝ), y ∈ Set.Ioo (x - r) (x + r) →
        c * ((k : ℝ) + 1) ≤ |(2 * (k : ℝ) + 1) * π - 2 * y| ∧
        c * ((k : ℝ) + 1) ≤ |(2 * (k : ℝ) + 1) * π + 2 * y| := by
  have hpi : 0 < π := Real.pi_pos
  set w : ℝ := x / π - 1 / 2
  have hw_ne : ∀ m : ℤ, w ≠ (m : ℝ) := by
    intro m hm
    apply hcos
    rw [Real.cos_eq_zero_iff]
    refine ⟨m, ?_⟩
    simp only [w] at hm
    have h1 : x / π = (m : ℝ) + 1 / 2 := by linarith
    have h2 : x = ((m : ℝ) + 1 / 2) * π := (div_eq_iff Real.pi_ne_zero).mp h1
    linarith
  set f : ℝ := Int.fract w
  have hf_pos : 0 < f := by
    rcases lt_or_eq_of_le (Int.fract_nonneg w) with h | h
    · exact h
    · exfalso; exact hw_ne ⌊w⌋ (sub_eq_zero.mp h.symm)
  set d : ℝ := min f (1 - f)
  have hd_pos : 0 < d := lt_min hf_pos (sub_pos.mpr (Int.fract_lt_one w))
  have hf_eq : f = w - (⌊w⌋ : ℝ) := rfl
  have hd_le : ∀ m : ℤ, d ≤ |w - (m : ℝ)| := by
    intro m
    by_cases hm : m ≤ ⌊w⌋
    · have hm' : (m : ℝ) ≤ (⌊w⌋ : ℝ) := Int.cast_le.mpr hm
      have h1 : d ≤ w - (m : ℝ) := by linarith [min_le_left f (1 - f)]
      exact h1.trans (le_abs_self _)
    · have hm' : (⌊w⌋ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast (by omega : ⌊w⌋ + 1 ≤ m)
      have h1 : d ≤ (m : ℝ) - w := by linarith [min_le_right f (1 - f)]
      rw [abs_sub_comm]
      exact h1.trans (le_abs_self _)
  have hdist_x : ∀ m : ℤ, 2 * π * d ≤ |(2 * (m : ℝ) + 1) * π - 2 * x| := by
    intro m
    have heq : (2 * (m : ℝ) + 1) * π - 2 * x = -(2 * π * (w - (m : ℝ))) := by
      simp only [w]; field_simp [Real.pi_ne_zero]; ring
    rw [heq, abs_neg, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
    exact mul_le_mul_of_nonneg_left (hd_le m) (by positivity)
  set r : ℝ := π * d / 2
  have hr : 0 < r := by positivity
  have hr_eq : 2 * r = π * d := by simp only [r]; ring
  set M : ℝ := 4 * (|x| + r) + π
  have hM : 0 < M := by positivity
  set c : ℝ := min (π / 2) (π ^ 2 * d / M)
  have hc : 0 < c := lt_min (by positivity) (by positivity)
  have hdist_y : ∀ (m : ℤ) {y : ℝ}, y ∈ Set.Ioo (x - r) (x + r) →
      π * d ≤ |(2 * (m : ℝ) + 1) * π - 2 * y| := by
    intro m y hy
    have hyx : |y - x| < r := abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have htri : |(2 * (m : ℝ) + 1) * π - 2 * x| ≤
        |(2 * (m : ℝ) + 1) * π - 2 * y| + 2 * |y - x| := by
      calc
        |(2 * (m : ℝ) + 1) * π - 2 * x| =
            |((2 * (m : ℝ) + 1) * π - 2 * y) + 2 * (y - x)| := by ring_nf
        _ ≤ |(2 * (m : ℝ) + 1) * π - 2 * y| + |2 * (y - x)| := abs_add_le _ _
        _ = |(2 * (m : ℝ) + 1) * π - 2 * y| + 2 * |y - x| := by
            rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith [hdist_x m, hr_eq]
  refine ⟨r, hr, c, hc, ?_, ?_⟩
  · intro y hy h0
    obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp h0
    have h1 := hdist_y m hy
    have h2 : (2 * (m : ℝ) + 1) * π - 2 * y = 0 := by linarith
    rw [h2, abs_zero] at h1
    linarith [mul_pos hpi hd_pos]
  · intro k y hy
    have hminus : π * d ≤ |(2 * (k : ℝ) + 1) * π - 2 * y| := by
      simpa using hdist_y (k : ℤ) hy
    have hplus : π * d ≤ |(2 * (k : ℝ) + 1) * π + 2 * y| := by
      have h := hdist_y (-(k : ℤ) - 1) hy
      have heq : (2 * ((-(k : ℤ) - 1 : ℤ) : ℝ) + 1) * π - 2 * y =
          -((2 * (k : ℝ) + 1) * π + 2 * y) := by push_cast; ring
      rwa [heq, abs_neg] at h
    have hyx : |y - x| < r := abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hy_abs : |y| ≤ |x| + r := by
      calc
        |y| = |(y - x) + x| := by ring_nf
        _ ≤ |y - x| + |x| := abs_add_le _ _
        _ ≤ |x| + r := by linarith
    by_cases hk : 4 * (|x| + r) ≤ (2 * (k : ℝ) + 1) * π
    · have hc_mul : c * ((k : ℝ) + 1) ≤ (2 * (k : ℝ) + 1) * π / 2 := by
        have h1 : c * ((k : ℝ) + 1) ≤ (π / 2) * ((k : ℝ) + 1) :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)
        nlinarith
      have hy_le : 2 * y ≤ 2 * (|x| + r) := by linarith [le_abs_self y]
      have hny_le : -(2 * y) ≤ 2 * (|x| + r) := by linarith [neg_le_abs y]
      exact ⟨le_trans (by linarith) (le_abs_self _), le_trans (by linarith) (le_abs_self _)⟩
    · push Not at hk
      have hk_div : (k : ℝ) + 1 ≤ M / π := (le_div_iff₀ hpi).mpr (by nlinarith)
      have hc_bound : c * ((k : ℝ) + 1) ≤ π * d := by
        calc
          c * ((k : ℝ) + 1) ≤ (π ^ 2 * d / M) * (M / π) :=
            mul_le_mul (min_le_right _ _) hk_div (by positivity) (by positivity)
          _ = π * d := by field_simp [hM.ne', Real.pi_ne_zero]
      exact ⟨hc_bound.trans hminus, hc_bound.trans hplus⟩

private lemma oddPi_sub_ne_zero {x : ℝ} (hcos : Real.cos x ≠ 0) (k : ℕ) :
    (2 * (k : ℝ) + 1) * π - 2 * x ≠ 0 := by
  intro h; apply hcos; rw [Real.cos_eq_zero_iff]; exact ⟨(k : ℤ), by push_cast; linarith⟩

private lemma oddPi_add_ne_zero {x : ℝ} (hcos : Real.cos x ≠ 0) (k : ℕ) :
    (2 * (k : ℝ) + 1) * π + 2 * x ≠ 0 := by
  intro h; apply hcos; rw [Real.cos_eq_zero_iff]; exact ⟨-(k : ℤ) - 1, by push_cast; linarith⟩

private lemma oddPi_sq_sub_ne_zero {x : ℝ} (hcos : Real.cos x ≠ 0) (k : ℕ) :
    ((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2 ≠ 0 := by
  have hfac : ((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2 =
      ((2 * (k : ℝ) + 1) * π - 2 * x) * ((2 * (k : ℝ) + 1) * π + 2 * x) := by ring
  rw [hfac]
  exact mul_ne_zero (oddPi_sub_ne_zero hcos k) (oddPi_add_ne_zero hcos k)

private lemma abs_inv_oddPi_sq_sub_pow_le {c y : ℝ} (hc : 0 < c) {k : ℕ} (m : ℕ) (hm : 1 ≤ m)
    (hminus : c * ((k : ℝ) + 1) ≤ |(2 * (k : ℝ) + 1) * π - 2 * y|)
    (hplus : c * ((k : ℝ) + 1) ≤ |(2 * (k : ℝ) + 1) * π + 2 * y|) :
    |1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * y ^ 2)| ^ m ≤
      (1 / c ^ (2 * m)) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hfac : |((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * y ^ 2| =
      |(2 * (k : ℝ) + 1) * π - 2 * y| * |(2 * (k : ℝ) + 1) * π + 2 * y| := by
    rw [← abs_mul]; congr 1; ring
  have hden_ge : (c * ((k : ℝ) + 1)) ^ 2 ≤ |((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * y ^ 2| := by
    rw [hfac, sq]; exact mul_le_mul hminus hplus (by positivity) (by positivity)
  have hinv : |1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * y ^ 2)| ≤
      1 / (c * ((k : ℝ) + 1)) ^ 2 := by
    rw [one_div, abs_inv, one_div]; exact inv_anti₀ (by positivity) hden_ge
  have hk1 : (1 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by
    have : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    nlinarith
  have hpow_ge : ((k : ℝ) + 1) ^ 2 ≤ (((k : ℝ) + 1) ^ 2) ^ m := le_self_pow₀ hk1 (by omega)
  calc
    |1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * y ^ 2)| ^ m
      ≤ (1 / (c * ((k : ℝ) + 1)) ^ 2) ^ m := pow_le_pow_left₀ (abs_nonneg _) hinv m
    _ = (1 / c ^ (2 * m)) * (1 / (((k : ℝ) + 1) ^ 2) ^ m) := by
        rw [mul_pow, div_pow, one_pow, mul_pow, pow_mul, one_div, one_div, one_div, mul_inv]
    _ ≤ (1 / c ^ (2 * m)) * (1 / ((k : ℝ) + 1) ^ 2) := by gcongr

private lemma abs_diff_inv_oddPi_pow_le {c y : ℝ} (hc : 0 < c) {k : ℕ} (m : ℕ)
    (hminus : c * ((k : ℝ) + 1) ≤ |(2 * (k : ℝ) + 1) * π - 2 * y|)
    (hplus : c * ((k : ℝ) + 1) ≤ |(2 * (k : ℝ) + 1) * π + 2 * y|) :
    |1 / ((2 * (k : ℝ) + 1) * π - 2 * y) ^ (m + 2) -
        (-1 : ℝ) ^ (m + 1) / ((2 * (k : ℝ) + 1) * π + 2 * y) ^ (m + 2)| ≤
      (2 / c ^ (m + 2)) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow_ge : ((k : ℝ) + 1) ^ 2 ≤ ((k : ℝ) + 1) ^ (m + 2) := pow_le_pow_right₀ hk1 (by omega)
  have h1 : |1 / ((2 * (k : ℝ) + 1) * π - 2 * y) ^ (m + 2)| ≤
      (1 / c ^ (m + 2)) * (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [one_div, abs_inv, abs_pow]
    calc
      (|(2 * (k : ℝ) + 1) * π - 2 * y| ^ (m + 2))⁻¹
        ≤ ((c * ((k : ℝ) + 1)) ^ (m + 2))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hminus _)
      _ = (1 / c ^ (m + 2)) * (1 / ((k : ℝ) + 1) ^ (m + 2)) := by
          rw [mul_pow, mul_inv, one_div, one_div]
      _ ≤ (1 / c ^ (m + 2)) * (1 / ((k : ℝ) + 1) ^ 2) := by gcongr
  have h2 : |(-1 : ℝ) ^ (m + 1) / ((2 * (k : ℝ) + 1) * π + 2 * y) ^ (m + 2)| ≤
      (1 / c ^ (m + 2)) * (1 / ((k : ℝ) + 1) ^ 2) := by
    rw [abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_pow, one_div]
    calc
      (|(2 * (k : ℝ) + 1) * π + 2 * y| ^ (m + 2))⁻¹
        ≤ ((c * ((k : ℝ) + 1)) ^ (m + 2))⁻¹ :=
          inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hplus _)
      _ = (1 / c ^ (m + 2)) * (1 / ((k : ℝ) + 1) ^ (m + 2)) := by
          rw [mul_pow, mul_inv, one_div, one_div]
      _ ≤ (1 / c ^ (m + 2)) * (1 / ((k : ℝ) + 1) ^ 2) := by gcongr
  calc
    |1 / ((2 * (k : ℝ) + 1) * π - 2 * y) ^ (m + 2) -
        (-1 : ℝ) ^ (m + 1) / ((2 * (k : ℝ) + 1) * π + 2 * y) ^ (m + 2)|
      ≤ |1 / ((2 * (k : ℝ) + 1) * π - 2 * y) ^ (m + 2)| +
          |(-1 : ℝ) ^ (m + 1) / ((2 * (k : ℝ) + 1) * π + 2 * y) ^ (m + 2)| := abs_sub _ _
    _ ≤ (1 / c ^ (m + 2)) * (1 / ((k : ℝ) + 1) ^ 2) +
          (1 / c ^ (m + 2)) * (1 / ((k : ℝ) + 1) ^ 2) := add_le_add h1 h2
    _ = (2 / c ^ (m + 2)) * (1 / ((k : ℝ) + 1) ^ 2) := by ring

private lemma hasDerivAt_inv_sub_four_sq_pow (n : ℕ) {A x : ℝ} (hden : A - 4 * x ^ 2 ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (1 / (A - 4 * t ^ 2)) ^ (n + 1))
      (8 * ((n : ℝ) + 1) * x * (1 / (A - 4 * x ^ 2)) ^ (n + 2)) x := by
  have hsq : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
  have h1 : HasDerivAt (fun t : ℝ ↦ A - 4 * t ^ 2) (-(4 * (2 * x))) x := by
    simpa using (hasDerivAt_const x A).fun_sub (hsq.const_mul 4)
  have h2 : HasDerivAt (fun t : ℝ ↦ (A - 4 * t ^ 2)⁻¹)
      (-(-(4 * (2 * x))) / (A - 4 * x ^ 2) ^ 2) x := h1.fun_inv hden
  have h3 : HasDerivAt (fun t : ℝ ↦ (1 / (A - 4 * t ^ 2)) ^ (n + 1))
      (((n + 1 : ℕ) : ℝ) * ((A - 4 * x ^ 2)⁻¹) ^ n *
        (-(-(4 * (2 * x))) / (A - 4 * x ^ 2) ^ 2)) x := by
    simpa only [one_div, Nat.add_sub_cancel] using h2.fun_pow (n + 1)
  convert h3 using 1
  push_cast
  rw [one_div, inv_pow, inv_pow, pow_add]
  have hpow : (A - 4 * x ^ 2) ^ n ≠ 0 := pow_ne_zero n hden
  field_simp [hden, hpow]
  ring

private lemma hasDerivAt_inv_linear_pow (m : ℕ) {A a x : ℝ} (hden : A + a * x ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ 1 / (A + a * t) ^ (m + 1))
      (-(a * ((m : ℝ) + 1) * (1 / (A + a * x) ^ (m + 2)))) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ A + a * t) a x := by
    simpa using (hasDerivAt_const x A).fun_add ((hasDerivAt_id x).const_mul a)
  have h2 : HasDerivAt (fun t : ℝ ↦ (A + a * t) ^ (m + 1))
      (((m + 1 : ℕ) : ℝ) * (A + a * x) ^ m * a) x := by
    simpa only [Nat.add_sub_cancel] using h1.fun_pow (m + 1)
  have h3 : HasDerivAt (fun t : ℝ ↦ 1 / (A + a * t) ^ (m + 1))
      (-(((m + 1 : ℕ) : ℝ) * (A + a * x) ^ m * a) / ((A + a * x) ^ (m + 1)) ^ 2) x := by
    simpa only [one_div] using h2.fun_inv (pow_ne_zero (m + 1) hden)
  convert h3 using 1
  push_cast
  have hpow : ((A + a * x) ^ (m + 1)) ^ 2 = (A + a * x) ^ m * (A + a * x) ^ (m + 2) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  rw [hpow]
  have hm0 : (A + a * x) ^ m ≠ 0 := pow_ne_zero m hden
  have hm2 : (A + a * x) ^ (m + 2) ≠ 0 := pow_ne_zero (m + 2) hden
  field_simp [hm0, hm2]

private lemma hasDerivAt_diff_inv_pow (m : ℕ) {A x : ℝ}
    (hsub : A - 2 * x ≠ 0) (hadd : A + 2 * x ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ 1 / (A - 2 * t) ^ (m + 1) - (-1 : ℝ) ^ m / (A + 2 * t) ^ (m + 1))
      (2 * ((m : ℝ) + 1) *
        (1 / (A - 2 * x) ^ (m + 2) - (-1 : ℝ) ^ (m + 1) / (A + 2 * x) ^ (m + 2))) x := by
  have hsub' : A + (-2) * x ≠ 0 := by rwa [show A + (-2) * x = A - 2 * x by ring]
  have h1 : HasDerivAt (fun t : ℝ ↦ 1 / (A - 2 * t) ^ (m + 1))
      (-((-2) * ((m : ℝ) + 1) * (1 / (A - 2 * x) ^ (m + 2)))) x := by
    simpa only [neg_mul, ← sub_eq_add_neg] using hasDerivAt_inv_linear_pow m hsub'
  have h2 := (hasDerivAt_inv_linear_pow m hadd).const_mul ((-1 : ℝ) ^ m)
  have h3 : HasDerivAt
      (fun t : ℝ ↦ 1 / (A - 2 * t) ^ (m + 1) - (-1 : ℝ) ^ m / (A + 2 * t) ^ (m + 1))
      (-((-2) * ((m : ℝ) + 1) * (1 / (A - 2 * x) ^ (m + 2))) -
        (-1 : ℝ) ^ m * -(2 * ((m : ℝ) + 1) * (1 / (A + 2 * x) ^ (m + 2)))) x := by
    simpa only [mul_one_div] using h1.fun_sub h2
  convert h3 using 1
  rw [pow_succ]
  ring

private lemma partialFrac_diff_term {A x : ℝ} (hsub : A - 2 * x ≠ 0) (hadd : A + 2 * x ≠ 0) :
    2 * (1 / (A - 2 * x) - 1 / (A + 2 * x)) = 8 * x / (A ^ 2 - 4 * x ^ 2) := by
  have hfac : A ^ 2 - 4 * x ^ 2 = (A - 2 * x) * (A + 2 * x) := by ring
  rw [hfac]
  field_simp
  ring

/-! ### Iterated scaled differential operator and Theorem 2.2 -/

/-- Iterated scaled differential operator `D_n` defined by `D_0 f = f` and
`D_{n+1} f x = (1 / (8 * (n + 1) * x)) * deriv (D_n f) x`. -/
noncomputable def scaledDerivOp : ℕ → (ℝ → ℝ) → (ℝ → ℝ)
  | 0, f => f
  | n + 1, f => fun x ↦ (1 / (8 * ((n : ℝ) + 1) * x)) * deriv (scaledDerivOp n f) x

@[simp]
theorem scaledDerivOp_zero (f : ℝ → ℝ) : scaledDerivOp 0 f = f := by
  rw [scaledDerivOp]

@[simp]
theorem scaledDerivOp_succ (n : ℕ) (f : ℝ → ℝ) (x : ℝ) :
    scaledDerivOp (n + 1) f x =
      (1 / (8 * ((n : ℝ) + 1) * x)) * deriv (scaledDerivOp n f) x := by
  rw [scaledDerivOp]

/-- First iterate of the scaled differential operator:
`D_1 f x = (1 / (8 * x)) * deriv f x`. -/
theorem scaledDerivOp_one (f : ℝ → ℝ) (x : ℝ) :
    scaledDerivOp 1 f x = (1 / (8 * x)) * deriv f x := by
  simp

/-- Second iterate of the scaled differential operator:
`D_2 f x = (1 / (16 * x)) * deriv (fun t ↦ (1 / (8 * t)) * deriv f t) x`. -/
theorem scaledDerivOp_two (f : ℝ → ℝ) (x : ℝ) :
    scaledDerivOp 2 f x =
      (1 / (16 * x)) * deriv (fun t ↦ (1 / (8 * t)) * deriv f t) x := by
  have h1 : scaledDerivOp 1 f = fun t ↦ (1 / (8 * t)) * deriv f t := by
    ext t; exact scaledDerivOp_one f t
  rw [scaledDerivOp_succ, h1]
  norm_num

private lemma summable_inv_oddPi_sq_sub_pow (n : ℕ) {x : ℝ} (hcos : Real.cos x ≠ 0) :
    Summable (fun k : ℕ+ ↦ (1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2)) ^ (n + 1)) := by
  obtain ⟨r, hr, c, hc, _, hbound⟩ := exists_interval_oddPi_bound hcos
  have hxmem : x ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
  refine Summable.of_norm_bounded (summable_inv_pnat_add_one_sq.mul_left (1 / c ^ (2 * (n + 1))))
    fun k ↦ ?_
  obtain ⟨hminus, hplus⟩ := hbound (k : ℕ) x hxmem
  rw [Real.norm_eq_abs, abs_pow]
  exact abs_inv_oddPi_sq_sub_pow_le hc (n + 1) (Nat.succ_pos n) hminus hplus

private lemma hasDerivAt_tsum_inv_oddPi_sq_sub_pow (n : ℕ) {x : ℝ} (hcos : Real.cos x ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' k : ℕ+, (1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * t ^ 2)) ^ (n + 1))
      (8 * ((n : ℝ) + 1) * x *
        ∑' k : ℕ+, (1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2)) ^ (n + 2)) x := by
  obtain ⟨r, hr, c, hc, hcos_ball, hbound⟩ := exists_interval_oddPi_bound hcos
  have hxmem : x ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
  set C : ℝ := 8 * ((n : ℝ) + 1) * (|x| + r) / c ^ (2 * (n + 2))
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (u := fun k : ℕ+ ↦ C * (1 / ((k : ℝ) + 1) ^ 2))
    (g := fun (k : ℕ+) (t : ℝ) ↦ (1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * t ^ 2)) ^ (n + 1))
    (g' := fun (k : ℕ+) (t : ℝ) ↦
      8 * ((n : ℝ) + 1) * t * (1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * t ^ 2)) ^ (n + 2))
    (summable_inv_pnat_add_one_sq.mul_left C)
    isOpen_Ioo isPreconnected_Ioo
    (fun k y hy ↦ hasDerivAt_inv_sub_four_sq_pow n (oddPi_sq_sub_ne_zero (hcos_ball y hy) k))
    (fun k y hy ↦ ?_) hxmem (summable_inv_oddPi_sq_sub_pow n hcos) hxmem
  · simpa only [tsum_mul_left] using hderiv
  · obtain ⟨hminus, hplus⟩ := hbound (k : ℕ) y hy
    have hpow := abs_inv_oddPi_sq_sub_pow_le hc (n + 2) (by omega) hminus hplus
    have hyx : |y - x| < r := abs_sub_lt_iff.mpr ⟨by linarith [hy.2], by linarith [hy.1]⟩
    have hy_abs : |y| ≤ |x| + r := by
      calc |y| = |(y - x) + x| := by ring_nf
      _ ≤ |y - x| + |x| := abs_add_le _ _
      _ ≤ |x| + r := by linarith
    rw [Real.norm_eq_abs, abs_mul, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < 8 * ((n : ℝ) + 1)), abs_pow]
    calc
      8 * ((n : ℝ) + 1) * |y| * |1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * y ^ 2)| ^ (n + 2)
        ≤ 8 * ((n : ℝ) + 1) * (|x| + r) *
            ((1 / c ^ (2 * (n + 2))) * (1 / ((k : ℝ) + 1) ^ 2)) := by
          gcongr
      _ = C * (1 / ((k : ℝ) + 1) ^ 2) := by simp only [C]; ring

/-- Iterated scaled derivative expansion of `tan x / (8 x) + 1 / (4 x^2 - π^2)` as a `HasSum`
identity for every `n : ℕ` and every `x : ℝ` with `x ≠ 0` and `cos x ≠ 0`. -/
theorem hasSum_scaledDerivOp_tan (n : ℕ) {x : ℝ} (hx : x ≠ 0) (hcos : Real.cos x ≠ 0) :
    HasSum (fun k : ℕ+ ↦ (1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2)) ^ (n + 1))
      (scaledDerivOp n (fun t ↦ Real.tan t / (8 * t) + 1 / (4 * t ^ 2 - π ^ 2)) x) := by
  have htsum : ∀ (m : ℕ) {y : ℝ}, y ≠ 0 → Real.cos y ≠ 0 →
      ∑' k : ℕ+, (1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * y ^ 2)) ^ (m + 1) =
        scaledDerivOp m (fun t ↦ Real.tan t / (8 * t) + 1 / (4 * t ^ 2 - π ^ 2)) y := by
    intro m
    induction m with
    | zero =>
      intro y hy hcosy
      have h0 := tan_div_eight_mul_eq hy hcosy
      have hneg : (1 : ℝ) / (4 * y ^ 2 - π ^ 2) = -(1 / (π ^ 2 - 4 * y ^ 2)) := by
        rw [show 4 * y ^ 2 - π ^ 2 = -(π ^ 2 - 4 * y ^ 2) by ring, div_neg]
      rw [scaledDerivOp_zero, h0, hneg]
      simp only [zero_add, pow_one]
      ring
    | succ m ih =>
      intro y hy hcosy
      set U : Set ℝ := {t : ℝ | t ≠ 0 ∧ Real.cos t ≠ 0}
      have hU_open : IsOpen U := isOpen_ne.inter (isOpen_ne.preimage Real.continuous_cos)
      have hev : scaledDerivOp m (fun t ↦ Real.tan t / (8 * t) + 1 / (4 * t ^ 2 - π ^ 2)) =ᶠ[𝓝 y]
          fun t ↦ ∑' k : ℕ+, (1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * t ^ 2)) ^ (m + 1) := by
        filter_upwards [hU_open.mem_nhds ⟨hy, hcosy⟩] with t ht
        exact (ih ht.1 ht.2).symm
      rw [scaledDerivOp_succ, hev.deriv_eq, (hasDerivAt_tsum_inv_oddPi_sq_sub_pow m hcosy).deriv]
      have hfac : 8 * ((m : ℝ) + 1) * y ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (by positivity)) hy
      rw [← mul_assoc, one_div_mul_cancel hfac, one_mul]
  rw [← htsum n hx hcos]
  exact (summable_inv_oddPi_sq_sub_pow n hcos).hasSum

/-- Iterated scaled derivative series identity for every `n : ℕ` and every `x : ℝ` with
`x ≠ 0` and `cos x ≠ 0`:
`∑_{k=1}^∞ (1 / (((2k+1) π)^2 - 4 x^2))^(n+1) = D_n (t ↦ tan t / (8 t) + 1 / (4 t^2 - π^2)) x`. -/
theorem theorem_2_2 (n : ℕ) {x : ℝ} (hx : x ≠ 0) (hcos : Real.cos x ≠ 0) :
    ∑' k : ℕ+, (1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2)) ^ (n + 1) =
      scaledDerivOp n (fun t ↦ Real.tan t / (8 * t) + 1 / (4 * t ^ 2 - π ^ 2)) x :=
  (hasSum_scaledDerivOp_tan n hx hcos).tsum_eq

/-- Specialization of the iterated scaled derivative identity at `x = π / 4`:
`D_n (t ↦ tan t / (8 t) + 1 / (4 t^2 - π^2)) (π / 4) =`
`(4^(n+1) / π^(2n+2)) ∑_{k=1}^∞ (1 / ((4k+1)(4k+3)))^(n+1)`. -/
theorem theorem_2_2_at_pi_div_four (n : ℕ) :
    scaledDerivOp n (fun t ↦ Real.tan t / (8 * t) + 1 / (4 * t ^ 2 - π ^ 2)) (π / 4) =
      (4 ^ (n + 1) / π ^ (2 * n + 2)) *
        ∑' k : ℕ+, (1 / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3))) ^ (n + 1) := by
  have hcos : Real.cos (π / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  rw [← theorem_2_2 n (by positivity) hcos, ← tsum_mul_left]
  congr 1; ext k
  have hden : ((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * (π / 4) ^ 2 =
      (4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3) * π ^ 2 / 4 := by ring
  have hterm : 1 / (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * (π / 4) ^ 2) =
      (4 / π ^ 2) * (1 / ((4 * (k : ℝ) + 1) * (4 * (k : ℝ) + 3))) := by
    rw [hden]
    have hpi : π ≠ 0 := Real.pi_ne_zero
    have hk1 : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hk3 : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
    field_simp [hpi, hk1, hk3]
  rw [hterm, mul_pow, div_pow, ← pow_mul, show 2 * (n + 1) = 2 * n + 2 by omega]

/-! ### Higher derivatives of `tan x` and Hurwitz zeta identities -/

/-- Partial fraction difference expansion of `tan x` for `cos x ≠ 0`:
`tan x = 2 ∑_{k=0}^∞ (1 / ((2k+1) π - 2 x) - 1 / ((2k+1) π + 2 x))`. -/
theorem eq_27_tan_partialFrac_diff {x : ℝ} (hcos : Real.cos x ≠ 0) :
    Real.tan x =
      2 * ∑' k : ℕ,
        (1 / ((2 * (k : ℝ) + 1) * π - 2 * x) - 1 / ((2 * (k : ℝ) + 1) * π + 2 * x)) := by
  rw [← (hasSum_tan_partialFrac hcos).tsum_eq, ← tsum_mul_left]
  congr 1; ext k
  exact (partialFrac_diff_term (oddPi_sub_ne_zero hcos k) (oddPi_add_ne_zero hcos k)).symm

private lemma summable_diff_inv_oddPi_pow (m : ℕ) {x : ℝ} (hcos : Real.cos x ≠ 0) :
    Summable (fun k : ℕ ↦
      1 / ((2 * (k : ℝ) + 1) * π - 2 * x) ^ (m + 1) -
        (-1 : ℝ) ^ m / ((2 * (k : ℝ) + 1) * π + 2 * x) ^ (m + 1)) := by
  cases m with
  | zero =>
    refine ((hasSum_tan_partialFrac hcos).summable.mul_left (1 / 2)).congr fun k ↦ ?_
    have h := partialFrac_diff_term (oddPi_sub_ne_zero hcos k) (oddPi_add_ne_zero hcos k)
    simp only [zero_add, pow_zero, pow_one]
    linarith
  | succ m =>
    obtain ⟨r, hr, c, hc, _, hbound⟩ := exists_interval_oddPi_bound hcos
    have hxmem : x ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
    refine Summable.of_norm_bounded
      (summable_inv_nat_add_one_sq.mul_left (2 / c ^ (m + 2))) fun k ↦ ?_
    obtain ⟨hminus, hplus⟩ := hbound k x hxmem
    rw [Real.norm_eq_abs]
    exact abs_diff_inv_oddPi_pow_le hc m hminus hplus

private lemma hasDerivAt_tsum_diff_inv_oddPi_pow (m : ℕ) {x : ℝ} (hcos : Real.cos x ≠ 0) :
    HasDerivAt
      (fun t : ℝ ↦ ∑' k : ℕ,
        (1 / ((2 * (k : ℝ) + 1) * π - 2 * t) ^ (m + 1) -
          (-1 : ℝ) ^ m / ((2 * (k : ℝ) + 1) * π + 2 * t) ^ (m + 1)))
      (2 * ((m : ℝ) + 1) * ∑' k : ℕ,
        (1 / ((2 * (k : ℝ) + 1) * π - 2 * x) ^ (m + 2) -
          (-1 : ℝ) ^ (m + 1) / ((2 * (k : ℝ) + 1) * π + 2 * x) ^ (m + 2))) x := by
  obtain ⟨r, hr, c, hc, hcos_ball, hbound⟩ := exists_interval_oddPi_bound hcos
  have hxmem : x ∈ Set.Ioo (x - r) (x + r) := ⟨by linarith, by linarith⟩
  set C : ℝ := 4 * ((m : ℝ) + 1) / c ^ (m + 2)
  have hderiv := hasDerivAt_tsum_of_isPreconnected
    (u := fun k : ℕ ↦ C * (1 / ((k : ℝ) + 1) ^ 2))
    (g := fun (k : ℕ) (t : ℝ) ↦
      1 / ((2 * (k : ℝ) + 1) * π - 2 * t) ^ (m + 1) -
        (-1 : ℝ) ^ m / ((2 * (k : ℝ) + 1) * π + 2 * t) ^ (m + 1))
    (g' := fun (k : ℕ) (t : ℝ) ↦
      2 * ((m : ℝ) + 1) *
        (1 / ((2 * (k : ℝ) + 1) * π - 2 * t) ^ (m + 2) -
          (-1 : ℝ) ^ (m + 1) / ((2 * (k : ℝ) + 1) * π + 2 * t) ^ (m + 2)))
    (summable_inv_nat_add_one_sq.mul_left C)
    isOpen_Ioo isPreconnected_Ioo
    (fun k y hy ↦
      hasDerivAt_diff_inv_pow m
        (oddPi_sub_ne_zero (hcos_ball y hy) k) (oddPi_add_ne_zero (hcos_ball y hy) k))
    (fun k y hy ↦ ?_) hxmem (summable_diff_inv_oddPi_pow m hcos) hxmem
  · simpa only [tsum_mul_left] using hderiv
  · obtain ⟨hminus, hplus⟩ := hbound k y hy
    have hdiff := abs_diff_inv_oddPi_pow_le hc m hminus hplus
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1))]
    calc
      2 * ((m : ℝ) + 1) *
          |1 / ((2 * (k : ℝ) + 1) * π - 2 * y) ^ (m + 2) -
            (-1 : ℝ) ^ (m + 1) / ((2 * (k : ℝ) + 1) * π + 2 * y) ^ (m + 2)|
        ≤ 2 * ((m : ℝ) + 1) * ((2 / c ^ (m + 2)) * (1 / ((k : ℝ) + 1) ^ 2)) := by gcongr
      _ = C * (1 / ((k : ℝ) + 1) ^ 2) := by simp only [C]; ring

/-- Closed-form `m`-th derivative of the elementary partial fraction difference
`t ↦ 1 / (A - 2 t) - 1 / (A + 2 t)` away from its poles `A ± 2 x = 0`. -/
theorem iteratedDeriv_inv_sub_inv_add (m : ℕ) {A x : ℝ}
    (hsub : A - 2 * x ≠ 0) (hadd : A + 2 * x ≠ 0) :
    iteratedDeriv m (fun t ↦ 1 / (A - 2 * t) - 1 / (A + 2 * t)) x =
      2 ^ m * (m.factorial : ℝ) *
        (1 / (A - 2 * x) ^ (m + 1) - (-1 : ℝ) ^ m / (A + 2 * x) ^ (m + 1)) := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    set U : Set ℝ := {t : ℝ | A - 2 * t ≠ 0 ∧ A + 2 * t ≠ 0}
    have hU_open : IsOpen U :=
      (isOpen_ne.preimage (by fun_prop)).inter (isOpen_ne.preimage (by fun_prop))
    have hev : iteratedDeriv m (fun t ↦ 1 / (A - 2 * t) - 1 / (A + 2 * t)) =ᶠ[𝓝 x]
        fun t ↦ 2 ^ m * (m.factorial : ℝ) *
          (1 / (A - 2 * t) ^ (m + 1) - (-1 : ℝ) ^ m / (A + 2 * t) ^ (m + 1)) := by
      filter_upwards [hU_open.mem_nhds ⟨hsub, hadd⟩] with t ht
      exact ih ht.1 ht.2
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((hasDerivAt_diff_inv_pow m hsub hadd).const_mul (2 ^ m * (m.factorial : ℝ))).deriv,
      Nat.factorial_succ, pow_succ]
    push_cast; ring

/-- Unified partial fraction series for every `m`-th derivative of `tan x` (`cos x ≠ 0`):
`iteratedDeriv m tan x =`
`2^(m+1) * m! * ∑_{k=0}^∞ (1 / ((2k+1) π - 2 x)^(m+1) - (-1)^m / ((2k+1) π + 2 x)^(m+1))`. -/
theorem iteratedDeriv_tan_eq_tsum (m : ℕ) {x : ℝ} (hcos : Real.cos x ≠ 0) :
    iteratedDeriv m Real.tan x =
      2 ^ (m + 1) * (m.factorial : ℝ) *
        ∑' k : ℕ,
          (1 / ((2 * (k : ℝ) + 1) * π - 2 * x) ^ (m + 1) -
            (-1 : ℝ) ^ m / ((2 * (k : ℝ) + 1) * π + 2 * x) ^ (m + 1)) := by
  induction m generalizing x with
  | zero => simpa using eq_27_tan_partialFrac_diff hcos
  | succ m ih =>
    have hU_open : IsOpen {t : ℝ | Real.cos t ≠ 0} := isOpen_ne.preimage Real.continuous_cos
    have hev : iteratedDeriv m Real.tan =ᶠ[𝓝 x]
        fun t ↦ 2 ^ (m + 1) * (m.factorial : ℝ) *
          ∑' k : ℕ,
            (1 / ((2 * (k : ℝ) + 1) * π - 2 * t) ^ (m + 1) -
              (-1 : ℝ) ^ m / ((2 * (k : ℝ) + 1) * π + 2 * t) ^ (m + 1)) := by
      filter_upwards [hU_open.mem_nhds hcos] with t ht
      exact ih ht
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((hasDerivAt_tsum_diff_inv_oddPi_pow m hcos).const_mul
        (2 ^ (m + 1) * (m.factorial : ℝ))).deriv,
      Nat.factorial_succ, pow_succ]
    push_cast; ring

/-- Even-order derivative identity for `tan x` (`n ≥ 1`, `cos x ≠ 0`):
`(1 / (2^(2n-1) (2n-2)!)) (d^(2n-2)/dx^(2n-2)) tan x =`
`∑_{k=0}^∞ (1 / ((2k+1) π - 2 x)^(2n-1) - 1 / ((2k+1) π + 2 x)^(2n-1))`. -/
theorem eq_28_iteratedDeriv_tan {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hcos : Real.cos x ≠ 0) :
    (1 / (2 ^ (2 * n - 1) * ((2 * n - 2).factorial : ℝ))) *
        iteratedDeriv (2 * n - 2) Real.tan x =
      ∑' k : ℕ,
        (1 / ((2 * (k : ℝ) + 1) * π - 2 * x) ^ (2 * n - 1) -
          1 / ((2 * (k : ℝ) + 1) * π + 2 * x) ^ (2 * n - 1)) := by
  have h := iteratedDeriv_tan_eq_tsum (2 * n - 2) hcos
  have hsub : 2 * n - 2 + 1 = 2 * n - 1 := by omega
  have heven : (-1 : ℝ) ^ (2 * n - 2) = 1 := by
    rw [show 2 * n - 2 = 2 * (n - 1) by omega, pow_mul]; norm_num
  rw [hsub, heven] at h
  have hne : (2 : ℝ) ^ (2 * n - 1) * ((2 * n - 2).factorial : ℝ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  rw [h, ← mul_assoc, one_div_mul_cancel hne, one_mul]

/-- Leibniz series for `π / 4` obtained by taking `n = 1` and `x = π / 4`:
`π / 4 = ∑_{k=0}^∞ (1 / (4k + 1) - 1 / (4k + 3))`. -/
theorem leibniz_pi_div_four :
    π / 4 = ∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)) := by
  have hcos : Real.cos (π / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have h := eq_28_iteratedDeriv_tan (n := 1) le_rfl hcos
  simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one,
    iteratedDeriv_zero, Real.tan_pi_div_four, pow_one, show 2 - 1 = 1 by omega] at h
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hterm : (∑' k : ℕ,
      (1 / ((2 * (k : ℝ) + 1) * π - 2 * (π / 4)) -
        1 / ((2 * (k : ℝ) + 1) * π + 2 * (π / 4)))) =
      (2 / π) * ∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)) := by
    rw [← tsum_mul_left]
    congr 1; ext k
    have h1 : (2 * (k : ℝ) + 1) * π - 2 * (π / 4) = (4 * (k : ℝ) + 1) * (π / 2) := by ring
    have h2 : (2 * (k : ℝ) + 1) * π + 2 * (π / 4) = (4 * (k : ℝ) + 3) * (π / 2) := by ring
    have hk1 : (4 * (k : ℝ) + 1) ≠ 0 := by positivity
    have hk3 : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
    rw [h1, h2]; field_simp [hpi, hk1, hk3]
  rw [hterm] at h
  have hmul := congrArg (fun t ↦ (π / 2) * t) h
  have hrhs : (π / 2) * ((2 / π) *
      ∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3))) =
      ∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) - 1 / (4 * (k : ℝ) + 3)) := by field_simp [hpi]
  linarith

/-- Specialization of the even-order tangent derivative identity at `x = π / 4` (`n ≥ 1`):
`(1 / (2^(2n-1) (2n-2)!)) (d^(2n-2)/dx^(2n-2)) tan (π / 4) =`
`(2 / π)^(2n-1) ∑_{k=0}^∞ (1 / (4k+1)^(2n-1) - 1 / (4k+3)^(2n-1))`. -/
theorem eq_31_iteratedDeriv_tan_at_pi_div_four {n : ℕ} (hn : 1 ≤ n) :
    (1 / (2 ^ (2 * n - 1) * ((2 * n - 2).factorial : ℝ))) *
        iteratedDeriv (2 * n - 2) Real.tan (π / 4) =
      (2 / π) ^ (2 * n - 1) *
        ∑' k : ℕ,
          (1 / (4 * (k : ℝ) + 1) ^ (2 * n - 1) - 1 / (4 * (k : ℝ) + 3) ^ (2 * n - 1)) := by
  have hcos : Real.cos (π / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  rw [eq_28_iteratedDeriv_tan hn hcos, ← tsum_mul_left]
  congr 1; ext k
  have h1 : (2 * (k : ℝ) + 1) * π - 2 * (π / 4) = (4 * (k : ℝ) + 1) * (π / 2) := by ring
  have h2 : (2 * (k : ℝ) + 1) * π + 2 * (π / 4) = (4 * (k : ℝ) + 3) * (π / 2) := by ring
  have hpi_pow : π ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hk1 : (4 * (k : ℝ) + 1) ^ (2 * n - 1) ≠ 0 := by positivity
  have hk3 : (4 * (k : ℝ) + 3) ^ (2 * n - 1) ≠ 0 := by positivity
  rw [h1, h2, mul_pow, mul_pow, div_pow, div_pow]
  field_simp [hpi_pow, hk1, hk3]

private lemma summable_inv_four_mul_add_pow {a : ℝ} (ha : 0 < a) {p : ℕ} (hp : 1 < p) :
    Summable (fun k : ℕ ↦ (1 : ℝ) / (4 * (k : ℝ) + a) ^ p) := by
  have hshift : Summable (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1) ^ p) := by
    refine ((summable_nat_add_iff 1).mpr (Real.summable_nat_pow_inv.mpr hp)).congr fun k ↦ ?_
    simp [one_div]
  refine Summable.of_nonneg_of_le (fun k ↦ by positivity) (fun k ↦ ?_)
    (hshift.mul_left ((max 1 (1 / a)) ^ p))
  have hle : (k : ℝ) + 1 ≤ max 1 (1 / a) * (4 * (k : ℝ) + a) := by
    have h1 : (1 : ℝ) ≤ max 1 (1 / a) := le_max_left _ _
    have h3 : (1 : ℝ) ≤ max 1 (1 / a) * a := by
      calc (1 : ℝ) = (1 / a) * a := by field_simp [ha.ne']
      _ ≤ max 1 (1 / a) * a := mul_le_mul_of_nonneg_right (le_max_right _ _) ha.le
    nlinarith [Nat.cast_nonneg (α := ℝ) k]
  have hpow : ((k : ℝ) + 1) ^ p ≤ (max 1 (1 / a)) ^ p * (4 * (k : ℝ) + a) ^ p := by
    rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hle p
  rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
  simpa [one_mul] using hpow

/-- Even-order tangent derivative at `π / 4` as a difference of convergent reciprocal power series
for `n ≥ 2`:
`(π / 4)^(2n-1) / (2n-2)! * (d^(2n-2)/dx^(2n-2)) tan (π / 4) =`
`∑_{k=0}^∞ 1 / (4k+1)^(2n-1) - ∑_{k=0}^∞ 1 / (4k+3)^(2n-1)`. -/
theorem theorem_2_3_tsum {n : ℕ} (hn : 2 ≤ n) :
    (π / 4) ^ (2 * n - 1) * (1 / ((2 * n - 2).factorial : ℝ)) *
        iteratedDeriv (2 * n - 2) Real.tan (π / 4) =
      (∑' k : ℕ, (1 : ℝ) / (4 * (k : ℝ) + 1) ^ (2 * n - 1)) -
        (∑' k : ℕ, (1 : ℝ) / (4 * (k : ℝ) + 3) ^ (2 * n - 1)) := by
  have h31 := eq_31_iteratedDeriv_tan_at_pi_div_four (n := n) (by omega)
  have hsum1 := summable_inv_four_mul_add_pow (a := 1) (by norm_num) (p := 2 * n - 1) (by omega)
  have hsum3 := summable_inv_four_mul_add_pow (a := 3) (by norm_num) (p := 2 * n - 1) (by omega)
  rw [← hsum1.tsum_sub hsum3]
  have hmul := congrArg (fun t ↦ (π / 2) ^ (2 * n - 1) * t) h31
  have hfac : ((2 * n - 2).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hcancel_lhs : (π / 2) ^ (2 * n - 1) *
      ((1 / (2 ^ (2 * n - 1) * ((2 * n - 2).factorial : ℝ))) *
        iteratedDeriv (2 * n - 2) Real.tan (π / 4)) =
      (π / 4) ^ (2 * n - 1) * (1 / ((2 * n - 2).factorial : ℝ)) *
        iteratedDeriv (2 * n - 2) Real.tan (π / 4) := by
    have h4 : (4 : ℝ) ^ (2 * n - 1) = (2 : ℝ) ^ (2 * n - 1) * (2 : ℝ) ^ (2 * n - 1) := by
      rw [← mul_pow]; norm_num
    rw [div_pow, div_pow, h4]; field_simp [hfac]
  have hcancel_rhs : (π / 2) ^ (2 * n - 1) * ((2 / π) ^ (2 * n - 1) *
      ∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) ^ (2 * n - 1) - 1 / (4 * (k : ℝ) + 3) ^ (2 * n - 1))) =
      ∑' k : ℕ, (1 / (4 * (k : ℝ) + 1) ^ (2 * n - 1) - 1 / (4 * (k : ℝ) + 3) ^ (2 * n - 1)) := by
    rw [← mul_assoc, ← mul_pow, show (π / 2) * (2 / π) = 1 by field_simp [Real.pi_ne_zero],
      one_pow, one_mul]
  rw [hcancel_lhs, hcancel_rhs] at hmul
  exact hmul

/-- Hurwitz zeta evaluation of the even-order tangent derivatives at `π / 4` (`n ≥ 2`):
`(π / 4)^(2n-1) / (2n-2)! * (d^(2n-2)/dx^(2n-2)) tan (π / 4) =`
`(1 / 4^(2n-1)) (ζ(2n-1, 1/4) - ζ(2n-1, 3/4))`. -/
theorem theorem_2_3_hurwitzZeta {n : ℕ} (hn : 2 ≤ n) :
    (((π / 4) ^ (2 * n - 1) * (1 / ((2 * n - 2).factorial : ℝ)) *
        iteratedDeriv (2 * n - 2) Real.tan (π / 4) : ℝ) : ℂ) =
      (1 / (4 : ℂ) ^ (2 * n - 1)) *
        (HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) ((2 * n - 1 : ℕ) : ℂ) -
          HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) ((2 * n - 1 : ℕ) : ℂ)) := by
  have hs : 1 < (((2 * n - 1 : ℕ) : ℂ)).re := by
    rw [Complex.natCast_re]; exact_mod_cast (by omega : 1 < 2 * n - 1)
  have hz1 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (a := (1 / 4 : ℝ)) (by constructor <;> norm_num) hs
  have hz3 := HurwitzZeta.hasSum_hurwitzZeta_of_one_lt_re
    (a := (3 / 4 : ℝ)) (by constructor <;> norm_num) hs
  have h1 : (∑' k : ℕ, (1 : ℂ) / (4 * (k : ℂ) + 1) ^ (2 * n - 1)) =
      (1 / (4 : ℂ) ^ (2 * n - 1)) *
        HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) ((2 * n - 1 : ℕ) : ℂ) := by
    rw [← hz1.tsum_eq, ← tsum_mul_left]
    congr 1; ext k
    rw [Complex.cpow_natCast, show (4 * (k : ℂ) + 1) = 4 * ((k : ℂ) + ((1 / 4 : ℝ) : ℂ)) by
      push_cast; ring, mul_pow]
    ring
  have h3 : (∑' k : ℕ, (1 : ℂ) / (4 * (k : ℂ) + 3) ^ (2 * n - 1)) =
      (1 / (4 : ℂ) ^ (2 * n - 1)) *
        HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) ((2 * n - 1 : ℕ) : ℂ) := by
    rw [← hz3.tsum_eq, ← tsum_mul_left]
    congr 1; ext k
    rw [Complex.cpow_natCast, show (4 * (k : ℂ) + 3) = 4 * ((k : ℂ) + ((3 / 4 : ℝ) : ℂ)) by
      push_cast; ring, mul_pow]
    ring
  rw [theorem_2_3_tsum hn, Complex.ofReal_sub, Complex.ofReal_tsum, Complex.ofReal_tsum]
  have hc1 : (∑' k : ℕ, (((1 : ℝ) / (4 * (k : ℝ) + 1) ^ (2 * n - 1) : ℝ) : ℂ)) =
      ∑' k : ℕ, (1 : ℂ) / (4 * (k : ℂ) + 1) ^ (2 * n - 1) := by congr 1; ext k; push_cast; rfl
  have hc3 : (∑' k : ℕ, (((1 : ℝ) / (4 * (k : ℝ) + 3) ^ (2 * n - 1) : ℝ) : ℂ)) =
      ∑' k : ℕ, (1 : ℂ) / (4 * (k : ℂ) + 3) ^ (2 * n - 1) := by congr 1; ext k; push_cast; rfl
  rw [hc1, hc3, h1, h3, ← mul_sub]

/-- Real-part version of the Hurwitz zeta evaluation of even-order tangent derivatives at `π / 4`
for `n ≥ 2`. -/
theorem theorem_2_3_hurwitzZeta_re {n : ℕ} (hn : 2 ≤ n) :
    (π / 4) ^ (2 * n - 1) * (1 / ((2 * n - 2).factorial : ℝ)) *
        iteratedDeriv (2 * n - 2) Real.tan (π / 4) =
      (1 / (4 : ℝ) ^ (2 * n - 1)) *
        ((HurwitzZeta.hurwitzZeta ((1 / 4 : ℝ) : UnitAddCircle) ((2 * n - 1 : ℕ) : ℂ)).re -
          (HurwitzZeta.hurwitzZeta ((3 / 4 : ℝ) : UnitAddCircle) ((2 * n - 1 : ℕ) : ℂ)).re) := by
  have h := congrArg Complex.re (theorem_2_3_hurwitzZeta hn)
  rw [Complex.ofReal_re] at h
  have hcoeff : (1 / (4 : ℂ) ^ (2 * n - 1)) = (((1 / (4 : ℝ) ^ (2 * n - 1) : ℝ) : ℂ)) := by
    push_cast; rfl
  rw [hcoeff, Complex.re_ofReal_mul, Complex.sub_re] at h
  exact h

/-! ### Secant-squared series, Theorem 2.4, and Corollary 2.5 -/

/-- Partial fraction series expansion of `sec^2 x = 1 / cos^2 x` for `cos x ≠ 0`:
`1 / cos^2 x = 8 ∑_{k=0}^∞ (((2k+1) π)^2 + 4 x^2) / (((2k+1) π)^2 - 4 x^2)^2`. -/
theorem eq_32_deriv_tan {x : ℝ} (hcos : Real.cos x ≠ 0) :
    1 / Real.cos x ^ 2 =
      8 * ∑' k : ℕ,
        (((2 * (k : ℝ) + 1) * π) ^ 2 + 4 * x ^ 2) /
          (((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2) ^ 2 := by
  have h := iteratedDeriv_tan_eq_tsum 1 hcos
  rw [iteratedDeriv_one, (Real.hasDerivAt_tan hcos).deriv] at h
  simp only [Nat.reduceAdd, Nat.factorial_one, Nat.cast_one, mul_one, pow_one,
    show (2 : ℝ) ^ 2 = 4 by norm_num] at h
  rw [h, ← tsum_mul_left, ← tsum_mul_left]
  congr 1; ext k
  have hsub := oddPi_sub_ne_zero hcos k
  have hadd := oddPi_add_ne_zero hcos k
  have hfac : ((2 * (k : ℝ) + 1) * π) ^ 2 - 4 * x ^ 2 =
      ((2 * (k : ℝ) + 1) * π - 2 * x) * ((2 * (k : ℝ) + 1) * π + 2 * x) := by ring
  rw [hfac, mul_pow]
  field_simp [hsub, hadd]
  ring

/-- Divided partial fraction series for `(1 / 8) sec^2 x` (`cos x ≠ 0`):
`(1 / 8) * (1 / cos^2 x) = ∑_{k=0}^∞ ((2k+1)^2 π^2 + 4 x^2) / (4 x^2 - (2k+1)^2 π^2)^2`. -/
theorem eq_33_sec_sq_div_eight {x : ℝ} (hcos : Real.cos x ≠ 0) :
    (1 / 8) * (1 / Real.cos x ^ 2) =
      ∑' k : ℕ,
        (((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 + 4 * x ^ 2) /
          (4 * x ^ 2 - (2 * (k : ℝ) + 1) ^ 2 * π ^ 2) ^ 2) := by
  rw [eq_32_deriv_tan hcos, ← mul_assoc, show (1 / 8 : ℝ) * 8 = 1 by norm_num, one_mul]
  congr 1; ext k
  congr 1 <;> ring

/-- Nonvanishing of `cos (π / (2 n + 1))` for every integer `n : ℤ`. -/
theorem cos_pi_div_two_mul_add_one_ne_zero (n : ℤ) :
    Real.cos (π / (2 * (n : ℝ) + 1)) ≠ 0 := by
  intro h0
  obtain ⟨m, hm⟩ := Real.cos_eq_zero_iff.mp h0
  have hu : (2 * (n : ℝ) + 1) ≠ 0 := by exact_mod_cast (by omega : (2 * n + 1 : ℤ) ≠ 0)
  have hprod_real : (2 * (n : ℝ) + 1) * (2 * (m : ℝ) + 1) = 2 := by
    have h1 := congrArg (fun t ↦ t * (2 * (2 * (n : ℝ) + 1))) hm
    field_simp [hu] at h1
    exact h1.symm
  have hprod_int : (2 * n + 1) * (2 * m + 1) = 2 := by exact_mod_cast hprod_real
  have hodd : 2 * (2 * n * m + n + m) + 1 = 2 := by linarith
  omega

/-- Series identity for `π^2` parametrized by an arbitrary integer `n : ℤ`:
`π^2 = 8 (2n+1)^2 cos^2(π / (2n+1)) *`
`∑_{k=0}^∞ (4 + (2n+1)^2 (2k+1)^2) / (4 - (2n+1)^2 (2k+1)^2)^2`. -/
theorem theorem_2_4 (n : ℤ) :
    π ^ 2 =
      8 * (2 * (n : ℝ) + 1) ^ 2 * Real.cos (π / (2 * (n : ℝ) + 1)) ^ 2 *
        ∑' k : ℕ,
          ((4 + (2 * (n : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2) /
            (4 - (2 * (n : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2) ^ 2) := by
  have hcos := cos_pi_div_two_mul_add_one_ne_zero n
  have h33 := eq_33_sec_sq_div_eight hcos
  have hu : (2 * (n : ℝ) + 1) ≠ 0 := by exact_mod_cast (by omega : (2 * n + 1 : ℤ) ≠ 0)
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have hstep :
      (∑' k : ℕ,
        (((2 * (k : ℝ) + 1) ^ 2 * π ^ 2 + 4 * (π / (2 * (n : ℝ) + 1)) ^ 2) /
          (4 * (π / (2 * (n : ℝ) + 1)) ^ 2 - (2 * (k : ℝ) + 1) ^ 2 * π ^ 2) ^ 2)) =
      ((2 * (n : ℝ) + 1) ^ 2 / π ^ 2) *
        ∑' k : ℕ,
          ((4 + (2 * (n : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2) /
            (4 - (2 * (n : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2) ^ 2) := by
    rw [← tsum_mul_left]
    congr 1; ext k
    have hnum : (2 * (k : ℝ) + 1) ^ 2 * π ^ 2 + 4 * (π / (2 * (n : ℝ) + 1)) ^ 2 =
        (4 + (2 * (n : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2) *
          (π / (2 * (n : ℝ) + 1)) ^ 2 := by field_simp [hu]; ring
    have hden : 4 * (π / (2 * (n : ℝ) + 1)) ^ 2 - (2 * (k : ℝ) + 1) ^ 2 * π ^ 2 =
        (4 - (2 * (n : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2) *
          (π / (2 * (n : ℝ) + 1)) ^ 2 := by field_simp [hu]
    have hden_ne : 4 - (2 * (n : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2 ≠ 0 := by
      intro h0
      have hsq : ((2 * (n : ℝ) + 1) * (2 * (k : ℝ) + 1)) ^ 2 = 2 ^ 2 := by linarith
      have hint : ((2 * n + 1) * (2 * (k : ℤ) + 1)) ^ 2 = 4 := by exact_mod_cast hsq
      set q : ℤ := 2 * n * (k : ℤ) + n + (k : ℤ)
      have hq : (2 * q + 1) ^ 2 = 4 := by
        rw [show 2 * q + 1 = (2 * n + 1) * (2 * (k : ℤ) + 1) by simp only [q]; ring]
        exact hint
      have h4 : 2 * (2 * q ^ 2 + 2 * q) + 1 = 4 := by linarith
      omega
    rw [hnum, hden, mul_pow]
    field_simp [hu, hpi, hden_ne]
  rw [hstep] at h33
  have hmul := congrArg (fun t ↦ 8 * π ^ 2 * Real.cos (π / (2 * (n : ℝ) + 1)) ^ 2 * t) h33
  have hcos2 : Real.cos (π / (2 * (n : ℝ) + 1)) ^ 2 ≠ 0 := pow_ne_zero 2 hcos
  have hpi2 : π ^ 2 ≠ 0 := pow_ne_zero 2 hpi
  have hlhs : 8 * π ^ 2 * Real.cos (π / (2 * (n : ℝ) + 1)) ^ 2 *
      ((1 / 8) * (1 / Real.cos (π / (2 * (n : ℝ) + 1)) ^ 2)) = π ^ 2 := by field_simp [hcos2]
  have hrhs : 8 * π ^ 2 * Real.cos (π / (2 * (n : ℝ) + 1)) ^ 2 *
      (((2 * (n : ℝ) + 1) ^ 2 / π ^ 2) *
        ∑' k : ℕ,
          ((4 + (2 * (n : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2) /
            (4 - (2 * (n : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2) ^ 2)) =
      8 * (2 * (n : ℝ) + 1) ^ 2 * Real.cos (π / (2 * (n : ℝ) + 1)) ^ 2 *
        ∑' k : ℕ,
          ((4 + (2 * (n : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2) /
            (4 - (2 * (n : ℝ) + 1) ^ 2 * (2 * (k : ℝ) + 1) ^ 2) ^ 2) := by
    field_simp [hpi2]
  rw [hlhs, hrhs] at hmul
  exact hmul

/-- Square-root series formula for `π / 2` obtained by specializing `n = 0`:
`π / 2 = √(2 ∑_{k=0}^∞ (4 + (2k+1)^2) / (4 - (2k+1)^2)^2)`. -/
theorem corollary_2_5 :
    π / 2 =
      Real.sqrt
        (2 * ∑' k : ℕ, ((4 + (2 * (k : ℝ) + 1) ^ 2) / (4 - (2 * (k : ℝ) + 1) ^ 2) ^ 2)) := by
  have h0 := theorem_2_4 0
  simp only [Int.cast_zero, mul_zero, zero_add, div_one, Real.cos_pi, one_pow, mul_one, one_mul,
    even_two, Even.neg_pow] at h0
  have hsq : (π / 2) ^ 2 =
      2 * ∑' k : ℕ, ((4 + (2 * (k : ℝ) + 1) ^ 2) / (4 - (2 * (k : ℝ) + 1) ^ 2) ^ 2) := by
    linarith
  rw [← hsq, Real.sqrt_sq (by positivity)]

end Papers.arxiv_2407_19885
