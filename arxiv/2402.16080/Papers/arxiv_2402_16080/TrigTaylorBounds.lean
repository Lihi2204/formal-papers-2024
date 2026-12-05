module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jipei Chen, Victor M. Calo, Quanling Deng,
   "Generalised Soft Finite Element Method for Elliptic Eigenvalue Problems", arXiv:2402.16080,
   https://arxiv.org/abs/2402.16080. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Alternating Taylor Polynomial Bounds for Cosine and Sine

Inductive two-sided alternating Taylor polynomial inequalities for `Real.cos` and `Real.sin` on
`[0, ∞)`, providing explicit rational-coefficient polynomial bounds for `Real.cos t` and
`Real.cos (2 * t)` on `(0, π)` used in the superconvergence proofs of Section 4 of
`arXiv:2402.16080v1`.

## Main declarations

* `Papers.arxiv_2402_16080.cosTaylorPoly`: alternating Taylor polynomial
  `∑ k ∈ Finset.range (m + 1), (-1)^k * t^(2k) / (2k)!`.
* `Papers.arxiv_2402_16080.sinTaylorPoly`: alternating Taylor polynomial
  `∑ k ∈ Finset.range (m + 1), (-1)^k * t^(2k+1) / (2k+1)!`.
* `Papers.arxiv_2402_16080.cos_le_cosTaylorPoly_even`,
  `Papers.arxiv_2402_16080.cosTaylorPoly_odd_le_cos`: universal two-sided alternating Taylor
  inequalities for `Real.cos t` (`0 ≤ t`).
* `Papers.arxiv_2402_16080.cos_lower_deg14`, `Papers.arxiv_2402_16080.cos_upper_deg12`,
  `Papers.arxiv_2402_16080.cos_lower_deg16`, `Papers.arxiv_2402_16080.cos_upper_deg14`:
  explicit high-order polynomial upper and lower bounds for `Real.cos t` on `0 ≤ t`.

## Source correspondence

* `gsFEM.tex` (`arXiv:2402.16080v1`):
  * `\label{thm:gsfemp1}`, `\label{thm:combp1}`: analytical cosine
    enclosures supporting the `O(h⁶)` and `O(h⁸)` relative eigenvalue error bounds.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2402_16080

/-- Alternating Taylor polynomial of `cos t` of degree `2 * m`:
`∑ k ∈ Finset.range (m + 1), (-1)^k * t^(2k) / (2k)!`. -/
noncomputable def cosTaylorPoly (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ)

/-- Definitional unfolding of `cosTaylorPoly`. -/
theorem cosTaylorPoly_def (m : ℕ) (t : ℝ) :
    cosTaylorPoly m t =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * t ^ (2 * k) / ((2 * k).factorial : ℝ) := by
  rfl

/-- Alternating Taylor polynomial of `sin t` of degree `2 * m + 1`:
`∑ k ∈ Finset.range (m + 1), (-1)^k * t^(2k+1) / (2k+1)!`. -/
noncomputable def sinTaylorPoly (m : ℕ) (t : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)

/-- Definitional unfolding of `sinTaylorPoly`. -/
theorem sinTaylorPoly_def (m : ℕ) (t : ℝ) :
    sinTaylorPoly m t =
      ∑ k ∈ Finset.range (m + 1), (-1 : ℝ) ^ k * t ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) := by
  rfl

private lemma integral_pow_div_factorial (n : ℕ) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, u ^ n / (n.factorial : ℝ)) = t ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  have hn : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t,
      HasDerivAt (fun s ↦ s ^ (n + 1) / ((n + 1).factorial : ℝ)) (x ^ n / (n.factorial : ℝ)) x := by
    intro x _
    have h1 := (hasDerivAt_pow (n + 1) x).div_const (((n + 1).factorial : ℝ))
    convert h1 using 1
    rw [Nat.factorial_succ]
    push_cast
    field_simp [hn, hn1]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

private lemma intervalIntegral_sum_range (n : ℕ) (f : ℕ → ℝ → ℝ) (t : ℝ)
    (hf : ∀ k, Continuous (f k)) :
    (∫ u in (0 : ℝ)..t, ∑ k ∈ Finset.range n, f k u) =
      ∑ k ∈ Finset.range n, ∫ u in (0 : ℝ)..t, f k u := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp_rw [Finset.sum_range_succ]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (hf n) _ _), ih]

private lemma integral_sinTaylorPoly (m : ℕ) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, sinTaylorPoly m u) = 1 - cosTaylorPoly (m + 1) t := by
  simp_rw [sinTaylorPoly_def]
  rw [intervalIntegral_sum_range (m + 1) _ t (fun k ↦ by fun_prop)]
  have hterm : ∀ k : ℕ,
      (∫ u in (0 : ℝ)..t, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) =
        -((-1 : ℝ) ^ (k + 1) * t ^ (2 * (k + 1)) / ((2 * (k + 1)).factorial : ℝ)) := by
    intro k
    have hrew : ∀ u : ℝ, (-1 : ℝ) ^ k * u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ) =
        (-1 : ℝ) ^ k * (u ^ (2 * k + 1) / ((2 * k + 1).factorial : ℝ)) := fun u ↦ by ring
    simp_rw [hrew, intervalIntegral.integral_const_mul, integral_pow_div_factorial]
    have hidx : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    rw [hidx, pow_succ]
    ring
  simp_rw [hterm, Finset.sum_neg_distrib, cosTaylorPoly_def, Finset.sum_range_succ']
  simp

private lemma integral_cosTaylorPoly (m : ℕ) (t : ℝ) :
    (∫ u in (0 : ℝ)..t, cosTaylorPoly m u) = sinTaylorPoly m t := by
  simp_rw [cosTaylorPoly_def, sinTaylorPoly_def]
  rw [intervalIntegral_sum_range (m + 1) _ t (fun k ↦ by fun_prop)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hrew : ∀ u : ℝ, (-1 : ℝ) ^ k * u ^ (2 * k) / ((2 * k).factorial : ℝ) =
      (-1 : ℝ) ^ k * (u ^ (2 * k) / ((2 * k).factorial : ℝ)) := fun u ↦ by ring
  simp_rw [hrew, intervalIntegral.integral_const_mul, integral_pow_div_factorial]
  ring

private lemma integral_cos_zero_to (t : ℝ) :
    (∫ u in (0 : ℝ)..t, Real.cos u) = Real.sin t := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    (fun x _ ↦ Real.hasDerivAt_sin x) (Real.continuous_cos.intervalIntegrable 0 t)
  simpa using h

private lemma integral_sin_zero_to (t : ℝ) :
    (∫ u in (0 : ℝ)..t, Real.sin u) = 1 - Real.cos t := by
  have hderiv : ∀ x ∈ uIcc (0 : ℝ) t, HasDerivAt (fun s ↦ -Real.cos s) (Real.sin x) x := by
    intro x _
    have h1 := (Real.hasDerivAt_cos x).neg
    convert h1 using 1
    ring
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t)
    hderiv (Real.continuous_sin.intervalIntegrable 0 t)
  simp only [Real.cos_zero] at h
  linarith

private lemma continuous_cosTaylorPoly (m : ℕ) : Continuous (cosTaylorPoly m) := by
  have h : Continuous fun t ↦ cosTaylorPoly m t := by
    simp only [cosTaylorPoly_def]; fun_prop
  exact h

private lemma continuous_sinTaylorPoly (m : ℕ) : Continuous (sinTaylorPoly m) := by
  have h : Continuous fun t ↦ sinTaylorPoly m t := by
    simp only [sinTaylorPoly_def]; fun_prop
  exact h

private lemma cos_upper_step {m : ℕ}
    (h_upper : ∀ u : ℝ, 0 ≤ u → Real.cos u ≤ cosTaylorPoly m u) :
    (∀ t : ℝ, 0 ≤ t → Real.sin t ≤ sinTaylorPoly m t) ∧
      (∀ t : ℝ, 0 ≤ t → cosTaylorPoly (m + 1) t ≤ Real.cos t) := by
  have hsin : ∀ t : ℝ, 0 ≤ t → Real.sin t ≤ sinTaylorPoly m t := by
    intro t ht
    rw [← integral_cos_zero_to t, ← integral_cosTaylorPoly m t]
    exact intervalIntegral.integral_mono_on ht
      (Real.continuous_cos.intervalIntegrable _ _)
      ((continuous_cosTaylorPoly m).intervalIntegrable _ _)
      (fun u hu ↦ h_upper u hu.1)
  refine ⟨hsin, fun t ht ↦ ?_⟩
  have h1 : 1 - Real.cos t ≤ 1 - cosTaylorPoly (m + 1) t := by
    rw [← integral_sin_zero_to t, ← integral_sinTaylorPoly m t]
    exact intervalIntegral.integral_mono_on ht
      (Real.continuous_sin.intervalIntegrable _ _)
      ((continuous_sinTaylorPoly m).intervalIntegrable _ _)
      (fun u hu ↦ hsin u hu.1)
  linarith

private lemma cos_lower_step {m : ℕ}
    (h_lower : ∀ u : ℝ, 0 ≤ u → cosTaylorPoly m u ≤ Real.cos u) :
    (∀ t : ℝ, 0 ≤ t → sinTaylorPoly m t ≤ Real.sin t) ∧
      (∀ t : ℝ, 0 ≤ t → Real.cos t ≤ cosTaylorPoly (m + 1) t) := by
  have hsin : ∀ t : ℝ, 0 ≤ t → sinTaylorPoly m t ≤ Real.sin t := by
    intro t ht
    rw [← integral_cos_zero_to t, ← integral_cosTaylorPoly m t]
    exact intervalIntegral.integral_mono_on ht
      ((continuous_cosTaylorPoly m).intervalIntegrable _ _)
      (Real.continuous_cos.intervalIntegrable _ _)
      (fun u hu ↦ h_lower u hu.1)
  refine ⟨hsin, fun t ht ↦ ?_⟩
  have h1 : 1 - cosTaylorPoly (m + 1) t ≤ 1 - Real.cos t := by
    rw [← integral_sin_zero_to t, ← integral_sinTaylorPoly m t]
    exact intervalIntegral.integral_mono_on ht
      ((continuous_sinTaylorPoly m).intervalIntegrable _ _)
      (Real.continuous_sin.intervalIntegrable _ _)
      (fun u hu ↦ hsin u hu.1)
  linarith

/-- **Alternating Taylor bounds for `Real.cos` on `[0, ∞)`**: for every `k : ℕ` and `0 ≤ t`,
`cosTaylorPoly (2 * k + 1) t ≤ Real.cos t ≤ cosTaylorPoly (2 * k) t`. -/
theorem cosTaylorPoly_two_sided (k : ℕ) :
    (∀ t : ℝ, 0 ≤ t → Real.cos t ≤ cosTaylorPoly (2 * k) t) ∧
      (∀ t : ℝ, 0 ≤ t → cosTaylorPoly (2 * k + 1) t ≤ Real.cos t) := by
  induction k with
  | zero =>
    have h0 : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ cosTaylorPoly 0 t := by
      intro t _
      rw [cosTaylorPoly_def]
      norm_num [Finset.sum_range_succ]
      exact Real.cos_le_one t
    exact ⟨h0, (cos_upper_step h0).2⟩
  | succ k ih =>
    have heven : ∀ t : ℝ, 0 ≤ t → Real.cos t ≤ cosTaylorPoly (2 * (k + 1)) t := by
      simpa [Nat.mul_add] using (cos_lower_step ih.2).2
    exact ⟨heven, (cos_upper_step heven).2⟩

/-- Explicit degree-12 Taylor upper bound for `Real.cos t` on `0 ≤ t`. -/
theorem cos_le_taylor12 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600 := by
  have h := (cosTaylorPoly_two_sided 3).1 t ht
  simp only [cosTaylorPoly_def] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Explicit degree-14 Taylor lower bound for `Real.cos t` on `0 ≤ t`. -/
theorem taylor14_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200 ≤ Real.cos t := by
  have h := (cosTaylorPoly_two_sided 3).2 t ht
  simp only [cosTaylorPoly_def] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Explicit degree-14 Taylor upper bound for `Real.cos t` on `0 ≤ t`. -/
theorem cos_le_taylor14 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200 +
      t ^ 16 / 20922789888000 := by
  have h := (cosTaylorPoly_two_sided 4).1 t ht
  simp only [cosTaylorPoly_def] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Explicit degree-18 Taylor lower bound for `Real.cos t` on `0 ≤ t`. -/
theorem taylor18_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 + t ^ 8 / 40320 -
      t ^ 10 / 3628800 + t ^ 12 / 479001600 - t ^ 14 / 87178291200 +
      t ^ 16 / 20922789888000 - t ^ 18 / 6402373705728000 ≤ Real.cos t := by
  have h := (cosTaylorPoly_two_sided 4).2 t ht
  simp only [cosTaylorPoly_def] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Explicit degree-3 Taylor lower bound `x - x³ / 6 ≤ sin x` on `0 ≤ x`. -/
theorem taylor3_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 ≤ Real.sin x := by
  have h := (cos_lower_step (cosTaylorPoly_two_sided 0).2).1 x hx
  simp only [sinTaylorPoly_def] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Explicit degree-5 Taylor upper bound `sin x ≤ x - x³ / 6 + x⁵ / 120` on `0 ≤ x`. -/
theorem sin_le_taylor5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := (cos_upper_step (cosTaylorPoly_two_sided 1).1).1 x hx
  simp only [sinTaylorPoly_def] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Explicit degree-7 Taylor lower bound `x - x³ / 6 + x⁵ / 120 - x⁷ / 5040 ≤ sin x` on `0 ≤ x`. -/
theorem taylor7_le_sin {x : ℝ} (hx : 0 ≤ x) :
    x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 ≤ Real.sin x := by
  have h := (cos_lower_step (cosTaylorPoly_two_sided 1).2).1 x hx
  simp only [sinTaylorPoly_def] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Explicit degree-9 Taylor upper bound
`sin x ≤ x - x³ / 6 + x⁵ / 120 - x⁷ / 5040 + x⁹ / 362880` on `0 ≤ x`. -/
theorem sin_le_taylor9 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - x ^ 7 / 5040 + x ^ 9 / 362880 := by
  have h := (cos_upper_step (cosTaylorPoly_two_sided 2).1).1 x hx
  simp only [sinTaylorPoly_def] at h
  norm_num [Finset.sum_range_succ] at h
  linarith

end Papers.arxiv_2402_16080
