module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cetin Hakimoglu, "Accelerating the
   Hypergeometric Function with the Beta Integral to Derive New Infinite Series for $\pi$ and
   Values of the Gamma Function", arXiv:2402.08693, https://arxiv.org/abs/2402.08693v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08693.HigherOrderAcceleration

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrability.Log
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Accelerated Series for Catalan's Constant

This module formalizes the Catalan constant identities in Section 5 of
`main.tex` (equations (5.8)–(5.10)), together with a counterexample
and repaired identity for equation (5.9).

## Main declarations

- `catalan_series_3F2_eq_centralBinom`: first equality of equation (5.8).
- `eq_5_9_counterexample` and `catalan_series_bisection_repaired`: source erratum in equation (5.9)
  and its repaired bisection series.
- `catalan_series_trisection`: trisection acceleration in equation (5.10).
- `catalan_series_centralBinom_eq_catalan` and `catalan_series_3F2`: second equality and combined
  identity of equation (5.8) evaluating the series via Catalan's constant.

## Source correspondence

- `main.tex` (`arXiv:2402.08693`, CC BY 4.0): Section 5,
  equations (5.8)–(5.10).

## Formalization Notes

- Equation (5.9) omits a factor of $2$ in the denominator.
-/

public section

namespace Papers.arxiv_2402_08693

open Filter MeasureTheory Set
open scoped Topology Nat

/-! ### Series Grouping Helpers -/

private lemma sum_range_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (2 * N), f m = ∑ n ∈ Finset.range N, (f (2 * n) + f (2 * n + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h2 : 2 * (N + 1) = 2 * N + 2 := by ring
    rw [h2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih]
    ring

private lemma hasSum_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    HasSum (fun n : ℕ ↦ f (2 * n) + f (2 * n + 1)) (∑' m : ℕ, f m) := by
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have hlim := hf.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ ↦ 2 * N) atTop atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
    have hcomp := hlim.comp h2
    change Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (2 * N), f m) atTop (𝓝 (∑' m, f m)) at hcomp
    simpa only [sum_range_two_mul] using hcomp
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ norm_add_le (f (2 * n)) (f (2 * n + 1))) ?_
    have hnorm := hf.norm
    have h0 : Summable (fun n : ℕ ↦ ‖f (2 * n)‖) :=
      hnorm.comp_injective (fun _ _ h ↦ by omega)
    have h1 : Summable (fun n : ℕ ↦ ‖f (2 * n + 1)‖) :=
      hnorm.comp_injective (fun _ _ h ↦ by omega)
    exact h0.add h1

private lemma tsum_eq_tsum_even_add_odd {f : ℕ → ℝ} (hf : Summable f) :
    ∑' m : ℕ, f m = ∑' n : ℕ, (f (2 * n) + f (2 * n + 1)) :=
  (hasSum_even_add_odd hf).tsum_eq.symm

private lemma sum_range_three_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range (3 * N), f m =
      ∑ n ∈ Finset.range N, (f (3 * n) + f (3 * n + 1) + f (3 * n + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have h3 : 3 * (N + 1) = 3 * N + 3 := by ring
    rw [h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, ih]
    ring

private lemma tsum_eq_tsum_three_group {f : ℕ → ℝ} (hf : Summable f) :
    ∑' m : ℕ, f m = ∑' n : ℕ, (f (3 * n) + f (3 * n + 1) + f (3 * n + 2)) := by
  suffices h : HasSum (fun n : ℕ ↦ f (3 * n) + f (3 * n + 1) + f (3 * n + 2)) (∑' m, f m) from
    h.tsum_eq.symm
  rw [hasSum_iff_tendsto_nat_of_summable_norm]
  · have hlim := hf.hasSum.tendsto_sum_nat
    have h3 : Tendsto (fun N : ℕ ↦ 3 * N) atTop atTop :=
      Filter.tendsto_atTop_atTop_of_monotone (fun _ _ h ↦ by omega) fun b ↦ ⟨b, by omega⟩
    have hcomp := hlim.comp h3
    change Tendsto (fun N : ℕ ↦ ∑ m ∈ Finset.range (3 * N), f m) atTop (𝓝 (∑' m, f m)) at hcomp
    simpa only [sum_range_three_mul] using hcomp
  · refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ le_trans (norm_add_le _ _) (add_le_add (norm_add_le _ _) le_rfl)) ?_
    have hnorm := hf.norm
    have h0 : Summable (fun n : ℕ ↦ ‖f (3 * n)‖) :=
      hnorm.comp_injective (fun _ _ h ↦ by omega)
    have h1 : Summable (fun n : ℕ ↦ ‖f (3 * n + 1)‖) :=
      hnorm.comp_injective (fun _ _ h ↦ by omega)
    have h2 : Summable (fun n : ℕ ↦ ‖f (3 * n + 2)‖) :=
      hnorm.comp_injective (fun _ _ h ↦ by omega)
    exact (h0.add h1).add h2


/-! ### Catalan's Constant Series (Equations 5.8–5.10) -/

private lemma ascPochhammer_half_mul_four_pow (n : ℕ) :
    (ascPochhammer ℝ n).eval (1 / 2 : ℝ) * (4 : ℝ) ^ n =
      (Nat.centralBinom n : ℝ) * (n ! : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcb := Nat.succ_mul_centralBinom_succ n
    have hcb_real : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      exact_mod_cast hcb
    push_cast at hcb_real
    rw [ascPochhammer_succ_eval, pow_succ, Nat.factorial_succ]
    push_cast
    calc
      (ascPochhammer ℝ n).eval (1 / 2) * (1 / 2 + (n : ℝ)) * ((4 : ℝ) ^ n * 4)
        = ((ascPochhammer ℝ n).eval (1 / 2) * (4 : ℝ) ^ n) * (2 * (2 * (n : ℝ) + 1)) := by ring
      _ = (Nat.centralBinom n : ℝ) * (n ! : ℝ) * (2 * (2 * (n : ℝ) + 1)) := by rw [ih]
      _ = (2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)) * (n ! : ℝ) := by ring
      _ = (((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ)) * (n ! : ℝ) := by rw [← hcb_real]
      _ = (Nat.centralBinom (n + 1) : ℝ) * (((n : ℝ) + 1) * (n ! : ℝ)) := by ring

private lemma ascPochhammer_three_halves_eq (n : ℕ) :
    (ascPochhammer ℝ n).eval (3 / 2 : ℝ) =
      (2 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 / 2 : ℝ) := by
  have h1 := ascPochhammer_eval_add_nat (1 / 2 : ℝ) 1 n
  have h2 := ascPochhammer_succ_eval (S := ℝ) (k := 1 / 2) (n := n)
  rw [Nat.add_comm 1 n] at h1
  rw [h1] at h2
  have h1eval : (ascPochhammer ℝ 1).eval (1 / 2 : ℝ) = 1 / 2 := by simp
  have hadd : (1 / 2 : ℝ) + (1 : ℕ) = 3 / 2 := by norm_num
  rw [h1eval, hadd] at h2
  linarith

/-- First equality of equation (5.8):
${}_3 F_2(1, 1, 1/2; 3/2, 3/2; 1/4) = \sum_{n=0}^\infty \frac{1}{(2n+1)^2 \binom{2n}{n}}$. -/
theorem catalan_series_3F2_eq_centralBinom :
    hypergeometric3F2 (1 : ℝ) 1 (1 / 2) (3 / 2) (3 / 2) (1 / 4) =
      ∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) := by
  rw [hypergeometric3F2_one_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [ascPochhammer_eval_one_eq_factorial, ascPochhammer_three_halves_eq]
  have hhalf := ascPochhammer_half_mul_four_pow n
  have hcb_ne : (Nat.centralBinom n : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
  have hfac_ne : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have h2n1 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h4n : (4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  have hhalf_ne : (ascPochhammer ℝ n).eval (1 / 2 : ℝ) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hhalf
    exact mul_ne_zero hcb_ne hfac_ne hhalf.symm
  have h4inv : (1 / 4 : ℝ) ^ n = ((4 : ℝ) ^ n)⁻¹ := by rw [one_div, inv_pow]
  rw [h4inv]
  calc
    (n ! : ℝ) * (ascPochhammer ℝ n).eval (1 / 2) /
        (((2 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 / 2)) *
          ((2 * (n : ℝ) + 1) * (ascPochhammer ℝ n).eval (1 / 2))) * ((4 : ℝ) ^ n)⁻¹
      = (n ! : ℝ) / ((2 * (n : ℝ) + 1) ^ 2 * ((ascPochhammer ℝ n).eval (1 / 2) * (4 : ℝ) ^ n)) := by
        field_simp [hhalf_ne, h2n1, h4n]
    _ = (n ! : ℝ) / ((2 * (n : ℝ) + 1) ^ 2 * ((Nat.centralBinom n : ℝ) * (n ! : ℝ))) := by
        rw [hhalf]
    _ = 1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) := by
        field_simp [hfac_ne, h2n1, hcb_ne]

private lemma centralBinom_series_summable :
    Summable (fun n : ℕ ↦ 1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ))) := by
  have hzeta0 : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 : ℕ)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hzeta : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ (2 : ℕ)) := by
    rw [← summable_nat_add_iff 1] at hzeta0
    simpa [Nat.cast_add, Nat.cast_one] using hzeta0
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) hzeta
  have hcb1 : (1 : ℝ) ≤ (Nat.centralBinom n : ℝ) :=
    Nat.one_le_cast.mpr (Nat.centralBinom_pos n)
  have hbase : (n : ℝ) + 1 ≤ 2 * (n : ℝ) + 1 := by
    linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
  have hsq : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 := by gcongr
  have hden : ((n : ℝ) + 1) ^ 2 ≤ (2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ) := by
    nlinarith
  exact one_div_le_one_div_of_le (by positivity) hden

/-- Counterexample showing that the printed equation (5.9) in
`main.tex` (omitting the factor of $2$ in the denominator) is
false. -/
theorem eq_5_9_counterexample :
    ∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) ≠
      ∑' n : ℕ,
        (40 * (n : ℝ) ^ 2 + 54 * n + 19) /
          (((4 * (n : ℝ) + 1) * (4 * n + 3)) ^ 2 * (Nat.centralBinom (2 * n) : ℝ)) := by
  let f : ℕ → ℝ := fun m ↦ 1 / ((2 * (m : ℝ) + 1) ^ 2 * (Nat.centralBinom m : ℝ))
  have hf := centralBinom_series_summable
  have hterm : ∀ n : ℕ,
      (40 * (n : ℝ) ^ 2 + 54 * n + 19) /
        (((4 * (n : ℝ) + 1) * (4 * n + 3)) ^ 2 * (Nat.centralBinom (2 * n) : ℝ)) =
      2 * (f (2 * n) + f (2 * n + 1)) := by
    intro n
    have hcb : (2 * (n : ℝ) + 1) * (Nat.centralBinom (2 * n + 1) : ℝ) =
        2 * (4 * (n : ℝ) + 1) * (Nat.centralBinom (2 * n) : ℝ) := by
      have h := Nat.succ_mul_centralBinom_succ (2 * n)
      have h' : ((2 * n + 1 : ℕ) : ℝ) * (Nat.centralBinom (2 * n + 1) : ℝ) =
          2 * (2 * ((2 * n : ℕ) : ℝ) + 1) * (Nat.centralBinom (2 * n) : ℝ) := by exact_mod_cast h
      push_cast at h'
      linarith
    have hcb0 : (Nat.centralBinom (2 * n) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero (2 * n))
    have h41 : 4 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h43 : 4 * (n : ℝ) + 3 ≠ 0 := by positivity
    have h21 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hcb1_val : (Nat.centralBinom (2 * n + 1) : ℝ) =
        2 * (4 * (n : ℝ) + 1) * (Nat.centralBinom (2 * n) : ℝ) / (2 * (n : ℝ) + 1) :=
      (eq_div_iff_mul_eq h21).mpr (by linarith)
    simp only [f, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [hcb1_val]
    field_simp [hcb0, h41, h43, h21]
    ring
  simp_rw [hterm]
  rw [tsum_mul_left, ← tsum_eq_tsum_even_add_odd hf]
  have hpos : 0 < ∑' m : ℕ, f m := by
    have h0 : f 0 ≤ ∑' m : ℕ, f m := hf.le_tsum 0 (fun m _ ↦ by positivity)
    have hf0 : f 0 = 1 := by simp [f]
    linarith
  linarith

/-- Repaired equation (5.9): bisection acceleration of the Catalan central-binomial series
including the factor of $2$ in the denominator. -/
theorem catalan_series_bisection_repaired :
    ∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) =
      ∑' n : ℕ,
        (40 * (n : ℝ) ^ 2 + 54 * n + 19) /
          (2 * ((4 * (n : ℝ) + 1) * (4 * n + 3)) ^ 2 * (Nat.centralBinom (2 * n) : ℝ)) := by
  let f : ℕ → ℝ := fun m ↦ 1 / ((2 * (m : ℝ) + 1) ^ 2 * (Nat.centralBinom m : ℝ))
  have hf := centralBinom_series_summable
  change ∑' m, f m = _
  rw [tsum_eq_tsum_even_add_odd hf]
  refine tsum_congr fun n ↦ ?_
  have hcb : (2 * (n : ℝ) + 1) * (Nat.centralBinom (2 * n + 1) : ℝ) =
      2 * (4 * (n : ℝ) + 1) * (Nat.centralBinom (2 * n) : ℝ) := by
    have h := Nat.succ_mul_centralBinom_succ (2 * n)
    have h' : ((2 * n + 1 : ℕ) : ℝ) * (Nat.centralBinom (2 * n + 1) : ℝ) =
        2 * (2 * ((2 * n : ℕ) : ℝ) + 1) * (Nat.centralBinom (2 * n) : ℝ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have hcb0 : (Nat.centralBinom (2 * n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero (2 * n))
  have h41 : 4 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h43 : 4 * (n : ℝ) + 3 ≠ 0 := by positivity
  have h21 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hcb1_val : (Nat.centralBinom (2 * n + 1) : ℝ) =
      2 * (4 * (n : ℝ) + 1) * (Nat.centralBinom (2 * n) : ℝ) / (2 * (n : ℝ) + 1) :=
    (eq_div_iff_mul_eq h21).mpr (by linarith)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcb1_val]
  field_simp [hcb0, h41, h43, h21]
  ring

/-- Equation (5.10): trisection acceleration of the Catalan central-binomial series. -/
theorem catalan_series_trisection :
    4 * ∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) =
      ∑' n : ℕ,
        (6804 * (n : ℝ) ^ 4 + 17172 * n ^ 3 + 15903 * n ^ 2 + 6405 * n + 956) /
          (((6 * (n : ℝ) + 1) * (6 * n + 3) * (6 * n + 5)) ^ 2 *
            (Nat.centralBinom (3 * n) : ℝ)) := by
  let f : ℕ → ℝ := fun m ↦ 1 / ((2 * (m : ℝ) + 1) ^ 2 * (Nat.centralBinom m : ℝ))
  have hf := centralBinom_series_summable
  change 4 * ∑' m, f m = _
  rw [tsum_eq_tsum_three_group hf, ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have h31 : 3 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h32 : 3 * (n : ℝ) + 2 ≠ 0 := by positivity
  have h61 : 6 * (n : ℝ) + 1 ≠ 0 := by positivity
  have h63 : 6 * (n : ℝ) + 3 ≠ 0 := by positivity
  have h65 : 6 * (n : ℝ) + 5 ≠ 0 := by positivity
  have hcb0 : (Nat.centralBinom (3 * n) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero (3 * n))
  have hcb1 : (Nat.centralBinom (3 * n + 1) : ℝ) =
      2 * (6 * (n : ℝ) + 1) * (Nat.centralBinom (3 * n) : ℝ) / (3 * (n : ℝ) + 1) := by
    have h := Nat.succ_mul_centralBinom_succ (3 * n)
    have h' : ((3 * n + 1 : ℕ) : ℝ) * (Nat.centralBinom (3 * n + 1) : ℝ) =
        2 * (2 * ((3 * n : ℕ) : ℝ) + 1) * (Nat.centralBinom (3 * n) : ℝ) := by exact_mod_cast h
    push_cast at h'
    exact (eq_div_iff_mul_eq h31).mpr (by linarith)
  have hcb2 : (Nat.centralBinom (3 * n + 2) : ℝ) =
      4 * (6 * (n : ℝ) + 1) * (6 * (n : ℝ) + 3) * (Nat.centralBinom (3 * n) : ℝ) /
        ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2)) := by
    have h := Nat.succ_mul_centralBinom_succ (3 * n + 1)
    have h' : ((3 * n + 2 : ℕ) : ℝ) * (Nat.centralBinom (3 * n + 2) : ℝ) =
        2 * (2 * ((3 * n + 1 : ℕ) : ℝ) + 1) * (Nat.centralBinom (3 * n + 1) : ℝ) := by
      exact_mod_cast h
    push_cast at h'
    rw [hcb1] at h'
    refine (eq_div_iff_mul_eq (mul_ne_zero h31 h32)).mpr ?_
    calc
      (Nat.centralBinom (3 * n + 2) : ℝ) * ((3 * (n : ℝ) + 1) * (3 * (n : ℝ) + 2))
        = (((3 * (n : ℝ) + 2) * (Nat.centralBinom (3 * n + 2) : ℝ)) * (3 * (n : ℝ) + 1)) := by
          ring
      _ = (2 * (2 * ((n : ℝ) * 3 + 1) + 1) *
            (2 * (6 * (n : ℝ) + 1) * (Nat.centralBinom (3 * n) : ℝ) / (3 * (n : ℝ) + 1))) *
            (3 * (n : ℝ) + 1) := by rw [h']; ring
      _ = 4 * (6 * (n : ℝ) + 1) * (6 * (n : ℝ) + 3) * (Nat.centralBinom (3 * n) : ℝ) := by
          field_simp [h31]
          ring
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  rw [hcb1, hcb2]
  field_simp [hcb0, h61, h63, h65, h31, h32]
  ring

private lemma tendsto_integral_left_nhdsGT {f : ℝ → ℝ} {b : ℝ} (hb : 0 < b)
    (hf : IntervalIntegrable f volume 0 b) :
    Tendsto (fun ε : ℝ ↦ ∫ x in ε..b, f x) (𝓝[>] 0) (𝓝 (∫ x in (0 : ℝ)..b, f x)) := by
  have hint : IntegrableOn f (uIcc 0 b) volume := by
    rw [uIcc_of_le hb.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le hb.le).mp hf
  have hc := (intervalIntegral.continuousOn_primitive_interval_left hint).continuousWithinAt
    (by rw [uIcc_of_le hb.le]; exact left_mem_Icc.mpr hb.le)
  rw [uIcc_of_le hb.le] at hc
  exact hc.tendsto.mono_left
    (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsGT hb) Ioo_subset_Icc_self))

private lemma tendsto_mul_log_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ ε * Real.log ε) (𝓝[>] 0) (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun ε : ℝ ↦ 2 * Real.sqrt ε) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
    have hsqrt_pos : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
    have hlog_le : -Real.log ε ≤ 2 / Real.sqrt ε := by
      have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
      have h2 : Real.log ((Real.sqrt ε)⁻¹) = -(1 / 2) * Real.log ε := by
        rw [Real.log_inv, Real.log_sqrt hε.1.le]; ring
      rw [h2] at h1
      have h3 : (Real.sqrt ε)⁻¹ = 1 / Real.sqrt ε := inv_eq_one_div _
      have h4 : 2 * (1 / Real.sqrt ε) = 2 / Real.sqrt ε := by ring
      linarith
    have hmul_sq : ε * (2 / Real.sqrt ε) = 2 * Real.sqrt ε := by
      have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.1.le
      field_simp [hsqrt_pos.ne']; linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε.1,
      abs_of_nonpos (Real.log_nonpos hε.1.le hε.2.le)]
    nlinarith [hε.1]
  · have hcont : Continuous (fun ε : ℝ ↦ 2 * Real.sqrt ε) := by fun_prop
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds

private lemma catalan_coeff_pos_le_one (n : ℕ) :
    0 < (4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)) ∧
      (4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)) ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hcb : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
      have h' : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
          2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      push_cast at h'; exact h'
    have hcbn : (Nat.centralBinom n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
    have h21 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h23 : 2 * ((n + 1 : ℕ) : ℝ) + 1 ≠ 0 := by positivity
    have hstep : (4 : ℝ) ^ (n + 1) /
        ((2 * ((n + 1 : ℕ) : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ)) =
        (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 3)) *
          ((4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ))) := by
      have hcbs_val : (Nat.centralBinom (n + 1) : ℝ) =
          2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) / ((n : ℝ) + 1) :=
        (eq_div_iff_mul_eq (by positivity)).mpr (by linarith)
      rw [pow_succ, hcbs_val]; push_cast; field_simp [hcbn, h21, h23]; ring
    rw [hstep]
    have hfac_pos : 0 < 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 3) := by positivity
    have hfac_le : 2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 3) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith)
    refine ⟨mul_pos hfac_pos ih.1, ?_⟩
    calc
      (2 * ((n : ℝ) + 1) / (2 * (n : ℝ) + 3)) *
          ((4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)))
        ≤ 1 * 1 := mul_le_mul hfac_le ih.2 ih.1.le zero_le_one
      _ = 1 := one_mul 1

private lemma catalan_term_bound {z : ℝ} (hz : z ∈ Ioo (-(3 / 4 : ℝ)) (3 / 4)) (n : ℕ) :
    ‖((4 : ℝ) ^ n / (Nat.centralBinom n : ℝ)) * z ^ (2 * n)‖ ≤
      (2 * (n : ℝ) + 1) * (9 / 16 : ℝ) ^ n := by
  have hz_abs : |z| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hcn := (catalan_coeff_pos_le_one n).2
  have hcb_pos : 0 ≤ (4 : ℝ) ^ n / (Nat.centralBinom n : ℝ) := by positivity
  have h21 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
  have hrew : (4 : ℝ) ^ n / (Nat.centralBinom n : ℝ) =
      (2 * (n : ℝ) + 1) * ((4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ))) := by
    field_simp [h21]
  simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hcb_pos]
  rw [hrew]
  have hpow_le : |z| ^ (2 * n) ≤ (9 / 16 : ℝ) ^ n := by
    calc
      |z| ^ (2 * n) ≤ (3 / 4 : ℝ) ^ (2 * n) := by gcongr
      _ = ((3 / 4 : ℝ) ^ 2) ^ n := pow_mul _ 2 n
      _ = (9 / 16 : ℝ) ^ n := by norm_num
  calc
    (2 * (n : ℝ) + 1) * ((4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ))) *
        |z| ^ (2 * n)
      ≤ (2 * (n : ℝ) + 1) * 1 * (9 / 16 : ℝ) ^ n := by gcongr
    _ = (2 * (n : ℝ) + 1) * (9 / 16 : ℝ) ^ n := by ring

private lemma catalan_arcsin_series {y : ℝ} (hy : y ∈ Ioo (-(3 / 4 : ℝ)) (3 / 4)) :
    Real.sqrt (1 - y ^ 2) *
        ∑' n : ℕ, ((4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ))) *
          y ^ (2 * n + 1) =
      Real.arcsin y := by
  let c : ℕ → ℝ := fun n ↦ (4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ))
  let g : ℝ → ℝ := fun z ↦ ∑' n : ℕ, c n * z ^ (2 * n + 1)
  let g' : ℝ → ℝ := fun z ↦ ∑' n : ℕ, ((4 : ℝ) ^ n / (Nat.centralBinom n : ℝ)) * z ^ (2 * n)
  let u : ℕ → ℝ := fun n ↦ (2 * (n : ℝ) + 1) * (9 / 16 : ℝ) ^ n
  have hu : Summable u := by
    have h1 : Summable (fun n : ℕ ↦ (n : ℝ) ^ 1 * (9 / 16 : ℝ) ^ n) :=
      summable_pow_mul_geometric_of_norm_lt_one 1 (by norm_num : ‖(9 / 16 : ℝ)‖ < 1)
    have h0 : Summable (fun n : ℕ ↦ (9 / 16 : ℝ) ^ n) :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    refine ((h1.mul_left 2).add h0).congr fun n ↦ ?_
    simp only [u, pow_one]; ring
  have hg_deriv : ∀ z ∈ Ioo (-(3 / 4 : ℝ)) (3 / 4), HasDerivAt g (g' z) z := by
    intro z hz
    refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      (fun n w _ ↦ ?_) (fun n w hw ↦ catalan_term_bound hw n)
      (by norm_num : (0 : ℝ) ∈ Ioo (-(3 / 4)) (3 / 4)) (by simp) hz
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (2 * n + 1))
        (((2 * n + 1 : ℕ) : ℝ) * w ^ (2 * n)) w := by
      simpa using hasDerivAt_pow (2 * n + 1) w
    convert hpow.const_mul (c n) using 1
    have h21 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    simp only [c]; push_cast; field_simp [h21]
  have hg'_sum : ∀ z ∈ Ioo (-(3 / 4 : ℝ)) (3 / 4),
      Summable (fun n : ℕ ↦ ((4 : ℝ) ^ n / (Nat.centralBinom n : ℝ)) * z ^ (2 * n)) :=
    fun z hz ↦ Summable.of_norm_bounded (g := u) hu (catalan_term_bound hz)
  have hg_sum : ∀ z ∈ Ioo (-(3 / 4 : ℝ)) (3 / 4),
      Summable (fun n : ℕ ↦ c n * z ^ (2 * n + 1)) := by
    intro z hz
    refine Summable.of_norm_bounded (g := u) hu fun n ↦ ?_
    have hz_abs : |z| ≤ 3 / 4 := abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    have hc_nonneg : 0 ≤ c n := (catalan_coeff_pos_le_one n).1.le
    have hc_le : c n ≤ 1 := (catalan_coeff_pos_le_one n).2
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hc_nonneg]
    have hpow_le : |z| ^ (2 * n + 1) ≤ (9 / 16 : ℝ) ^ n := by
      calc
        |z| ^ (2 * n + 1) = |z| ^ (2 * n) * |z| := pow_succ _ _
        _ ≤ (3 / 4 : ℝ) ^ (2 * n) * 1 := by gcongr; linarith
        _ = (9 / 16 : ℝ) ^ n := by rw [mul_one, pow_mul]; norm_num
    have h1_le : (1 : ℝ) ≤ 2 * (n : ℝ) + 1 := by
      linarith [show (0 : ℝ) ≤ (n : ℝ) from Nat.cast_nonneg n]
    calc
      c n * |z| ^ (2 * n + 1) ≤ 1 * (9 / 16 : ℝ) ^ n := by gcongr
      _ ≤ (2 * (n : ℝ) + 1) * (9 / 16 : ℝ) ^ n := by gcongr
      _ = u n := rfl
  have hode : ∀ z ∈ Ioo (-(3 / 4 : ℝ)) (3 / 4), (1 - z ^ 2) * g' z - z * g z = 1 := by
    intro z hz
    have hsplit := (hg'_sum z hz).tsum_eq_zero_add
    simp only [pow_zero, Nat.centralBinom_zero, Nat.cast_one, div_one] at hsplit
    have hstep : ∀ n : ℕ,
        ((4 : ℝ) ^ (n + 1) / (Nat.centralBinom (n + 1) : ℝ)) * z ^ (2 * (n + 1)) =
        (((4 : ℝ) ^ n / (Nat.centralBinom n : ℝ)) * z ^ (2 * n)) * z ^ 2 +
          (c n * z ^ (2 * n + 1)) * z := by
      intro n
      have hcb : ((n : ℝ) + 1) * (Nat.centralBinom (n + 1) : ℝ) =
          2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
        have h' : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
            2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
          exact_mod_cast Nat.succ_mul_centralBinom_succ n
        push_cast at h'; exact h'
      have hcbn : (Nat.centralBinom n : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
      have h21 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
      have hcbs_val : (Nat.centralBinom (n + 1) : ℝ) =
          2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) / ((n : ℝ) + 1) :=
        (eq_div_iff_mul_eq (by positivity)).mpr (by linarith)
      have hpow2 : z ^ (2 * (n + 1)) = z ^ (2 * n) * z ^ 2 := by
        rw [show 2 * (n + 1) = 2 * n + 2 by ring, pow_add]
      have hpow1 : z ^ (2 * n + 1) * z = z ^ (2 * n) * z ^ 2 := by
        rw [pow_succ, mul_assoc, ← sq]
      simp only [c]
      rw [pow_succ, hcbs_val, hpow2, ← hpow1]
      field_simp [hcbn, h21]; ring
    simp_rw [hstep] at hsplit
    rw [((hg'_sum z hz).mul_right _).tsum_add ((hg_sum z hz).mul_right _),
      tsum_mul_right, tsum_mul_right] at hsplit
    dsimp only [g, g']
    linarith
  let H : ℝ → ℝ := fun z ↦ Real.sqrt (1 - z ^ 2) * g z - Real.arcsin z
  have hH_deriv : ∀ z ∈ Ioo (-(3 / 4 : ℝ)) (3 / 4), HasDerivAt H 0 z := by
    intro z hz
    have h1z : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
    have hsub : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * z) z := by
      simpa using (hasDerivAt_id z).pow 2 |>.const_sub 1
    have hpow2 : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * Real.sqrt (1 - z ^ 2))
        (Real.sqrt (1 - z ^ 2)) := by
      simpa using hasDerivAt_pow 2 (Real.sqrt (1 - z ^ 2))
    have hsqrt0 : HasDerivAt Real.sqrt (2 * Real.sqrt (1 - z ^ 2))⁻¹ (1 - z ^ 2) :=
      hpow2.of_local_left_inverse Real.continuous_sqrt.continuousAt (by positivity)
        (Filter.eventually_of_mem (Ici_mem_nhds h1z) fun u hu ↦ Real.sq_sqrt hu)
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))
        ((2 * Real.sqrt (1 - z ^ 2))⁻¹ * (-2 * z)) z := hsqrt0.comp z hsub
    have harcsin := Real.hasDerivAt_arcsin (by linarith [hz.1]) (by linarith [hz.2])
    convert (hsqrt.mul (hg_deriv z hz)).sub harcsin using 1
    have hsq_ne : Real.sqrt (1 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1z).ne'
    have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z.le
    have hode_z := hode z hz
    rw [← hsq] at hode_z
    field_simp [hsq_ne]
    linarith
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun z hz ↦ (hH_deriv z hz).differentiableAt.differentiableWithinAt)
    (fun z hz ↦ (hH_deriv z hz).deriv) hy
    (by norm_num : (0 : ℝ) ∈ Ioo (-(3 / 4)) (3 / 4))
  have hH0 : H 0 = 0 := by simp [H, g]
  rw [hH0] at hconst
  dsimp only [H, g, c] at hconst
  linarith

private lemma catalan_series_centralBinom_eq_integral :
    ∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) =
      2 * ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 6), θ / Real.sin θ := by
  have hpi6 : 0 < Real.pi / 6 := by positivity
  let c : ℕ → ℝ := fun n ↦ (4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ))
  let F : ℕ → ℝ → ℝ := fun n θ ↦ 2 * c n * Real.sin θ ^ (2 * n) * Real.cos θ
  let w : ℕ → ℝ → ℝ := fun n _ ↦ 2 * (1 / 4 : ℝ) ^ n
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioc 0 (Real.pi / 6))) :=
    fun n ↦ (by fun_prop : Continuous (F n)).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ θ ∂(volume.restrict (Ioc 0 (Real.pi / 6))), ‖F n θ‖ ≤ w n θ := by
    intro n
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hθ_pi2 : θ ≤ Real.pi / 2 := by linarith [hθ.2, Real.pi_pos]
    have hsin0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.1.le (by linarith)
    have hsin_le : Real.sin θ ≤ 1 / 2 := by
      have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := θ) (y := Real.pi / 6)
        (by linarith [hθ.1, Real.pi_pos]) (by linarith [Real.pi_pos]) hθ.2
      rw [Real.sin_pi_div_six] at hlt
      exact hlt.le
    have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ_pi2⟩
    have hcos1 : Real.cos θ ≤ 1 := Real.cos_le_one θ
    have hc_nonneg : 0 ≤ c n := (catalan_coeff_pos_le_one n).1.le
    have hc_le : c n ≤ 1 := (catalan_coeff_pos_le_one n).2
    simp only [F, w, Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hc_nonneg,
      abs_of_nonneg hsin0, abs_of_nonneg hcos0, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hpow : Real.sin θ ^ (2 * n) ≤ (1 / 4 : ℝ) ^ n := by
      calc
        Real.sin θ ^ (2 * n) ≤ (1 / 2 : ℝ) ^ (2 * n) := by gcongr
        _ = (1 / 4 : ℝ) ^ n := by rw [pow_mul]; norm_num
    calc
      2 * c n * Real.sin θ ^ (2 * n) * Real.cos θ ≤ 2 * 1 * (1 / 4 : ℝ) ^ n * 1 := by gcongr
      _ = 2 * (1 / 4 : ℝ) ^ n := by ring
  have hw_sum : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (Real.pi / 6))), Summable (fun n ↦ w n θ) := by
    filter_upwards with _
    exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 2
  have hw_int : Integrable (fun θ ↦ ∑' n, w n θ) (volume.restrict (Ioc 0 (Real.pi / 6))) := by
    have : Fact (volume (Ioc (0 : ℝ) (Real.pi / 6)) < ⊤) := ⟨measure_Ioc_lt_top⟩
    exact integrable_const (∑' n : ℕ, 2 * (1 / 4 : ℝ) ^ n)
  have hsum_pt : ∀ᵐ θ ∂(volume.restrict (Ioc 0 (Real.pi / 6))),
      HasSum (fun n ↦ F n θ) (2 * (θ / Real.sin θ)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
    have hθ_pi2 : θ ≤ Real.pi / 2 := by linarith [hθ.2, Real.pi_pos]
    have hsin0 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith)
    have hsin_lt : Real.sin θ < 1 / 2 := by
      have hlt := Real.sin_lt_sin_of_lt_of_le_pi_div_two (x := θ) (y := Real.pi / 6)
        (by linarith [hθ.1, Real.pi_pos]) (by linarith [Real.pi_pos]) hθ.2
      rwa [Real.sin_pi_div_six] at hlt
    have hcos0 : 0 ≤ Real.cos θ := Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ_pi2⟩
    have harcsin := catalan_arcsin_series
      (⟨by linarith, by linarith⟩ : Real.sin θ ∈ Ioo (-(3 / 4 : ℝ)) (3 / 4))
    have hsqrt : Real.sqrt (1 - Real.sin θ ^ 2) = Real.cos θ := by
      rw [← Real.cos_sq', Real.sqrt_sq hcos0]
    have hasin : Real.arcsin (Real.sin θ) = θ := Real.arcsin_sin (by linarith [hθ.1]) hθ_pi2
    rw [hsqrt, hasin] at harcsin
    have hsum_g : Summable (fun n : ℕ ↦ c n * Real.sin θ ^ (2 * n + 1)) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ ↦ (1 / 4 : ℝ) ^ n)
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)) fun n ↦ ?_
      have hc_nonneg : 0 ≤ c n := (catalan_coeff_pos_le_one n).1.le
      have hc_le : c n ≤ 1 := (catalan_coeff_pos_le_one n).2
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg hc_nonneg, abs_of_pos hsin0]
      calc
        c n * Real.sin θ ^ (2 * n + 1) = c n * (Real.sin θ ^ (2 * n) * Real.sin θ) := by
          rw [pow_succ]
        _ ≤ 1 * ((1 / 2 : ℝ) ^ (2 * n) * 1) := by gcongr; linarith
        _ = (1 / 4 : ℝ) ^ n := by rw [mul_one, one_mul, pow_mul]; norm_num
    have hmul := hsum_g.hasSum.mul_left (2 * Real.cos θ / Real.sin θ)
    have hrhs : (2 * Real.cos θ / Real.sin θ) *
        ∑' n : ℕ, c n * Real.sin θ ^ (2 * n + 1) = 2 * (θ / Real.sin θ) := by
      calc
        (2 * Real.cos θ / Real.sin θ) * ∑' n : ℕ, c n * Real.sin θ ^ (2 * n + 1)
          = (2 / Real.sin θ) * (Real.cos θ * ∑' n : ℕ, c n * Real.sin θ ^ (2 * n + 1)) := by
            ring
        _ = (2 / Real.sin θ) * θ := by rw [harcsin]
        _ = 2 * (θ / Real.sin θ) := by ring
    rw [hrhs] at hmul
    convert hmul using 2 with n
    simp only [F, pow_succ]
    field_simp [hsin0.ne']
  have hdom := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc 0 (Real.pi / 6))) w hF_meas hF_bound hw_sum hw_int hsum_pt
  have hterm : ∀ n : ℕ, (∫ θ in Ioc (0 : ℝ) (Real.pi / 6), F n θ) =
      1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) := by
    intro n
    simp only [F, ← intervalIntegral.integral_of_le hpi6.le]
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    have hftc : ∫ θ in (0 : ℝ)..(Real.pi / 6), Real.sin θ ^ (2 * n) * Real.cos θ =
        (1 / 2 : ℝ) ^ (2 * n + 1) / (2 * (n : ℝ) + 1) := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun θ : ℝ ↦ Real.sin θ ^ (2 * n + 1) / (2 * (n : ℝ) + 1))
        (f' := fun θ : ℝ ↦ Real.sin θ ^ (2 * n) * Real.cos θ)
        (fun θ _ ↦ ?_)
        ((by fun_prop : Continuous fun θ : ℝ ↦ Real.sin θ ^ (2 * n) * Real.cos θ).intervalIntegrable
          0 (Real.pi / 6))
      · simpa [Real.sin_pi_div_six] using h
      · convert ((Real.hasDerivAt_sin θ).pow (2 * n + 1)).div_const (2 * (n : ℝ) + 1) using 1
        have h21 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
        push_cast; field_simp [h21]
    rw [hftc]
    have hcb_ne : (Nat.centralBinom n : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero n)
    have h21 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have h4pow : (4 : ℝ) ^ n * (1 / 2 : ℝ) ^ (2 * n + 1) = 1 / 2 := by
      rw [pow_succ, ← mul_assoc, pow_mul, ← mul_pow]; norm_num
    simp only [c]
    calc
      2 * ((4 : ℝ) ^ n / ((2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)) *
          ((1 / 2 : ℝ) ^ (2 * n + 1) / (2 * (n : ℝ) + 1)))
        = (2 * ((4 : ℝ) ^ n * (1 / 2 : ℝ) ^ (2 * n + 1))) /
            ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) := by
          field_simp [hcb_ne, h21]
      _ = 1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) := by rw [h4pow]; ring
  simp_rw [hterm] at hdom
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hpi6.le] at hdom
  exact hdom.tsum_eq

private lemma tan_pi_div_twelve_eq : Real.tan (Real.pi / 12) = 2 - Real.sqrt 3 := by
  have h2 : 2 * (Real.pi / 12) = Real.pi / 6 := by ring
  have htan2 := Real.tan_two_mul (x := Real.pi / 12)
  rw [h2, Real.tan_pi_div_six] at htan2
  set t := Real.tan (Real.pi / 12)
  have ht_pos : 0 < t :=
    Real.tan_pos_of_pos_of_lt_pi_div_two (by positivity) (by linarith [Real.pi_pos])
  have ht_lt : t < 1 := by
    have hlt := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two (by positivity)
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos] : Real.pi / 12 < Real.pi / 4)
    rwa [Real.tan_pi_div_four] at hlt
  have h1t : 1 - t ^ 2 ≠ 0 := by nlinarith
  have hsqrt3 : Real.sqrt 3 ≠ 0 := by positivity
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have heq : 1 - t ^ 2 = 2 * Real.sqrt 3 * t := by
    field_simp [h1t, hsqrt3] at htan2; linarith
  have hquad : (t + Real.sqrt 3) ^ 2 = 4 := by nlinarith
  have hsum : t + Real.sqrt 3 = 2 := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  linarith

private lemma integral_log_tan_integrable {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hb : b < Real.pi / 2) :
    IntervalIntegrable (fun x : ℝ ↦ Real.log (Real.tan x)) volume a b := by
  have hsub := (intervalIntegrable_log_sin (a := a) (b := b)).sub
    (intervalIntegrable_log_cos (a := a) (b := b))
  refine hsub.congr_ae ?_
  rw [uIoc_of_le hab, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hsin0 : 0 < Real.sin x :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  have hcos0 : 0 < Real.cos x :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1], by linarith [hx.2]⟩
  simp only [Function.comp_apply, Real.tan_eq_sin_div_cos, Real.log_div hsin0.ne' hcos0.ne']

private lemma integral_theta_div_sin_eq :
    2 * ∫ θ : ℝ in (0 : ℝ)..(Real.pi / 6), θ / Real.sin θ =
      (Real.pi / 3) * Real.log (2 - Real.sqrt 3) -
        4 * ∫ t : ℝ in (0 : ℝ)..(Real.pi / 12), Real.log (Real.tan t) := by
  have hpi6 : 0 < Real.pi / 6 := by positivity
  have hpi12 : 0 < Real.pi / 12 := by positivity
  have hibp : ∀ ε ∈ Ioo (0 : ℝ) (Real.pi / 6),
      ∫ θ in ε..(Real.pi / 6), θ / Real.sin θ =
        (Real.pi / 6) * Real.log (2 - Real.sqrt 3) - ε * Real.log (Real.tan (ε / 2)) -
          ∫ θ in ε..(Real.pi / 6), Real.log (Real.tan (θ / 2)) := by
    intro ε hε
    have htan_cont : ContinuousOn (fun x : ℝ ↦ Real.log (Real.tan (x / 2)))
        (uIcc ε (Real.pi / 6)) := by
      refine ContinuousOn.log
        (Real.continuousOn_tan.comp
          (by fun_prop : Continuous fun x : ℝ ↦ x / 2).continuousOn fun x hx ↦ ?_)
        fun x hx ↦ ?_
      · rw [uIcc_of_le hε.2.le] at hx
        exact (Real.cos_pos_of_mem_Ioo
          ⟨by linarith [hε.1, hx.1, Real.pi_pos], by linarith [hx.2, Real.pi_pos]⟩).ne'
      · rw [uIcc_of_le hε.2.le] at hx
        exact (Real.tan_pos_of_pos_of_lt_pi_div_two
          (by linarith [hε.1, hx.1]) (by linarith [hx.2, Real.pi_pos])).ne'
    have hsin_cont : ContinuousOn (fun x : ℝ ↦ x / Real.sin x) (uIcc ε (Real.pi / 6)) := by
      refine ContinuousOn.div continuousOn_id Real.continuous_sin.continuousOn fun x hx ↦ ?_
      rw [uIcc_of_le hε.2.le] at hx
      exact (Real.sin_pos_of_pos_of_lt_pi
        (by linarith [hε.1, hx.1]) (by linarith [hx.2, Real.pi_pos])).ne'
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t : ℝ ↦ t * Real.log (Real.tan (t / 2)))
      (f' := fun t : ℝ ↦ Real.log (Real.tan (t / 2)) + t / Real.sin t)
      (a := ε) (b := Real.pi / 6) (fun t ht ↦ ?_) (htan_cont.add hsin_cont).intervalIntegrable
    · rw [intervalIntegral.integral_add htan_cont.intervalIntegrable
        hsin_cont.intervalIntegrable] at hftc
      have hdiv : Real.pi / 6 / 2 = Real.pi / 12 := by ring
      rw [hdiv, tan_pi_div_twelve_eq] at hftc
      linarith
    · rw [uIcc_of_le hε.2.le] at ht
      have ht0 : 0 < t := by linarith [hε.1, ht.1]
      have ht_pi : t < Real.pi := by linarith [ht.2, Real.pi_pos]
      have htan_pos : 0 < Real.tan (t / 2) :=
        Real.tan_pos_of_pos_of_lt_pi_div_two (by linarith) (by linarith)
      have hcos_ne : Real.cos (t / 2) ≠ 0 :=
        (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).ne'
      have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) t :=
        (hasDerivAt_id t).div_const (2 : ℝ)
      have htan_d : HasDerivAt (Real.tan ∘ fun s : ℝ ↦ s / 2)
          ((1 / Real.cos (t / 2) ^ 2) * (1 / 2)) t :=
        (Real.hasDerivAt_tan hcos_ne).comp t hhalf
      have hlog_d : HasDerivAt (fun s : ℝ ↦ Real.log (Real.tan (s / 2)))
          (((1 / Real.cos (t / 2) ^ 2) * (1 / 2)) / Real.tan (t / 2)) t :=
        htan_d.log htan_pos.ne'
      have hprod : HasDerivAt (fun s : ℝ ↦ s * Real.log (Real.tan (s / 2)))
          (1 * Real.log (Real.tan (t / 2)) +
            t * (((1 / Real.cos (t / 2) ^ 2) * (1 / 2)) / Real.tan (t / 2))) t :=
        (hasDerivAt_id t).mul hlog_d
      convert hprod using 1
      have hsin_eq : Real.sin t = 2 * Real.sin (t / 2) * Real.cos (t / 2) := by
        simpa [two_mul] using Real.sin_two_mul (t / 2)
      have hsin_ne : Real.sin t ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ht0 ht_pi).ne'
      rw [Real.tan_eq_sin_div_cos, hsin_eq]
      field_simp [hcos_ne, htan_pos.ne', hsin_ne]
  have hint_sin : IntervalIntegrable (fun θ : ℝ ↦ θ / Real.sin θ) volume 0 (Real.pi / 6) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hpi6.le]
    refine (integrableOn_const (hs := measure_Ioc_lt_top.ne) (C := (2 : ℝ))).mono' ?_ ?_
    · exact (continuous_id.measurable.div Real.continuous_sin.measurable).aestronglyMeasurable
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ
      have hsin0 : 0 < Real.sin θ :=
        Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [hθ.2, Real.pi_pos])
      have hsin_lb : θ / 2 ≤ Real.sin θ := by
        have h1 := Real.sin_gt_sub_cube hθ.1
        have hθ1 : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2, Real.pi_le_four]
        nlinarith [hθ.1]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hθ.1, abs_of_pos hsin0]
      exact (div_le_iff₀ hsin0).mpr (by linarith)
  have hint_log : IntervalIntegrable (fun θ : ℝ ↦ Real.log (Real.tan (θ / 2)))
      volume 0 (Real.pi / 6) := by
    have hmul := (integral_log_tan_integrable le_rfl hpi12.le
      (by linarith [Real.pi_pos])).comp_mul_left (c := (1 / 2 : ℝ))
    have heq_a : (0 : ℝ) / (1 / 2 : ℝ) = 0 := by ring
    have heq_b : Real.pi / 12 / (1 / 2 : ℝ) = Real.pi / 6 := by ring
    rw [heq_a, heq_b] at hmul
    refine hmul.congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring_nf
  have ht_eps : Tendsto (fun ε : ℝ ↦ ε * Real.log (Real.tan (ε / 2))) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun ε : ℝ ↦ 2 * |(ε / 2) * Real.log (ε / 2)|) ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT hpi6] with ε hε
      have hε2_0 : 0 < ε / 2 := by linarith [hε.1]
      have htan_ge : ε / 2 ≤ Real.tan (ε / 2) :=
        (Real.lt_tan hε2_0 (by linarith [hε.2, Real.pi_pos])).le
      have htan_le : Real.tan (ε / 2) ≤ 1 := by
        have hlt := Real.tan_lt_tan_of_nonneg_of_lt_pi_div_two hε2_0.le
          (by linarith [hε.2, Real.pi_pos]) (by linarith [hε.2, Real.pi_pos] : ε / 2 < Real.pi / 4)
        rw [Real.tan_pi_div_four] at hlt
        exact hlt.le
      have hlog_nonpos : Real.log (Real.tan (ε / 2)) ≤ 0 :=
        Real.log_nonpos (le_trans hε2_0.le htan_ge) htan_le
      have hlog_ge : Real.log (ε / 2) ≤ Real.log (Real.tan (ε / 2)) :=
        Real.log_le_log hε2_0 htan_ge
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hε.1, abs_of_nonpos hlog_nonpos,
        abs_mul, abs_of_pos hε2_0, abs_of_nonpos (by linarith)]
      nlinarith [hε.1]
    · have hhalf : Tendsto (fun ε : ℝ ↦ ε / 2) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hc : Continuous (fun ε : ℝ ↦ ε / 2) := by fun_prop
          simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ε hε
          exact half_pos hε
      have hcomp := (tendsto_mul_log_nhdsGT_zero.comp hhalf).norm.const_mul 2
      simpa [Function.comp_def, div_eq_mul_inv] using hcomp
  have heq0 := tendsto_nhds_unique
    ((tendsto_integral_left_nhdsGT hpi6 hint_sin).congr'
      (by filter_upwards [Ioo_mem_nhdsGT hpi6] with ε hε; exact hibp ε hε))
    ((tendsto_const_nhds.sub ht_eps).sub (tendsto_integral_left_nhdsGT hpi6 hint_log))
  have hsub_half : ∫ θ in (0 : ℝ)..(Real.pi / 6), Real.log (Real.tan (θ / 2)) =
      2 * ∫ t in (0 : ℝ)..(Real.pi / 12), Real.log (Real.tan t) := by
    have h := intervalIntegral.integral_comp_mul_sub (f := fun t ↦ Real.log (Real.tan t))
      (a := 0) (b := Real.pi / 6) (c := (1 / 2 : ℝ)) (by norm_num) 0
    simp only [mul_zero, sub_zero, one_div, inv_inv, smul_eq_mul] at h
    have heq_b : (2 : ℝ)⁻¹ * (Real.pi / 6) = Real.pi / 12 := by ring
    rw [heq_b] at h
    have hfun : ∫ x in (0 : ℝ)..(Real.pi / 6), Real.log (Real.tan (x / 2)) =
        ∫ x in (0 : ℝ)..(Real.pi / 6), Real.log (Real.tan ((2 : ℝ)⁻¹ * x)) := by
      congr 1; ext x; ring_nf
    linarith
  linarith

private lemma triple_tan_identity {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) (Real.pi / 12)) :
    Real.tan (3 * t) =
      Real.tan t * Real.tan (Real.pi / 3 - t) * Real.tan (Real.pi / 3 + t) := by
  have hpi3 : Real.sin (Real.pi / 3) = Real.sqrt 3 / 2 := Real.sin_pi_div_three
  have hcos3 : Real.cos (Real.pi / 3) = 1 / 2 := Real.cos_pi_div_three
  have hpyth := Real.sin_sq_add_cos_sq t
  have hsin_prod : 4 * Real.sin t * Real.sin (Real.pi / 3 - t) * Real.sin (Real.pi / 3 + t) =
      Real.sin (3 * t) := by
    rw [Real.sin_sub, Real.sin_add, hpi3, hcos3,
      show 3 * t = 2 * t + t by ring, Real.sin_add, Real.sin_two_mul, Real.cos_two_mul]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hmul_s : Real.sin t * (Real.sin t ^ 2 + Real.cos t ^ 2) = Real.sin t * 1 := by rw [hpyth]
    linarith
  have hcos_prod : 4 * Real.cos t * Real.cos (Real.pi / 3 - t) * Real.cos (Real.pi / 3 + t) =
      Real.cos (3 * t) := by
    rw [Real.cos_sub, Real.cos_add, hpi3, hcos3,
      show 3 * t = 2 * t + t by ring, Real.cos_add, Real.sin_two_mul, Real.cos_two_mul]
    ring_nf
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hmul_c : Real.cos t * (Real.sin t ^ 2 + Real.cos t ^ 2) = Real.cos t * 1 := by rw [hpyth]
    linarith
  have hc1 : Real.cos t ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩).ne'
  have hc2 : Real.cos (Real.pi / 3 - t) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht.2, Real.pi_pos], by linarith [ht.1, Real.pi_pos]⟩).ne'
  have hc3 : Real.cos (Real.pi / 3 + t) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo
      ⟨by linarith [ht.1, Real.pi_pos], by linarith [ht.2, Real.pi_pos]⟩).ne'
  rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos,
    Real.tan_eq_sin_div_cos, ← hsin_prod, ← hcos_prod]
  field_simp [hc1, hc2, hc3]

private lemma integral_log_tan_pi_div_twelve :
    ∫ t : ℝ in (0 : ℝ)..(Real.pi / 12), Real.log (Real.tan t) =
      (2 / 3 : ℝ) * ∫ u : ℝ in (0 : ℝ)..(Real.pi / 4), Real.log (Real.tan u) := by
  have hpi12 : 0 < Real.pi / 12 := by positivity
  have htriple_ae :
      (fun t : ℝ ↦ Real.log (Real.tan (3 * t))) =ᵐ[volume.restrict (uIoc 0 (Real.pi / 12))]
        fun t : ℝ ↦ Real.log (Real.tan t) + Real.log (Real.tan (Real.pi / 3 - t)) +
          Real.log (Real.tan (Real.pi / 3 + t)) := by
    rw [uIoc_of_le hpi12.le, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have h1 : 0 < Real.tan t :=
      Real.tan_pos_of_pos_of_lt_pi_div_two ht.1 (by linarith [ht.2, Real.pi_pos])
    have h2 : 0 < Real.tan (Real.pi / 3 - t) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two
        (by linarith [ht.2, Real.pi_pos]) (by linarith [ht.1, Real.pi_pos])
    have h3 : 0 < Real.tan (Real.pi / 3 + t) :=
      Real.tan_pos_of_pos_of_lt_pi_div_two
        (by linarith [ht.1, Real.pi_pos]) (by linarith [ht.2, Real.pi_pos])
    rw [triple_tan_identity ht, Real.log_mul (mul_pos h1 h2).ne' h3.ne',
      Real.log_mul h1.ne' h2.ne']
  have hi1 := integral_log_tan_integrable le_rfl hpi12.le (by linarith [Real.pi_pos])
  have hi2 : IntervalIntegrable (fun t ↦ Real.log (Real.tan (Real.pi / 3 - t)))
      volume 0 (Real.pi / 12) := by
    have h := (integral_log_tan_integrable (a := Real.pi / 4) (b := Real.pi / 3)
      (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).comp_sub_left (Real.pi / 3)
    rw [show Real.pi / 3 - Real.pi / 3 = (0 : ℝ) by ring,
      show Real.pi / 3 - Real.pi / 4 = Real.pi / 12 by ring] at h
    exact h.symm
  have hi3 : IntervalIntegrable (fun t ↦ Real.log (Real.tan (Real.pi / 3 + t)))
      volume 0 (Real.pi / 12) := by
    have h := (integral_log_tan_integrable (a := Real.pi / 3) (b := 5 * Real.pi / 12)
      (by positivity) (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])).comp_add_left (Real.pi / 3)
    rw [show Real.pi / 3 - Real.pi / 3 = (0 : ℝ) by ring,
      show 5 * Real.pi / 12 - Real.pi / 3 = Real.pi / 12 by ring] at h
    exact h
  have hint_eq := intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict htriple_ae)
  rw [intervalIntegral.integral_add (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2] at hint_eq
  have hlhs : ∫ t in (0 : ℝ)..(Real.pi / 12), Real.log (Real.tan (3 * t)) =
      (1 / 3 : ℝ) * ∫ u in (0 : ℝ)..(Real.pi / 4), Real.log (Real.tan u) := by
    have h := intervalIntegral.integral_comp_mul_sub (f := fun u ↦ Real.log (Real.tan u))
      (a := 0) (b := Real.pi / 12) (c := (3 : ℝ)) (by norm_num) 0
    simp only [mul_zero, sub_zero, smul_eq_mul] at h
    rw [show (3 : ℝ) * (Real.pi / 12) = Real.pi / 4 by ring] at h
    linarith
  have hrhs2 : ∫ t in (0 : ℝ)..(Real.pi / 12), Real.log (Real.tan (Real.pi / 3 - t)) =
      ∫ u in (Real.pi / 4)..(Real.pi / 3), Real.log (Real.tan u) := by
    have h := intervalIntegral.integral_comp_sub_left (f := fun u ↦ Real.log (Real.tan u))
      (a := 0) (b := Real.pi / 12) (d := Real.pi / 3)
    simpa [show Real.pi / 3 - Real.pi / 12 = Real.pi / 4 by ring,
      show Real.pi / 3 - 0 = Real.pi / 3 by ring] using h
  have hrhs3 : ∫ t in (0 : ℝ)..(Real.pi / 12), Real.log (Real.tan (Real.pi / 3 + t)) =
      ∫ u in (Real.pi / 3)..(5 * Real.pi / 12), Real.log (Real.tan u) := by
    have h := intervalIntegral.integral_comp_add_left (f := fun u ↦ Real.log (Real.tan u))
      (a := 0) (b := Real.pi / 12) (d := Real.pi / 3)
    simpa [show Real.pi / 3 + 0 = Real.pi / 3 by ring,
      show Real.pi / 3 + Real.pi / 12 = 5 * Real.pi / 12 by ring] using h
  have hcombine := intervalIntegral.integral_add_adjacent_intervals
    (integral_log_tan_integrable (a := Real.pi / 4) (b := Real.pi / 3)
      (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
    (integral_log_tan_integrable (a := Real.pi / 3) (b := 5 * Real.pi / 12)
      (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))
  have hrefl : ∫ u in (Real.pi / 4)..(5 * Real.pi / 12), Real.log (Real.tan u) =
      -(∫ v in (Real.pi / 12)..(Real.pi / 4), Real.log (Real.tan v)) := by
    have h := intervalIntegral.integral_comp_sub_left (f := fun v ↦ -Real.log (Real.tan v))
      (a := Real.pi / 4) (b := 5 * Real.pi / 12) (d := Real.pi / 2)
    have hae : (fun u : ℝ ↦ Real.log (Real.tan u)) =ᵐ[volume.restrict
        (uIoc (Real.pi / 4) (5 * Real.pi / 12))]
        fun u : ℝ ↦ -Real.log (Real.tan (Real.pi / 2 - u)) := by
      rw [uIoc_of_le (by linarith [Real.pi_pos]), ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
      rw [Real.tan_pi_div_two_sub, Real.log_inv, neg_neg]
    rw [intervalIntegral.integral_congr_ae (ae_imp_of_ae_restrict hae)]
    simpa [intervalIntegral.integral_neg,
      show Real.pi / 2 - 5 * Real.pi / 12 = Real.pi / 12 by ring,
      show Real.pi / 2 - Real.pi / 4 = Real.pi / 4 by ring] using h
  have hsplit_pi4 := (intervalIntegral.integral_add_adjacent_intervals hi1
    (integral_log_tan_integrable (a := Real.pi / 12) (b := Real.pi / 4)
      (by positivity) (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]))).symm
  rw [hlhs, hrhs2, hrhs3, add_assoc, hcombine, hrefl, hsplit_pi4] at hint_eq
  linarith

private lemma neg_integral_log_tan_pi_div_four :
    -(∫ u : ℝ in (0 : ℝ)..(Real.pi / 4), Real.log (Real.tan u)) =
      ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 := by
  have hint_u := integral_log_tan_integrable le_rfl (by positivity)
    (by linarith [Real.pi_pos] : Real.pi / 4 < Real.pi / 2)
  have hint_t : IntervalIntegrable (fun t : ℝ ↦ Real.log t / (1 + t ^ 2)) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hlog : IntegrableOn Real.log (Ioc 0 1) volume :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
        intervalIntegral.intervalIntegrable_log'
    refine hlog.norm.mono' ?_ ?_
    · exact (Real.measurable_log.div (by fun_prop)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      have hden : 1 ≤ 1 + t ^ 2 := by nlinarith [ht.1]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (by linarith : 0 < 1 + t ^ 2)]
      exact div_le_self (abs_nonneg _) hden
  have hsub_eps : ∀ ε ∈ Ioo (0 : ℝ) 1,
      ∫ u in (Real.arctan ε)..(Real.pi / 4), Real.log (Real.tan u) =
        ∫ t in ε..1, Real.log t / (1 + t ^ 2) := by
    intro ε hε
    have h := intervalIntegral.integral_comp_mul_deriv'
      (f := Real.arctan) (f' := fun t : ℝ ↦ 1 / (1 + t ^ 2))
      (g := fun u : ℝ ↦ Real.log (Real.tan u)) (a := ε) (b := 1)
      (fun t _ ↦ Real.hasDerivAt_arctan t)
      (continuousOn_const.div (by fun_prop) fun t _ ↦ by positivity)
      (ContinuousOn.log (Real.continuousOn_tan.mono fun u hu ↦ ?_) fun u hu ↦ ?_)
    · simp only [Function.comp_apply, Real.arctan_one] at h
      symm
      convert h using 2 with t
      simp [Real.tan_arctan, div_eq_mul_inv]
    · rcases hu with ⟨t, _, rfl⟩
      exact (Real.cos_pos_of_mem_Ioo
        ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩).ne'
    · rcases hu with ⟨t, ht, rfl⟩
      rw [uIcc_of_le hε.2.le] at ht
      exact (Real.tan_pos_of_pos_of_lt_pi_div_two
        (Real.arctan_pos.mpr (lt_of_lt_of_le hε.1 ht.1)) (Real.arctan_lt_pi_div_two t)).ne'
  have ht_lhs : Tendsto (fun ε : ℝ ↦ ∫ u in (Real.arctan ε)..(Real.pi / 4), Real.log (Real.tan u))
      (𝓝[>] 0) (𝓝 (∫ u in (0 : ℝ)..(Real.pi / 4), Real.log (Real.tan u))) := by
    have harctan : Tendsto Real.arctan (𝓝[>] 0) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
      · simpa [Real.arctan_zero] using
          (Real.continuous_arctan.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        exact Real.arctan_pos.mpr hε
    exact (tendsto_integral_left_nhdsGT (by positivity) hint_u).comp harctan
  have hsub := tendsto_nhds_unique
    (ht_lhs.congr' (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact hsub_eps ε hε))
    (tendsto_integral_left_nhdsGT zero_lt_one hint_t)
  rw [hsub, ← intervalIntegral.integral_neg]
  let F : ℕ → ℝ → ℝ := fun n t ↦ (-1 : ℝ) ^ n * t ^ (2 * n) * (-Real.log t)
  let w : ℕ → ℝ → ℝ := fun n t ↦ t ^ (2 * n) * (-Real.log t)
  have hterm : ∀ n : ℕ, (∫ t in Ioc (0 : ℝ) 1, F n t) = (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 := by
    intro n
    simp only [F, ← intervalIntegral.integral_of_le zero_le_one]
    have h21 : 2 * (n : ℝ) + 1 ≠ 0 := by positivity
    have hint_w : IntervalIntegrable (fun t : ℝ ↦ t ^ (2 * n) * (-Real.log t)) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      have hlog : IntegrableOn Real.log (Ioc 0 1) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
          intervalIntegral.intervalIntegrable_log'
      refine hlog.norm.mono' ?_ ?_
      · exact ((by fun_prop : Measurable (fun t : ℝ ↦ t ^ (2 * n))).mul
          Real.measurable_log.neg).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos ht.1, abs_neg]
        exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ ht.1.le ht.2)
    have hftc_eps : ∀ ε ∈ Ioo (0 : ℝ) 1,
        ∫ t in ε..1, t ^ (2 * n) * (-Real.log t) =
          1 / (2 * (n : ℝ) + 1) ^ 2 -
            ε ^ (2 * n + 1) * (1 / (2 * (n : ℝ) + 1) ^ 2 - Real.log ε / (2 * (n : ℝ) + 1)) := by
      intro ε hε
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun t : ℝ ↦
          t ^ (2 * n + 1) * (1 / (2 * (n : ℝ) + 1) ^ 2 - Real.log t / (2 * (n : ℝ) + 1)))
        (f' := fun t : ℝ ↦ t ^ (2 * n) * (-Real.log t))
        (a := ε) (b := 1) (fun t ht ↦ ?_) (ContinuousOn.intervalIntegrable ?_)
      · simpa using h
      · rw [uIcc_of_le hε.2.le] at ht
        have ht0 : 0 < t := lt_of_lt_of_le hε.1 ht.1
        have hd1 : HasDerivAt (fun s : ℝ ↦ s ^ (2 * n + 1))
            (((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n)) t := by
          simpa using hasDerivAt_pow (2 * n + 1) t
        have hd2 : HasDerivAt
            (fun s : ℝ ↦ 1 / (2 * (n : ℝ) + 1) ^ 2 - Real.log s / (2 * (n : ℝ) + 1))
            (-(t⁻¹ / (2 * (n : ℝ) + 1))) t := by
          simpa using ((Real.hasDerivAt_log ht0.ne').div_const (2 * (n : ℝ) + 1)).const_sub _
        convert hd1.mul hd2 using 1
        push_cast; field_simp [h21, ht0.ne']; ring
      · refine (continuousOn_pow (2 * n)).mul (ContinuousOn.neg ?_)
        refine Real.continuousOn_log.mono fun t ht ↦ ?_
        rw [uIcc_of_le hε.2.le] at ht
        exact (lt_of_lt_of_le hε.1 ht.1).ne'
    have ht_eps : Tendsto
        (fun ε : ℝ ↦
          ε ^ (2 * n + 1) * (1 / (2 * (n : ℝ) + 1) ^ 2 - Real.log ε / (2 * (n : ℝ) + 1)))
        (𝓝[>] 0) (𝓝 0) := by
      have h1 : Tendsto (fun ε : ℝ ↦ ε ^ (2 * n + 1) * (1 / (2 * (n : ℝ) + 1) ^ 2))
          (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ ↦ ε ^ (2 * n + 1) * (1 / (2 * (n : ℝ) + 1) ^ 2)) := by
          fun_prop
        simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      have h2 : Tendsto (fun ε : ℝ ↦ ε ^ (2 * n) * (ε * Real.log ε) / (2 * (n : ℝ) + 1))
          (𝓝[>] 0) (𝓝 0) := by
        have hc : Continuous (fun ε : ℝ ↦ ε ^ (2 * n)) := by fun_prop
        have hmul := ((hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).mul
          tendsto_mul_log_nhdsGT_zero
        simpa using hmul.div_const (2 * (n : ℝ) + 1)
      have heq : (fun ε : ℝ ↦
          ε ^ (2 * n + 1) * (1 / (2 * (n : ℝ) + 1) ^ 2 - Real.log ε / (2 * (n : ℝ) + 1))) =
          fun ε : ℝ ↦ ε ^ (2 * n + 1) * (1 / (2 * (n : ℝ) + 1) ^ 2) -
            ε ^ (2 * n) * (ε * Real.log ε) / (2 * (n : ℝ) + 1) := by
        ext ε; rw [pow_succ']; ring
      rw [heq]
      simpa using h1.sub h2
    have hsub_pow := tendsto_nhds_unique
      ((tendsto_integral_left_nhdsGT zero_lt_one hint_w).congr'
        (by filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε; exact hftc_eps ε hε))
      (tendsto_const_nhds.sub ht_eps)
    rw [sub_zero] at hsub_pow
    simp_rw [mul_assoc, intervalIntegral.integral_const_mul]
    rw [hsub_pow]; ring
  have hF_meas : ∀ n : ℕ, AEStronglyMeasurable (F n) (volume.restrict (Ioc 0 1)) := fun n ↦
    ((by fun_prop : Measurable (fun t : ℝ ↦ (-1 : ℝ) ^ n * t ^ (2 * n))).mul
      Real.measurable_log.neg).aestronglyMeasurable
  have hF_bound : ∀ n : ℕ, ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), ‖F n t‖ ≤ w n t := by
    intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    have hlog : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2)
    simp only [F, w, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos ht.1, abs_of_nonneg hlog, le_rfl]
  have hw_sum : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)), Summable (fun n ↦ w n t) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hgeom : Summable (fun n : ℕ ↦ (t ^ 2) ^ n) :=
      summable_geometric_of_lt_one (by positivity) (by nlinarith [ht.1, ht.2])
    simpa only [w, pow_mul] using hgeom.mul_right (-Real.log t)
  have hw_int : Integrable (fun t ↦ ∑' n, w n t) (volume.restrict (Ioc 0 1)) := by
    have hb := realBetaIntegral_convergent (a := 1 / 2) (b := 1) (by norm_num) zero_lt_one
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hb
    have hb' : Integrable (fun t : ℝ ↦ 2 * t ^ (-(1 / 2 : ℝ))) (volume.restrict (Ioc 0 1)) := by
      have h12 : (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) := by norm_num
      have hb0 : Integrable (fun t : ℝ ↦ t ^ (-(1 / 2 : ℝ))) (volume.restrict (Ioc 0 1)) := by
        refine hb.congr (Filter.Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [h12]
        simp
      exact hb0.const_mul 2
    refine hb'.mono' ?_ ?_
    · refine AEStronglyMeasurable.tsum fun n ↦ ?_
      exact ((by fun_prop : Measurable (fun t : ℝ ↦ t ^ (2 * n))).mul
        Real.measurable_log.neg).aestronglyMeasurable
    · rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      have ht2 : t ^ 2 < 1 := by nlinarith [ht.1, ht.2]
      have htsum_eq : ∑' n : ℕ, w n t = (-Real.log t) / (1 - t ^ 2) := by
        have hpow : (fun n : ℕ ↦ w n t) = fun n : ℕ ↦ (t ^ 2) ^ n * (-Real.log t) := by
          ext n; simp only [w, pow_mul]
        rw [hpow, tsum_mul_right,
          tsum_geometric_of_lt_one (by positivity : 0 ≤ t ^ 2) ht2, div_eq_mul_inv, mul_comm]
      have hlog_nonneg : 0 ≤ -Real.log t := neg_nonneg.mpr (Real.log_nonpos ht.1.le ht.2.le)
      have hsqrt_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
      have hsqrt_lt : Real.sqrt t < 1 := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt ht.1.le ht.2
      have hlog_le : -Real.log t ≤ 2 * (1 - Real.sqrt t) / Real.sqrt t := by
        have h1 := Real.log_le_sub_one_of_pos (inv_pos.mpr hsqrt_pos)
        have h2 : Real.log ((Real.sqrt t)⁻¹) = -(1 / 2) * Real.log t := by
          rw [Real.log_inv, Real.log_sqrt ht.1.le]; ring
        rw [h2] at h1
        have h3 : 2 * ((Real.sqrt t)⁻¹ - 1) = 2 * (1 - Real.sqrt t) / Real.sqrt t := by
          field_simp [hsqrt_pos.ne']
        linarith
      have hfac_t : 1 - t ^ 2 = (1 - Real.sqrt t) * (1 + Real.sqrt t) * (1 + t) := by
        have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
        nlinarith
      have hinv_sqrt : (Real.sqrt t)⁻¹ = t ^ (-(1 / 2 : ℝ)) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ht.1.le]
      rw [htsum_eq, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hlog_nonneg (by linarith)),
        hfac_t, ← hinv_sqrt]
      have h1s : 0 < 1 - Real.sqrt t := sub_pos.mpr hsqrt_lt
      have h2s : 1 ≤ (1 + Real.sqrt t) * (1 + t) := by nlinarith [ht.1]
      have hden0 : 0 ≤ (1 - Real.sqrt t) * (1 + Real.sqrt t) * (1 + t) :=
        mul_nonneg (mul_nonneg h1s.le (by linarith [hsqrt_pos])) (by linarith [ht.1])
      calc
        (-Real.log t) / ((1 - Real.sqrt t) * (1 + Real.sqrt t) * (1 + t))
          ≤ (2 * (1 - Real.sqrt t) / Real.sqrt t) /
              ((1 - Real.sqrt t) * (1 + Real.sqrt t) * (1 + t)) :=
            div_le_div_of_nonneg_right hlog_le hden0
        _ = 2 * (Real.sqrt t)⁻¹ / ((1 + Real.sqrt t) * (1 + t)) := by
              field_simp [h1s.ne', hsqrt_pos.ne']
        _ ≤ 2 * (Real.sqrt t)⁻¹ / 1 :=
            div_le_div_of_nonneg_left
              (mul_nonneg (by norm_num) (inv_nonneg.mpr hsqrt_pos.le)) zero_lt_one h2s
        _ = 2 * (Real.sqrt t)⁻¹ := div_one _
  have hsum_pt : ∀ᵐ t ∂(volume.restrict (Ioc 0 1)),
      HasSum (fun n ↦ F n t) (-(Real.log t / (1 + t ^ 2))) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hq : |-(t ^ 2)| < 1 := by
      rw [abs_neg, abs_of_pos (sq_pos_of_pos ht.1)]; nlinarith [ht.1, ht.2]
    have hgeom := (hasSum_geometric_of_abs_lt_one hq).mul_right (-Real.log t)
    convert hgeom using 2 with n
    · simp only [F, pow_mul]; ring
    · ring
  have hdom := hasSum_integral_of_dominated_convergence
    (μ := volume.restrict (Ioc 0 1)) w hF_meas hF_bound hw_sum hw_int hsum_pt
  simp_rw [hterm] at hdom
  rw [← intervalIntegral.integral_of_le zero_le_one] at hdom
  exact hdom.tsum_eq.symm

/-- Second equality of equation (5.8): evaluation of the Catalan central-binomial series in terms
of $\ln(2 - \sqrt{3})$ and Catalan's constant $G = \sum_{n=0}^\infty \frac{(-1)^n}{(2n+1)^2}$. -/
theorem catalan_series_centralBinom_eq_catalan :
    ∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) =
      (Real.pi / 3) * Real.log (2 - Real.sqrt 3) +
        (8 / 3 : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 := by
  rw [catalan_series_centralBinom_eq_integral, integral_theta_div_sin_eq,
    integral_log_tan_pi_div_twelve]
  have hcat := neg_integral_log_tan_pi_div_four
  linarith

/-- Equation (5.8): combined identity expressing ${}_3 F_2(1, 1, 1/2; 3/2, 3/2; 1/4)$ both as a
central-binomial series and in terms of $\ln(2 - \sqrt{3})$ and Catalan's constant. -/
theorem catalan_series_3F2 :
    hypergeometric3F2 (1 : ℝ) 1 (1 / 2) (3 / 2) (3 / 2) (1 / 4) =
      ∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) ∧
    ∑' n : ℕ, 1 / ((2 * (n : ℝ) + 1) ^ 2 * (Nat.centralBinom n : ℝ)) =
      (Real.pi / 3) * Real.log (2 - Real.sqrt 3) +
        (8 / 3 : ℝ) * ∑' n : ℕ, (-1 : ℝ) ^ n / (2 * (n : ℝ) + 1) ^ 2 :=
  ⟨catalan_series_3F2_eq_centralBinom, catalan_series_centralBinom_eq_catalan⟩

end Papers.arxiv_2402_08693
