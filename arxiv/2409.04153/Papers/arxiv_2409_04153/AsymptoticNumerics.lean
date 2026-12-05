module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Ramsey, "A Stackelberg Game based on
   the Secretary Problem: Optimal Response is History Dependent", arXiv:2409.04153 (v1),
   https://arxiv.org/abs/2409.04153. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_04153.SecretaryBasics
public import Papers.arxiv_2409_04153.Asymptotics
public import Papers.arxiv_2409_04153.MemoryBounds
public import Papers.arxiv_2409_04153.AsymptoticLimit
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Certified Numerical Enclosures for Tables 5 and 6 (`tab3` and `tabbound`)

This module certifies the numerical enclosures from Section 5.2 of Ramsey (`arXiv:2409.04153v1`):

1. **Asymptotic thresholds (Table `tab3`)**:
   - Four-decimal enclosures `0.4429 < asympThreshold 3 < 0.4430` and
     `0.4247 < asympThreshold 4 < 0.4248`.
2. **Memory-truncation error bounds and `k = 0` lower bound (Table `tabbound`)**:
   - `6.915 × 10^{-2} < memTruncErrorBound 0 < 6.916 × 10^{-2}`,
     `2.847 × 10^{-3} < memTruncErrorBound 1 < 2.848 × 10^{-3}`, and
     `7.092 × 10^{-5} < memTruncErrorBound 2 < 7.094 × 10^{-5}` (complementing
     `memTruncErrorBound_three_bounds` in `MemoryBounds`).
   - Exact closed-form constant `memTruncC 0 = e t_1 (1 - t_1) + 3 t_1 - 3` and certified enclosure
     `0.19568 < memTruncPreValue 0 0 < 0.19569`.
   - Bracketing enclosure `0.1990 < asympInfT0 < 0.1996` linking `ex3T0` (`k = 1`) and `upperT0`.

## Main declarations and source correspondence

* `\label{tab3}` (`sec_inc.tex`, lines 1314–1315):
  `asympThreshold_three_bounds`, `asympThreshold_four_bounds`.
* `\label{tabbound}` (`sec_inc.tex`, lines 1555–1568):
  `memTruncErrorBound_zero_bounds`, `memTruncErrorBound_one_bounds`,
  `memTruncErrorBound_two_bounds`, `memTruncPreValue_zero_zero_bounds`, `asympInfT0_bounds`.
-/

public section

namespace Papers.arxiv_2409_04153

open Filter Set MeasureTheory intervalIntegral

private theorem intble_Ioi {f : ℝ → ℝ} (hf : ContinuousOn f (Ioi 0)) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) : IntervalIntegrable f volume a b := by
  apply ContinuousOn.intervalIntegrable
  exact hf.mono fun _ hx ↦ lt_of_lt_of_le (lt_min ha hb) hx.1

private theorem poissonTailBound_eq (k : ℕ) : poissonTailBound k = 1 -
    ∑ i ∈ Finset.range (k + 2),
      Real.exp (-poissonParam k) * (poissonParam k) ^ i / (Nat.factorial i : ℝ) := rfl

private theorem memTruncErrorBound_eq (k : ℕ) : memTruncErrorBound k =
    (((k : ℝ) * asympThreshold (k + 1) + (asympThreshold (k + 1)) ^ 2) / ((k : ℝ) + 1) ^ 2) *
      poissonTailBound k := rfl

private theorem lt_asympThreshold_of_lt_exp' {m : ℕ} (hm : 1 ≤ m) {x : ℝ}
    (hx : x < Real.exp ((1 - (m : ℝ) - x) / (m : ℝ))) : x < asympThreshold m := by
  by_contra! hle; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith :
    1 - (m : ℝ) - x ≤ 1 - (m : ℝ) - asympThreshold m) hm_pos.le)
  rw [← asympThreshold_eq_exp hm] at this; linarith

private theorem asympThreshold_lt_of_exp_lt' {m : ℕ} (hm : 1 ≤ m) {y : ℝ}
    (hy : Real.exp ((1 - (m : ℝ) - y) / (m : ℝ)) < y) : asympThreshold m < y := by
  by_contra! hle; have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by linarith :
    1 - (m : ℝ) - asympThreshold m ≤ 1 - (m : ℝ) - y) hm_pos.le)
  rw [← asympThreshold_eq_exp hm] at this; linarith

private theorem exp_gt_of_taylor' {x lo : ℝ} (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n)
    (h : lo < (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) -
      |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ)))) : lo < Real.exp x :=
  lt_of_lt_of_le h (by linarith [(abs_sub_le_iff.mp (Real.exp_bound hx hn)).2])

private theorem exp_lt_of_taylor' {x hi : ℝ} (hx : |x| ≤ 1) (n : ℕ) (hn : 0 < n)
    (h : (∑ m ∈ Finset.range n, x ^ m / (m.factorial : ℝ)) +
      |x| ^ n * ((n.succ : ℝ) / ((n.factorial : ℝ) * (n : ℝ))) < hi) : Real.exp x < hi :=
  lt_of_le_of_lt (by linarith [(abs_sub_le_iff.mp (Real.exp_bound hx hn)).1]) h

private theorem asympThreshold_one_tight' :
    (567143 : ℝ) / 1000000 < asympThreshold 1 ∧ asympThreshold 1 < (567144 : ℝ) / 1000000 := by
  refine ⟨lt_asympThreshold_of_lt_exp' le_rfl ?_, asympThreshold_lt_of_exp_lt' le_rfl ?_⟩
  · refine exp_gt_of_taylor' (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_lt_of_taylor' (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem asympThreshold_two_tight' :
    (477670 : ℝ) / 1000000 < asympThreshold 2 ∧ asympThreshold 2 < (477671 : ℝ) / 1000000 := by
  refine ⟨lt_asympThreshold_of_lt_exp' (by decide) ?_, asympThreshold_lt_of_exp_lt' (by decide) ?_⟩
  · refine exp_gt_of_taylor' (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_lt_of_taylor' (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem asympThreshold_three_tight' :
    (442942 : ℝ) / 1000000 < asympThreshold 3 ∧ asympThreshold 3 < (442944 : ℝ) / 1000000 := by
  refine ⟨lt_asympThreshold_of_lt_exp' (by decide) ?_, asympThreshold_lt_of_exp_lt' (by decide) ?_⟩
  · refine exp_gt_of_taylor' (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_lt_of_taylor' (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

private theorem asympThreshold_four_tight' :
    (42477 : ℝ) / 100000 < asympThreshold 4 ∧ asympThreshold 4 < (42478 : ℝ) / 100000 := by
  refine ⟨lt_asympThreshold_of_lt_exp' (by decide) ?_, asympThreshold_lt_of_exp_lt' (by decide) ?_⟩
  · refine exp_gt_of_taylor' (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  · refine exp_lt_of_taylor' (by norm_num) 9 (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]

/-- Four-decimal certified enclosure `0.4429 < asympThreshold 3 < 0.4430` (Table `tab3`). -/
theorem asympThreshold_three_bounds :
    (0.4429 : ℝ) < asympThreshold 3 ∧ asympThreshold 3 < (0.4430 : ℝ) :=
  ⟨by linarith [asympThreshold_three_tight'.1], by linarith [asympThreshold_three_tight'.2]⟩

/-- Four-decimal certified enclosure `0.4247 < asympThreshold 4 < 0.4248` (Table `tab3`). -/
theorem asympThreshold_four_bounds :
    (0.4247 : ℝ) < asympThreshold 4 ∧ asympThreshold 4 < (0.4248 : ℝ) :=
  ⟨by linarith [asympThreshold_four_tight'.1], by linarith [asympThreshold_four_tight'.2]⟩

private theorem poissonTailBound_factor' (k : ℕ) :
    poissonTailBound k = Real.exp (-poissonParam k) * (Real.exp (poissonParam k) -
      ∑ i ∈ Finset.range (k + 2), (poissonParam k) ^ i / (Nat.factorial i : ℝ)) := by
  rw [poissonTailBound_eq, mul_sub]
  have hexp : Real.exp (-poissonParam k) * Real.exp (poissonParam k) = 1 := by
    rw [← Real.exp_add]; simp
  rw [hexp, Finset.mul_sum]; congr 1; apply Finset.sum_congr rfl; intro i _; ring

/-- Certified error bound enclosure for `k = 0` (`6.915 × 10^{-2}`, Table `tabbound`). -/
theorem memTruncErrorBound_zero_bounds :
    (6915 : ℝ) / 10 ^ 5 < memTruncErrorBound 0 ∧ memTruncErrorBound 0 < (6916 : ℝ) / 10 ^ 5 := by
  obtain ⟨ht1_lo, ht1_hi⟩ := asympThreshold_one_tight'
  set lam := poissonParam 0
  have hlam_pos : 0 < lam := poissonParam_pos 0
  have hp0 := poissonParam_eq 0; norm_num at hp0
  have hlam_lo : (865712 : ℝ) / 1000000 < lam := by linarith only [hp0, ht1_hi]
  have hlam_hi : lam < (865714 : ℝ) / 1000000 := by linarith only [hp0, ht1_lo]
  have hexp_lo : (420750 : ℝ) / 1000000 < Real.exp (-lam) := by
    refine lt_trans (exp_gt_of_taylor' (x := -(865714 : ℝ) / 1000000) (by norm_num) 10
      (by decide) ?_) (Real.exp_lt_exp.mpr (by linarith only [hlam_hi]))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_hi : Real.exp (-lam) < (420752 : ℝ) / 1000000 := by
    refine lt_trans (Real.exp_lt_exp.mpr (by linarith only [hlam_lo]))
      (exp_lt_of_taylor' (x := -(865712 : ℝ) / 1000000) (by norm_num) 10 (by decide) ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have habs : |lam| ≤ 1 := by rw [abs_of_pos hlam_pos]; linarith only [hlam_hi]
  have hb := abs_sub_le_iff.mp (Real.exp_bound habs (n := 10) (by decide))
  rw [abs_of_pos hlam_pos] at hb; norm_num [Nat.factorial] at hb
  have hsplit : (∑ m ∈ Finset.range 10, lam ^ m / (m.factorial : ℝ)) =
      (∑ i ∈ Finset.range 2, lam ^ i / (i.factorial : ℝ)) +
        lam ^ 2 / 2 + lam ^ 3 / 6 + lam ^ 4 / 24 + lam ^ 5 / 120 + lam ^ 6 / 720 +
        lam ^ 7 / 5040 + lam ^ 8 / 40320 + lam ^ 9 / 362880 := by
    rw [Finset.sum_range_succ _ 9, Finset.sum_range_succ _ 8, Finset.sum_range_succ _ 7,
      Finset.sum_range_succ _ 6, Finset.sum_range_succ _ 5, Finset.sum_range_succ _ 4,
      Finset.sum_range_succ _ 3, Finset.sum_range_succ _ 2]
    norm_num [Nat.factorial]
  set rem := Real.exp lam - ∑ i ∈ Finset.range 2, lam ^ i / (Nat.factorial i : ℝ)
  have hlo : ∀ m : ℕ, ((865712 : ℝ) / 1000000) ^ m ≤ lam ^ m := fun m ↦
    pow_le_pow_left₀ (by norm_num) hlam_lo.le m
  have hhi : ∀ m : ℕ, lam ^ m ≤ ((865714 : ℝ) / 1000000) ^ m := fun m ↦
    pow_le_pow_left₀ hlam_pos.le hlam_hi.le m
  have hrem_lo : (510985 : ℝ) / 10 ^ 6 < rem := by
    have hnum : (510985 : ℝ) / 10 ^ 6 <
        ((865712 : ℝ) / 1000000) ^ 2 / 2 + ((865712 : ℝ) / 1000000) ^ 3 / 6 +
        ((865712 : ℝ) / 1000000) ^ 4 / 24 + ((865712 : ℝ) / 1000000) ^ 5 / 120 +
        ((865712 : ℝ) / 1000000) ^ 6 / 720 + ((865712 : ℝ) / 1000000) ^ 7 / 5040 +
        ((865712 : ℝ) / 1000000) ^ 8 / 40320 + ((865712 : ℝ) / 1000000) ^ 9 / 362880 -
        ((865714 : ℝ) / 1000000) ^ 10 * 11 / 36288000 := by norm_num
    linarith only [hb.2, hsplit, hlo 2, hlo 3, hlo 4, hlo 5, hlo 6, hlo 7, hlo 8, hlo 9, hhi 10,
      hnum]
  have hrem_hi : rem < (510990 : ℝ) / 10 ^ 6 := by
    have hnum : ((865714 : ℝ) / 1000000) ^ 2 / 2 + ((865714 : ℝ) / 1000000) ^ 3 / 6 +
        ((865714 : ℝ) / 1000000) ^ 4 / 24 + ((865714 : ℝ) / 1000000) ^ 5 / 120 +
        ((865714 : ℝ) / 1000000) ^ 6 / 720 + ((865714 : ℝ) / 1000000) ^ 7 / 5040 +
        ((865714 : ℝ) / 1000000) ^ 8 / 40320 + ((865714 : ℝ) / 1000000) ^ 9 / 362880 +
        ((865714 : ℝ) / 1000000) ^ 10 * 11 / 36288000 < (510990 : ℝ) / 10 ^ 6 := by norm_num
    linarith only [hb.1, hsplit, hhi 2, hhi 3, hhi 4, hhi 5, hhi 6, hhi 7, hhi 8, hhi 9, hhi 10,
      hnum]
  have htail_lo : (214996 : ℝ) / 10 ^ 6 < poissonTailBound 0 := by
    rw [poissonTailBound_factor']
    exact lt_trans (by norm_num) (mul_lt_mul'' hexp_lo hrem_lo (by norm_num) (by norm_num))
  have htail_hi : poissonTailBound 0 < (215001 : ℝ) / 10 ^ 6 := by
    rw [poissonTailBound_factor']
    exact lt_trans (mul_lt_mul'' hexp_hi hrem_hi (Real.exp_pos _).le
      (by linarith only [hrem_lo])) (by norm_num)
  have ht1_pos : 0 < asympThreshold 1 := asympThreshold_pos le_rfl
  have hcoef_lo : (321651 : ℝ) / 10 ^ 6 <
      (((0 : ℕ) : ℝ) * asympThreshold 1 + (asympThreshold 1) ^ 2) / (((0 : ℕ) : ℝ) + 1) ^ 2 := by
    have hsq := sq_lt_sq' (by linarith only [ht1_pos]) ht1_lo; norm_num at hsq ⊢; linarith
  have hcoef_hi : (((0 : ℕ) : ℝ) * asympThreshold 1 + (asympThreshold 1) ^ 2) /
      (((0 : ℕ) : ℝ) + 1) ^ 2 < (321653 : ℝ) / 10 ^ 6 := by
    have hsq := sq_lt_sq' (by linarith only [ht1_pos, ht1_hi]) ht1_hi; norm_num at hsq ⊢; linarith
  rw [memTruncErrorBound_eq]
  refine ⟨lt_trans (by norm_num) (mul_lt_mul'' hcoef_lo htail_lo (by norm_num) (by norm_num)), ?_⟩
  exact lt_trans (mul_lt_mul'' hcoef_hi htail_hi (by positivity) (poissonTailBound_pos 0).le)
    (by norm_num)

/-- Certified error bound enclosure for `k = 1` (`2.848 × 10^{-3}`, Table `tabbound`). -/
theorem memTruncErrorBound_one_bounds :
    (2847 : ℝ) / 10 ^ 6 < memTruncErrorBound 1 ∧ memTruncErrorBound 1 < (2848 : ℝ) / 10 ^ 6 := by
  obtain ⟨ht2_lo, ht2_hi⟩ := asympThreshold_two_tight'
  set lam := poissonParam 1
  have hlam_pos : 0 < lam := poissonParam_pos 1
  have hp1 := poissonParam_eq 1; norm_num at hp1
  have hlam_lo : (522329 : ℝ) / 1000000 < lam := by linarith only [hp1, ht2_hi]
  have hlam_hi : lam < (522330 : ℝ) / 1000000 := by linarith only [hp1, ht2_lo]
  have hexp_lo : (593136 : ℝ) / 1000000 < Real.exp (-lam) := by
    refine lt_trans (exp_gt_of_taylor' (x := -(522330 : ℝ) / 1000000) (by norm_num) 9
      (by decide) ?_) (Real.exp_lt_exp.mpr (by linarith only [hlam_hi]))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_hi : Real.exp (-lam) < (593138 : ℝ) / 1000000 := by
    refine lt_trans (Real.exp_lt_exp.mpr (by linarith only [hlam_lo]))
      (exp_lt_of_taylor' (x := -(522329 : ℝ) / 1000000) (by norm_num) 9 (by decide) ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have habs : |lam| ≤ 1 := by rw [abs_of_pos hlam_pos]; linarith only [hlam_hi]
  have hb := abs_sub_le_iff.mp (Real.exp_bound habs (n := 9) (by decide))
  rw [abs_of_pos hlam_pos] at hb; norm_num [Nat.factorial] at hb
  have hsplit : (∑ m ∈ Finset.range 9, lam ^ m / (m.factorial : ℝ)) =
      (∑ i ∈ Finset.range 3, lam ^ i / (i.factorial : ℝ)) +
        lam ^ 3 / 6 + lam ^ 4 / 24 + lam ^ 5 / 120 + lam ^ 6 / 720 +
        lam ^ 7 / 5040 + lam ^ 8 / 40320 := by
    rw [Finset.sum_range_succ _ 8, Finset.sum_range_succ _ 7, Finset.sum_range_succ _ 6,
      Finset.sum_range_succ _ 5, Finset.sum_range_succ _ 4, Finset.sum_range_succ _ 3]
    norm_num [Nat.factorial]
  set rem := Real.exp lam - ∑ i ∈ Finset.range 3, lam ^ i / (Nat.factorial i : ℝ)
  have hlo : ∀ m : ℕ, ((522329 : ℝ) / 1000000) ^ m ≤ lam ^ m := fun m ↦
    pow_le_pow_left₀ (by norm_num) hlam_lo.le m
  have hhi : ∀ m : ℕ, lam ^ m ≤ ((522330 : ℝ) / 1000000) ^ m := fun m ↦
    pow_le_pow_left₀ hlam_pos.le hlam_hi.le m
  have hrem_lo : (272068 : ℝ) / 10 ^ 7 < rem := by
    have hnum : (272068 : ℝ) / 10 ^ 7 <
        ((522329 : ℝ) / 1000000) ^ 3 / 6 + ((522329 : ℝ) / 1000000) ^ 4 / 24 +
        ((522329 : ℝ) / 1000000) ^ 5 / 120 + ((522329 : ℝ) / 1000000) ^ 6 / 720 +
        ((522329 : ℝ) / 1000000) ^ 7 / 5040 + ((522329 : ℝ) / 1000000) ^ 8 / 40320 -
        ((522330 : ℝ) / 1000000) ^ 9 * 10 / 3265920 := by norm_num
    linarith only [hb.2, hsplit, hlo 3, hlo 4, hlo 5, hlo 6, hlo 7, hlo 8, hhi 9, hnum]
  have hrem_hi : rem < (272074 : ℝ) / 10 ^ 7 := by
    have hnum : ((522330 : ℝ) / 1000000) ^ 3 / 6 + ((522330 : ℝ) / 1000000) ^ 4 / 24 +
        ((522330 : ℝ) / 1000000) ^ 5 / 120 + ((522330 : ℝ) / 1000000) ^ 6 / 720 +
        ((522330 : ℝ) / 1000000) ^ 7 / 5040 + ((522330 : ℝ) / 1000000) ^ 8 / 40320 +
        ((522330 : ℝ) / 1000000) ^ 9 * 10 / 3265920 < (272074 : ℝ) / 10 ^ 7 := by norm_num
    linarith only [hb.1, hsplit, hhi 3, hhi 4, hhi 5, hhi 6, hhi 7, hhi 8, hhi 9, hnum]
  have htail_lo : (161370 : ℝ) / 10 ^ 7 < poissonTailBound 1 := by
    rw [poissonTailBound_factor']
    exact lt_trans (by norm_num) (mul_lt_mul'' hexp_lo hrem_lo (by norm_num) (by norm_num))
  have htail_hi : poissonTailBound 1 < (161380 : ℝ) / 10 ^ 7 := by
    rw [poissonTailBound_factor']
    exact lt_trans (mul_lt_mul'' hexp_hi hrem_hi (Real.exp_pos _).le
      (by linarith only [hrem_lo])) (by norm_num)
  have ht2_pos : 0 < asympThreshold 2 := asympThreshold_pos (by decide)
  have hcoef_lo : (176459 : ℝ) / 10 ^ 6 <
      (((1 : ℕ) : ℝ) * asympThreshold 2 + (asympThreshold 2) ^ 2) / (((1 : ℕ) : ℝ) + 1) ^ 2 := by
    have hsq := sq_lt_sq' (by linarith only [ht2_pos]) ht2_lo; norm_num at hsq ⊢; linarith
  have hcoef_hi : (((1 : ℕ) : ℝ) * asympThreshold 2 + (asympThreshold 2) ^ 2) /
      (((1 : ℕ) : ℝ) + 1) ^ 2 < (176461 : ℝ) / 10 ^ 6 := by
    have hsq := sq_lt_sq' (by linarith only [ht2_pos, ht2_hi]) ht2_hi; norm_num at hsq ⊢; linarith
  rw [memTruncErrorBound_eq]
  refine ⟨lt_trans (by norm_num) (mul_lt_mul'' hcoef_lo htail_lo (by norm_num) (by norm_num)), ?_⟩
  exact lt_trans (mul_lt_mul'' hcoef_hi htail_hi (by positivity) (poissonTailBound_pos 1).le)
    (by norm_num)

/-- Certified error bound enclosure for `k = 2` (`7.093 × 10^{-5}`, Table `tabbound`). -/
theorem memTruncErrorBound_two_bounds :
    (7092 : ℝ) / 10 ^ 8 < memTruncErrorBound 2 ∧ memTruncErrorBound 2 < (7094 : ℝ) / 10 ^ 8 := by
  obtain ⟨ht3_lo, ht3_hi⟩ := asympThreshold_three_tight'
  set lam := poissonParam 2
  have hlam_pos : 0 < lam := poissonParam_pos 2
  have hp2 := poissonParam_eq 2; norm_num at hp2
  have hlam_lo : (371370 : ℝ) / 1000000 < lam := by linarith only [hp2, ht3_hi]
  have hlam_hi : lam < (371373 : ℝ) / 1000000 := by linarith only [hp2, ht3_lo]
  have hexp_lo : (689786 : ℝ) / 1000000 < Real.exp (-lam) := by
    refine lt_trans (exp_gt_of_taylor' (x := -(371373 : ℝ) / 1000000) (by norm_num) 9
      (by decide) ?_) (Real.exp_lt_exp.mpr (by linarith only [hlam_hi]))
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hexp_hi : Real.exp (-lam) < (689789 : ℝ) / 1000000 := by
    refine lt_trans (Real.exp_lt_exp.mpr (by linarith only [hlam_lo]))
      (exp_lt_of_taylor' (x := -(371370 : ℝ) / 1000000) (by norm_num) 9 (by decide) ?_)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have habs : |lam| ≤ 1 := by rw [abs_of_pos hlam_pos]; linarith only [hlam_hi]
  have hb := abs_sub_le_iff.mp (Real.exp_bound habs (n := 9) (by decide))
  rw [abs_of_pos hlam_pos] at hb; norm_num [Nat.factorial] at hb
  have hsplit : (∑ m ∈ Finset.range 9, lam ^ m / (m.factorial : ℝ)) =
      (∑ i ∈ Finset.range 4, lam ^ i / (i.factorial : ℝ)) +
        lam ^ 4 / 24 + lam ^ 5 / 120 + lam ^ 6 / 720 + lam ^ 7 / 5040 + lam ^ 8 / 40320 := by
    rw [Finset.sum_range_succ _ 8, Finset.sum_range_succ _ 7, Finset.sum_range_succ _ 6,
      Finset.sum_range_succ _ 5, Finset.sum_range_succ _ 4]
    norm_num [Nat.factorial]
  set rem := Real.exp lam - ∑ i ∈ Finset.range 4, lam ^ i / (Nat.factorial i : ℝ)
  have hlo : ∀ m : ℕ, ((371370 : ℝ) / 1000000) ^ m ≤ lam ^ m := fun m ↦
    pow_le_pow_left₀ (by norm_num) hlam_lo.le m
  have hhi : ∀ m : ℕ, lam ^ m ≤ ((371373 : ℝ) / 1000000) ^ m := fun m ↦
    pow_le_pow_left₀ hlam_pos.le hlam_hi.le m
  have hrem_lo : (85524 : ℝ) / 10 ^ 8 < rem := by
    have hnum : (85524 : ℝ) / 10 ^ 8 <
        ((371370 : ℝ) / 1000000) ^ 4 / 24 + ((371370 : ℝ) / 1000000) ^ 5 / 120 +
        ((371370 : ℝ) / 1000000) ^ 6 / 720 + ((371370 : ℝ) / 1000000) ^ 7 / 5040 +
        ((371370 : ℝ) / 1000000) ^ 8 / 40320 -
        ((371373 : ℝ) / 1000000) ^ 9 * 10 / 3265920 := by norm_num
    linarith only [hb.2, hsplit, hlo 4, hlo 5, hlo 6, hlo 7, hlo 8, hhi 9, hnum]
  have hrem_hi : rem < (85529 : ℝ) / 10 ^ 8 := by
    have hnum : ((371373 : ℝ) / 1000000) ^ 4 / 24 + ((371373 : ℝ) / 1000000) ^ 5 / 120 +
        ((371373 : ℝ) / 1000000) ^ 6 / 720 + ((371373 : ℝ) / 1000000) ^ 7 / 5040 +
        ((371373 : ℝ) / 1000000) ^ 8 / 40320 +
        ((371373 : ℝ) / 1000000) ^ 9 * 10 / 3265920 < (85529 : ℝ) / 10 ^ 8 := by norm_num
    linarith only [hb.1, hsplit, hhi 4, hhi 5, hhi 6, hhi 7, hhi 8, hhi 9, hnum]
  have htail_lo : (58993 : ℝ) / 10 ^ 8 < poissonTailBound 2 := by
    rw [poissonTailBound_factor']
    exact lt_trans (by norm_num) (mul_lt_mul'' hexp_lo hrem_lo (by norm_num) (by norm_num))
  have htail_hi : poissonTailBound 2 < (58998 : ℝ) / 10 ^ 8 := by
    rw [poissonTailBound_factor']
    exact lt_trans (mul_lt_mul'' hexp_hi hrem_hi (Real.exp_pos _).le
      (by linarith only [hrem_lo])) (by norm_num)
  have ht3_pos : 0 < asympThreshold 3 := asympThreshold_pos (by decide)
  have hcoef_lo : (120231 : ℝ) / 10 ^ 6 <
      (((2 : ℕ) : ℝ) * asympThreshold 3 + (asympThreshold 3) ^ 2) / (((2 : ℕ) : ℝ) + 1) ^ 2 := by
    have hsq := sq_lt_sq' (by linarith only [ht3_pos]) ht3_lo; norm_num at hsq ⊢; linarith
  have hcoef_hi : (((2 : ℕ) : ℝ) * asympThreshold 3 + (asympThreshold 3) ^ 2) /
      (((2 : ℕ) : ℝ) + 1) ^ 2 < (120233 : ℝ) / 10 ^ 6 := by
    have hsq := sq_lt_sq' (by linarith only [ht3_pos, ht3_hi]) ht3_hi; norm_num at hsq ⊢; linarith
  rw [memTruncErrorBound_eq]
  refine ⟨lt_trans (by norm_num) (mul_lt_mul'' hcoef_lo htail_lo (by norm_num) (by norm_num)), ?_⟩
  exact lt_trans (mul_lt_mul'' hcoef_hi htail_hi (by positivity) (poissonTailBound_pos 2).le)
    (by norm_num)

/-- Certified enclosure `0.19568 < memTruncPreValue 0 0 < 0.19569` (Table `tabbound`, printing
`0.195684`). -/
theorem memTruncPreValue_zero_zero_bounds :
    (19568 : ℝ) / 10 ^ 5 < memTruncPreValue 0 0 ∧
      memTruncPreValue 0 0 < (19569 : ℝ) / 10 ^ 5 := by
  set t1 := asympThreshold 1
  have hexp0 : 0 < Real.exp (-1) := Real.exp_pos (-1)
  have ht1_pos : 0 < t1 := asympThreshold_pos le_rfl
  have hexp_lt : Real.exp (-1) < t1 := exp_neg_one_lt_asympThreshold le_rfl
  have ht1_lt : t1 < 1 := asympThreshold_lt_one le_rfl
  have hc_v : ContinuousOn (fun s ↦ Real.exp (-1) * memTruncValue 0 0 s / s ^ 2) (Ioi 0) :=
    fun s hs ↦ (continuousOn_const.mul (continuousOn_memTruncValue 0 0) s hs).div
      ((continuous_pow 2).continuousWithinAt) (pow_ne_zero 2 hs.ne')
  have hsplit : memTruncPostPre 0 (Real.exp (-1)) =
      (∫ s in (Real.exp (-1))..t1, Real.exp (-1) * memTruncValue 0 0 s / s ^ 2) +
        (∫ s in t1..1, Real.exp (-1) * memTruncValue 0 0 s / s ^ 2) := by
    rw [memTruncPostPre_def]
    exact (integral_add_adjacent_intervals (intble_Ioi hc_v hexp0 ht1_pos)
      (intble_Ioi hc_v ht1_pos zero_lt_one)).symm
  have h1 : (∫ s in (Real.exp (-1))..t1, Real.exp (-1) * memTruncValue 0 0 s / s ^ 2) =
      t1 * (1 - t1) * (1 - Real.exp (-1) / t1) := by
    have hcongr : (∫ s in (Real.exp (-1))..t1, Real.exp (-1) * memTruncValue 0 0 s / s ^ 2) =
        (Real.exp (-1) * (t1 * (1 - t1))) * ∫ s in (Real.exp (-1))..t1, (1 : ℝ) / s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]; apply integral_congr
      rw [uIcc_of_le hexp_lt.le]; intro s hs; dsimp only
      rcases lt_or_eq_of_le hs.2 with hlt | rfl
      · rw [memTruncValue_eq_memTruncBoundaryVal 0 hlt, memTruncBoundaryVal_def]; norm_num; ring
      · rw [memTruncValue_of_asympThreshold_le le_rfl le_rfl, asympApproxW_eq]; norm_num; ring
    have hinv : (∫ s in (Real.exp (-1))..t1, (1 : ℝ) / s ^ 2) = Real.exp 1 - 1 / t1 := by
      have hd : ∀ s ∈ uIcc (Real.exp (-1)) t1, HasDerivAt (fun x : ℝ ↦ -x⁻¹) (1 / s ^ 2) s := by
        intro s hs; rw [uIcc_of_le hexp_lt.le] at hs
        have hs0 : s ≠ 0 := (lt_of_lt_of_le hexp0 hs.1).ne'
        convert (hasDerivAt_inv hs0).neg using 1; ring
      have hc : ContinuousOn (fun s : ℝ ↦ (1 : ℝ) / s ^ 2) (Ioi 0) := fun s hs ↦ by
        have h0 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs.ne'
        exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
      rw [integral_eq_sub_of_hasDerivAt hd (intble_Ioi hc hexp0 ht1_pos), Real.exp_neg, inv_inv]
      ring
    rw [hcongr, hinv]
    have hexp : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-1) * (t1 * (1 - t1)) * (Real.exp 1 - 1 / t1)
        = (Real.exp (-1) * Real.exp 1) * (t1 * (1 - t1)) -
          Real.exp (-1) * (1 - t1) * (t1 / t1) := by ring
      _ = t1 * (1 - t1) - Real.exp (-1) * (1 - t1) := by rw [hexp, div_self ht1_pos.ne']; ring
      _ = t1 * (1 - t1) * (1 - Real.exp (-1) / t1) := by field_simp [ht1_pos.ne']
  have h2 : (∫ s in t1..1, Real.exp (-1) * memTruncValue 0 0 s / s ^ 2) =
      Real.exp (-1) * (2 * t1 - 1) := by
    have hcongr : (∫ s in t1..1, Real.exp (-1) * memTruncValue 0 0 s / s ^ 2) =
        Real.exp (-1) * ∫ s in t1..1, (1 - s) / s := by
      rw [← intervalIntegral.integral_const_mul]; apply integral_congr
      rw [uIcc_of_le ht1_lt.le]; intro s hs; dsimp only
      have hs0 : s ≠ 0 := (lt_of_lt_of_le ht1_pos hs.1).ne'
      rw [memTruncValue_of_asympThreshold_le le_rfl hs.1, asympApproxW_eq]
      norm_num; field_simp [hs0]
    have hd : ∀ s ∈ uIcc t1 1, HasDerivAt (fun x : ℝ ↦ Real.log x - x) ((1 - s) / s) s := by
      intro s hs; rw [uIcc_of_le ht1_lt.le] at hs
      have hs0 : s ≠ 0 := (lt_of_lt_of_le ht1_pos hs.1).ne'
      convert (Real.hasDerivAt_log hs0).sub (hasDerivAt_id' s) using 1
      field_simp [hs0]
    have hc : ContinuousOn (fun s : ℝ ↦ (1 - s) / s) (Ioi 0) := fun s hs ↦ by
      have hs0 : s ≠ 0 := hs.ne'
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
    have hint : (∫ s in t1..1, (1 - s) / s) = 2 * t1 - 1 := by
      rw [integral_eq_sub_of_hasDerivAt hd (intble_Ioi hc ht1_pos zero_lt_one), Real.log_one]
      have hlog : Real.log t1 = -t1 := by linarith [neg_log_asympThreshold_one]
      linarith
    rw [hcongr, hint]
  have hc0 : memTruncC 0 = Real.exp 1 * (t1 * (1 - t1)) + 3 * t1 - 3 := by
    rw [memTruncC_def, hsplit, h1, h2]
    have hexp : Real.exp 1 * Real.exp (-1) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp 1 * (t1 * (1 - t1) * (1 - Real.exp (-1) / t1) +
            Real.exp (-1) * (2 * t1 - 1)) - 1
        = Real.exp 1 * (t1 * (1 - t1)) -
          (Real.exp 1 * Real.exp (-1)) * ((1 - t1) * (t1 / t1)) +
          (Real.exp 1 * Real.exp (-1)) * (2 * t1 - 1) - 1 := by ring
      _ = Real.exp 1 * (t1 * (1 - t1)) + 3 * t1 - 3 := by
        rw [hexp, div_self ht1_pos.ne']; ring
  obtain ⟨ht1_lo, ht1_hi⟩ := asympThreshold_one_tight'
  have hq_lo : (2454912 : ℝ) / 10 ^ 7 < t1 * (1 - t1) := by nlinarith
  have hq_hi : t1 * (1 - t1) < (2454923 : ℝ) / 10 ^ 7 := by nlinarith
  have hc0_lo : -(631257 : ℝ) / 1000000 < memTruncC 0 := by
    rw [hc0]; nlinarith [Real.exp_one_gt_d9]
  have hc0_hi : memTruncC 0 < -(631250 : ℝ) / 1000000 := by
    rw [hc0]; nlinarith [Real.exp_one_lt_d9]
  have he_lo : (531922 : ℝ) / 1000000 < Real.exp (memTruncC 0) := lt_trans
    (exp_gt_of_taylor' (by norm_num) 9 (by decide)
      (by norm_num [Finset.sum_range_succ, Nat.factorial])) (Real.exp_lt_exp.mpr hc0_lo)
  have he_hi : Real.exp (memTruncC 0) < (531928 : ℝ) / 1000000 := lt_trans
    (Real.exp_lt_exp.mpr hc0_hi)
    (exp_lt_of_taylor' (by norm_num) 9 (by decide)
      (by norm_num [Finset.sum_range_succ, Nat.factorial]))
  rw [memTruncPreValue_zero, show memTruncT0 0 = Real.exp (-1) * Real.exp (memTruncC 0) by
    rw [memTruncT0_def, ← Real.exp_add]; ring_nf]
  exact ⟨by nlinarith [Real.exp_neg_one_gt_d9, Real.exp_pos (-1), Real.exp_pos (memTruncC 0)],
    by nlinarith [Real.exp_neg_one_lt_d9, Real.exp_pos (-1), Real.exp_pos (memTruncC 0)]⟩

/-- Bracketing enclosure `0.1990 < asympInfT0 < 0.1996` linking `ex3T0` (`k = 1`) and `upperT0`. -/
theorem asympInfT0_bounds : (0.1990 : ℝ) < asympInfT0 ∧ asympInfT0 < (0.1996 : ℝ) := by
  refine ⟨?_, lt_of_le_of_lt (by simpa [upperUNeg1_zero] using asympInfT0_le_upperUNeg1_zero)
    upperT0_bounds.2⟩
  have hk1 := memTruncPreValue_lt_asympInfT0 1
  rw [memTruncPreValue_one_zero] at hk1
  exact lt_trans ex3T0_bounds.1 hk1

end Papers.arxiv_2409_04153
