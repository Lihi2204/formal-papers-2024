module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roswitha Rissner, Nicholas J. Werner,
   "Counting core sets in matrix rings over finite fields", arXiv:2405.04106,
   https://arxiv.org/abs/2405.04106, DOI: https://doi.org/10.1016/j.laa.2025.04.006. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Asymptotic inequalities for core set proportions in `M_2(F_q)`

This module formalizes the analytic and elementary asymptotic inequalities from Rissner and
Werner, "Counting core sets in matrix rings over finite fields" (`arXiv:2405.04106`), working over
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2405_04106.rpow_one_sub_inv_four_lt`: for every real `x ≥ 1`,
  `(1 - 1 / 4 ^ x) ^ (-x) < 1 + 1 / 2 ^ x`.
* `Papers.arxiv_2405_04106.asymptoticRho`: the proportion `ρ(q)` of core subsets in a single
  SQD minimal polynomial class over `F_q`.
* `Papers.arxiv_2405_04106.asymptoticRho_pos` and
  `Papers.arxiv_2405_04106.asymptoticRho_lt_one`: positivity and upper bound `0 < ρ(q) < 1` for
  `q ≥ 2`.
* `Papers.arxiv_2405_04106.asymptoticRho_gt`: the lower bound `1 - 1 / 2 ^ (q ^ 2 - q) < ρ(q)`
  for `q ≥ 2`.
* `Papers.arxiv_2405_04106.inv_asymptoticRho_pow_sub_one_lt`: the bound
  `1 / ρ(q) ^ ((q ^ 2 - q) / 2) - 1 < 1 / 2 ^ ((q ^ 2 - q) / 2)` for `q ≥ 2`.

## Source correspondence

* `section-asymptotics.tex:11-50`: `rpow_one_sub_inv_four_lt` (`Lemma \ref{1/2^x lem}`).
* `section-asymptotics.tex:52-53`: `asymptoticRho` (`Lemma \ref{Asymptotic lem}`).
* `section-asymptotics.tex:57-58, 68-74`: `asymptoticRho_gt`
  (`Lemma \ref{Asymptotic lem}` part 2).
* `section-asymptotics.tex:59-60, 75-82`: `inv_asymptoticRho_pow_sub_one_lt`
  (`Lemma \ref{Asymptotic lem}` part 3).

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2405_04106

section AnalyticInequality

private lemma two_le_two_rpow {x : ℝ} (hx : 1 ≤ x) : (2 : ℝ) ≤ (2 : ℝ) ^ x := by
  simpa using Real.rpow_le_rpow_of_exponent_le (x := (2 : ℝ)) (by norm_num) hx

private lemma four_rpow_eq_two_rpow_sq (x : ℝ) : (4 : ℝ) ^ x = ((2 : ℝ) ^ x) ^ 2 := by
  rw [show (4 : ℝ) = 2 * 2 by norm_num, Real.mul_rpow (by norm_num) (by norm_num), sq]

private lemma four_le_four_rpow {x : ℝ} (hx : 1 ≤ x) : (4 : ℝ) ≤ (4 : ℝ) ^ x := by
  simpa using Real.rpow_le_rpow_of_exponent_le (x := (4 : ℝ)) (by norm_num) hx

private lemma inv_four_rpow_pos (x : ℝ) : 0 < 1 / (4 : ℝ) ^ x :=
  div_pos one_pos (Real.rpow_pos_of_pos (by norm_num) x)

private lemma inv_four_rpow_le_quarter {x : ℝ} (hx : 1 ≤ x) : 1 / (4 : ℝ) ^ x ≤ 1 / 4 :=
  one_div_le_one_div_of_le (by norm_num) (four_le_four_rpow hx)

private lemma inv_two_rpow_pos (x : ℝ) : 0 < 1 / (2 : ℝ) ^ x :=
  div_pos one_pos (Real.rpow_pos_of_pos (by norm_num) x)

private lemma inv_two_rpow_le_half {x : ℝ} (hx : 1 ≤ x) : 1 / (2 : ℝ) ^ x ≤ 1 / 2 :=
  one_div_le_one_div_of_le (by norm_num) (two_le_two_rpow hx)

private lemma linear_add_lt_two_rpow {a b x : ℝ} (ha : a < 2 * Real.log 2) (hab : a + b < 2)
    (hx : 1 ≤ x) : a * x + b < (2 : ℝ) ^ x := by
  let g : ℝ → ℝ := fun t ↦ Real.exp (Real.log 2 * t) - (a * t + b)
  have hlog2 : (0 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hd_g : ∀ t : ℝ, HasDerivAt g (Real.exp (Real.log 2 * t) * Real.log 2 - a) t := by
    intro t
    have hd_lin : HasDerivAt (fun s : ℝ ↦ Real.log 2 * s) (Real.log 2) t := by
      simpa using (hasDerivAt_id t).const_mul (Real.log 2)
    have hd_aff : HasDerivAt (fun s : ℝ ↦ a * s + b) a t := by
      simpa using ((hasDerivAt_id t).const_mul a).add_const b
    exact hd_lin.exp.sub hd_aff
  have hg_mono : StrictMonoOn g (Set.Ici (1 : ℝ)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun t _ ↦ (hd_g t).continuousAt.continuousWithinAt) ?_
    intro t ht
    rw [interior_Ici] at ht
    rw [(hd_g t).deriv]
    have h2t : (2 : ℝ) ≤ Real.exp (Real.log 2 * t) := by
      rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) t]
      exact two_le_two_rpow ht.le
    nlinarith
  have hg1 : 0 < g 1 := by
    dsimp [g]
    rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) 1, Real.rpow_one]
    linarith
  have hgx : 0 < g x := by
    rcases eq_or_lt_of_le hx with rfl | h1x
    · exact hg1
    · exact hg1.trans (hg_mono (Set.mem_Ici.mpr le_rfl) hx h1x)
  dsimp [g] at hgx
  rw [← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2) x] at hgx
  linarith

private lemma nine_eighths_mul_add_half_lt_two_rpow {x : ℝ} (hx : 1 ≤ x) :
    (9 / 8 : ℝ) * x + 1 / 2 < (2 : ℝ) ^ x :=
  linear_add_lt_two_rpow (by linarith [Real.log_two_gt_d9]) (by norm_num) hx

private lemma five_fourths_mul_lt_two_rpow {x : ℝ} (hx : 1 ≤ x) :
    (5 / 4 : ℝ) * x < (2 : ℝ) ^ x := by
  simpa using linear_add_lt_two_rpow (a := 5 / 4) (b := 0)
    (by linarith [Real.log_two_gt_d9]) (by norm_num) hx

private lemma sum_range_two_mul (f : ℕ → ℝ) (K : ℕ) :
    ∑ i ∈ Finset.range (2 * K), f i =
      ∑ k ∈ Finset.range K, (f (2 * k) + f (2 * k + 1)) := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Nat.mul_succ, Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

private lemma hasSum_pair_of_nonneg {f : ℕ → ℝ} {L : ℝ} (hf : HasSum f L)
    (hnonneg : ∀ k : ℕ, 0 ≤ f (2 * k) + f (2 * k + 1)) :
    HasSum (fun k : ℕ ↦ f (2 * k) + f (2 * k + 1)) L := by
  rw [hasSum_iff_tendsto_nat_of_nonneg hnonneg]
  have htend : Filter.Tendsto (fun K : ℕ ↦ 2 * K) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun K : ℕ ↦ by dsimp; omega) Filter.tendsto_id
  simpa only [Function.comp_def, sum_range_two_mul] using hf.tendsto_sum_nat.comp htend

private noncomputable def lhsTerm (x : ℝ) (n : ℕ) : ℝ :=
  x * ((1 / (4 : ℝ) ^ x) ^ (n + 1) / ((n : ℝ) + 1))

private noncomputable def rhsTerm (x : ℝ) (n : ℕ) : ℝ :=
  -((- (1 / (2 : ℝ) ^ x)) ^ (n + 1) / ((n : ℝ) + 1))

private noncomputable def lhsPair (x : ℝ) (k : ℕ) : ℝ :=
  x * ((1 / (4 : ℝ) ^ x) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) +
    (1 / (4 : ℝ) ^ x) ^ (2 * k + 2) / (2 * (k : ℝ) + 2))

private noncomputable def rhsPair (x : ℝ) (k : ℕ) : ℝ :=
  (1 / (2 : ℝ) ^ x) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) -
    (1 / (2 : ℝ) ^ x) ^ (2 * k + 2) / (2 * (k : ℝ) + 2)

private lemma lhsTerm_pair_eq (x : ℝ) (k : ℕ) :
    lhsTerm x (2 * k) + lhsTerm x (2 * k + 1) = lhsPair x k := by
  dsimp [lhsTerm, lhsPair]
  push_cast
  ring

private lemma rhsTerm_pair_eq (x : ℝ) (k : ℕ) :
    rhsTerm x (2 * k) + rhsTerm x (2 * k + 1) = rhsPair x k := by
  dsimp [rhsTerm, rhsPair]
  have hodd : (-(1 / (2 : ℝ) ^ x)) ^ (2 * k + 1) = -((1 / (2 : ℝ) ^ x) ^ (2 * k + 1)) :=
    Odd.neg_pow ⟨k, rfl⟩ _
  have heven : (-(1 / (2 : ℝ) ^ x)) ^ (2 * k + 1 + 1) = (1 / (2 : ℝ) ^ x) ^ (2 * k + 2) := by
    rw [show 2 * k + 1 + 1 = 2 * k + 2 by ring]
    exact Even.neg_pow ⟨k + 1, by ring⟩ _
  rw [hodd, heven]
  push_cast
  ring

private lemma lhsPair_nonneg {x : ℝ} (hx : 1 ≤ x) (k : ℕ) : 0 ≤ lhsPair x k := by
  dsimp [lhsPair]
  have hx0 : 0 ≤ x := by linarith
  have ha0 : 0 ≤ 1 / (4 : ℝ) ^ x := (inv_four_rpow_pos x).le
  positivity

private lemma rpow_pair_scaled_lt {x : ℝ} (hx : 1 ≤ x) (k : ℕ) :
    x * (1 / (2 * (k : ℝ) + 1) + 1 / (2 * (k : ℝ) + 2) * (1 / (4 : ℝ) ^ x)) +
        1 / (2 * (k : ℝ) + 2) * ((2 : ℝ) ^ x) ^ (2 * k) <
      1 / (2 * (k : ℝ) + 1) * ((2 : ℝ) ^ x) ^ (2 * k + 1) := by
  cases k with
  | zero =>
    simp only [Nat.cast_zero, mul_zero, zero_add, pow_zero, pow_one, mul_one, div_one, one_mul]
    have h4 : 1 / (4 : ℝ) ^ x ≤ 1 / 4 := inv_four_rpow_le_quarter hx
    have hx0 : 0 ≤ x := by linarith
    have hle : x * (1 + 1 / 2 * (1 / (4 : ℝ) ^ x)) + 1 / 2 ≤
        (9 / 8 : ℝ) * x + 1 / 2 := by
      nlinarith
    exact hle.trans_lt (nine_eighths_mul_add_half_lt_two_rpow hx)
  | succ k' =>
    let m : ℝ := 2 * ((k' + 1 : ℕ) : ℝ) + 1
    let c : ℝ := (2 : ℝ) ^ x
    have hm_pos : 0 < m := by positivity
    have hm_lt : m < m + 1 := lt_add_one m
    have hinv_lt : 1 / (m + 1) < 1 / m := one_div_lt_one_div_of_lt hm_pos hm_lt
    have hx_pos : 0 < x := by linarith
    have ha_pos : 0 < 1 / (4 : ℝ) ^ x := inv_four_rpow_pos x
    have ha_le : 1 / (4 : ℝ) ^ x ≤ 1 / 4 := inv_four_rpow_le_quarter hx
    have hc2 : 2 ≤ c := two_le_two_rpow hx
    have hc_pos : 0 < c := by linarith
    have hck_pos : 0 < c ^ (2 * (k' + 1)) := pow_pos hc_pos _
    have h1 : x * (1 / m + 1 / (m + 1) * (1 / (4 : ℝ) ^ x)) + 1 / (m + 1) * c ^ (2 * (k' + 1)) <
        (1 / m) * (x * (1 + 1 / (4 : ℝ) ^ x) + c ^ (2 * (k' + 1))) := by
      have hsub1 : 1 / (m + 1) * (1 / (4 : ℝ) ^ x) < 1 / m * (1 / (4 : ℝ) ^ x) :=
        mul_lt_mul_of_pos_right hinv_lt ha_pos
      have hsub2 : 1 / (m + 1) * c ^ (2 * (k' + 1)) < 1 / m * c ^ (2 * (k' + 1)) :=
        mul_lt_mul_of_pos_right hinv_lt hck_pos
      have hsub3 : x * (1 / m + 1 / (m + 1) * (1 / (4 : ℝ) ^ x)) <
          x * (1 / m + 1 / m * (1 / (4 : ℝ) ^ x)) := by
        gcongr
      linarith [show x * (1 / m + 1 / m * (1 / (4 : ℝ) ^ x)) + 1 / m * c ^ (2 * (k' + 1)) =
        (1 / m) * (x * (1 + 1 / (4 : ℝ) ^ x) + c ^ (2 * (k' + 1))) by ring]
    have h2 : x * (1 + 1 / (4 : ℝ) ^ x) ≤ (5 / 4 : ℝ) * x := by nlinarith
    have h3 : (5 / 4 : ℝ) * x < c := five_fourths_mul_lt_two_rpow hx
    have h4 : c ≤ c ^ (2 * (k' + 1)) := by
      simpa using pow_le_pow_right₀ (by linarith : 1 ≤ c) (by omega : 1 ≤ 2 * (k' + 1))
    have h5 : c ^ (2 * (k' + 1)) + c ^ (2 * (k' + 1)) ≤ c ^ (2 * (k' + 1) + 1) := by
      rw [pow_succ', show c ^ (2 * (k' + 1)) + c ^ (2 * (k' + 1)) = 2 * c ^ (2 * (k' + 1)) by ring]
      exact mul_le_mul_of_nonneg_right hc2 hck_pos.le
    have h6 : (1 / m) * (x * (1 + 1 / (4 : ℝ) ^ x) + c ^ (2 * (k' + 1))) <
        (1 / m) * c ^ (2 * (k' + 1) + 1) := by
      refine mul_lt_mul_of_pos_left ?_ (one_div_pos.mpr hm_pos)
      linarith
    have hm1 : 2 * ((k' + 1 : ℕ) : ℝ) + 2 = m + 1 := by
      dsimp [m]
      ring
    simpa only [m, c, hm1] using h1.trans h6

private lemma rpow_pair_lt {x : ℝ} (hx : 1 ≤ x) (k : ℕ) : lhsPair x k < rhsPair x k := by
  have ha_pos : 0 < 1 / (4 : ℝ) ^ x := inv_four_rpow_pos x
  have hscaled := mul_lt_mul_of_pos_right (rpow_pair_scaled_lt hx k) (pow_pos ha_pos (2 * k + 1))
  let c : ℝ := (2 : ℝ) ^ x
  have hpow1 : c ^ (2 * k) * (1 / (4 : ℝ) ^ x) ^ (2 * k + 1) = (1 / c) ^ (2 * k + 2) := by
    rw [four_rpow_eq_two_rpow_sq, one_div_pow, one_div_pow, ← pow_mul,
      show 2 * (2 * k + 1) = 2 * k + (2 * k + 2) by ring, pow_add]
    dsimp [c]
    field_simp
  have hpow2 : c ^ (2 * k + 1) * (1 / (4 : ℝ) ^ x) ^ (2 * k + 1) = (1 / c) ^ (2 * k + 1) := by
    rw [four_rpow_eq_two_rpow_sq, one_div_pow, one_div_pow, ← pow_mul,
      show 2 * (2 * k + 1) = (2 * k + 1) + (2 * k + 1) by ring, pow_add]
    dsimp [c]
    field_simp
    ring
  have hlhs_eq :
      x * (1 / (2 * (k : ℝ) + 1) + 1 / (2 * (k : ℝ) + 2) * (1 / (4 : ℝ) ^ x)) *
          (1 / (4 : ℝ) ^ x) ^ (2 * k + 1) =
        lhsPair x k := by
    dsimp [lhsPair]
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by ring, pow_succ]
    ring
  have hmid_eq :
      1 / (2 * (k : ℝ) + 2) * c ^ (2 * k) * (1 / (4 : ℝ) ^ x) ^ (2 * k + 1) =
        (1 / c) ^ (2 * k + 2) / (2 * (k : ℝ) + 2) := by
    rw [mul_assoc, hpow1]
    ring
  have hrhs_eq :
      1 / (2 * (k : ℝ) + 1) * c ^ (2 * k + 1) * (1 / (4 : ℝ) ^ x) ^ (2 * k + 1) =
        (1 / c) ^ (2 * k + 1) / (2 * (k : ℝ) + 1) := by
    rw [mul_assoc, hpow2]
    ring
  change (x * (1 / (2 * (k : ℝ) + 1) + 1 / (2 * (k : ℝ) + 2) * (1 / (4 : ℝ) ^ x)) +
      1 / (2 * (k : ℝ) + 2) * c ^ (2 * k)) * (1 / (4 : ℝ) ^ x) ^ (2 * k + 1) <
    1 / (2 * (k : ℝ) + 1) * c ^ (2 * k + 1) * (1 / (4 : ℝ) ^ x) ^ (2 * k + 1) at hscaled
  rw [add_mul, hlhs_eq, hmid_eq, hrhs_eq] at hscaled
  dsimp [rhsPair]
  exact lt_sub_iff_add_lt.mpr hscaled

/-- For every real `x ≥ 1`, `(1 - 1 / 4 ^ x) ^ (-x) < 1 + 1 / 2 ^ x`. -/
theorem rpow_one_sub_inv_four_lt {x : ℝ} (hx : 1 ≤ x) :
    (1 - 1 / (4 : ℝ) ^ x) ^ (-x) < 1 + 1 / (2 : ℝ) ^ x := by
  have ha_pos : 0 < 1 / (4 : ℝ) ^ x := inv_four_rpow_pos x
  have ha_le : 1 / (4 : ℝ) ^ x ≤ 1 / 4 := inv_four_rpow_le_quarter hx
  have hb_pos : 0 < 1 / (2 : ℝ) ^ x := inv_two_rpow_pos x
  have hb_le : 1 / (2 : ℝ) ^ x ≤ 1 / 2 := inv_two_rpow_le_half hx
  have h4pos : 0 < 1 - 1 / (4 : ℝ) ^ x := by linarith
  have h2pos : 0 < 1 + 1 / (2 : ℝ) ^ x := by linarith
  have hlhs_pos : 0 < (1 - 1 / (4 : ℝ) ^ x) ^ (-x) := Real.rpow_pos_of_pos h4pos (-x)
  rw [← Real.log_lt_log_iff hlhs_pos h2pos, Real.log_rpow h4pos]
  have ha_abs : |1 / (4 : ℝ) ^ x| < 1 := by
    rw [abs_of_pos ha_pos]
    linarith
  have hb_abs : |-(1 / (2 : ℝ) ^ x)| < 1 := by
    rw [abs_neg, abs_of_pos hb_pos]
    linarith
  have hsumL_raw :
      HasSum (lhsTerm x) (-x * Real.log (1 - 1 / (4 : ℝ) ^ x)) := by
    convert (Real.hasSum_pow_div_log_of_abs_lt_one ha_abs).mul_left x using 1
    · rfl
    · ring
  have hsumR_raw :
      HasSum (rhsTerm x) (Real.log (1 + 1 / (2 : ℝ) ^ x)) := by
    convert (Real.hasSum_pow_div_log_of_abs_lt_one hb_abs).mul_left (-1) using 1
    · ext n
      dsimp [rhsTerm]
      ring
    · rw [sub_neg_eq_add]; ring
  have hsumL : HasSum (lhsPair x) (-x * Real.log (1 - 1 / (4 : ℝ) ^ x)) := by
    have hpair := hasSum_pair_of_nonneg hsumL_raw fun k ↦ by
      rw [lhsTerm_pair_eq]
      exact lhsPair_nonneg hx k
    simpa only [lhsTerm_pair_eq] using hpair
  have hsumR : HasSum (rhsPair x) (Real.log (1 + 1 / (2 : ℝ) ^ x)) := by
    have hpair := hasSum_pair_of_nonneg hsumR_raw fun k ↦ by
      rw [rhsTerm_pair_eq]
      exact (lhsPair_nonneg hx k).trans (rpow_pair_lt hx k).le
    simpa only [rhsTerm_pair_eq] using hpair
  rw [← hsumL.tsum_eq, ← hsumR.tsum_eq]
  exact hsumR.summable.tsum_lt_tsum_of_nonneg (lhsPair_nonneg hx)
    (fun k ↦ (rpow_pair_lt hx k).le) (rpow_pair_lt hx 0)

end AnalyticInequality

section AsymptoticRho

/-- The proportion `ρ(q)` of core subsets in an SQD minimal polynomial class over `F_q`. -/
noncomputable def asymptoticRho (q : ℕ) : ℝ :=
  1 - ((q : ℝ) + 1) * (2 ^ (q + 1) - q - 2) / 2 ^ (q ^ 2 + q)

/-- Unfolding formula for `asymptoticRho`. -/
theorem asymptoticRho_def (q : ℕ) :
    asymptoticRho q = 1 - ((q : ℝ) + 1) * (2 ^ (q + 1) - q - 2) / 2 ^ (q ^ 2 + q) := by
  rw [asymptoticRho]

private lemma nat_add_one_mul_pow_le {q : ℕ} (hq : 3 ≤ q) :
    (q + 1) * 2 ^ (q + 1) ≤ 2 ^ (2 * q) := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ q hq ih =>
    have hlin : 2 * (q + 2) ≤ 4 * (q + 1) := by omega
    calc
      (q + 1 + 1) * 2 ^ (q + 1 + 1) = 2 * (q + 2) * 2 ^ (q + 1) := by
        rw [pow_succ']
        ring
      _ ≤ 4 * (q + 1) * 2 ^ (q + 1) := Nat.mul_le_mul_right _ hlin
      _ = 4 * ((q + 1) * 2 ^ (q + 1)) := by ring
      _ ≤ 4 * 2 ^ (2 * q) := Nat.mul_le_mul_left 4 ih
      _ = 2 ^ (2 * (q + 1)) := by
        rw [show 2 * (q + 1) = 2 * q + 2 by ring, pow_add]
        ring

/-- For every `q ≥ 2`, `1 - 1 / 2 ^ (q ^ 2 - q) < asymptoticRho q`. -/
theorem asymptoticRho_gt {q : ℕ} (hq : 2 ≤ q) :
    1 - 1 / (2 : ℝ) ^ (q ^ 2 - q) < asymptoticRho q := by
  rw [asymptoticRho_def]
  rcases eq_or_lt_of_le hq with rfl | hq3
  · norm_num
  · have hq_ge3 : 3 ≤ q := hq3
    have hnat : ((q : ℝ) + 1) * 2 ^ (q + 1) ≤ (2 : ℝ) ^ (2 * q) := by
      exact_mod_cast nat_add_one_mul_pow_le hq_ge3
    have hq1_pos : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    have hdiff_lt : (2 : ℝ) ^ (q + 1) - (q : ℝ) - 2 < (2 : ℝ) ^ (q + 1) := by
      have hq2_pos : (0 : ℝ) < (q : ℝ) + 2 := by positivity
      linarith
    have hnum_lt : ((q : ℝ) + 1) * (2 ^ (q + 1) - q - 2) < (2 : ℝ) ^ (2 * q) := by
      have hmul := mul_lt_mul_of_pos_left hdiff_lt hq1_pos
      exact hmul.trans_le hnat
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (q ^ 2 + q) := by positivity
    have hfrac_lt :
        ((q : ℝ) + 1) * (2 ^ (q + 1) - q - 2) / 2 ^ (q ^ 2 + q) <
          (2 : ℝ) ^ (2 * q) / 2 ^ (q ^ 2 + q) :=
      div_lt_div_of_pos_right hnum_lt hden_pos
    have hpow_eq : (2 : ℝ) ^ (2 * q) / 2 ^ (q ^ 2 + q) = 1 / (2 : ℝ) ^ (q ^ 2 - q) := by
      have hle : q ≤ q ^ 2 := by
        simpa [sq] using Nat.le_mul_self q
      have hexp : 2 * q + (q ^ 2 - q) = q ^ 2 + q := by omega
      rw [← hexp, pow_add]
      have h2q : (2 : ℝ) ^ (2 * q) ≠ 0 := by positivity
      field_simp [h2q]
    rw [hpow_eq] at hfrac_lt
    linarith

/-- For every `q ≥ 2`, `0 < asymptoticRho q`. -/
theorem asymptoticRho_pos {q : ℕ} (hq : 2 ≤ q) : 0 < asymptoticRho q := by
  have hlt := asymptoticRho_gt hq
  have h1 : 1 ≤ q ^ 2 - q := by
    have hsq : q * (q - 1) = q ^ 2 - q := by
      rw [Nat.mul_sub_left_distrib, mul_one, sq]
    have hprod : 2 * 1 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have hpow : (2 : ℝ) ≤ (2 : ℝ) ^ (q ^ 2 - q) := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) h1
    simpa using h
  have hinv : 1 / (2 : ℝ) ^ (q ^ 2 - q) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) hpow
  linarith

/-- For every `q ≥ 2`, `asymptoticRho q < 1`. -/
theorem asymptoticRho_lt_one {q : ℕ} (hq : 2 ≤ q) : asymptoticRho q < 1 := by
  rw [asymptoticRho_def]
  have hnat : ∀ n : ℕ, 2 ≤ n → n + 2 < 2 ^ (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ']
      omega
  have hdiff : (0 : ℝ) < (2 : ℝ) ^ (q + 1) - (q : ℝ) - 2 := by
    have hlt : ((q + 2 : ℕ) : ℝ) < ((2 ^ (q + 1) : ℕ) : ℝ) := by
      exact_mod_cast hnat q hq
    push_cast at hlt
    linarith
  have hpos : 0 < ((q : ℝ) + 1) * (2 ^ (q + 1) - q - 2) / 2 ^ (q ^ 2 + q) := by
    positivity
  linarith

private lemma two_mul_sq_sub_self_div_two (q : ℕ) : 2 * ((q ^ 2 - q) / 2) = q ^ 2 - q := by
  have hsq : q ^ 2 - q = q * (q - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one, sq]
  rw [hsq]
  rcases Nat.even_or_odd q with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hmul : (m + m) * (m + m - 1) = 2 * (m * (m + m - 1)) := by ring
    rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]
  · have hmul : (2 * m + 1) * (2 * m + 1 - 1) = 2 * ((2 * m + 1) * m) := by
      rw [Nat.add_sub_cancel]
      ring
    rw [hmul, Nat.mul_div_cancel_left _ (by norm_num)]

/-- For every `q ≥ 2`, `1 / asymptoticRho q ^ ((q ^ 2 - q) / 2) - 1 < 1 / 2 ^ ((q ^ 2 - q) / 2)`. -/
theorem inv_asymptoticRho_pow_sub_one_lt {q : ℕ} (hq : 2 ≤ q) :
    1 / (asymptoticRho q) ^ ((q ^ 2 - q) / 2) - 1 < 1 / (2 : ℝ) ^ ((q ^ 2 - q) / 2) := by
  let k : ℕ := (q ^ 2 - q) / 2
  have hk_mul : 2 * k = q ^ 2 - q := two_mul_sq_sub_self_div_two q
  have hk_pos : 0 < k := by
    have hsq : q ^ 2 - q = q * (q - 1) := by
      rw [Nat.mul_sub_left_distrib, mul_one, sq]
    have hprod : 2 * 1 ≤ q * (q - 1) := Nat.mul_le_mul hq (by omega)
    omega
  have hk_real : (1 : ℝ) ≤ (k : ℝ) := by
    exact_mod_cast hk_pos
  have hpow4 : (2 : ℝ) ^ (q ^ 2 - q) = (4 : ℝ) ^ (k : ℝ) := by
    rw [← hk_mul, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.rpow_natCast]
  have hrho_gt : 1 - 1 / (4 : ℝ) ^ (k : ℝ) < asymptoticRho q := by
    simpa only [hpow4] using asymptoticRho_gt hq
  have hbase_pos : 0 < 1 - 1 / (4 : ℝ) ^ (k : ℝ) := by
    have h4 : 1 / (4 : ℝ) ^ (k : ℝ) ≤ 1 / 4 := inv_four_rpow_le_quarter hk_real
    linarith
  have hpow_lt : (1 - 1 / (4 : ℝ) ^ (k : ℝ)) ^ k < (asymptoticRho q) ^ k :=
    pow_lt_pow_left₀ hrho_gt hbase_pos.le hk_pos.ne'
  have hinv_lt :
      1 / (asymptoticRho q) ^ k < 1 / (1 - 1 / (4 : ℝ) ^ (k : ℝ)) ^ k :=
    one_div_lt_one_div_of_lt (pow_pos hbase_pos k) hpow_lt
  have hinv_eq :
      1 / (1 - 1 / (4 : ℝ) ^ (k : ℝ)) ^ k = (1 - 1 / (4 : ℝ) ^ (k : ℝ)) ^ (-(k : ℝ)) := by
    rw [← Real.rpow_natCast (1 - 1 / (4 : ℝ) ^ (k : ℝ)) k, one_div,
      ← Real.rpow_neg hbase_pos.le]
  have hlem := rpow_one_sub_inv_four_lt hk_real
  rw [Real.rpow_natCast (2 : ℝ) k] at hlem
  have hlt : 1 / (asymptoticRho q) ^ k < 1 + 1 / (2 : ℝ) ^ k := by
    rw [hinv_eq] at hinv_lt
    exact hinv_lt.trans hlem
  exact sub_lt_iff_lt_add'.mpr hlt

end AsymptoticRho

end Papers.arxiv_2405_04106
