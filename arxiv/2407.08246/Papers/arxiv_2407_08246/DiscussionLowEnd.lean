module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José A. Adell, "Explicit estimates for the
   Stirling numbers of the second kind", arXiv:2407.08246v1, https://arxiv.org/abs/2407.08246v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Theta
public import Papers.arxiv_2407_08246.DiscussionCase3

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Central-Region Asymptotic Regime (Case 3): Low-End Orders, Counterexamples, and Global Bound

This module completes the formalization of Case 3 in Section 5 ("Discussion") of José A. Adell's
preprint *Explicit estimates for the Stirling numbers of the second kind* (`arXiv:2407.08246`),
establishing elementary variance enclosures, the exact low-end orders when
$q_m \sim m^{\alpha - 1}$, counterexamples to the source's low-end variance and remainder claims,
and the sharp global $O(m^{-\alpha})$ remainder bound across the entire Case 3 regime, in Lean with
standard Lean axioms.

## Main declarations

- Low-end variance orders and erratum counterexamples:
  `case3_low_end_orders`, `case3_low_end_erratum_counterexample`,
  `case3_n_low_end_erratum_counterexample`.
- Sharp global Case 3 remainder bound:
  `case3_remainder_isBigO`.

## Source correspondence

Source file: `AdellARXIV2024.tex` (Section 5, lines 672–680):
- Low-end regime $p_m \sim 1 - 2 / m^{1 - \alpha}$ (lines 672–679):
  `case3_low_end_orders`, `case3_low_end_erratum_counterexample`,
  `case3_n_low_end_erratum_counterexample`.
- Global Case 3 remainder bound (line 680):
  `case3_remainder_isBigO`.

## Formalization notes

In Case 3 (`arXiv:2407.08246`, lines 672–680), at the low-end regime
$p_m \sim 1 - 2 / m^{1 - \alpha}$ ($0 < \alpha < 1 / 2$), the text states
$\sigma_m^2 \sim \sigma_{m-1}^2 \sim m$, $1 / \sigma_m \sim 1 / \sqrt{m}$, and
$1 / (p \sigma_m^2) \sim 1 / (p \sigma_m \sigma_{m-1}) \sim 1 / m$ (and asserts on line 680 that
the remainder always has order $1 / m$). In fact, when $q_m = 1 - p_m \sim 2 / m^{1 - \alpha}$,
direct summation gives $\sigma_m^2 \sim \sigma_{m-1}^2 \sim m^\alpha$,
$1 / \sigma_m \sim m^{-\alpha / 2}$, and
$1 / (p \sigma_m^2) \sim 1 / (p \sigma_m \sigma_{m-1}) \sim m^{-\alpha}$
(`case3_low_end_orders`, `case3_low_end_erratum_counterexample`,
`case3_n_low_end_erratum_counterexample`), while across all of Case 3 the remainder is
$O(m^{-\alpha})$ (`case3_remainder_isBigO`).
-/

@[expose] public section

namespace Papers.arxiv_2407_08246

noncomputable section

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped BigOperators Topology

/-! ### Case 3 Low-End Orders, Counterexamples, and Global Remainder Bound -/

section Case3LowEnd

private lemma two_mul_sum_fin_val (k : ℕ) :
    2 * ∑ i : Fin k, (i : ℕ) = k * (k - 1) := by
  induction k with
  | zero => simp
  | @succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [mul_add, ih, Nat.add_sub_cancel]
    rcases n with _ | m
    · simp
    · rw [Nat.add_sub_cancel]
      ring

private lemma adellSigmaPrevSq_bounds_of_Ioo {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ}
    (hm : 1 ≤ m) :
    q * (((m : ℝ) - 1) / 2) ≤ adellSigmaPrevSq q m ∧
      adellSigmaPrevSq q m ≤ (q / (1 - q) ^ 2) * (((m : ℝ) - 1) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hp_pos : 0 < 1 - q := sub_pos.2 hq.2
  have hsum_j :
      (∑ j : Fin (m - 1), (((j : ℕ) + 1 : ℝ) / (m : ℝ))) = ((m : ℝ) - 1) / 2 := by
    have h1 : (∑ j : Fin (m - 1), ((j : ℕ) + 1 : ℝ)) = ((m : ℝ) - 1) * (m : ℝ) / 2 := by
      have hid := two_mul_sum_fin_val (m - 1)
      have hid' : (∑ i : Fin (m - 1), ((i : ℕ) : ℝ)) =
          ((m - 1 : ℕ) : ℝ) * (((m - 1 : ℕ) : ℝ) - 1) / 2 := by
        have hreal := congrArg (Nat.cast (R := ℝ)) hid
        push_cast at hreal
        rcases eq_or_lt_of_le hm with rfl | hm2
        · simp
        · have hm_sub : 1 ≤ m - 1 := by omega
          rw [Nat.cast_sub hm_sub, Nat.cast_one] at hreal
          linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hid', Nat.cast_sub hm, Nat.cast_one]
      ring
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, h1]
    field_simp [hm_pos.ne']
  rw [adellSigmaPrevSq_def]
  have hterm_lo : ∀ j : Fin (m - 1),
      q * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) ≤
        q * adellVQ m j / (1 - q * adellVQ m j) ^ 2 := by
    intro j
    have hv := adellVQ_mem_Ioo m j
    have h1qv_pos : 0 < 1 - q * adellVQ m j :=
      sub_pos.2 ((mul_le_mul_of_nonneg_left hv.2.le hq.1.le).trans_lt (by simpa using hq.2))
    have hsq_le : (1 - q * adellVQ m j) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_of_pos h1qv_pos]
      linarith [mul_nonneg hq.1.le hv.1.le]
    have hadell : q * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) = q * adellVQ m j := by
      rw [adellVQ_def]
    rw [hadell]
    exact le_div_self (mul_nonneg hq.1.le hv.1.le) (sq_pos_of_pos h1qv_pos) hsq_le
  have hterm_hi : ∀ j : Fin (m - 1),
      q * adellVQ m j / (1 - q * adellVQ m j) ^ 2 ≤
        (q / (1 - q) ^ 2) * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) := by
    intro j
    have hv := adellVQ_mem_Ioo m j
    have h1qv_ge : 1 - q ≤ 1 - q * adellVQ m j := by
      have : q * adellVQ m j ≤ q := mul_le_of_le_one_right hq.1.le hv.2.le
      linarith
    have hsq_ge : (1 - q) ^ 2 ≤ (1 - q * adellVQ m j) ^ 2 :=
      sq_le_sq' (by linarith) h1qv_ge
    have hadell : ((j : ℕ) + 1 : ℝ) / (m : ℝ) = adellVQ m j := (adellVQ_def m j).symm
    rw [hadell, show (q / (1 - q) ^ 2) * adellVQ m j = (q * adellVQ m j) / (1 - q) ^ 2 by ring]
    exact div_le_div_of_nonneg_left (mul_nonneg hq.1.le hv.1.le) (sq_pos_of_pos hp_pos) hsq_ge
  refine ⟨?_, ?_⟩
  · calc
      q * (((m : ℝ) - 1) / 2) = ∑ j : Fin (m - 1), q * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) := by
        rw [← Finset.mul_sum, hsum_j]
      _ ≤ ∑ j : Fin (m - 1), q * adellVQ m j / (1 - q * adellVQ m j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm_lo j
  · calc
      ∑ j : Fin (m - 1), q * adellVQ m j / (1 - q * adellVQ m j) ^ 2
          ≤ ∑ j : Fin (m - 1), (q / (1 - q) ^ 2) * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hterm_hi j
      _ = (q / (1 - q) ^ 2) * (((m : ℝ) - 1) / 2) := by rw [← Finset.mul_sum, hsum_j]

private lemma adellSigmaSq_bounds_of_Ioo {q : ℝ} (hq : q ∈ Set.Ioo (0 : ℝ) 1) {m : ℕ}
    (hm : 1 ≤ m) :
    q * (((m : ℝ) + 1) / 2) ≤ adellSigmaSq q m ∧
      adellSigmaSq q m ≤ (q / (1 - q) ^ 2) * (((m : ℝ) + 1) / 2) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hp_pos : 0 < 1 - q := sub_pos.2 hq.2
  have hsum_j :
      (∑ j : Fin m, (((j : ℕ) + 1 : ℝ) / (m : ℝ))) = ((m : ℝ) + 1) / 2 := by
    have h1 : (∑ j : Fin m, ((j : ℕ) + 1 : ℝ)) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
      have hid := two_mul_sum_fin_val m
      have hid' : (∑ i : Fin m, ((i : ℕ) : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
        have hreal := congrArg (Nat.cast (R := ℝ)) hid
        push_cast at hreal
        rw [Nat.cast_sub hm, Nat.cast_one] at hreal
        linarith
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one, hid']
      ring
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, h1]
    field_simp [hm_pos.ne']
  rw [adellSigmaSq_def]
  have hterm_lo : ∀ j : Fin m,
      q * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) ≤ adellQ q m j / (1 - adellQ q m j) ^ 2 := by
    intro j
    have hv := adellQ_mem_Ico (Set.Ioo_subset_Ico_self hq) m j
    have h1q_pos : 0 < 1 - adellQ q m j := sub_pos.2 hv.2
    have hsq_le : (1 - adellQ q m j) ^ 2 ≤ 1 := by
      rw [sq_le_one_iff_abs_le_one, abs_of_pos h1q_pos]
      linarith [hv.1]
    have hadell : q * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) = adellQ q m j := (adellQ_def q m j).symm
    rw [hadell]
    exact le_div_self hv.1 (sq_pos_of_pos h1q_pos) hsq_le
  have hterm_hi : ∀ j : Fin m,
      adellQ q m j / (1 - adellQ q m j) ^ 2 ≤
        (q / (1 - q) ^ 2) * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) := by
    intro j
    have hv := adellQ_mem_Ico (Set.Ioo_subset_Ico_self hq) m j
    have hj_le : ((j : ℕ) + 1 : ℝ) / (m : ℝ) ≤ 1 := by
      rw [div_le_one hm_pos]
      exact_mod_cast j.isLt
    have hadell : adellQ q m j = q * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) := adellQ_def q m j
    have h1q_ge : 1 - q ≤ 1 - adellQ q m j := by
      rw [hadell]
      have : q * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) ≤ q := mul_le_of_le_one_right hq.1.le hj_le
      linarith
    have hsq_ge : (1 - q) ^ 2 ≤ (1 - adellQ q m j) ^ 2 :=
      sq_le_sq' (by linarith) h1q_ge
    rw [show (q / (1 - q) ^ 2) * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) = adellQ q m j / (1 - q) ^ 2 by
      rw [hadell]; ring]
    exact div_le_div_of_nonneg_left hv.1 (sq_pos_of_pos hp_pos) hsq_ge
  refine ⟨?_, ?_⟩
  · calc
      q * (((m : ℝ) + 1) / 2) = ∑ j : Fin m, q * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) := by
        rw [← Finset.mul_sum, hsum_j]
      _ ≤ ∑ j : Fin m, adellQ q m j / (1 - adellQ q m j) ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ hterm_lo j
  · calc
      ∑ j : Fin m, adellQ q m j / (1 - adellQ q m j) ^ 2
          ≤ ∑ j : Fin m, (q / (1 - q) ^ 2) * (((j : ℕ) + 1 : ℝ) / (m : ℝ)) :=
        Finset.sum_le_sum fun j _ ↦ hterm_hi j
      _ = (q / (1 - q) ^ 2) * (((m : ℝ) + 1) / 2) := by rw [← Finset.mul_sum, hsum_j]

/-- Low-end orders in the intermediate central regime: if $\alpha < 1$, $q_m \in (0, 1)$, and
$q_m = 1 - p_m \sim m^{\alpha - 1}$, then $p_m \to 1$,
$\sigma_{m-1}^2 \sim \sigma_m^2 \sim m^\alpha$, $1 / \sigma_m \sim m^{-\alpha / 2}$, and both
central-estimate remainder terms satisfy $1 / (p_m \sigma_m^2) \sim
1 / (p_m \sigma_{m-1} \sigma_m) \sim m^{-\alpha}$ (rather than $1 / m$). -/
theorem case3_low_end_orders {α : ℝ} (hα1 : α < 1) {q : ℕ → ℝ}
    (hq : ∀ᶠ m : ℕ in Filter.atTop, q m ∈ Set.Ioo (0 : ℝ) 1)
    (hq_theta : q =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (α - 1))) :
    let p : ℕ → ℝ := fun m ↦ 1 - q m
    (Filter.Tendsto p Filter.atTop (𝓝 1)) ∧
      ((fun m : ℕ ↦ adellSigmaPrevSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ α)) ∧
      ((fun m : ℕ ↦ adellSigmaSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ α)) ∧
      ((fun m : ℕ ↦ 1 / adellSigma (q m) m) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α / 2))) ∧
      ((fun m : ℕ ↦ 1 / (p m * adellSigmaSq (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α))) ∧
      ((fun m : ℕ ↦ 1 / (p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α))) := by
  intro p
  have h1α : 0 < 1 - α := by linarith
  have hq0 : Filter.Tendsto q Filter.atTop (𝓝 0) := by
    have hpow0 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (α - 1)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, show -(1 - α) = α - 1 by ring] using
        (tendsto_rpow_neg_atTop h1α).comp tendsto_natCast_atTop_atTop
    exact hq_theta.1.trans_tendsto hpow0
  have hp1 : Filter.Tendsto p Filter.atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hq0
  have hp_theta1 : p =Θ[Filter.atTop] (fun _ : ℕ ↦ (1 : ℝ)) := by
    refine ⟨IsBigO.of_bound 1 ?_, IsBigO.of_bound 2 ?_⟩
    · filter_upwards [hq] with m hqm
      have hp_pos : 0 < p m := sub_pos.2 hqm.2
      have hp_lt : p m < 1 := by dsimp only [p]; linarith [hqm.1]
      rw [Real.norm_of_nonneg hp_pos.le, norm_one, one_mul]
      exact hp_lt.le
    · filter_upwards [hq, hq0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
        with m hqm hql
      have hp_pos : 0 < p m := sub_pos.2 hqm.2
      rw [norm_one, Real.norm_of_nonneg hp_pos.le]
      dsimp only [p]
      linarith
  have hqm_theta : (fun m : ℕ ↦ q m * (m : ℝ)) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ α) := by
    have hmul := hq_theta.mul (isTheta_refl (fun m : ℕ ↦ (m : ℝ)) Filter.atTop)
    have hev : (fun m : ℕ ↦ (m : ℝ) ^ (α - 1) * (m : ℝ)) =ᶠ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ α) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hm_pos, Real.rpow_one]
    exact ⟨hmul.1.congr' EventuallyEq.rfl hev, hmul.2.congr' hev EventuallyEq.rfl⟩
  have hsigmaPrevSq_theta :
      (fun m : ℕ ↦ adellSigmaPrevSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ α) := by
    have h_qm :
        (fun m : ℕ ↦ adellSigmaPrevSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ q m * (m : ℝ)) := by
      refine ⟨IsBigO.of_bound 2 ?_, IsBigO.of_bound 4 ?_⟩
      · filter_upwards [Filter.eventually_ge_atTop 2, hq,
          hq0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm hqm hql
        have hm1 : 1 ≤ m := by omega
        have hbd := (adellSigmaPrevSq_bounds_of_Ioo hqm hm1).2
        have hp_ge : 1 / 2 ≤ 1 - q m := by linarith
        have hp2_ge : 1 / 4 ≤ (1 - q m) ^ 2 := by nlinarith
        have h_hi : (q m / (1 - q m) ^ 2) * (((m : ℝ) - 1) / 2) ≤ 2 * (q m * (m : ℝ)) := by
          have h1 : q m / (1 - q m) ^ 2 ≤ 4 * q m := by
            rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.2 hqm.2))]
            linarith [mul_le_mul_of_nonneg_right hp2_ge hqm.1.le]
          have hm_sub : ((m : ℝ) - 1) / 2 ≤ (m : ℝ) / 2 := by linarith
          have h2 : 0 ≤ (m : ℝ) - 1 := by
            have hm1' : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
            linarith
          have hmul : (q m / (1 - q m) ^ 2) * (((m : ℝ) - 1) / 2) ≤
              (4 * q m) * ((m : ℝ) / 2) :=
            mul_le_mul h1 hm_sub (div_nonneg h2 zero_le_two) (mul_nonneg (by norm_num) hqm.1.le)
          linarith
        rw [Real.norm_of_nonneg (adellSigmaPrevSq_nonneg hqm.1.le m),
          Real.norm_of_nonneg (mul_nonneg hqm.1.le (Nat.cast_nonneg m))]
        exact hbd.trans h_hi
      · filter_upwards [Filter.eventually_ge_atTop 2, hq] with m hm hqm
        have hm1 : 1 ≤ m := by omega
        have hbd := (adellSigmaPrevSq_bounds_of_Ioo hqm hm1).1
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have h_lo : (1 / 4 : ℝ) * (q m * (m : ℝ)) ≤ q m * (((m : ℝ) - 1) / 2) := by
          have h1 : (m : ℝ) / 4 ≤ ((m : ℝ) - 1) / 2 := by linarith
          calc
            (1 / 4 : ℝ) * (q m * (m : ℝ)) = q m * ((m : ℝ) / 4) := by ring
            _ ≤ q m * (((m : ℝ) - 1) / 2) := mul_le_mul_of_nonneg_left h1 hqm.1.le
        rw [Real.norm_of_nonneg (mul_nonneg hqm.1.le (Nat.cast_nonneg m)),
          Real.norm_of_nonneg (adellSigmaPrevSq_nonneg hqm.1.le m)]
        linarith
    exact h_qm.trans hqm_theta
  have hsigmaSq_theta :
      (fun m : ℕ ↦ adellSigmaSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ α) := by
    have h_qm :
        (fun m : ℕ ↦ adellSigmaSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ q m * (m : ℝ)) := by
      refine ⟨IsBigO.of_bound 4 ?_, IsBigO.of_bound 2 ?_⟩
      · filter_upwards [Filter.eventually_ge_atTop 2, hq,
          hq0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm hqm hql
        have hm1 : 1 ≤ m := by omega
        have hbd := (adellSigmaSq_bounds_of_Ioo hqm hm1).2
        have hp_ge : 1 / 2 ≤ 1 - q m := by linarith
        have hp2_ge : 1 / 4 ≤ (1 - q m) ^ 2 := by nlinarith
        have h1 : q m / (1 - q m) ^ 2 ≤ 4 * q m := by
          rw [div_le_iff₀ (sq_pos_of_pos (sub_pos.2 hqm.2))]
          linarith [mul_le_mul_of_nonneg_right hp2_ge hqm.1.le]
        have hm2 : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
        have hm_add : ((m : ℝ) + 1) / 2 ≤ (m : ℝ) := by linarith
        rw [Real.norm_of_nonneg (adellSigmaSq_nonneg hqm.1.le m),
          Real.norm_of_nonneg (mul_nonneg hqm.1.le (Nat.cast_nonneg m))]
        calc
          adellSigmaSq (q m) m ≤ (q m / (1 - q m) ^ 2) * (((m : ℝ) + 1) / 2) := hbd
          _ ≤ (4 * q m) * (m : ℝ) :=
            mul_le_mul h1 hm_add (by positivity) (mul_nonneg (by norm_num) hqm.1.le)
          _ = 4 * (q m * (m : ℝ)) := by ring
      · filter_upwards [Filter.eventually_ge_atTop 1, hq] with m hm hqm
        have hbd := (adellSigmaSq_bounds_of_Ioo hqm hm).1
        have h1 : (m : ℝ) / 2 ≤ ((m : ℝ) + 1) / 2 := by linarith
        rw [Real.norm_of_nonneg (mul_nonneg hqm.1.le (Nat.cast_nonneg m)),
          Real.norm_of_nonneg (adellSigmaSq_nonneg hqm.1.le m)]
        calc
          q m * (m : ℝ) = 2 * (q m * ((m : ℝ) / 2)) := by ring
          _ ≤ 2 * (q m * (((m : ℝ) + 1) / 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 hqm.1.le) zero_le_two
          _ ≤ 2 * adellSigmaSq (q m) m := mul_le_mul_of_nonneg_left hbd zero_le_two
    exact h_qm.trans hqm_theta
  have hsigmaPrev_nonneg : ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ adellSigmaPrevSq (q m) m := by
    filter_upwards [hq] with m hqm
    exact adellSigmaPrevSq_nonneg hqm.1.le m
  have hsigma_nonneg : ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ adellSigmaSq (q m) m := by
    filter_upwards [hq] with m hqm
    exact adellSigmaSq_nonneg hqm.1.le m
  have hpow_nonneg : ∀ᶠ m : ℕ in Filter.atTop, 0 ≤ (m : ℝ) ^ α :=
    Filter.Eventually.of_forall fun m ↦ Real.rpow_nonneg (Nat.cast_nonneg m) α
  have h_sqrt_pow :
      (fun m : ℕ ↦ Real.sqrt ((m : ℝ) ^ α)) =ᶠ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (α / 2)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Nat.cast_nonneg m)]
    congr 2; ring
  have hsigmaPrev_theta :
      (fun m : ℕ ↦ adellSigmaPrev (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (α / 2)) := by
    have h0 := isTheta_sqrt_of_nonneg hsigmaPrev_nonneg hpow_nonneg hsigmaPrevSq_theta
    exact ⟨h0.1.congr' EventuallyEq.rfl h_sqrt_pow, h0.2.congr' h_sqrt_pow EventuallyEq.rfl⟩
  have hsigma_theta :
      (fun m : ℕ ↦ adellSigma (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (α / 2)) := by
    have h0 := isTheta_sqrt_of_nonneg hsigma_nonneg hpow_nonneg hsigmaSq_theta
    exact ⟨h0.1.congr' EventuallyEq.rfl h_sqrt_pow, h0.2.congr' h_sqrt_pow EventuallyEq.rfl⟩
  have hev_neg_half :
      (fun m : ℕ ↦ ((m : ℝ) ^ (α / 2))⁻¹) =ᶠ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-α / 2)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [← Real.rpow_neg (Nat.cast_nonneg m)]
    congr 2; ring
  have hev_neg_alpha :
      (fun m : ℕ ↦ ((m : ℝ) ^ α)⁻¹) =ᶠ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-α)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [Real.rpow_neg (Nat.cast_nonneg m)]
  have hinv_sigma_theta :
      (fun m : ℕ ↦ 1 / adellSigma (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (-α / 2)) := by
    have h0 := hsigma_theta.inv
    have h1 : (fun m : ℕ ↦ (adellSigma (q m) m)⁻¹) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α / 2)) :=
      ⟨h0.1.congr' EventuallyEq.rfl hev_neg_half, h0.2.congr' hev_neg_half EventuallyEq.rfl⟩
    simpa only [one_div] using h1
  have hrem1_theta :
      (fun m : ℕ ↦ 1 / (p m * adellSigmaSq (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α)) := by
    have hmul := hp_theta1.mul hsigmaSq_theta
    have hev1 : (fun m : ℕ ↦ (1 : ℝ) * (m : ℝ) ^ α) =ᶠ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ α) :=
      Filter.Eventually.of_forall fun m ↦ one_mul _
    have hden : (fun m : ℕ ↦ p m * adellSigmaSq (q m) m) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ α) :=
      ⟨hmul.1.congr' EventuallyEq.rfl hev1, hmul.2.congr' hev1 EventuallyEq.rfl⟩
    have h0 := hden.inv
    have h1 : (fun m : ℕ ↦ (p m * adellSigmaSq (q m) m)⁻¹) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α)) :=
      ⟨h0.1.congr' EventuallyEq.rfl hev_neg_alpha, h0.2.congr' hev_neg_alpha EventuallyEq.rfl⟩
    simpa only [one_div] using h1
  have hrem2_theta :
      (fun m : ℕ ↦ 1 / (p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α)) := by
    have hmul := (hp_theta1.mul hsigmaPrev_theta).mul hsigma_theta
    have hev_prod :
        (fun m : ℕ ↦ 1 * (m : ℝ) ^ (α / 2) * (m : ℝ) ^ (α / 2)) =ᶠ[Filter.atTop]
          (fun m : ℕ ↦ (m : ℝ) ^ α) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
      rw [one_mul, ← Real.rpow_add hm_pos, add_halves]
    have hden :
        (fun m : ℕ ↦ p m * adellSigmaPrev (q m) m * adellSigma (q m) m) =Θ[Filter.atTop]
          (fun m : ℕ ↦ (m : ℝ) ^ α) :=
      ⟨hmul.1.congr' EventuallyEq.rfl hev_prod, hmul.2.congr' hev_prod EventuallyEq.rfl⟩
    have h0 := hden.inv
    have h1 :
        (fun m : ℕ ↦ (p m * adellSigmaPrev (q m) m * adellSigma (q m) m)⁻¹) =Θ[Filter.atTop]
          (fun m : ℕ ↦ (m : ℝ) ^ (-α)) :=
      ⟨h0.1.congr' EventuallyEq.rfl hev_neg_alpha, h0.2.congr' hev_neg_alpha EventuallyEq.rfl⟩
    simpa only [one_div] using h1
  exact ⟨hp1, hsigmaPrevSq_theta, hsigmaSq_theta, hinv_sigma_theta, hrem1_theta, hrem2_theta⟩

private lemma not_isTheta_rpow_of_lt {α β : ℝ} (h : α < β) :
    ¬ ((fun m : ℕ ↦ (m : ℝ) ^ α) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ β)) := by
  intro hθ
  have h0 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ α / (m : ℝ) ^ β) Filter.atTop (𝓝 0) := by
    have hneg : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-(β - α))) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < β - α)).comp tendsto_natCast_atTop_atTop
    refine hneg.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    rw [← Real.rpow_sub hm_pos]
    congr 2; ring
  obtain ⟨c, hc⟩ := hθ.2.bound
  have hc_pos : 0 < max c 1 := by positivity
  have hge : ∀ᶠ m : ℕ in Filter.atTop, (max c 1)⁻¹ ≤ (m : ℝ) ^ α / (m : ℝ) ^ β := by
    filter_upwards [Filter.eventually_ge_atTop 1, hc] with m hm hcm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have ha_pos : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm_pos _
    have hb_pos : 0 < (m : ℝ) ^ β := Real.rpow_pos_of_pos hm_pos _
    rw [Real.norm_of_nonneg hb_pos.le, Real.norm_of_nonneg ha_pos.le] at hcm
    have hmul : (m : ℝ) ^ β ≤ max c 1 * (m : ℝ) ^ α :=
      hcm.trans (mul_le_mul_of_nonneg_right (le_max_left c 1) ha_pos.le)
    rw [le_div_iff₀ hb_pos, inv_mul_le_iff₀ hc_pos]
    linarith
  have hle : (max c 1)⁻¹ ≤ 0 := ge_of_tendsto h0 hge
  linarith [inv_pos.2 hc_pos]

/-- Boundary counterexample in the intermediate central regime at $q_m = 2 / m^{1 - \alpha}$
($\alpha < 1 / 2$): the orders $\sigma_m^2 \sim m$, $\sigma_{m-1}^2 \sim m$,
$1 / \sigma_m \sim 1 / \sqrt{m}$, $1 / (p_m \sigma_m^2) \sim 1 / m$, and
$1 / (p_m \sigma_{m-1} \sigma_m) \sim 1 / m$ all fail (their true orders are $m^\alpha$,
$m^{-\alpha / 2}$, and $m^{-\alpha}$). -/
theorem case3_low_end_erratum_counterexample {α : ℝ} (hα : α < 1 / 2) :
    let q : ℕ → ℝ := fun m ↦ 2 / (m : ℝ) ^ (1 - α)
    let p : ℕ → ℝ := fun m ↦ 1 - q m
    (∀ᶠ m : ℕ in Filter.atTop, q m ∈ Set.Ioo (0 : ℝ) 1) ∧
      (¬ ((fun m : ℕ ↦ adellSigmaSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)))) ∧
      (¬ ((fun m : ℕ ↦ adellSigmaPrevSq (q m) m) =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ)))) ∧
      (¬ ((fun m : ℕ ↦ 1 / adellSigma (q m) m) =Θ[Filter.atTop]
        (fun m : ℕ ↦ 1 / Real.sqrt (m : ℝ)))) ∧
      (¬ ((fun m : ℕ ↦ 1 / (p m * adellSigmaSq (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)))) ∧
      (¬ ((fun m : ℕ ↦ 1 / (p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)))) := by
  intro q p
  have h1α : 0 < 1 - α := by linarith
  have hq_lim : Filter.Tendsto q Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_rpow_atTop h1α).comp tendsto_natCast_atTop_atTop)
  have hq_mem : ∀ᶠ m : ℕ in Filter.atTop, q m ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1,
      hq_lim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))] with m hm hlt
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    exact ⟨div_pos two_pos (Real.rpow_pos_of_pos hm_pos _), hlt⟩
  have hq_theta : q =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (α - 1)) := by
    have hev : q =ᶠ[Filter.atTop] (fun m : ℕ ↦ (2 : ℝ) * (m : ℝ) ^ (α - 1)) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with m hm
      dsimp only [q]
      rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg (Nat.cast_nonneg m), div_eq_mul_inv]
    have h0 := (isTheta_refl (fun m : ℕ ↦ (m : ℝ) ^ (α - 1)) Filter.atTop).const_mul_left
      (two_ne_zero : (2 : ℝ) ≠ 0)
    exact ⟨h0.1.congr' hev.symm EventuallyEq.rfl, h0.2.congr' EventuallyEq.rfl hev.symm⟩
  have hord := case3_low_end_orders (by linarith) hq_mem hq_theta
  have hm1_eq : (fun m : ℕ ↦ (m : ℝ)) =ᶠ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (1 : ℝ)) := by
    filter_upwards with m; rw [Real.rpow_one]
  have hsqrt_eq : (fun m : ℕ ↦ 1 / Real.sqrt (m : ℝ)) =ᶠ[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-1 / 2 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (Nat.cast_nonneg m)]
    congr 2; ring
  have hinv_eq : (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) =ᶠ[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [one_div, Real.rpow_neg_one]
  refine ⟨hq_mem, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h' := hord.2.2.1.symm.trans h
    exact not_isTheta_rpow_of_lt (by linarith : α < 1)
      ⟨h'.1.congr' EventuallyEq.rfl hm1_eq, h'.2.congr' hm1_eq EventuallyEq.rfl⟩
  · intro h
    have h' := hord.2.1.symm.trans h
    exact not_isTheta_rpow_of_lt (by linarith : α < 1)
      ⟨h'.1.congr' EventuallyEq.rfl hm1_eq, h'.2.congr' hm1_eq EventuallyEq.rfl⟩
  · intro h
    have h' := hord.2.2.2.1.symm.trans h
    exact not_isTheta_rpow_of_lt (by linarith : (-1 / 2 : ℝ) < -α / 2)
      ⟨h'.2.congr' hsqrt_eq EventuallyEq.rfl, h'.1.congr' EventuallyEq.rfl hsqrt_eq⟩
  · intro h
    have h' := hord.2.2.2.2.1.symm.trans h
    exact not_isTheta_rpow_of_lt (by linarith : (-1 : ℝ) < -α)
      ⟨h'.2.congr' hinv_eq EventuallyEq.rfl, h'.1.congr' EventuallyEq.rfl hinv_eq⟩
  · intro h
    have h' := hord.2.2.2.2.2.symm.trans h
    exact not_isTheta_rpow_of_lt (by linarith : (-1 : ℝ) < -α)
      ⟨h'.2.congr' hinv_eq EventuallyEq.rfl, h'.1.congr' EventuallyEq.rfl hinv_eq⟩

/-- Sequence counterexample in the intermediate central regime: for any $0 < \alpha < 1 / 2$,
taking $n_m = m + \lceil m^\alpha \rceil$ and $r_m = 1 / \sqrt{m}$ satisfies every regime
assumption ($r_m > 0$, $r_m \to 0$, $m r_m \to \infty$, and
$m^\alpha \le n_m - m \le m \log(m r_m)$ eventually), yet the saddle-point parameter
$q_m = q(n_m, m)$ satisfies $q_m \sim m^{\alpha - 1}$, so the central-estimate remainder terms
satisfy $1 / (p_m \sigma_m^2) \sim 1 / (p_m \sigma_{m-1} \sigma_m) \sim m^{-\alpha}$ and fail
to have order $1 / m$. -/
theorem case3_n_low_end_erratum_counterexample {α : ℝ} (hα0 : 0 < α) (hα : α < 1 / 2) :
    let r : ℕ → ℝ := fun m ↦ 1 / Real.sqrt (m : ℝ)
    let n : ℕ → ℕ := fun m ↦ m + Nat.ceil ((m : ℝ) ^ α)
    let q : ℕ → ℝ := fun m ↦ adellQParam (n m) m
    let p : ℕ → ℝ := fun m ↦ 1 - q m
    (∀ᶠ m : ℕ in Filter.atTop, 0 < r m) ∧
      Filter.Tendsto r Filter.atTop (𝓝 0) ∧
      Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * r m) Filter.atTop Filter.atTop ∧
      (∀ᶠ m : ℕ in Filter.atTop,
        (m : ℝ) ^ α ≤ (n m : ℝ) - (m : ℝ) ∧
          (n m : ℝ) - (m : ℝ) ≤ (m : ℝ) * Real.log ((m : ℝ) * r m)) ∧
      ((fun m : ℕ ↦ 1 / (p m * adellSigmaSq (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α))) ∧
      (¬ ((fun m : ℕ ↦ 1 / (p m * adellSigmaSq (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)))) ∧
      (¬ ((fun m : ℕ ↦ 1 / (p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =Θ[Filter.atTop]
        (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)))) := by
  intro r n q p
  have hr_pos : ∀ᶠ m : ℕ in Filter.atTop, 0 < r m := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    exact one_div_pos.2 (Real.sqrt_pos.2 (Nat.cast_pos.2 hm))
  have hr0 : Filter.Tendsto r Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have hmr : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * r m) Filter.atTop Filter.atTop := by
    have hsqrt : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (m : ℝ)) Filter.atTop Filter.atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    refine hsqrt.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
    calc
      Real.sqrt (m : ℝ) = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) / Real.sqrt (m : ℝ) :=
        (mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hm_pos).ne').symm
      _ = (m : ℝ) * r m := by rw [hsq]; dsimp only [r]; ring
  have hn_cond : ∀ᶠ m : ℕ in Filter.atTop,
      (m : ℝ) ^ α ≤ (n m : ℝ) - (m : ℝ) ∧
        (n m : ℝ) - (m : ℝ) ≤ (m : ℝ) * Real.log ((m : ℝ) * r m) := by
    have hrpow0 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (α - 1)) Filter.atTop (𝓝 0) := by
      simpa only [Function.comp_def, show -(1 - α) = α - 1 by ring] using
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - α)).comp tendsto_natCast_atTop_atTop
    have hinv0 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ)⁻¹) Filter.atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop (Nat.ceil (Real.exp 6) + 1),
      hrpow0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hinv0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with m hm hmα hm1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hdiff_eq : (n m : ℝ) - (m : ℝ) = (Nat.ceil ((m : ℝ) ^ α) : ℝ) := by
      dsimp only [n]; push_cast; ring
    have hlo : (m : ℝ) ^ α ≤ (n m : ℝ) - (m : ℝ) := by
      rw [hdiff_eq]; exact Nat.le_ceil _
    have hceil_lt : (Nat.ceil ((m : ℝ) ^ α) : ℝ) < (m : ℝ) ^ α + 1 :=
      Nat.ceil_lt_add_one (Real.rpow_nonneg hm_pos.le α)
    have hm_gt_exp : Real.exp 6 < (m : ℝ) := by
      have h1 : (Nat.ceil (Real.exp 6) : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hm
      linarith [Nat.le_ceil (Real.exp 6)]
    have hlog_ge : 6 < Real.log (m : ℝ) := by
      simpa only [Real.log_exp] using Real.log_lt_log (Real.exp_pos 6) hm_gt_exp
    have hmr_eq : (m : ℝ) * r m = Real.sqrt (m : ℝ) := by
      have hsq : Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ) = (m : ℝ) := Real.mul_self_sqrt hm_pos.le
      calc
        (m : ℝ) * r m = (Real.sqrt (m : ℝ) * Real.sqrt (m : ℝ)) / Real.sqrt (m : ℝ) := by
          rw [hsq]; dsimp only [r]; ring
        _ = Real.sqrt (m : ℝ) := mul_div_cancel_right₀ _ (Real.sqrt_pos.2 hm_pos).ne'
    have hlog_mr : Real.log ((m : ℝ) * r m) = Real.log (m : ℝ) / 2 := by
      rw [hmr_eq, Real.log_sqrt hm_pos.le]
    have hm_le_mul : (m : ℝ) ^ α ≤ (m : ℝ) / 2 := by
      have hmul : (m : ℝ) ^ (α - 1) * (m : ℝ) < (1 / 2 : ℝ) * (m : ℝ) :=
        mul_lt_mul_of_pos_right hmα hm_pos
      have heq : (m : ℝ) ^ (α - 1) * (m : ℝ) = (m : ℝ) ^ α := by
        conv_rhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hm_pos, Real.rpow_one]
      linarith
    have h1_le_mul : 1 ≤ (m : ℝ) / 2 := by
      have := mul_lt_mul_of_pos_right hm1 hm_pos
      rw [inv_mul_cancel₀ hm_pos.ne'] at this
      linarith
    have h_hi : (n m : ℝ) - (m : ℝ) ≤ (m : ℝ) * Real.log ((m : ℝ) * r m) := by
      rw [hdiff_eq, hlog_mr]
      nlinarith
    exact ⟨hlo, h_hi⟩
  have hpb := case3_p_bounds hα0 (by linarith) hr_pos hr0 hmr hn_cond
  have hmn : ∀ᶠ m : ℕ in Filter.atTop, m < n m := by
    filter_upwards [Filter.eventually_ge_atTop 1, hn_cond] with m hm hnm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hpow_pos : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm_pos α
    exact_mod_cast show (m : ℝ) < (n m : ℝ) by linarith [hnm.1]
  have hq_mem : ∀ᶠ m : ℕ in Filter.atTop, q m ∈ Set.Ioo (0 : ℝ) 1 := by
    filter_upwards [Filter.eventually_ge_atTop 1, hmn] with m hm hm_lt
    exact adellQParam_mem_Ioo hm hm_lt
  have hq_ub : ∀ᶠ m : ℕ in Filter.atTop, q m < 4 / (m : ℝ) ^ (1 - α) := by
    let qHi : ℕ → ℝ := fun m ↦ 4 / (m : ℝ) ^ (1 - α)
    have h1α : 0 < 1 - α := by linarith
    have hqHi0 : Filter.Tendsto qHi Filter.atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        ((tendsto_rpow_atTop h1α).comp tendsto_natCast_atTop_atTop)
    have hmα0 : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) ^ (-α)) Filter.atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop hα0).comp tendsto_natCast_atTop_atTop
    filter_upwards [Filter.eventually_ge_atTop 10, hn_cond,
      hqHi0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)),
      hmα0.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10))]
      with m hm hnm hq_lt hma
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hm_lt_n : m < n m := by
      have hpow_pos : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm_pos α
      exact_mod_cast show (m : ℝ) < (n m : ℝ) by linarith [hnm.1]
    have hq_mem_m : q m ∈ Set.Ioo (0 : ℝ) 1 := adellQParam_mem_Ioo (by omega) hm_lt_n
    have hqHi_pos : 0 < qHi m := div_pos (by norm_num) (Real.rpow_pos_of_pos hm_pos _)
    have hqHi_mem : qHi m ∈ Set.Ioo (0 : ℝ) 1 := ⟨hqHi_pos, by linarith⟩
    have hm_inv_lt : (m : ℝ)⁻¹ < (1 / 10 : ℝ) * (m : ℝ) ^ (α - 1) := by
      rw [← Real.rpow_neg_one]
      have hstep : (m : ℝ) ^ (-1 : ℝ) = (m : ℝ) ^ (-α) * (m : ℝ) ^ (α - 1) := by
        rw [← Real.rpow_add hm_pos]; congr 2; ring
      rw [hstep]
      exact mul_lt_mul_of_pos_right hma (Real.rpow_pos_of_pos hm_pos _)
    have hn_div_le : (n m : ℝ) / (m : ℝ) < 1 + (11 / 10 : ℝ) * (m : ℝ) ^ (α - 1) := by
      have hdiff_eq : (n m : ℝ) - (m : ℝ) = (Nat.ceil ((m : ℝ) ^ α) : ℝ) := by
        dsimp only [n]; push_cast; ring
      have hceil_lt : (Nat.ceil ((m : ℝ) ^ α) : ℝ) < (m : ℝ) ^ α + 1 :=
        Nat.ceil_lt_add_one (Real.rpow_nonneg hm_pos.le α)
      have h1 : (n m : ℝ) / (m : ℝ) = 1 + ((n m : ℝ) - (m : ℝ)) / (m : ℝ) := by
        field_simp [hm_pos.ne']; ring
      have hpow_div : (m : ℝ) ^ α / (m : ℝ) = (m : ℝ) ^ (α - 1) := by
        conv_lhs => rw [show α = (α - 1) + 1 by ring, Real.rpow_add hm_pos, Real.rpow_one]
        field_simp [hm_pos.ne']
      rw [h1, hdiff_eq]
      have h2 : (Nat.ceil ((m : ℝ) ^ α) : ℝ) / (m : ℝ) < (m : ℝ) ^ (α - 1) + (m : ℝ)⁻¹ := by
        calc
          (Nat.ceil ((m : ℝ) ^ α) : ℝ) / (m : ℝ) < ((m : ℝ) ^ α + 1) / (m : ℝ) :=
            div_lt_div_of_pos_right hceil_lt hm_pos
          _ = (m : ℝ) ^ α / (m : ℝ) + 1 / (m : ℝ) := add_div _ _ _
          _ = (m : ℝ) ^ (α - 1) + (m : ℝ)⁻¹ := by rw [hpow_div, one_div]
      linarith
    have hlow_gt : 1 + (11 / 10 : ℝ) * (m : ℝ) ^ (α - 1) <
        1 / ((m : ℝ) * (1 - qHi m)) -
          (1 / qHi m) * Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) := by
      let u : ℝ := qHi m * ((m : ℝ) - 1) / (m : ℝ)
      have hm_ge10 : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hc_le : ((m : ℝ) - 1) / (m : ℝ) ≤ 1 := (div_le_one hm_pos).2 (by linarith)
      have hu_pos : 0 < u := by
        dsimp only [u]; exact div_pos (mul_pos hqHi_pos (by linarith)) hm_pos
      have hu_lt : u < 1 := by
        dsimp only [u]
        calc
          qHi m * ((m : ℝ) - 1) / (m : ℝ) = qHi m * (((m : ℝ) - 1) / (m : ℝ)) := by ring
          _ ≤ qHi m * 1 := mul_le_mul_of_nonneg_left hc_le hqHi_pos.le
          _ < 1 := by linarith
      have hquad := quad_le_neg_log_one_sub hu_pos.le hu_lt
      have hscale :
          -(1 / qHi m) * Real.log (1 - u) =
            (((m : ℝ) - 1) / (m : ℝ)) * (-(1 / u) * Real.log (1 - u)) := by
        dsimp only [u]; field_simp [hqHi_pos.ne', hm_pos.ne', (show (m : ℝ) - 1 ≠ 0 by linarith)]
      have hlog_ge : 1 + u / 2 ≤ -(1 / u) * Real.log (1 - u) := by
        have h1 := div_le_div_of_nonneg_right hquad hu_pos.le
        have heq1 : (u + u ^ 2 / 2) / u = 1 + u / 2 := by field_simp [hu_pos.ne']
        have heq2 : -Real.log (1 - u) / u = -(1 / u) * Real.log (1 - u) := by ring
        linarith
      have hqHi_eq : qHi m = 4 * (m : ℝ) ^ (α - 1) := by
        dsimp only [qHi]
        rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
      have hterm2 : 1 - (m : ℝ)⁻¹ + (81 / 50 : ℝ) * (m : ℝ) ^ (α - 1) ≤
          -(1 / qHi m) * Real.log (1 - u) := by
        rw [hscale]
        have hmul := mul_le_mul_of_nonneg_left hlog_ge
          (div_nonneg (by linarith) hm_pos.le : 0 ≤ ((m : ℝ) - 1) / (m : ℝ))
        have hsub : ((m : ℝ) - 1) / (m : ℝ) * (1 + u / 2) =
            1 - (m : ℝ)⁻¹ + (((m : ℝ) - 1) / (m : ℝ)) ^ 2 * (qHi m / 2) := by
          dsimp only [u]; field_simp [hm_pos.ne']
        have hc_ge : (9 / 10 : ℝ) ≤ ((m : ℝ) - 1) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]; linarith
        have hsq_ge : (81 / 100 : ℝ) ≤ (((m : ℝ) - 1) / (m : ℝ)) ^ 2 := by nlinarith
        have h_extra : (81 / 50 : ℝ) * (m : ℝ) ^ (α - 1) ≤
            (((m : ℝ) - 1) / (m : ℝ)) ^ 2 * (qHi m / 2) := by
          rw [hqHi_eq]
          nlinarith [Real.rpow_pos_of_pos hm_pos (α - 1)]
        linarith
      have hinv_pos : 0 < 1 / ((m : ℝ) * (1 - qHi m)) :=
        div_pos one_pos (mul_pos hm_pos (sub_pos.2 hqHi_mem.2))
      dsimp only [u] at hterm2
      linarith
    have h9 := (lemma9_mean_bounds_adellQParam (m := m) (n := n m) (by omega) hm_lt_n).1
    have hlt_lower : 1 / ((m : ℝ) * (1 - q m)) -
        (1 / q m) * Real.log (1 - q m * ((m : ℝ) - 1) / (m : ℝ)) <
        1 / ((m : ℝ) * (1 - qHi m)) -
          (1 / qHi m) * Real.log (1 - qHi m * ((m : ℝ) - 1) / (m : ℝ)) := by
      dsimp only [q] at h9 ⊢
      linarith
    by_contra hle
    push Not at hle
    change qHi m ≤ q m at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · rw [heq] at hlt_lower; exact lt_irrefl _ hlt_lower
    · exact absurd hlt_lower (not_lt_of_gt
        (strictMonoOn_adellMean_lower (by omega) hqHi_mem hq_mem_m hlt))
  have hq_O : q =O[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (α - 1)) := by
    refine IsBigO.of_bound 4 ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hq_mem, hq_ub] with m hm hqm hub
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    rw [Real.norm_of_nonneg hqm.1.le, Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _)]
    have heq : 4 * (m : ℝ) ^ (α - 1) = 4 / (m : ℝ) ^ (1 - α) := by
      rw [show α - 1 = -(1 - α) by ring, Real.rpow_neg hm_pos.le, div_eq_mul_inv]
    linarith
  have hq_theta : q =Θ[Filter.atTop] (fun m : ℕ ↦ (m : ℝ) ^ (α - 1)) := ⟨hq_O, hpb.2.2.2⟩
  have hord := case3_low_end_orders (by linarith) hq_mem hq_theta
  have hinv_eq : (fun m : ℕ ↦ (1 : ℝ) / (m : ℝ)) =ᶠ[Filter.atTop]
      (fun m : ℕ ↦ (m : ℝ) ^ (-1 : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    rw [one_div, Real.rpow_neg_one]
  refine ⟨hr_pos, hr0, hmr, hn_cond, hord.2.2.2.2.1, ?_, ?_⟩
  · intro h
    have h' := hord.2.2.2.2.1.symm.trans h
    exact not_isTheta_rpow_of_lt (by linarith : (-1 : ℝ) < -α)
      ⟨h'.2.congr' hinv_eq EventuallyEq.rfl, h'.1.congr' EventuallyEq.rfl hinv_eq⟩
  · intro h
    have h' := hord.2.2.2.2.2.symm.trans h
    exact not_isTheta_rpow_of_lt (by linarith : (-1 : ℝ) < -α)
      ⟨h'.2.congr' hinv_eq EventuallyEq.rfl, h'.1.congr' EventuallyEq.rfl hinv_eq⟩

private lemma mul_neg_log_div_one_sub_le_log_two {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1 / 2) :
    (t / (1 - t)) * (-Real.log t) ≤ Real.log 2 := by
  let g : ℝ → ℝ := fun x ↦ (x / (1 - x)) * (-Real.log x)
  have hderiv : ∀ x ∈ Set.Icc t (1 / 2),
      HasDerivAt g ((-Real.log x - (1 - x)) / (1 - x) ^ 2) x := fun x hx ↦ by
    have hx_pos : 0 < x := ht0.trans_le hx.1
    have h1x_pos : 0 < 1 - x := by linarith [hx.2]
    have hd1 : HasDerivAt (fun u : ℝ ↦ u / (1 - u)) (1 / (1 - x) ^ 2) x := by
      have hlin : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      have hq := (hasDerivAt_id x).div hlin h1x_pos.ne'
      refine hq.congr_deriv ?_
      change (1 * (1 - x) - x * -1) / (1 - x) ^ 2 = 1 / (1 - x) ^ 2
      field_simp [h1x_pos.ne']
      ring
    have hd2 : HasDerivAt (fun u : ℝ ↦ -Real.log u) (-x⁻¹) x :=
      (Real.hasDerivAt_log hx_pos.ne').neg
    refine (hd1.mul hd2).congr_deriv ?_
    field_simp [hx_pos.ne', h1x_pos.ne']
    ring
  have hmono : MonotoneOn g (Set.Icc t (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc t (1 / 2)) ?_ ?_ ?_
    · refine ContinuousOn.mul ?_ ?_
      · exact ContinuousOn.div continuousOn_id (continuousOn_const.sub continuousOn_id)
          fun x hx ↦ by linarith [hx.2]
      · exact ContinuousOn.neg (continuousOn_id.log fun x hx ↦ (ht0.trans_le hx.1).ne')
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x (Set.Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x (Set.Ioo_subset_Icc_self hx)).deriv]
      have hx_pos : 0 < x := ht0.trans_le (Set.Ioo_subset_Icc_self hx).1
      have hx_lt1 : x < 1 := lt_of_le_of_lt (Set.Ioo_subset_Icc_self hx).2 (by norm_num)
      have hlog := Real.log_lt_sub_one_of_pos hx_pos hx_lt1.ne
      exact div_nonneg (by linarith) (sq_nonneg _)
  have hle := hmono ⟨le_rfl, ht1⟩ ⟨ht1, le_rfl⟩ ht1
  have hg_half : g (1 / 2) = Real.log 2 := by
    dsimp only [g]
    rw [show (1 / 2 : ℝ) / (1 - 1 / 2 : ℝ) = 1 by norm_num, one_mul, one_div, Real.log_inv,
      neg_neg]
  exact hle.trans_eq hg_half

private lemma log_two_lt_three_fourths : Real.log 2 < 3 / 4 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have hexp := Real.sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 4
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_zero] at hexp
  norm_num at hexp
  linarith

/-- Sharp global remainder bound in the intermediate central regime: across the entire range
$m^\alpha \le n_m - m \le m \log(m r_m)$ ($0 < \alpha < 1$, $r_m > 0$, $r_m \to 0$,
$m r_m \to \infty$), the central-estimate remainder terms and full central error bound are
$O(m^{-\alpha})$. -/
theorem case3_remainder_isBigO {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {r : ℕ → ℝ}
    (hr_pos : ∀ᶠ m : ℕ in Filter.atTop, 0 < r m) (hr0 : Filter.Tendsto r Filter.atTop (𝓝 0))
    (hmr : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * r m) Filter.atTop Filter.atTop)
    {n : ℕ → ℕ}
    (hn : ∀ᶠ m : ℕ in Filter.atTop,
      (m : ℝ) ^ α ≤ (n m : ℝ) - (m : ℝ) ∧
        (n m : ℝ) - (m : ℝ) ≤ (m : ℝ) * Real.log ((m : ℝ) * r m)) :
    let q : ℕ → ℝ := fun m ↦ adellQParam (n m) m
    let p : ℕ → ℝ := fun m ↦ 1 - q m
    ((fun m : ℕ ↦ 1 / (p m * adellSigmaSq (q m) m)) =O[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α))) ∧
      ((fun m : ℕ ↦ 1 / (p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =O[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α))) ∧
      ((fun m : ℕ ↦
          (2 + 9 * Real.sqrt (2 * Real.pi)) / (2 * Real.pi * p m * adellSigmaSq (q m) m) +
            6 * Real.sqrt 2 /
              (Real.pi * p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =O[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α))) := by
  intro q p
  have hpb := case3_p_bounds hα0 hα1 hr_pos hr0 hmr hn
  have hmn : ∀ᶠ m : ℕ in Filter.atTop, m < n m := by
    filter_upwards [Filter.eventually_ge_atTop 1, hn] with m hm hnm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hpow_pos : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hm_pos α
    exact_mod_cast show (m : ℝ) < (n m : ℝ) by linarith [hnm.1]
  have hmp_top : Filter.Tendsto (fun m : ℕ ↦ (m : ℝ) * p m) Filter.atTop Filter.atTop := by
    have hinv_r : Filter.Tendsto (fun m : ℕ ↦ Real.exp (-2) / r m) Filter.atTop Filter.atTop := by
      have h0 : Filter.Tendsto r Filter.atTop (𝓝[>] 0) :=
        tendsto_nhdsWithin_iff.2 ⟨hr0, hr_pos⟩
      have h_inv := tendsto_inv_nhdsGT_zero.comp h0
      simpa only [Function.comp_def, div_eq_mul_inv] using h_inv.const_mul_atTop (Real.exp_pos _)
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hinv_r
    filter_upwards [Filter.eventually_ge_atTop 1, hr_pos, hpb.1] with m hm hrm hlo
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have h1 : Real.exp (-2) / r m = (m : ℝ) * (Real.exp (-2) / ((m : ℝ) * r m)) := by
      field_simp [hm_pos.ne', hrm.ne']
    rw [h1]
    exact mul_le_mul_of_nonneg_left hlo hm_pos.le
  have h_lower_prod :
      ∀ᶠ m : ℕ in Filter.atTop, (3 / 20 : ℝ) * (m : ℝ) ^ α ≤ p m * adellSigmaPrevSq (q m) m := by
    filter_upwards [Filter.eventually_ge_atTop 20, hmn, hpb.2.1, hmp_top.eventually_ge_atTop 19]
      with m hm hm_lt hphi hmp
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hq_mem : q m ∈ Set.Ioo (0 : ℝ) 1 := adellQParam_mem_Ioo (by omega) hm_lt
    have hp_pos : 0 < p m := sub_pos.2 hq_mem.2
    by_cases hp_half : 1 / 2 ≤ p m
    · have hq_lo : (3 / 2 : ℝ) / (m : ℝ) ^ (1 - α) ≤ q m := by
        change p m ≤ 1 - (3 / 2 : ℝ) / (m : ℝ) ^ (1 - α) at hphi
        dsimp only [p] at hphi; linarith
      have hm1_nat : 1 ≤ m := by omega
      have h_sig := (adellSigmaPrevSq_bounds_of_Ioo hq_mem hm1_nat).1
      have hm20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hm_sub : (m : ℝ) / 4 ≤ ((m : ℝ) - 1) / 2 := by linarith
      have h1 : (3 / 8 : ℝ) * (m : ℝ) ^ α ≤ adellSigmaPrevSq (q m) m := by
        have hpow_eq : (m : ℝ) ^ α = ((m : ℝ) ^ (1 - α))⁻¹ * (m : ℝ) := by
          calc
            (m : ℝ) ^ α = (m : ℝ) ^ (-(1 - α) + 1) := by congr 1; ring
            _ = (m : ℝ) ^ (-(1 - α)) * (m : ℝ) := by rw [Real.rpow_add hm_pos, Real.rpow_one]
            _ = ((m : ℝ) ^ (1 - α))⁻¹ * (m : ℝ) := by rw [Real.rpow_neg hm_pos.le]
        calc
          (3 / 8 : ℝ) * (m : ℝ) ^ α
              = ((3 / 2 : ℝ) / (m : ℝ) ^ (1 - α)) * ((m : ℝ) / 4) := by
                rw [hpow_eq, div_eq_mul_inv]; ring
          _ ≤ q m * (((m : ℝ) - 1) / 2) := mul_le_mul hq_lo hm_sub (by positivity) hq_mem.1.le
          _ ≤ adellSigmaPrevSq (q m) m := h_sig
      have h2 : (3 / 16 : ℝ) * (m : ℝ) ^ α ≤ p m * adellSigmaPrevSq (q m) m := by
        calc
          (3 / 16 : ℝ) * (m : ℝ) ^ α = (1 / 2 : ℝ) * ((3 / 8 : ℝ) * (m : ℝ) ^ α) := by ring
          _ ≤ p m * adellSigmaPrevSq (q m) m :=
            mul_le_mul hp_half h1 (by positivity) hp_pos.le
      linarith [Real.rpow_pos_of_pos hm_pos α]
    · push Not at hp_half
      have h9 := (lemma9_sigmaPrevSq_bounds (m := m) (by omega) hq_mem).1
      have hm20 : (20 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have h_lead : (361 / 400 : ℝ) * (m : ℝ) ≤
          p m * ((m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p m + q m)) := by
        have hq_le1 : q m ≤ 1 := hq_mem.2.le
        have hden_pos : 0 < (m : ℝ) * p m + q m := by
          exact add_pos (mul_pos hm_pos hp_pos) hq_mem.1
        have h1 : (19 / 20 : ℝ) * (m : ℝ) ≤ (m : ℝ) - 1 := by linarith
        have h2 : (19 / 20 : ℝ) * ((m : ℝ) * p m + q m) ≤ (m : ℝ) * p m := by nlinarith
        rw [show p m * ((m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p m + q m)) =
            ((m : ℝ) - 1) * ((m : ℝ) * p m) / ((m : ℝ) * p m + q m) by ring,
          le_div_iff₀ hden_pos]
        calc
          (361 / 400 : ℝ) * (m : ℝ) * ((m : ℝ) * p m + q m)
              = ((19 / 20 : ℝ) * (m : ℝ)) * ((19 / 20 : ℝ) * ((m : ℝ) * p m + q m)) := by ring
          _ ≤ ((m : ℝ) - 1) * ((m : ℝ) * p m) :=
            mul_le_mul h1 h2 (mul_nonneg (by norm_num) hden_pos.le) (by linarith)
      have h_log_bd : -(3 / 4 : ℝ) * (m : ℝ) ≤
          p m * (((m : ℝ) / q m) * Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ))) := by
        have harg_ge : p m ≤ (((m : ℝ) - 1) * p m + 1) / (m : ℝ) := by
          rw [le_div_iff₀ hm_pos]
          have : p m < 1 := by dsimp only [p]; linarith [hq_mem.1]
          linarith
        have hlog_ge : Real.log (p m) ≤ Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ)) :=
          Real.log_le_log hp_pos harg_ge
        have h_mul := mul_neg_log_div_one_sub_le_log_two hp_pos hp_half.le
        have hlog2 := log_two_lt_three_fourths
        have heq_q : 1 - p m = q m := by dsimp only [p]; ring
        rw [heq_q] at h_mul
        have h_neg : (p m / q m) * (-Real.log (p m)) ≤ 3 / 4 := h_mul.trans hlog2.le
        have h_m_neg : -(3 / 4 : ℝ) * (m : ℝ) ≤ (m : ℝ) * ((p m / q m) * Real.log (p m)) := by
          nlinarith
        have h_step : (m : ℝ) * ((p m / q m) * Real.log (p m)) ≤
            p m * (((m : ℝ) / q m) * Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ))) := by
          have hnonneg : 0 ≤ (m : ℝ) * (p m / q m) :=
            mul_nonneg hm_pos.le (div_nonneg hp_pos.le hq_mem.1.le)
          calc
            (m : ℝ) * ((p m / q m) * Real.log (p m))
                = ((m : ℝ) * (p m / q m)) * Real.log (p m) := by ring
            _ ≤ ((m : ℝ) * (p m / q m)) * Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ)) :=
              mul_le_mul_of_nonneg_left hlog_ge hnonneg
            _ = p m * (((m : ℝ) / q m) * Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ))) := by ring
        exact h_m_neg.trans h_step
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by linarith
      have hpow_le : (m : ℝ) ^ α ≤ (m : ℝ) := by
        calc
          (m : ℝ) ^ α ≤ (m : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 hα1.le
          _ = (m : ℝ) := Real.rpow_one _
      have hpm_mul : p m * ((m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p m + q m) +
          ((m : ℝ) / q m) * Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ))) ≤
          p m * adellSigmaPrevSq (q m) m := by
        have h9' : (m : ℝ) * ((m : ℝ) - 1) / ((m : ℝ) * p m + q m) +
            ((m : ℝ) / q m) * Real.log ((((m : ℝ) - 1) * p m + 1) / (m : ℝ)) ≤
            adellSigmaPrevSq (q m) m := by
          dsimp only [p] at h9 ⊢
          exact h9
        exact mul_le_mul_of_nonneg_left h9' hp_pos.le
      rw [mul_add] at hpm_mul
      nlinarith
  have ho1 :
      (fun m : ℕ ↦ 1 / (p m * adellSigmaSq (q m) m)) =O[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α)) := by
    refine IsBigO.of_bound (20 / 3 : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 1, hmn, h_lower_prod] with m hm hm_lt hlo
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
    have hq_mem : q m ∈ Set.Ioo (0 : ℝ) 1 := adellQParam_mem_Ioo hm hm_lt
    have hp_pos : 0 < p m := sub_pos.2 hq_mem.2
    have hsig_le : adellSigmaPrevSq (q m) m ≤ adellSigmaSq (q m) m := by
      rw [adellSigmaSq_eq_add hm]
      linarith [div_nonneg hq_mem.1.le (sq_nonneg (1 - q m))]
    have hprod_ge : (3 / 20 : ℝ) * (m : ℝ) ^ α ≤ p m * adellSigmaSq (q m) m :=
      hlo.trans (mul_le_mul_of_nonneg_left hsig_le hp_pos.le)
    have hprod_pos : 0 < p m * adellSigmaSq (q m) m := by
      have : 0 < (3 / 20 : ℝ) * (m : ℝ) ^ α := by positivity
      linarith
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one hprod_pos.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _), Real.rpow_neg hm_pos.le, one_div,
      show (20 / 3 : ℝ) * ((m : ℝ) ^ α)⁻¹ = (20 / 3 : ℝ) / (m : ℝ) ^ α from
        (div_eq_mul_inv _ _).symm,
      le_div_iff₀ (Real.rpow_pos_of_pos hm_pos α), inv_mul_le_iff₀ hprod_pos]
    nlinarith
  have ho2 :
      (fun m : ℕ ↦ 1 / (p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =O[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α)) := by
    refine IsBigO.of_bound (20 / 3 : ℝ) ?_
    filter_upwards [Filter.eventually_ge_atTop 2, hmn, h_lower_prod] with m hm hm_lt hlo
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hq_mem : q m ∈ Set.Ioo (0 : ℝ) 1 := adellQParam_mem_Ioo (by omega) hm_lt
    have hp_pos : 0 < p m := sub_pos.2 hq_mem.2
    have hsig_le : adellSigmaPrevSq (q m) m ≤ adellSigmaSq (q m) m := by
      rw [adellSigmaSq_eq_add (by omega)]
      linarith [div_nonneg hq_mem.1.le (sq_nonneg (1 - q m))]
    have hsqrt_le : adellSigmaPrev (q m) m ≤ adellSigma (q m) m := Real.sqrt_le_sqrt hsig_le
    have hprev_nonneg : 0 ≤ adellSigmaPrev (q m) m := Real.sqrt_nonneg _
    have hsq_eq : adellSigmaPrev (q m) m * adellSigmaPrev (q m) m = adellSigmaPrevSq (q m) m :=
      Real.mul_self_sqrt (adellSigmaPrevSq_nonneg hq_mem.1.le m)
    have hprod_ge : (3 / 20 : ℝ) * (m : ℝ) ^ α ≤
        p m * adellSigmaPrev (q m) m * adellSigma (q m) m := by
      calc
        (3 / 20 : ℝ) * (m : ℝ) ^ α ≤ p m * adellSigmaPrevSq (q m) m := hlo
        _ = p m * adellSigmaPrev (q m) m * adellSigmaPrev (q m) m := by
          rw [mul_assoc, hsq_eq]
        _ ≤ p m * adellSigmaPrev (q m) m * adellSigma (q m) m :=
          mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hp_pos.le hprev_nonneg)
    have hprod_pos : 0 < p m * adellSigmaPrev (q m) m * adellSigma (q m) m := by
      have : 0 < (3 / 20 : ℝ) * (m : ℝ) ^ α := by positivity
      linarith
    rw [Real.norm_of_nonneg (div_nonneg zero_le_one hprod_pos.le),
      Real.norm_of_nonneg (Real.rpow_nonneg hm_pos.le _), Real.rpow_neg hm_pos.le, one_div,
      show (20 / 3 : ℝ) * ((m : ℝ) ^ α)⁻¹ = (20 / 3 : ℝ) / (m : ℝ) ^ α from
        (div_eq_mul_inv _ _).symm,
      le_div_iff₀ (Real.rpow_pos_of_pos hm_pos α), inv_mul_le_iff₀ hprod_pos]
    nlinarith
  have ho_full :
      (fun m : ℕ ↦
        (2 + 9 * Real.sqrt (2 * Real.pi)) / (2 * Real.pi * p m * adellSigmaSq (q m) m) +
          6 * Real.sqrt 2 /
            (Real.pi * p m * adellSigmaPrev (q m) m * adellSigma (q m) m)) =O[Filter.atTop]
        (fun m : ℕ ↦ (m : ℝ) ^ (-α)) := by
    have ht1 := ho1.const_mul_left ((2 + 9 * Real.sqrt (2 * Real.pi)) / (2 * Real.pi))
    have ht2 := ho2.const_mul_left (6 * Real.sqrt 2 / Real.pi)
    refine (ht1.add ht2).congr' (EventuallyEq.of_eq ?_) EventuallyEq.rfl
    ext m
    simp only [div_eq_mul_inv, one_mul, mul_inv]
    ring
  exact ⟨ho1, ho2, ho_full⟩

end Case3LowEnd

end

end Papers.arxiv_2407_08246
