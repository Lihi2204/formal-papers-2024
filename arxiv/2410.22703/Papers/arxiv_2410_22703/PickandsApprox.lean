module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cirkovic, Tiandong Wang, Daren B. H.
   Cline, "On tail inference in scale-free inhomogeneous random graphs", arXiv:2410.22703,
   https://arxiv.org/abs/2410.22703. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_22703.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Papers.arxiv_2410_22703.HillApprox
import Papers.arxiv_2410_22703.OrderAlignment
import Papers.arxiv_2410_22703.RenyiOrderStats
import Papers.arxiv_2410_22703.WeightHillCLT
import Papers.arxiv_2410_22703.WeightSpacings
import TauCeti.Probability.Quantile

/-!
# Degree-Based Pickands Estimator Approximation

Formalizes the Pickands case of Lemma 13 (`\label{lem:hill_approx}`, Section 6.6) from
Cirkovic, Wang, and Cline (*"On tail inference in scale-free inhomogeneous random graphs"*,
`arXiv:2410.22703`): under regular variation (`\eqref{eq:rv}`), lower quantile spacing
(`\eqref{eq:Ulower}`), `k(n) → ∞`, and `k(n) (log n)^α / n^{1/(4α + 1)} → 0`, the degree-based
Pickands estimator satisfies `√(k(n)) |γ̂^{Pick}_D(n) - γ̂^{Pick}_W(n)| →p 0`.

## Main declarations

* `Papers.«arxiv-2410.22703».lem_pickands_approx_norrosReittu`,
  `Papers.«arxiv-2410.22703».lem_pickands_approx_chungLu`: Lemma 13 (`\label{lem:hill_approx}`) for
  the Pickands estimator under the ordered Norros-Reittu and Chung-Lu models.

## Source correspondence

Corresponds to `InhomogeneousMRV2.tex` (`arXiv:2410.22703`,
Section 6.6 `\label{sec:tail_approx}`, `\label{lem:hill_approx}`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2410_22703

section PickandsApproxHelpers

private lemma pickandsEstimatorSeq_eq_ite (n k : ℕ) (x : Fin n → ℝ) :
    pickandsEstimatorSeq n k x =
      if hk : 0 < k ∧ 4 * k ≤ n then
        (Real.log 2)⁻¹ * Real.log
          ((decreasingOrderStat n x ⟨k - 1, by omega⟩ -
              decreasingOrderStat n x ⟨2 * k - 1, by omega⟩) /
            (decreasingOrderStat n x ⟨2 * k - 1, by omega⟩ -
              decreasingOrderStat n x ⟨4 * k - 1, by omega⟩))
      else 0 := rfl

private lemma abs_log_div_le_pick {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    |Real.log (x / y)| ≤ |x - y| / min x y := by
  rcases le_total y x with hxy | hxy
  · rw [abs_of_nonneg (Real.log_nonneg ((one_le_div hy).mpr hxy)),
      abs_of_nonneg (sub_nonneg.mpr hxy), min_eq_right hxy]
    exact (Real.log_le_sub_one_of_pos (div_pos hx hy)).trans_eq (by field_simp [hy.ne'])
  · rw [← neg_neg (Real.log (x / y)), abs_neg, ← Real.log_inv, inv_div,
      abs_of_nonneg (Real.log_nonneg ((one_le_div hx).mpr hxy)),
      abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr hxy), min_eq_left hxy]
    exact (Real.log_le_sub_one_of_pos (div_pos hy hx)).trans_eq (by field_simp [hx.ne'])

private lemma tendsto_prob_ordstat_ratio_le_two {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {α : ℝ} (hrv : HasRegularlyVaryingTailQuantile μ α)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ μ).real
      {w | ∀ h : 0 < k n ∧ 4 * k n ≤ n, ¬ (
        decreasingOrderStat n w ⟨k n - 1, by omega⟩ ≤
          (2 : ℝ) ^ (α⁻¹ + 1) * decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩ ∧
        decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩ ≤
          (2 : ℝ) ^ (α⁻¹ + 1) * decreasingOrderStat n w ⟨4 * k n - 1, by omega⟩)})
      atTop (𝓝 0) := by
  have hk2_top : Tendsto (fun n ↦ 2 * k n) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hk_top b; ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
  have hk4_top : Tendsto (fun n ↦ 4 * k n) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hk_top b; ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
  have h2kn_zero : Tendsto (fun n : ℕ ↦ ((2 * k n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_mul, mul_div_assoc'] using hkn_zero.const_mul 2
  have h4kn_zero : Tendsto (fun n : ℕ ↦ ((4 * k n : ℕ) : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    simpa [Nat.cast_mul, mul_div_assoc'] using hkn_zero.const_mul 4
  have h4k_lt : ∀ᶠ n in atTop, 4 * k n < n :=
    eventually_mul_le_of_div_tendsto_zero (by norm_num : 0 < 5) hkn_zero |>.and
      (hk_top.eventually_ge_atTop 1) |>.mono fun _ ⟨h5, hk1⟩ ↦ by omega
  have hp1 := tendsto_prob_decreasingOrderStat_div_tailQuantile_one hcont hrv
    ((hk_top.eventually_ge_atTop 1).and h4k_lt |>.mono fun _ ⟨h1, h4⟩ ↦ ⟨h1, by omega⟩)
    hk_top hkn_zero (by norm_num : (0 : ℝ) < 1 / 4)
  have hp2 := tendsto_prob_decreasingOrderStat_div_tailQuantile_one hcont hrv
    ((hk_top.eventually_ge_atTop 1).and h4k_lt |>.mono fun _ ⟨h1, h4⟩ ↦ ⟨by omega, by omega⟩)
    hk2_top h2kn_zero (by norm_num : (0 : ℝ) < 1 / 4)
  have hp4 := tendsto_prob_decreasingOrderStat_div_tailQuantile_one hcont hrv
    ((hk_top.eventually_ge_atTop 1).and h4k_lt |>.mono fun _ ⟨h1, h4⟩ ↦ ⟨by omega, h4⟩)
    hk4_top h4kn_zero (by norm_num : (0 : ℝ) < 1 / 4)
  have htn_top := tendsto_div_atTop_of_div_tendsto_zero hk_top hkn_zero
  have ht2_top := tendsto_div_atTop_of_div_tendsto_zero hk2_top h2kn_zero
  have ht4_top := tendsto_div_atTop_of_div_tendsto_zero hk4_top h4kn_zero
  have hU2_lim : Tendsto (fun n : ℕ ↦ tailQuantile μ ((n : ℝ) / (k n : ℝ)) /
      tailQuantile μ ((n : ℝ) / ((2 * k n : ℕ) : ℝ))) atTop (𝓝 ((2 : ℝ) ^ α⁻¹)) := by
    refine ((hrv.2.tendsto_div (c := 2) two_pos).comp ht2_top).congr' ?_
    filter_upwards [hk_top.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hk1 _
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]
    congr 1; congr 1; simp only [Nat.cast_mul, Nat.cast_ofNat]; field_simp [hk_ne]
  have hU4_lim : Tendsto (fun n : ℕ ↦ tailQuantile μ ((n : ℝ) / ((2 * k n : ℕ) : ℝ)) /
      tailQuantile μ ((n : ℝ) / ((4 * k n : ℕ) : ℝ))) atTop (𝓝 ((2 : ℝ) ^ α⁻¹)) := by
    refine ((hrv.2.tendsto_div (c := 2) two_pos).comp ht4_top).congr' ?_
    filter_upwards [hk_top.eventually_ge_atTop 1, eventually_gt_atTop 0] with n hk1 _
    have hk_ne : (k n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]
    congr 1; congr 1
    rw [show 4 * k n = 2 * (2 * k n) by ring]; simp only [Nat.cast_mul, Nat.cast_ofNat]
    field_simp [hk_ne]
  have h2_gap : (5 / 3 : ℝ) * (2 : ℝ) ^ α⁻¹ < (2 : ℝ) ^ (α⁻¹ + 1) := by
    rw [Real.rpow_add two_pos, Real.rpow_one]
    nlinarith [Real.rpow_pos_of_pos two_pos α⁻¹]
  have h2_hi : ((2 : ℝ) ^ (α⁻¹ + 1) / (5 / 3 : ℝ)) > (2 : ℝ) ^ α⁻¹ := by
    rw [gt_iff_lt, lt_div_iff₀ (by norm_num)]; linarith
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using (hp1.add hp2).add hp4)
  filter_upwards [hk_top.eventually_ge_atTop 1, h4k_lt,
    htn_top.eventually hrv.2.eventually_pos, ht2_top.eventually hrv.2.eventually_pos,
    ht4_top.eventually hrv.2.eventually_pos,
    hU2_lim.eventually (gt_mem_nhds h2_hi), hU4_lim.eventually (gt_mem_nhds h2_hi)] with
    n hk1 h4k hU1 hU2 hU4 hU2_lt hU4_lt
  have hsub : {w : Fin n → ℝ | ∀ h : 0 < k n ∧ 4 * k n ≤ n, ¬ (
      decreasingOrderStat n w ⟨k n - 1, by omega⟩ ≤
        (2 : ℝ) ^ (α⁻¹ + 1) * decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩ ∧
      decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩ ≤
        (2 : ℝ) ^ (α⁻¹ + 1) * decreasingOrderStat n w ⟨4 * k n - 1, by omega⟩)} ⊆
      ({w | ∀ hk : k n - 1 < n, 1 / 4 ≤ |decreasingOrderStat n w ⟨k n - 1, hk⟩ /
          tailQuantile μ ((n : ℝ) / (k n : ℝ)) - 1|} ∪
       {w | ∀ hk : 2 * k n - 1 < n, 1 / 4 ≤ |decreasingOrderStat n w ⟨2 * k n - 1, hk⟩ /
          tailQuantile μ ((n : ℝ) / ((2 * k n : ℕ) : ℝ)) - 1|}) ∪
       {w | ∀ hk : 4 * k n - 1 < n, 1 / 4 ≤ |decreasingOrderStat n w ⟨4 * k n - 1, hk⟩ /
          tailQuantile μ ((n : ℝ) / ((4 * k n : ℕ) : ℝ)) - 1|} := fun w hw ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_forall, not_le] at hnot hw
    obtain ⟨⟨⟨_, h1⟩, ⟨_, h2⟩⟩, ⟨_, h4⟩⟩ := hnot
    have h1_bd := abs_lt.mp h1; have h2_bd := abs_lt.mp h2; have h4_bd := abs_lt.mp h4
    have hW1_hi : decreasingOrderStat n w ⟨k n - 1, by omega⟩ ≤
        (5 / 4) * tailQuantile μ ((n : ℝ) / (k n : ℝ)) := by
      have := (div_lt_iff₀ hU1).mp (by linarith [h1_bd.2] :
        decreasingOrderStat n w ⟨k n - 1, by omega⟩ /
          tailQuantile μ ((n : ℝ) / (k n : ℝ)) < 5 / 4); linarith
    have hW2_lo : (3 / 4) * tailQuantile μ ((n : ℝ) / ((2 * k n : ℕ) : ℝ)) ≤
        decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩ := by
      have := (lt_div_iff₀ hU2).mp (by linarith [h2_bd.1] :
        3 / 4 < decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩ /
          tailQuantile μ ((n : ℝ) / ((2 * k n : ℕ) : ℝ))); linarith
    have hW2_hi : decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩ ≤
        (5 / 4) * tailQuantile μ ((n : ℝ) / ((2 * k n : ℕ) : ℝ)) := by
      have := (div_lt_iff₀ hU2).mp (by linarith [h2_bd.2] :
        decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩ /
          tailQuantile μ ((n : ℝ) / ((2 * k n : ℕ) : ℝ)) < 5 / 4); linarith
    have hW4_lo : (3 / 4) * tailQuantile μ ((n : ℝ) / ((4 * k n : ℕ) : ℝ)) ≤
        decreasingOrderStat n w ⟨4 * k n - 1, by omega⟩ := by
      have := (lt_div_iff₀ hU4).mp (by linarith [h4_bd.1] :
        3 / 4 < decreasingOrderStat n w ⟨4 * k n - 1, by omega⟩ /
          tailQuantile μ ((n : ℝ) / ((4 * k n : ℕ) : ℝ))); linarith
    have hU2_mul : (5 / 4 : ℝ) * tailQuantile μ ((n : ℝ) / (k n : ℝ)) ≤
        (2 : ℝ) ^ (α⁻¹ + 1) * ((3 / 4 : ℝ) * tailQuantile μ ((n : ℝ) / ((2 * k n : ℕ) : ℝ))) := by
      have hdiv := (div_lt_iff₀ hU2).mp hU2_lt
      nlinarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hU2]
    have hU4_mul : (5 / 4 : ℝ) * tailQuantile μ ((n : ℝ) / ((2 * k n : ℕ) : ℝ)) ≤
        (2 : ℝ) ^ (α⁻¹ + 1) * ((3 / 4 : ℝ) * tailQuantile μ ((n : ℝ) / ((4 * k n : ℕ) : ℝ))) := by
      have hdiv := (div_lt_iff₀ hU4).mp hU4_lt
      nlinarith [mul_pos (by norm_num : (0 : ℝ) < 3 / 4) hU4]
    exact hw ⟨hk1, h4k.le⟩ ⟨hW1_hi.trans (hU2_mul.trans (mul_le_mul_of_nonneg_left hW2_lo
      (by positivity))), hW2_hi.trans (hU4_mul.trans (mul_le_mul_of_nonneg_left hW4_lo
      (by positivity)))⟩
  exact (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

end PickandsApproxHelpers

section PickandsApprox

private lemma lem_pickands_approx_of_kernel {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {α : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0))
    (κ : ∀ n, Kernel (Fin n → ℝ) (UpperTriIdx n → ℕ)) [∀ n, IsMarkovKernel (κ n)]
    (hjoint4 : Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ∀ i : Fin n, i.val < 4 * k n →
        decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i = (adjDegree n p.2 i : ℝ) ∧
        |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
          Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) ∧
        5 * Real.log n < decreasingOrderStat n p.1 i ∧
        ∀ hi : i.val + 1 < n,
          2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) <
            decreasingOrderStat n p.1 i - decreasingOrderStat n p.1 ⟨i.val + 1, hi⟩})
      atTop (𝓝 1)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real
      {p | ε ≤ Real.sqrt (k n : ℝ) *
        |pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          pickandsEstimatorSeq n (k n) p.1|}) atTop (𝓝 0) := by
  have hα : 0 < α := hrv.1
  have hk_log := tendsto_k_mul_log_div_n_zero_of_repel_rate hα hk_rate
  have hkn_zero : Tendsto (fun n : ℕ ↦ (k n : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hk_log
    filter_upwards [(Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
      1] with n hlog1
    exact div_le_div_of_nonneg_right (le_mul_of_one_le_right (Nat.cast_nonneg _)
      (Real.one_le_rpow hlog1 hα.le)) (Nat.cast_nonneg _)
  let P (n : ℕ) : Measure ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) :=
    (Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n
  let Good4 (n : ℕ) : Set ((Fin n → ℝ) × (UpperTriIdx n → ℕ)) :=
    {p | ∀ i : Fin n, i.val < 4 * k n →
      decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i = (adjDegree n p.2 i : ℝ) ∧
      |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
        Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) ∧
      5 * Real.log n < decreasingOrderStat n p.1 i ∧
      ∀ hi : i.val + 1 < n,
        2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) <
          decreasingOrderStat n p.1 i - decreasingOrderStat n p.1 ⟨i.val + 1, hi⟩}
  have hGood4_meas (n : ℕ) : MeasurableSet (Good4 n) := by
    have hadj (i : Fin n) : Measurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
        (adjDegree n p.2 i : ℝ)) := by
      have hm : Measurable (fun a : UpperTriIdx n → ℕ ↦ adjDegree n a i) := by
        simp_rw [adjDegree_apply]; exact Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
      exact measurable_from_top.comp (hm.comp measurable_snd)
    have hdeg_ord (i : Fin n) : Measurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
        decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i) :=
      (measurable_decreasingOrderStat n i).comp (measurable_pi_iff.mpr fun j ↦ hadj j)
    have hW (i : Fin n) : Measurable (fun p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) ↦
        decreasingOrderStat n p.1 i) :=
      (measurable_decreasingOrderStat n i).comp measurable_fst
    rw [show Good4 n = ⋂ i : Fin n, ⋂ (_ : i.val < 4 * k n),
        ({p | decreasingOrderStat n (fun j ↦ (adjDegree n p.2 j : ℝ)) i =
            (adjDegree n p.2 i : ℝ)} ∩
         {p | |(adjDegree n p.2 i : ℝ) - decreasingOrderStat n p.1 i| <
            Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i)} ∩
         {p | 5 * Real.log n < decreasingOrderStat n p.1 i} ∩
         ⋂ hi : i.val + 1 < n, {p | 2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 i) <
            decreasingOrderStat n p.1 i - decreasingOrderStat n p.1 ⟨i.val + 1, hi⟩}) by
      ext p; simp [Good4, and_assoc]]
    refine MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦
      (((measurableSet_eq_fun (hdeg_ord i) (hadj i)).inter
        (measurableSet_lt (continuous_abs.measurable.comp ((hadj i).sub (hW i)))
          ((measurable_const.mul (hW i)).sqrt))).inter
        (measurableSet_lt measurable_const (hW i))).inter
        (MeasurableSet.iInter fun hi ↦ measurableSet_lt
          (((measurable_const.mul (hW i)).sqrt).const_mul 2) ((hW i).sub (hW ⟨i.val + 1, hi⟩)))
  have hGood4_compl : Tendsto (fun n ↦ (P n).real (Good4 n)ᶜ) atTop (𝓝 0) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hjoint4
    rw [sub_self] at h
    exact h.congr fun n ↦ (probReal_compl_eq_one_sub (hGood4_meas n)).symm
  let M : ℝ := (2 : ℝ) ^ (α⁻¹ + 1)
  let sM : ℝ := Real.sqrt M
  have hsM_pos : 0 < sM := Real.sqrt_pos.mpr (by positivity)
  let RatioBad (n : ℕ) : Set (Fin n → ℝ) :=
    {w | ∀ h : 0 < k n ∧ 4 * k n ≤ n, ¬ (
      decreasingOrderStat n w ⟨k n - 1, by omega⟩ ≤
        M * decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩ ∧
      decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩ ≤
        M * decreasingOrderStat n w ⟨4 * k n - 1, by omega⟩)}
  have hRatioBad_meas (n : ℕ) : MeasurableSet (RatioBad n) := by
    have hEq : RatioBad n = ⋂ (_ : 0 < k n ∧ 4 * k n ≤ n),
        ({w | decreasingOrderStat n w ⟨k n - 1, by omega⟩ ≤
            M * decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩} ∩
          {w | decreasingOrderStat n w ⟨2 * k n - 1, by omega⟩ ≤
            M * decreasingOrderStat n w ⟨4 * k n - 1, by omega⟩})ᶜ := by
      ext w
      simp only [RatioBad, Set.mem_iInter, Set.mem_compl_iff, Set.mem_inter_iff,
        Set.mem_ofPred_eq, not_and]
    rw [hEq]
    exact MeasurableSet.iInter fun _ ↦
      ((measurableSet_le (measurable_decreasingOrderStat n _)
        ((measurable_decreasingOrderStat n _).const_mul M)).inter
        (measurableSet_le (measurable_decreasingOrderStat n _)
          ((measurable_decreasingOrderStat n _).const_mul M))).compl
  have hRatio_zero : Tendsto (fun n ↦ (P n).real (Prod.fst ⁻¹' RatioBad n)) atTop (𝓝 0) :=
    (tendsto_prob_ordstat_ratio_le_two hcont hrv hk_top hkn_zero).congr fun n ↦ by
      dsimp only [P]
      have hfst : ((Measure.pi fun _ : Fin n ↦ μ) ⊗ₘ κ n).real (Prod.fst ⁻¹' RatioBad n) =
          (Measure.pi fun _ : Fin n ↦ μ).real (RatioBad n) := by
        rw [measureReal_def, ← Measure.fst_apply (hRatioBad_meas n), Measure.fst_compProd,
          measureReal_def]
      exact hfst.symm
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    (by simpa only [add_zero] using hGood4_compl.add hRatio_zero)
  have h4k_lt : ∀ᶠ n in atTop, 4 * k n < n :=
    eventually_mul_le_of_div_tendsto_zero (by norm_num : 0 < 5) hkn_zero |>.and
      (hk_top.eventually_ge_atTop 1) |>.mono fun _ ⟨h5, hk1⟩ ↦ by omega
  have h_k_small : Tendsto (fun n ↦ (Real.log 2)⁻¹ * Real.sqrt (k n : ℝ) *
      (sM / ((k n : ℝ) - sM) + sM / (2 * (k n : ℝ) - sM))) atTop (𝓝 0) := by
    have hk_r : Tendsto (fun n ↦ (k n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hk_top
    have h1 : Tendsto (fun n ↦ Real.sqrt (k n : ℝ) * (sM / ((k n : ℝ) - sM))) atTop (𝓝 0) := by
      have h_inv_sqrt : Tendsto (fun n ↦ (Real.sqrt (k n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hk_r)
      have h_fac : Tendsto (fun n ↦ sM / (1 - sM / (k n : ℝ))) atTop (𝓝 sM) := by
        have hden : Tendsto (fun n ↦ 1 - sM / (k n : ℝ)) atTop (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := sM)).div_atTop hk_r)
        have hdiv : Tendsto (fun n ↦ sM / (1 - sM / (k n : ℝ))) atTop (𝓝 (sM / 1)) :=
          (tendsto_const_nhds (x := sM)).div hden one_ne_zero
        simpa using hdiv
      have hmul : Tendsto (fun n ↦ (Real.sqrt (k n : ℝ))⁻¹ * (sM / (1 - sM / (k n : ℝ))))
          atTop (𝓝 0) := by
        simpa only [zero_mul] using h_inv_sqrt.mul h_fac
      refine hmul.congr' ((hk_r.eventually_gt_atTop sM).mono fun n hkn ↦ ?_)
      have hk_pos : (0 : ℝ) < k n := hsM_pos.trans hkn
      have hsqrt_ne : Real.sqrt (k n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      have hfrac : 1 - sM / (k n : ℝ) = ((k n : ℝ) - sM) / (k n : ℝ) := by
        field_simp [hk_pos.ne']
      dsimp only
      rw [hfrac, div_div_eq_mul_div, ← mul_div_assoc,
        show (Real.sqrt (k n : ℝ))⁻¹ * (sM * (k n : ℝ)) = Real.sqrt (k n : ℝ) * sM by
          field_simp [hsqrt_ne]; rw [Real.sq_sqrt hk_pos.le],
        mul_div_assoc]
    have h2 : Tendsto (fun n ↦ Real.sqrt (k n : ℝ) * (sM / (2 * (k n : ℝ) - sM)))
        atTop (𝓝 0) := by
      have h_inv_sqrt : Tendsto (fun n ↦ (Real.sqrt (k n : ℝ))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp hk_r)
      have h_fac : Tendsto (fun n ↦ sM / (2 - sM / (k n : ℝ))) atTop (𝓝 (sM / 2)) := by
        have hden : Tendsto (fun n ↦ 2 - sM / (k n : ℝ)) atTop (𝓝 2) := by
          simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub
            ((tendsto_const_nhds (x := sM)).div_atTop hk_r)
        exact (tendsto_const_nhds (x := sM)).div hden two_ne_zero
      have hmul : Tendsto (fun n ↦ (Real.sqrt (k n : ℝ))⁻¹ * (sM / (2 - sM / (k n : ℝ))))
          atTop (𝓝 0) := by
        simpa only [zero_mul] using h_inv_sqrt.mul h_fac
      refine hmul.congr' ((hk_r.eventually_gt_atTop sM).mono fun n hkn ↦ ?_)
      have hk_pos : (0 : ℝ) < k n := hsM_pos.trans hkn
      have hsqrt_ne : Real.sqrt (k n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
      have hfrac : 2 - sM / (k n : ℝ) = (2 * (k n : ℝ) - sM) / (k n : ℝ) := by
        field_simp [hk_pos.ne']
      dsimp only
      rw [hfrac, div_div_eq_mul_div, ← mul_div_assoc,
        show (Real.sqrt (k n : ℝ))⁻¹ * (sM * (k n : ℝ)) = Real.sqrt (k n : ℝ) * sM by
          field_simp [hsqrt_ne]; rw [Real.sq_sqrt hk_pos.le],
        mul_div_assoc]
    have h_sum := (h1.add h2).const_mul (Real.log 2)⁻¹
    rw [add_zero, mul_zero] at h_sum
    exact h_sum.congr fun _ ↦ by ring
  filter_upwards [eventually_ge_atTop 3,
    (tendsto_natCast_atTop_atTop.comp hk_top).eventually_gt_atTop (sM + 1),
    hk_top.eventually_ge_atTop 1, h4k_lt,
    h_k_small.eventually (gt_mem_nhds hε)] with n hn3 hk_sM hk1 h4k h_small
  have hk_sM' : sM + 1 < (k n : ℝ) := hk_sM
  have hL_pos : 0 < 5 * Real.log n := by
    have : 0 < Real.log n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
    positivity
  have hsub : {p : (Fin n → ℝ) × (UpperTriIdx n → ℕ) | ε ≤ Real.sqrt (k n : ℝ) *
        |pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          pickandsEstimatorSeq n (k n) p.1|} ⊆
      (Good4 n)ᶜ ∪ Prod.fst ⁻¹' RatioBad n := fun p hp ↦ by
    by_contra hnot
    simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not, Set.mem_preimage] at hnot
    obtain ⟨hp_good, hp_rat⟩ := hnot
    have hr1 : decreasingOrderStat n p.1 ⟨k n - 1, by omega⟩ ≤
        M * decreasingOrderStat n p.1 ⟨2 * k n - 1, by omega⟩ := by
      by_contra! hgt
      exact hp_rat fun _ ⟨h1, _⟩ ↦ not_lt_of_ge h1 hgt
    have hr2 : decreasingOrderStat n p.1 ⟨2 * k n - 1, by omega⟩ ≤
        M * decreasingOrderStat n p.1 ⟨4 * k n - 1, by omega⟩ := by
      by_contra! hgt
      exact hp_rat fun _ ⟨_, h2⟩ ↦ not_lt_of_ge h2 hgt
    have h_block_diff : ∀ {a b : ℕ} (ha : 0 < a) (hb : a < b) (hb4 : b ≤ 4 * k n),
        (((b - a : ℕ) : ℝ) * 2 *
            Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 ⟨b - 1, by omega⟩) <
          decreasingOrderStat n p.1 ⟨a - 1, by omega⟩ -
            decreasingOrderStat n p.1 ⟨b - 1, by omega⟩) ∧
        |(adjDegree n p.2 ⟨a - 1, by omega⟩ : ℝ) - (adjDegree n p.2 ⟨b - 1, by omega⟩ : ℝ) -
            (decreasingOrderStat n p.1 ⟨a - 1, by omega⟩ -
              decreasingOrderStat n p.1 ⟨b - 1, by omega⟩)| <
          2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 ⟨a - 1, by omega⟩) := by
      intro a b ha hb hb4
      let Wfn : ℕ → ℝ := fun r ↦ if hr : r < n then decreasingOrderStat n p.1 ⟨r, hr⟩ else 0
      have htel : decreasingOrderStat n p.1 ⟨a - 1, by omega⟩ -
            decreasingOrderStat n p.1 ⟨b - 1, by omega⟩ =
          ∑ i ∈ Finset.Ico (a - 1) (b - 1), (Wfn i - Wfn (i + 1)) := by
        have hf := sum_Ico_sub_succ Wfn (by omega : a - 1 ≤ b - 1)
        simp only [Wfn, dite_eq_left (by omega : a - 1 < n),
          dite_eq_left (by omega : b - 1 < n)] at hf
        rw [← neg_sub, ← hf, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h_ne : (Finset.Ico (a - 1) (b - 1)).Nonempty :=
        ⟨a - 1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
      have h_each : ∀ i ∈ Finset.Ico (a - 1) (b - 1),
          2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 ⟨b - 1, by omega⟩) <
            Wfn i - Wfn (i + 1) := fun i hi ↦ by
        have hi_mem := Finset.mem_Ico.mp hi
        have hin : i < n := by omega
        have hi1n : i + 1 < n := by omega
        simp only [Wfn, dite_eq_left hin, dite_eq_left hi1n]
        have hS := (hp_good ⟨i, hin⟩ (by simp; omega)).2.2.2 hi1n
        have hW_ge : decreasingOrderStat n p.1 ⟨b - 1, by omega⟩ ≤
            decreasingOrderStat n p.1 ⟨i, hin⟩ :=
          decreasingOrderStat_antitone n p.1 (Fin.mk_le_mk.mpr (by omega))
        have hsqrt_le : Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 ⟨b - 1, by omega⟩) ≤
            Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 ⟨i, hin⟩) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hW_ge hL_pos.le)
        exact (mul_le_mul_of_nonneg_left hsqrt_le zero_le_two).trans_lt hS
      have hsum_gt : ((b - a : ℕ) : ℝ) * 2 *
          Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 ⟨b - 1, by omega⟩) <
          decreasingOrderStat n p.1 ⟨a - 1, by omega⟩ -
            decreasingOrderStat n p.1 ⟨b - 1, by omega⟩ := by
        rw [htel]
        have hcard : (Finset.Ico (a - 1) (b - 1)).card = b - a := by
          rw [Nat.card_Ico]; omega
        calc ((b - a : ℕ) : ℝ) * 2 *
              Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 ⟨b - 1, by omega⟩)
            = ∑ _ ∈ Finset.Ico (a - 1) (b - 1), 2 *
                Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 ⟨b - 1, by omega⟩) := by
              rw [Finset.sum_const, hcard, nsmul_eq_mul]; ring
          _ < ∑ i ∈ Finset.Ico (a - 1) (b - 1), (Wfn i - Wfn (i + 1)) :=
              Finset.sum_lt_sum_of_nonempty h_ne h_each
      have hCa := (hp_good ⟨a - 1, by omega⟩ (by simp; omega)).2.1
      have hCb := (hp_good ⟨b - 1, by omega⟩ (by simp; omega)).2.1
      have hW_ab : decreasingOrderStat n p.1 ⟨b - 1, by omega⟩ ≤
          decreasingOrderStat n p.1 ⟨a - 1, by omega⟩ :=
        decreasingOrderStat_antitone n p.1 (Fin.mk_le_mk.mpr (by omega))
      have hsqrt_ab : Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 ⟨b - 1, by omega⟩) ≤
          Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 ⟨a - 1, by omega⟩) :=
        Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hW_ab hL_pos.le)
      have herr_lt : |(adjDegree n p.2 ⟨a - 1, by omega⟩ : ℝ) -
            (adjDegree n p.2 ⟨b - 1, by omega⟩ : ℝ) -
            (decreasingOrderStat n p.1 ⟨a - 1, by omega⟩ -
              decreasingOrderStat n p.1 ⟨b - 1, by omega⟩)| <
          2 * Real.sqrt (5 * Real.log n * decreasingOrderStat n p.1 ⟨a - 1, by omega⟩) := by
        have hre : (adjDegree n p.2 ⟨a - 1, by omega⟩ : ℝ) -
              (adjDegree n p.2 ⟨b - 1, by omega⟩ : ℝ) -
              (decreasingOrderStat n p.1 ⟨a - 1, by omega⟩ -
                decreasingOrderStat n p.1 ⟨b - 1, by omega⟩) =
            ((adjDegree n p.2 ⟨a - 1, by omega⟩ : ℝ) -
                decreasingOrderStat n p.1 ⟨a - 1, by omega⟩) -
              ((adjDegree n p.2 ⟨b - 1, by omega⟩ : ℝ) -
                decreasingOrderStat n p.1 ⟨b - 1, by omega⟩) := by ring
        rw [hre]
        exact (abs_sub _ _).trans_lt (by linarith [hCa, hCb, hsqrt_ab])
      exact ⟨hsum_gt, herr_lt⟩
    have hlog_block : ∀ {a b c : ℕ} (ha : 0 < a) (hb : a < b) (hb4 : b ≤ 4 * k n)
        (hc_eq : (b - a : ℕ) = c) (hc_gt : sM < (c : ℝ))
        (hrat : decreasingOrderStat n p.1 ⟨a - 1, by omega⟩ ≤
          M * decreasingOrderStat n p.1 ⟨b - 1, by omega⟩),
        0 < (adjDegree n p.2 ⟨a - 1, by omega⟩ : ℝ) - (adjDegree n p.2 ⟨b - 1, by omega⟩ : ℝ) ∧
        0 < decreasingOrderStat n p.1 ⟨a - 1, by omega⟩ -
          decreasingOrderStat n p.1 ⟨b - 1, by omega⟩ ∧
        |Real.log (((adjDegree n p.2 ⟨a - 1, by omega⟩ : ℝ) -
              (adjDegree n p.2 ⟨b - 1, by omega⟩ : ℝ)) /
            (decreasingOrderStat n p.1 ⟨a - 1, by omega⟩ -
              decreasingOrderStat n p.1 ⟨b - 1, by omega⟩))| ≤
          sM / ((c : ℝ) - sM) := by
      intro a b c ha hb hb4 hc_eq hc_gt hrat
      obtain ⟨h_gap, h_err⟩ := h_block_diff ha hb hb4
      set Wa := decreasingOrderStat n p.1 ⟨a - 1, by omega⟩
      set Wb := decreasingOrderStat n p.1 ⟨b - 1, by omega⟩
      set Da := (adjDegree n p.2 ⟨a - 1, by omega⟩ : ℝ)
      set Db := (adjDegree n p.2 ⟨b - 1, by omega⟩ : ℝ)
      have hWb_pos : 0 < Wb := hL_pos.trans (hp_good ⟨b - 1, by omega⟩ (by simp; omega)).2.2.1
      have hWa_pos : 0 < Wa := hL_pos.trans (hp_good ⟨a - 1, by omega⟩ (by simp; omega)).2.2.1
      have hsqrt_Wb_pos : 0 < Real.sqrt (5 * Real.log n * Wb) :=
        Real.sqrt_pos.mpr (mul_pos hL_pos hWb_pos)
      have hsqrt_ratio : Real.sqrt (5 * Real.log n * Wa) ≤
          sM * Real.sqrt (5 * Real.log n * Wb) := by
        rw [show sM * Real.sqrt (5 * Real.log n * Wb) =
            Real.sqrt (M * (5 * Real.log n * Wb)) from
          (Real.sqrt_mul (by positivity) _).symm]
        exact Real.sqrt_le_sqrt (by nlinarith [hrat, hL_pos])
      have hgap_c : (c : ℝ) * 2 * Real.sqrt (5 * Real.log n * Wb) < Wa - Wb := by
        simpa [hc_eq] using h_gap
      have hc_sub_pos : 0 < (c : ℝ) - sM := sub_pos.mpr hc_gt
      have hden_pos : 0 < 2 * ((c : ℝ) - sM) * Real.sqrt (5 * Real.log n * Wb) := by positivity
      have hD_gap_gt : 2 * ((c : ℝ) - sM) * Real.sqrt (5 * Real.log n * Wb) < Da - Db := by
        linarith [(abs_sub_lt_iff.mp h_err).2]
      have hD_pos : 0 < Da - Db := hden_pos.trans hD_gap_gt
      have hW_pos : 0 < Wa - Wb := (by positivity : 0 ≤ (c : ℝ) * 2 *
        Real.sqrt (5 * Real.log n * Wb)).trans_lt hgap_c
      have hmin_ge : 2 * ((c : ℝ) - sM) * Real.sqrt (5 * Real.log n * Wb) ≤
          min (Da - Db) (Wa - Wb) := by
        refine le_min hD_gap_gt.le ?_
        have : 2 * ((c : ℝ) - sM) * Real.sqrt (5 * Real.log n * Wb) ≤
            (c : ℝ) * 2 * Real.sqrt (5 * Real.log n * Wb) := by
          nlinarith [hsM_pos, hsqrt_Wb_pos]
        exact this.trans hgap_c.le
      have h_bd : |Da - Db - (Wa - Wb)| / min (Da - Db) (Wa - Wb) ≤
          (2 * Real.sqrt (5 * Real.log n * Wa)) /
            (2 * ((c : ℝ) - sM) * Real.sqrt (5 * Real.log n * Wb)) :=
        div_le_div₀ (by positivity) h_err.le hden_pos hmin_ge
      have h_rhs : (2 * Real.sqrt (5 * Real.log n * Wa)) /
          (2 * ((c : ℝ) - sM) * Real.sqrt (5 * Real.log n * Wb)) ≤ sM / ((c : ℝ) - sM) := by
        calc (2 * Real.sqrt (5 * Real.log n * Wa)) /
              (2 * ((c : ℝ) - sM) * Real.sqrt (5 * Real.log n * Wb))
            ≤ (2 * (sM * Real.sqrt (5 * Real.log n * Wb))) /
                (2 * ((c : ℝ) - sM) * Real.sqrt (5 * Real.log n * Wb)) :=
              div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt_ratio zero_le_two)
                hden_pos.le
          _ = sM / ((c : ℝ) - sM) := by
              field_simp [hsqrt_Wb_pos.ne', hc_sub_pos.ne']
      exact ⟨hD_pos, hW_pos, (abs_log_div_le_pick hD_pos hW_pos).trans (h_bd.trans h_rhs)⟩
    have hb1 := hlog_block (a := k n) (b := 2 * k n) (c := k n) hk1 (by omega) (by omega)
      (by omega) (by linarith [hk_sM']) hr1
    have hb2 := hlog_block (a := 2 * k n) (b := 4 * k n) (c := 2 * k n) (by omega) (by omega)
      le_rfl (by omega) (by push_cast; linarith [hsM_pos, hk_sM']) hr2
    have hpair_pick : 0 < k n ∧ 4 * k n ≤ n := ⟨hk1, h4k.le⟩
    let Dvec : Fin n → ℝ := fun j ↦ (adjDegree n p.2 j : ℝ)
    have hD1_ord : decreasingOrderStat n Dvec ⟨k n - 1, by omega⟩ =
        (adjDegree n p.2 ⟨k n - 1, by omega⟩ : ℝ) :=
      (hp_good ⟨k n - 1, by omega⟩ (by simp; omega)).1
    have hD2_ord : decreasingOrderStat n Dvec ⟨2 * k n - 1, by omega⟩ =
        (adjDegree n p.2 ⟨2 * k n - 1, by omega⟩ : ℝ) :=
      (hp_good ⟨2 * k n - 1, by omega⟩ (by simp; omega)).1
    have hD4_ord : decreasingOrderStat n Dvec ⟨4 * k n - 1, by omega⟩ =
        (adjDegree n p.2 ⟨4 * k n - 1, by omega⟩ : ℝ) :=
      (hp_good ⟨4 * k n - 1, by omega⟩ (by simp; omega)).1
    have hdiff_eq : pickandsEstimatorSeq n (k n) Dvec - pickandsEstimatorSeq n (k n) p.1 =
        (Real.log 2)⁻¹ *
          (Real.log (((adjDegree n p.2 ⟨k n - 1, by omega⟩ : ℝ) -
              (adjDegree n p.2 ⟨2 * k n - 1, by omega⟩ : ℝ)) /
            (decreasingOrderStat n p.1 ⟨k n - 1, by omega⟩ -
              decreasingOrderStat n p.1 ⟨2 * k n - 1, by omega⟩)) -
           Real.log (((adjDegree n p.2 ⟨2 * k n - 1, by omega⟩ : ℝ) -
              (adjDegree n p.2 ⟨4 * k n - 1, by omega⟩ : ℝ)) /
            (decreasingOrderStat n p.1 ⟨2 * k n - 1, by omega⟩ -
              decreasingOrderStat n p.1 ⟨4 * k n - 1, by omega⟩))) := by
      rw [pickandsEstimatorSeq_eq_ite, pickandsEstimatorSeq_eq_ite, dite_eq_left hpair_pick,
        dite_eq_left hpair_pick, hD1_ord, hD2_ord, hD4_ord, ← mul_sub]
      congr 1
      rw [Real.log_div hb1.1.ne' hb2.1.ne', Real.log_div hb1.2.1.ne' hb2.2.1.ne',
        Real.log_div hb1.1.ne' hb1.2.1.ne', Real.log_div hb2.1.ne' hb2.2.1.ne']; ring
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
    have hbd_est : Real.sqrt (k n : ℝ) *
        |pickandsEstimatorSeq n (k n) Dvec - pickandsEstimatorSeq n (k n) p.1| ≤
        (Real.log 2)⁻¹ * Real.sqrt (k n : ℝ) *
          (sM / ((k n : ℝ) - sM) + sM / (2 * (k n : ℝ) - sM)) := by
      rw [hdiff_eq, abs_mul, abs_of_pos (inv_pos.mpr hlog2_pos)]
      have h1 : |Real.log (((adjDegree n p.2 ⟨k n - 1, by omega⟩ : ℝ) -
            (adjDegree n p.2 ⟨2 * k n - 1, by omega⟩ : ℝ)) /
          (decreasingOrderStat n p.1 ⟨k n - 1, by omega⟩ -
            decreasingOrderStat n p.1 ⟨2 * k n - 1, by omega⟩)) -
         Real.log (((adjDegree n p.2 ⟨2 * k n - 1, by omega⟩ : ℝ) -
            (adjDegree n p.2 ⟨4 * k n - 1, by omega⟩ : ℝ)) /
          (decreasingOrderStat n p.1 ⟨2 * k n - 1, by omega⟩ -
            decreasingOrderStat n p.1 ⟨4 * k n - 1, by omega⟩))| ≤
          sM / ((k n : ℝ) - sM) + sM / (2 * (k n : ℝ) - sM) := by
        have h2 := hb2.2.2; push_cast at h2
        exact (abs_sub _ _).trans (add_le_add hb1.2.2 h2)
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hlog2_pos.le))
        (Real.sqrt_nonneg _)).trans_eq (by ring)
    have hp' : ε ≤ Real.sqrt (k n : ℝ) * |pickandsEstimatorSeq n (k n) Dvec -
        pickandsEstimatorSeq n (k n) p.1| := hp
    linarith
  exact (measureReal_mono (h₂ := measure_ne_top _ _) hsub).trans (measureReal_union_le _ _)

/-- **Lemma 13 (Pickands, Norros-Reittu, `\label{lem:hill_approx}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 0`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, `√(k(n)) |γ̂^{Pick}_D(n) - γ̂^{Pick}_W(n)| →p 0`. -/
theorem lem_pickands_approx_norrosReittu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ}
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (orderedNorrosReittuMeasure μ n).real
      {p | ε ≤ Real.sqrt (k n : ℝ) *
        |pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          pickandsEstimatorSeq n (k n) p.1|}) atTop (𝓝 0) :=
  have hk4_top : Tendsto (fun n ↦ 4 * k n) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hk_top b; ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
  lem_pickands_approx_of_kernel hcont hrv hk_top hk_rate norrosReittuKernel
    (tendsto_aligned_and_deg_conc_norrosReittu hpos hcont hrv hlow hk4_top
      (by simpa [Nat.cast_mul, mul_assoc, mul_div_assoc'] using hk_rate.const_mul (4 : ℝ))) hε

/-- **Lemma 13 (Pickands, Chung-Lu, `\label{lem:hill_approx}`)**: under regular variation
(`\eqref{eq:rv}`) with `α > 2`, lower quantile spacing (`\eqref{eq:Ulower}`), `k(n) → ∞`, and
`k(n) (log n)^α / n^{1/(4α + 1)} → 0`, `√(k(n)) |γ̂^{Pick}_D(n) - γ̂^{Pick}_W(n)| →p 0`. -/
theorem lem_pickands_approx_chungLu {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hpos : μ (Set.Iic 0) = 0) (hcont : Continuous (cdf μ)) {α η t₀ : ℝ} (hα : 2 < α)
    (hrv : HasRegularlyVaryingTailQuantile μ α) (hlow : HasLowerQuantileSpacing μ α η t₀)
    {k : ℕ → ℕ} (hk_top : Tendsto k atTop atTop)
    (hk_rate : Tendsto (fun n ↦ (k n : ℝ) * (Real.log n) ^ α / (n : ℝ) ^ ((4 * α + 1)⁻¹))
      atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n ↦ (orderedChungLuMeasure μ n).real
      {p | ε ≤ Real.sqrt (k n : ℝ) *
        |pickandsEstimatorSeq n (k n) (fun j ↦ (adjDegree n p.2 j : ℝ)) -
          pickandsEstimatorSeq n (k n) p.1|}) atTop (𝓝 0) :=
  have hk4_top : Tendsto (fun n ↦ 4 * k n) atTop atTop := tendsto_atTop_atTop.mpr fun b ↦
    let ⟨N, hN⟩ := tendsto_atTop_atTop.mp hk_top b; ⟨N, fun n hn ↦ by have := hN n hn; omega⟩
  lem_pickands_approx_of_kernel hcont hrv hk_top hk_rate chungLuKernel
    (tendsto_aligned_and_deg_conc_chungLu hpos hcont hα hrv hlow hk4_top
      (by simpa [Nat.cast_mul, mul_assoc, mul_div_assoc'] using hk_rate.const_mul (4 : ℝ))) hε

end PickandsApprox

end Papers.arxiv_2410_22703
