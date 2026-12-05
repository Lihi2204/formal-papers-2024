module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tristram de Piro, "Functions Analytic at
   Infinity and Normality", arXiv:2403.09584 (v1), https://arxiv.org/abs/2403.09584. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09584.AnalyticAtInfinity

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Order.IntermediateValue

/-!
# Very Moderate Decrease, Non-Oscillation, and Discrepancy Counterexamples

Continuation of the 1D analyticity-at-infinity theory from Tristram de Piro,
*Functions Analytic at Infinity and Normality* (`arXiv:2403.09584v1`), proved under standard
Lean axioms:

1. `IsAnalyticAtInfinity.veryModerate_outside`,
   `IsAnalyticAtInfinity.isVeryModerateDecrease1D`,
   `IsAnalyticAtInfinity.isVeryModerateDecrease1D_of_empty`, and
   `IsAnalyticAtInfinity.isNonOscillatory` (`\label{modulus3}`).
2. `inv_one_add_sq_isAnalyticAtInfinity` and `not_monotone_Iio_pos_inv_one_add_sq`
   (`\label{decrease}` sign-typo counterexample).
3. `not_isVeryModerateDecrease1D_inv_abs_sub_two` and
   `not_isModerateDecrease1D_deriv_inv_abs_sub_two` (`\label{modulus2}` / `\label{modulus3}`
   counterexamples showing that without $W \subseteq (-1, 1)$, singular sets outside $(-1, 1)$
   preclude a global $|x| > 1$ bound).

## Source correspondence

* `\label{modulus3}`: `IsAnalyticAtInfinity.veryModerate_outside`,
  `IsAnalyticAtInfinity.isVeryModerateDecrease1D`, `IsAnalyticAtInfinity.isNonOscillatory`.
* `\label{decrease}` (formalization note): `not_monotone_Iio_pos_inv_one_add_sq`.
* `\label{modulus2}`, `\label{modulus3}` (formalization note):
  `not_isVeryModerateDecrease1D_inv_abs_sub_two`, `not_isModerateDecrease1D_deriv_inv_abs_sub_two`.
-/

open Filter Set Topology
open scoped ContDiff

public section

namespace Papers.arxiv_2403_09584

/-! ### Very Moderate Decrease and Non-Oscillation (`\label{modulus3}`) -/

private lemma powerSeries_lowest_factor_or_zero {c : ℕ → ℝ} {x₀ r : ℝ}
    (hx₀ : x₀ ≠ 0) (hsum : Summable (fun n ↦ ‖c (n + 1) * x₀ ^ (n + 1)‖))
    (hr0 : 0 < r) (hr : r < |x₀|) :
    (∀ x : ℝ, |x| ≤ r → ∑' n, c (n + 1) * x ^ (n + 1) = 0) ∨
    (∃ (k : ℕ) (u : ℝ → ℝ),
      ContinuousOn u (Ioo (-r) r) ∧ u 0 ≠ 0 ∧
      ∀ x : ℝ, |x| ≤ r → ∑' n, c (n + 1) * x ^ (n + 1) = x ^ (k + 1) * u x) := by
  by_cases hall : ∀ n : ℕ, c (n + 1) = 0
  · left
    intro x _
    simp [hall]
  · right
    push Not at hall
    classical
    let k : ℕ := Nat.find hall
    have hk_ne : c (k + 1) ≠ 0 := Nat.find_spec hall
    have hk_min : ∀ j < k, c (j + 1) = 0 := fun j hj ↦ Classical.not_not.mp (Nat.find_min hall hj)
    obtain ⟨M, _, hM⟩ := exists_coeff_bound_of_summable hsum
    have hx₀_pos : 0 < |x₀| := abs_pos.mpr hx₀
    have hq0 : 0 < r / |x₀| := div_pos hr0 hx₀_pos
    have hq1 : r / |x₀| < 1 := (div_lt_one hx₀_pos).mpr hr
    let bound : ℕ → ℝ := fun j ↦ M * |x₀|⁻¹ ^ (k + 1) * (r / |x₀|) ^ j
    have hbound_sum : Summable bound :=
      (summable_geometric_of_lt_one hq0.le hq1).mul_left (M * |x₀|⁻¹ ^ (k + 1))
    let u : ℝ → ℝ := fun x ↦ ∑' j, c (k + j + 1) * x ^ j
    have hu_bound : ∀ (j : ℕ) (x : ℝ), |x| ≤ r → ‖c (k + j + 1) * x ^ j‖ ≤ bound j := by
      intro j x hx
      simp only [Real.norm_eq_abs, abs_mul, abs_pow, bound]
      have hpow : |x| ^ j ≤ (r / |x₀|) ^ j * |x₀| ^ j := by
        rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero j hx₀_pos.ne')]
        exact pow_le_pow_left₀ (abs_nonneg x) hx j
      have hx₀k : |x₀| ^ (k + j + 1) = |x₀| ^ j * |x₀| ^ (k + 1) := by
        rw [← pow_add]
        ring_nf
      have hcancel : |x₀| ^ (k + 1) * |x₀|⁻¹ ^ (k + 1) = 1 := by
        rw [← mul_pow, mul_inv_cancel₀ hx₀_pos.ne', one_pow]
      calc |c (k + j + 1)| * |x| ^ j
          ≤ |c (k + j + 1)| * ((r / |x₀|) ^ j * |x₀| ^ j) := by gcongr
        _ = (|c (k + j + 1)| * |x₀| ^ (k + j + 1)) * |x₀|⁻¹ ^ (k + 1) * (r / |x₀|) ^ j := by
            rw [hx₀k]
            calc |c (k + j + 1)| * ((r / |x₀|) ^ j * |x₀| ^ j)
                = |c (k + j + 1)| * |x₀| ^ j * 1 * (r / |x₀|) ^ j := by ring
              _ = |c (k + j + 1)| * |x₀| ^ j * (|x₀| ^ (k + 1) * |x₀|⁻¹ ^ (k + 1)) *
                    (r / |x₀|) ^ j := by rw [hcancel]
              _ = |c (k + j + 1)| * (|x₀| ^ j * |x₀| ^ (k + 1)) * |x₀|⁻¹ ^ (k + 1) *
                    (r / |x₀|) ^ j := by ring
        _ ≤ M * |x₀|⁻¹ ^ (k + 1) * (r / |x₀|) ^ j := by gcongr; exact hM (k + j)
    refine ⟨k, u, ?_, ?_, ?_⟩
    · refine continuousOn_tsum (fun j ↦ (continuous_const.mul (continuous_pow j)).continuousOn)
        hbound_sum (fun j x hx ↦ hu_bound j x (abs_le.mpr ⟨hx.1.le, hx.2.le⟩))
    · have hu0 : u 0 = c (k + 1) := by
        have hsumm0 : Summable (fun j ↦ c (k + j + 1) * (0 : ℝ) ^ j) :=
          hbound_sum.of_norm_bounded (fun j ↦ hu_bound j 0 (by simp [hr0.le]))
        rw [show u 0 = ∑' j, c (k + j + 1) * (0 : ℝ) ^ j from rfl, hsumm0.tsum_eq_zero_add]
        simp
      rw [hu0]
      exact hk_ne
    · intro x hx
      have hsumm_x : Summable (fun n ↦ c (n + 1) * x ^ (n + 1)) := by
        have h1 := summable_deriv_powerSeries hx₀ hsum hr0 hr hx
        refine ((h1.mul_left |x|).of_norm_bounded (fun n ↦ ?_)).of_norm
        simp only [Real.norm_eq_abs,
          abs_of_nonneg (by positivity : 0 ≤ |c (n + 1)| * |x| ^ (n + 1)),
          abs_mul, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have h1n : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        calc |c (n + 1)| * |x| ^ (n + 1)
            = |x| * (1 * |c (n + 1)| * |x| ^ n) := by rw [pow_succ']; ring
          _ ≤ |x| * (((n : ℝ) + 1) * |c (n + 1)| * |x| ^ n) := by gcongr
      rw [← hsumm_x.sum_add_tsum_nat_add k]
      have hhead : ∑ n ∈ Finset.range k, c (n + 1) * x ^ (n + 1) = 0 := by
        refine Finset.sum_eq_zero fun n hn ↦ ?_
        rw [hk_min n (Finset.mem_range.mp hn), zero_mul]
      rw [hhead, zero_add, show u x = ∑' j, c (k + j + 1) * x ^ j from rfl, ← tsum_mul_left]
      refine tsum_congr fun j ↦ ?_
      have hid : j + k + 1 = k + j + 1 := by omega
      rw [hid, pow_add]
      ring

private lemma powerSeries_linear_bound_and_nonzero {c : ℕ → ℝ} {x₀ r : ℝ}
    (hx₀ : x₀ ≠ 0) (hsum : Summable (fun n ↦ ‖c (n + 1) * x₀ ^ (n + 1)‖))
    (hr0 : 0 < r) (hr : r < |x₀|) :
    ∃ δ ∈ Ioo 0 (min r 1), ∃ C > 0,
      (∀ x : ℝ, |x| < δ → |∑' n, c (n + 1) * x ^ (n + 1)| ≤ C * |x|) ∧
      ((∀ x : ℝ, 0 < |x| → |x| < δ → ∑' n, c (n + 1) * x ^ (n + 1) = 0) ∨
       (∀ x : ℝ, 0 < |x| → |x| < δ → ∑' n, c (n + 1) * x ^ (n + 1) ≠ 0)) := by
  rcases powerSeries_lowest_factor_or_zero hx₀ hsum hr0 hr with hzero | ⟨k, u, hu_cont, hu0, hfac⟩
  · refine ⟨min r 1 / 2, ⟨half_pos (lt_min hr0 zero_lt_one), half_lt_self (lt_min hr0 zero_lt_one)⟩,
      1, zero_lt_one, ?_, Or.inl ?_⟩
    · intro x hx
      have hxr : |x| ≤ r :=
        hx.le.trans ((half_lt_self (lt_min hr0 zero_lt_one)).le.trans (min_le_left _ _))
      rw [hzero x hxr, abs_zero, one_mul]
      exact abs_nonneg x
    · intro x _ hx
      have hxr : |x| ≤ r :=
        hx.le.trans ((half_lt_self (lt_min hr0 zero_lt_one)).le.trans (min_le_left _ _))
      exact hzero x hxr
  · have hu_at0 : ContinuousAt u 0 :=
      hu_cont.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr hr0, hr0⟩)
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ :=
      Metric.continuousAt_iff.mp hu_at0 (|u 0| / 2) (half_pos (abs_pos.mpr hu0))
    let δ : ℝ := min (min r 1 / 2) δ₀
    have hδ_pos : 0 < δ := lt_min (half_pos (lt_min hr0 zero_lt_one)) hδ₀_pos
    have hδ_lt : δ < min r 1 :=
      (min_le_left _ _).trans_lt (half_lt_self (lt_min hr0 zero_lt_one))
    have hδ_r : δ ≤ r := hδ_lt.le.trans (min_le_left _ _)
    have hδ_one : δ ≤ 1 := hδ_lt.le.trans (min_le_right _ _)
    let C : ℝ := 3 * |u 0| / 2
    have hC : 0 < C := by dsimp [C]; positivity [abs_pos.mpr hu0]
    refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, C, hC, ?_, Or.inr ?_⟩
    · intro x hx
      have hxr : |x| ≤ r := hx.le.trans hδ_r
      have hx1 : |x| ≤ 1 := hx.le.trans hδ_one
      have hdist : dist x 0 < δ₀ := by
        simpa [Real.dist_eq] using hx.trans_le (min_le_right _ _)
      have hudist : |u x - u 0| < |u 0| / 2 := by
        simpa [Real.dist_eq] using hδ₀ hdist
      have hu_le : |u x| ≤ C := by
        have := abs_sub_abs_le_abs_sub (u x) (u 0)
        dsimp [C]
        linarith
      rw [hfac x hxr, abs_mul, abs_pow]
      have hpow_le : |x| ^ (k + 1) ≤ |x| := by
        rw [pow_succ']
        calc |x| * |x| ^ k ≤ |x| * 1 ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hx1 k) (abs_nonneg x)
          _ = |x| := by simp
      calc |x| ^ (k + 1) * |u x| ≤ |x| * C := mul_le_mul hpow_le hu_le (abs_nonneg _) (abs_nonneg _)
        _ = C * |x| := mul_comm _ _
    · intro x hx0 hx
      have hxr : |x| ≤ r := hx.le.trans hδ_r
      have hdist : dist x 0 < δ₀ := by
        simpa [Real.dist_eq] using hx.trans_le (min_le_right _ _)
      have hudist : |u x - u 0| < |u 0| / 2 := by
        simpa [Real.dist_eq] using hδ₀ hdist
      have hu_ne : u x ≠ 0 := by
        intro hux0
        rw [hux0, zero_sub, abs_neg] at hudist
        linarith [abs_pos.mpr hu0]
      rw [hfac x hxr]
      exact mul_ne_zero (pow_ne_zero (k + 1) (abs_pos.mp hx0)) hu_ne

/-- Outside a sufficiently large radius $R \ge 1$, a function analytic at infinity satisfies
$|f(x)| \le C / |x|$. -/
theorem IsAnalyticAtInfinity.veryModerate_outside {W : Set ℝ} {f : ℝ → ℝ}
    (hf : IsAnalyticAtInfinity W f) :
    ∃ R ≥ 1, ∃ C > 0, ∀ x : ℝ, R < |x| → |f x| ≤ C / |x| := by
  obtain ⟨_, _, _, ⟨ε₁, hε₁, a, ha⟩, ⟨ε₂, hε₂, b, hb⟩⟩ := hf
  obtain ⟨δ₁, hδ₁, C₁, hC₁, hbound₁, _⟩ := powerSeries_linear_bound_and_nonzero
    (x₀ := 3 * ε₁ / 4) (by linarith) (ha (3 * ε₁ / 4) ⟨by linarith, by linarith⟩).2.1
    (half_pos hε₁) (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨δ₂, hδ₂, C₂, hC₂, hbound₂, _⟩ := powerSeries_linear_bound_and_nonzero
    (x₀ := -(3 * ε₂ / 4)) (by linarith) (hb (-(3 * ε₂ / 4)) ⟨by linarith, by linarith⟩).2.1
    (half_pos hε₂) (by rw [abs_of_neg (by linarith), neg_neg]; linarith)
  refine ⟨max 1 (max δ₁⁻¹ δ₂⁻¹), le_max_left _ _, max C₁ C₂, lt_max_of_lt_left hC₁, fun x hx ↦ ?_⟩
  have hx1 : 1 < |x| := (le_max_left _ _).trans_lt hx
  have hx0 : x ≠ 0 := abs_pos.mp (zero_lt_one.trans hx1)
  have hxδ₁ : δ₁⁻¹ < |x| := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx
  have hxδ₂ : δ₂⁻¹ < |x| := ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hx
  rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
  · have hinv_abs : |x⁻¹| < δ₂ := by
      rw [abs_inv]
      exact (inv_lt_comm₀ hδ₂.1 (abs_pos.mpr hx0)).mp hxδ₂
    have hinv_mem : x⁻¹ ∈ Ioo (-ε₂) 0 := by
      refine ⟨?_, inv_lt_zero.mpr hxneg⟩
      rw [abs_of_neg (inv_lt_zero.mpr hxneg)] at hinv_abs
      linarith [hδ₂.2.trans_le (min_le_left _ _), half_lt_self hε₂]
    calc |f x|
        = |f (x⁻¹)⁻¹| := by rw [inv_inv]
      _ = |∑' n, b (n + 1) * (x⁻¹) ^ (n + 1)| := by rw [(hb x⁻¹ hinv_mem).2.2]
      _ ≤ C₂ * |x⁻¹| := hbound₂ x⁻¹ hinv_abs
      _ = C₂ / |x| := by rw [abs_inv, div_eq_mul_inv]
      _ ≤ max C₁ C₂ / |x| := by gcongr; exact le_max_right _ _
  · have hxδ₁' : δ₁⁻¹ < x := by rwa [abs_of_pos hxpos] at hxδ₁
    have hinv_abs : |x⁻¹| < δ₁ := by
      rw [abs_inv, abs_of_pos hxpos]
      exact (inv_lt_comm₀ hδ₁.1 hxpos).mp hxδ₁'
    have hinv_mem : x⁻¹ ∈ Ioo 0 ε₁ := by
      refine ⟨inv_pos.mpr hxpos, ?_⟩
      rw [abs_of_pos (inv_pos.mpr hxpos)] at hinv_abs
      linarith [hδ₁.2.trans_le (min_le_left _ _), half_lt_self hε₁]
    calc |f x|
        = |f (x⁻¹)⁻¹| := by rw [inv_inv]
      _ = |∑' n, a (n + 1) * (x⁻¹) ^ (n + 1)| := by rw [(ha x⁻¹ hinv_mem).2.2]
      _ ≤ C₁ * |x⁻¹| := hbound₁ x⁻¹ hinv_abs
      _ = C₁ / |x| := by rw [abs_inv, div_eq_mul_inv]
      _ ≤ max C₁ C₂ / |x| := by gcongr; exact le_max_left _ _

/-- Lemma `\label{modulus3}` (very moderate decrease): If $f$ is analytic at infinity on
$\mathbb{R} \setminus W$ with $W \subseteq (-1, 1)$, then $f$ is of very moderate decrease on
$\mathbb{R}$. -/
theorem IsAnalyticAtInfinity.isVeryModerateDecrease1D {W : Set ℝ} {f : ℝ → ℝ}
    (hf : IsAnalyticAtInfinity W f) (hW : W ⊆ Ioo (-1) 1) :
    IsVeryModerateDecrease1D f := by
  obtain ⟨_, _, C₀, hC₀, hdecay⟩ := hf.veryModerate_outside
  obtain ⟨C, hC, h⟩ := extend_decay_to_gt_one 1 hf.2.2.1.continuousOn hW hC₀
    (fun x hx ↦ by simpa only [pow_one] using hdecay x hx)
  exact ⟨C, hC, fun x hx ↦ by simpa only [pow_one] using h x hx⟩

/-- Corollary of `\label{modulus3}` when $W = \emptyset$: if $f$ is analytic at infinity on
$\mathbb{R}$, then $f$ is of very moderate decrease. -/
theorem IsAnalyticAtInfinity.isVeryModerateDecrease1D_of_empty {f : ℝ → ℝ}
    (hf : IsAnalyticAtInfinity ∅ f) : IsVeryModerateDecrease1D f :=
  hf.isVeryModerateDecrease1D (empty_subset _)

private lemma monotoneOn_or_antitoneOn_of_continuousOn_deriv_ne_zero {f : ℝ → ℝ} {s : Set ℝ}
    (hs_conv : Convex ℝ s) (hf_diff : DifferentiableOn ℝ f s)
    (hf'_cont : ContinuousOn (_root_.deriv f) s) (hf'_ne : ∀ x ∈ s, _root_.deriv f x ≠ 0) :
    MonotoneOn f s ∨ AntitoneOn f s := by
  by_cases hnonneg : ∀ x ∈ s, 0 ≤ _root_.deriv f x
  · exact Or.inl (monotoneOn_of_deriv_nonneg hs_conv hf_diff.continuousOn
      (hf_diff.mono interior_subset)
      (fun x hx ↦ hnonneg x (interior_subset hx)))
  · refine Or.inr (antitoneOn_of_deriv_nonpos hs_conv hf_diff.continuousOn
      (hf_diff.mono interior_subset)
      (fun x hx ↦ ?_))
    have hxb : x ∈ s := interior_subset hx
    by_contra! hpos
    push Not at hnonneg
    obtain ⟨a, ha, hga⟩ := hnonneg
    have hsub : uIcc a x ⊆ s := hs_conv.ordConnected.uIcc_subset ha hxb
    have h0mem : (0 : ℝ) ∈ uIcc (_root_.deriv f a) (_root_.deriv f x) :=
      mem_uIcc.mpr (Or.inl ⟨hga.le, hpos.le⟩)
    obtain ⟨c, hc, hfc⟩ := intermediate_value_uIcc (hf'_cont.mono hsub) h0mem
    exact hf'_ne c (hsub hc) hfc

/-- Lemma `\label{modulus3}` (non-oscillation): Every function $f$ analytic at infinity is
non-oscillatory, i.e., monotone or antitone on $(r, \infty)$ and on $(-\infty, -r)$ for some
$r > 0$. -/
theorem IsAnalyticAtInfinity.isNonOscillatory {W : Set ℝ} {f : ℝ → ℝ}
    (hf : IsAnalyticAtInfinity W f) : IsNonOscillatory f := by
  have hf_deriv := IsAnalyticAtInfinity.deriv hf
  obtain ⟨_, hW_bdd, hf_smooth, _⟩ := hf
  obtain ⟨R₀, _, hWR⟩ := exists_radius_subset_closedBall hW_bdd
  obtain ⟨_, _, hf'_smooth, ⟨ε₁, hε₁, a', ha'⟩, ⟨ε₂, hε₂, b', hb'⟩⟩ := hf_deriv
  obtain ⟨δ₁, hδ₁, _, _, _, hdich₁⟩ := powerSeries_linear_bound_and_nonzero
    (x₀ := 3 * ε₁ / 4) (by linarith) (ha' (3 * ε₁ / 4) ⟨by linarith, by linarith⟩).2.1
    (half_pos hε₁) (by rw [abs_of_pos (by linarith)]; linarith)
  obtain ⟨δ₂, hδ₂, _, _, _, hdich₂⟩ := powerSeries_linear_bound_and_nonzero
    (x₀ := -(3 * ε₂ / 4)) (by linarith) (hb' (-(3 * ε₂ / 4)) ⟨by linarith, by linarith⟩).2.1
    (half_pos hε₂) (by rw [abs_of_neg (by linarith), neg_neg]; linarith)
  let r : ℝ := max R₀ (max δ₁⁻¹ δ₂⁻¹)
  have hr_pos : 0 < r := by
    have : 0 < δ₁⁻¹ := inv_pos.mpr hδ₁.1
    linarith [le_max_left δ₁⁻¹ δ₂⁻¹, le_max_right R₀ (max δ₁⁻¹ δ₂⁻¹)]
  have hsub_pos : Ioi r ⊆ Wᶜ := fun x hx hxW ↦ by
    have h1 := hWR x hxW
    rw [abs_of_pos (hr_pos.trans hx)] at h1
    linarith [le_max_left R₀ (max δ₁⁻¹ δ₂⁻¹), hx.out]
  have hsub_neg : Iio (-r) ⊆ Wᶜ := fun x hx hxW ↦ by
    have h1 := hWR x hxW
    rw [abs_of_neg (hx.out.trans (neg_lt_zero.mpr hr_pos))] at h1
    linarith [le_max_left R₀ (max δ₁⁻¹ δ₂⁻¹), hx.out]
  have hf_diff_pos : DifferentiableOn ℝ f (Ioi r) :=
    (hf_smooth.differentiableOn (by simp)).mono hsub_pos
  have hf_diff_neg : DifferentiableOn ℝ f (Iio (-r)) :=
    (hf_smooth.differentiableOn (by simp)).mono hsub_neg
  have hf'_cont_pos : ContinuousOn (_root_.deriv f) (Ioi r) := hf'_smooth.continuousOn.mono hsub_pos
  have hf'_cont_neg : ContinuousOn (_root_.deriv f) (Iio (-r)) :=
    hf'_smooth.continuousOn.mono hsub_neg
  refine ⟨r, hr_pos, ?_, ?_⟩
  · have hinv_mem : ∀ x ∈ Ioi r, x⁻¹ ∈ Ioo 0 ε₁ := fun x hx ↦ by
      have hxpos : 0 < x := hr_pos.trans hx
      have hxδ₁ : δ₁⁻¹ < x := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx
      have h1 : x⁻¹ < δ₁ := (inv_lt_comm₀ hδ₁.1 hxpos).mp hxδ₁
      refine ⟨inv_pos.mpr hxpos, ?_⟩
      linarith [hδ₁.2.trans_le (min_le_left _ _), half_lt_self hε₁]
    rcases hdich₁ with hzero | hne
    · refine Or.inl (monotoneOn_of_deriv_nonneg (convex_Ioi r) hf_diff_pos.continuousOn
        (hf_diff_pos.mono interior_subset) (fun x hx ↦ ?_))
      have hxb : x ∈ Ioi r := interior_subset hx
      have hxpos : 0 < x := hr_pos.trans hxb
      have hxδ₁ : δ₁⁻¹ < x := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hxb
      have h1 : |x⁻¹| < δ₁ := by
        rw [abs_of_pos (inv_pos.mpr hxpos)]
        exact (inv_lt_comm₀ hδ₁.1 hxpos).mp hxδ₁
      rw [← inv_inv x, (ha' x⁻¹ (hinv_mem x hxb)).2.2,
        hzero x⁻¹ (abs_pos.mpr (inv_ne_zero hxpos.ne')) h1]
    · refine monotoneOn_or_antitoneOn_of_continuousOn_deriv_ne_zero (convex_Ioi r)
        hf_diff_pos hf'_cont_pos (fun x hx ↦ ?_)
      have hxpos : 0 < x := hr_pos.trans hx
      have hxδ₁ : δ₁⁻¹ < x := ((le_max_left _ _).trans (le_max_right _ _)).trans_lt hx
      have h1 : |x⁻¹| < δ₁ := by
        rw [abs_of_pos (inv_pos.mpr hxpos)]
        exact (inv_lt_comm₀ hδ₁.1 hxpos).mp hxδ₁
      rw [← inv_inv x, (ha' x⁻¹ (hinv_mem x hx)).2.2]
      exact hne x⁻¹ (abs_pos.mpr (inv_ne_zero hxpos.ne')) h1
  · have hinv_mem : ∀ x ∈ Iio (-r), x⁻¹ ∈ Ioo (-ε₂) 0 := fun x hx ↦ by
      have hxneg : x < 0 := hx.out.trans (neg_lt_zero.mpr hr_pos)
      have hxδ₂ : δ₂⁻¹ < -x := by
        have hrx : r < -x := by linarith [hx.out]
        exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hrx
      have h1 : (-x)⁻¹ < δ₂ := (inv_lt_comm₀ hδ₂.1 (neg_pos.mpr hxneg)).mp hxδ₂
      refine ⟨?_, inv_lt_zero.mpr hxneg⟩
      rw [inv_neg] at h1
      linarith [hδ₂.2.trans_le (min_le_left _ _), half_lt_self hε₂]
    rcases hdich₂ with hzero | hne
    · refine Or.inl (monotoneOn_of_deriv_nonneg (convex_Iio (-r)) hf_diff_neg.continuousOn
        (hf_diff_neg.mono interior_subset) (fun x hx ↦ ?_))
      have hxb : x ∈ Iio (-r) := interior_subset hx
      have hxneg : x < 0 := hxb.out.trans (neg_lt_zero.mpr hr_pos)
      have hxδ₂ : δ₂⁻¹ < -x := by
        have hrx : r < -x := by linarith [hxb.out]
        exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hrx
      have h1 : |x⁻¹| < δ₂ := by
        rw [abs_inv, abs_of_neg hxneg]
        exact (inv_lt_comm₀ hδ₂.1 (neg_pos.mpr hxneg)).mp hxδ₂
      rw [← inv_inv x, (hb' x⁻¹ (hinv_mem x hxb)).2.2,
        hzero x⁻¹ (abs_pos.mpr (inv_ne_zero hxneg.ne)) h1]
    · refine monotoneOn_or_antitoneOn_of_continuousOn_deriv_ne_zero (convex_Iio (-r))
        hf_diff_neg hf'_cont_neg (fun x hx ↦ ?_)
      have hxneg : x < 0 := hx.out.trans (neg_lt_zero.mpr hr_pos)
      have hxδ₂ : δ₂⁻¹ < -x := by
        have hrx : r < -x := by linarith [hx.out]
        exact ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hrx
      have h1 : |x⁻¹| < δ₂ := by
        rw [abs_inv, abs_of_neg hxneg]
        exact (inv_lt_comm₀ hδ₂.1 (neg_pos.mpr hxneg)).mp hxδ₂
      rw [← inv_inv x, (hb' x⁻¹ (hinv_mem x hx)).2.2]
      exact hne x⁻¹ (abs_pos.mpr (inv_ne_zero hxneg.ne)) h1

/-- Analyticity at infinity is preserved when enlarging the exceptional set to any closed bounded
superset $W_2 \supseteq W_1$. -/
theorem IsAnalyticAtInfinity.mono_set {W₁ W₂ : Set ℝ} {f : ℝ → ℝ}
    (hf : IsAnalyticAtInfinity W₁ f) (hW₂_cl : IsClosed W₂)
    (hW₂_bd : Bornology.IsBounded W₂) (hsub : W₁ ⊆ W₂) :
    IsAnalyticAtInfinity W₂ f := by
  obtain ⟨_, _, hf_smooth, ⟨ε₁, hε₁, a, ha⟩, ⟨ε₂, hε₂, b, hb⟩⟩ := hf
  obtain ⟨R, hRpos, hWR⟩ := exists_radius_subset_closedBall hW₂_bd
  have hR1 : 0 < R + 1 := by linarith
  refine ⟨hW₂_cl, hW₂_bd, hf_smooth.mono (compl_subset_compl.mpr hsub), ?_, ?_⟩
  · refine ⟨min ε₁ (R + 1)⁻¹, lt_min hε₁ (inv_pos.mpr hR1), a, fun x hx ↦ ?_⟩
    have hx_mem : x ∈ Ioo 0 ε₁ := ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    have hx_small : x < (R + 1)⁻¹ := hx.2.trans_le (min_le_right _ _)
    have hnotW : x⁻¹ ∈ W₂ᶜ := fun hxW ↦ by
      have h1 : |x⁻¹| ≤ R := hWR x⁻¹ hxW
      rw [abs_of_pos (inv_pos.mpr hx.1)] at h1
      have hlt : R + 1 < x⁻¹ := (lt_inv_comm₀ hx.1 hR1).mp hx_small
      linarith
    exact ⟨hnotW, (ha x hx_mem).2⟩
  · refine ⟨min ε₂ (R + 1)⁻¹, lt_min hε₂ (inv_pos.mpr hR1), b, fun x hx ↦ ?_⟩
    have hx_mem : x ∈ Ioo (-ε₂) 0 := ⟨(neg_le_neg (min_le_left _ _)).trans_lt hx.1, hx.2⟩
    have hx_small : -(R + 1)⁻¹ < x := (neg_le_neg (min_le_right _ _)).trans_lt hx.1
    have hnotW : x⁻¹ ∈ W₂ᶜ := fun hxW ↦ by
      have h1 : |x⁻¹| ≤ R := hWR x⁻¹ hxW
      rw [abs_of_neg (inv_lt_zero.mpr hx.2), neg_inv] at h1
      have hlt : R + 1 < (-x)⁻¹ := (lt_inv_comm₀ (neg_pos.mpr hx.2) hR1).mp (by linarith)
      linarith
    exact ⟨hnotW, (hb x hx_mem).2⟩

/-! ### Counterexamples for `\label{decrease}`, `\label{modulus2}`, and `\label{modulus3}` -/

private noncomputable def invOneAddSqCoeff (k : ℕ) : ℝ :=
  if Even k then (-1 : ℝ) ^ (k / 2 - 1) else 0

private lemma invOneAddSq_series_of_abs_lt_one {x : ℝ} (hx0 : x ≠ 0) (hx1 : |x| < 1) :
    Summable (fun n ↦ ‖invOneAddSqCoeff (n + 1) * x ^ (n + 1)‖) ∧
    (1 + x⁻¹ ^ 2)⁻¹ = ∑' n, invOneAddSqCoeff (n + 1) * x ^ (n + 1) := by
  have hxsq : ‖-x ^ 2‖ < 1 := by
    rw [Real.norm_eq_abs, abs_neg, abs_pow]
    exact pow_lt_one₀ (abs_nonneg x) hx1 two_ne_zero
  let g : ℕ → ℝ := fun n ↦ invOneAddSqCoeff (n + 1) * x ^ (n + 1)
  let ι : ℕ → ℕ := fun m ↦ 2 * m + 1
  have hι_inj : Function.Injective ι := fun m₁ m₂ h ↦ by dsimp [ι] at h; omega
  have hι_term : ∀ m : ℕ, g (ι m) = x ^ 2 * (-x ^ 2) ^ m := fun m ↦ by
    have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    have hdiv : (2 * m + 1 + 1) / 2 - 1 = m := by omega
    have hcoeff : invOneAddSqCoeff (2 * m + 1 + 1) = (-1 : ℝ) ^ m := by
      simp [invOneAddSqCoeff, hev, hdiv]
    dsimp [g, ι]
    rw [hcoeff, neg_pow, show 2 * m + 1 + 1 = 2 + 2 * m by omega, pow_add, pow_mul]
    ring
  have hsupp : ∀ n ∉ range ι, g n = 0 := fun n hn ↦ by
    have hodd : ¬ Even (n + 1) := by
      rintro ⟨k, hk⟩
      rcases eq_or_ne k 0 with rfl | hk0
      · omega
      · exact hn ⟨k - 1, by dsimp [ι]; omega⟩
    have hcoeff : invOneAddSqCoeff (n + 1) = 0 := by
      simp [invOneAddSqCoeff, hodd]
    simp [g, hcoeff]
  have hsupp_norm : ∀ n ∉ range ι, ‖g n‖ = 0 := fun n hn ↦ by
    rw [hsupp n hn, norm_zero]
  have hsupp_g : Function.support g ⊆ range ι := fun n hn ↦ by
    by_cases hmem : n ∈ range ι
    · exact hmem
    · exact False.elim (hn (hsupp n hmem))
  have hgeom_norm : Summable (fun m ↦ ‖g (ι m)‖) := by
    refine ((summable_geometric_of_norm_lt_one hxsq).norm.mul_left ‖x ^ 2‖).congr fun m ↦ ?_
    rw [hι_term m, norm_mul]
  refine ⟨(hι_inj.summable_iff hsupp_norm).mp hgeom_norm, ?_⟩
  have htsum : ∑' n, g n = ∑' m, g (ι m) := (hι_inj.tsum_eq hsupp_g).symm
  rw [show (∑' n, invOneAddSqCoeff (n + 1) * x ^ (n + 1)) = ∑' n, g n from rfl, htsum]
  simp_rw [hι_term]
  rw [tsum_mul_left, (hasSum_geometric_of_norm_lt_one hxsq).tsum_eq]
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have h1 : 1 + x⁻¹ ^ 2 = (1 - -x ^ 2) * (x ^ 2)⁻¹ := by
    rw [inv_pow, sub_neg_eq_add, add_mul, one_mul, mul_inv_cancel₀ hx2, add_comm]
  rw [h1, mul_inv, inv_inv, mul_comm]

/-- The smooth rational function $f(x) = (1 + x^2)^{-1}$ is analytic at infinity on $\mathbb{R}$
(with $W = \emptyset$). -/
theorem inv_one_add_sq_isAnalyticAtInfinity :
    IsAnalyticAtInfinity ∅ (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) := by
  have hsmooth : ContDiffOn ℝ ∞ (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) ∅ᶜ :=
    ((contDiff_const.add (contDiff_id.pow 2)).inv (fun x ↦ by positivity)).contDiffOn
  refine IsAnalyticAtInfinity.of_powerSeries isClosed_empty Bornology.isBounded_empty hsmooth
    zero_lt_one invOneAddSqCoeff
    (fun x hx ↦ (invOneAddSq_series_of_abs_lt_one hx.1.ne' (by rw [abs_of_pos hx.1]; exact hx.2)).1)
    (fun x hx ↦ (invOneAddSq_series_of_abs_lt_one hx.1.ne' (by rw [abs_of_pos hx.1]; exact hx.2)).2)
    zero_lt_one invOneAddSqCoeff
    (fun x hx ↦ (invOneAddSq_series_of_abs_lt_one hx.2.ne
      (by rw [abs_of_neg hx.2]; linarith [hx.1])).1)
    (fun x hx ↦ (invOneAddSq_series_of_abs_lt_one hx.2.ne
      (by rw [abs_of_neg hx.2]; linarith [hx.1])).2)

/-- Counterexample for `\label{decrease}`: for every $r > 0$, $(1 + x^2)^{-1}$ is neither
monotone nor antitone on $(-\infty, r)$ (since $-r < 0 < r/2 < r$ with values strictly below $1$
at $-r$ and $r/2$, and equal to $1$ at $0$). -/
theorem not_monotone_Iio_pos_inv_one_add_sq {r : ℝ} (hr : 0 < r) :
    ¬ (MonotoneOn (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (Iio r) ∨
       AntitoneOn (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (Iio r)) := by
  have hmem_neg : -r ∈ Iio r := mem_Iio.mpr (by linarith)
  have hmem_zero : (0 : ℝ) ∈ Iio r := mem_Iio.mpr hr
  have hmem_half : r / 2 ∈ Iio r := mem_Iio.mpr (half_lt_self hr)
  have hval_zero : (1 + (0 : ℝ) ^ 2)⁻¹ = 1 := by norm_num
  have hval_neg : (1 + (-r) ^ 2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by nlinarith)
  have hval_half : (1 + (r / 2) ^ 2)⁻¹ < 1 :=
    inv_lt_one_of_one_lt₀ (by nlinarith)
  rintro (hmono | hanti)
  · have hle := hmono hmem_zero hmem_half (half_pos hr).le
    linarith
  · have hle := hanti hmem_neg hmem_zero (by linarith)
    linarith

/-- Counterexample for `\label{modulus3}`: although $f_2(x) = |x - 2|^{-1}$ is analytic at
infinity on $\mathbb{R} \setminus \{2\}$, it does not satisfy the global $|x| > 1$ bound
$|f_2(x)| \le C / |x|$ on $\{2\}^c \cap \{|x| > 1\}$ for any $C > 0$. -/
theorem not_isVeryModerateDecrease1D_inv_abs_sub_two :
    ¬ (∃ C > 0, ∀ x ∈ ({2} : Set ℝ)ᶜ, 1 < |x| → |(|x - 2|⁻¹)| ≤ C / |x|) := by
  rintro ⟨C, hC, hbound⟩
  let δ : ℝ := (C + 2)⁻¹
  have hC2 : 0 < C + 2 := by positivity
  have hδ : 0 < δ := inv_pos.mpr hC2
  let x : ℝ := 2 + δ
  have hx_ne2 : x ∈ ({2} : Set ℝ)ᶜ := by
    simp only [mem_compl_iff, mem_singleton_iff, x]
    linarith
  have hx_gt1 : 1 < |x| := by
    rw [abs_of_pos (by dsimp [x]; linarith)]
    dsimp [x]; linarith
  have hle := hbound x hx_ne2 hx_gt1
  have hval : |(|x - 2|⁻¹)| = C + 2 := by
    have hsub : x - 2 = δ := by dsimp [x]; ring
    rw [hsub, abs_of_pos hδ, abs_of_pos (inv_pos.mpr hδ)]
    dsimp [δ]; exact inv_inv (C + 2)
  have hdiv : C / |x| < C := by
    rw [div_lt_iff₀ (zero_lt_one.trans hx_gt1)]
    exact lt_mul_of_one_lt_right hC hx_gt1
  linarith

/-- Counterexample for `\label{modulus3}` (unrestricted form): $f_2(x) = |x - 2|^{-1}$
is analytic at infinity on $\mathbb{R} \setminus \{2\}$ yet fails `IsVeryModerateDecrease1D`. -/
theorem not_isVeryModerateDecrease1D_inv_abs_sub_two_global :
    ¬ IsVeryModerateDecrease1D (fun x : ℝ ↦ |x - 2|⁻¹) := by
  intro ⟨C, hC, hbound⟩
  exact not_isVeryModerateDecrease1D_inv_abs_sub_two ⟨C, hC, fun x _ hx ↦ hbound x hx⟩

/-- Counterexample for `\label{modulus2}`: although $f_2(x) = |x - 2|^{-1}$ is analytic at
infinity on $\mathbb{R} \setminus \{2\}$, its derivative fails the $|x| > 1$ bound
$|f_2'(x)| \le C / |x|^2$ on $\{2\}^c \cap \{|x| > 1\}$ for any $C > 0$. -/
theorem not_isModerateDecrease1D_deriv_inv_abs_sub_two :
    ¬ (∃ C > 0, ∀ x ∈ ({2} : Set ℝ)ᶜ, 1 < |x| →
      |_root_.deriv (fun t : ℝ ↦ |t - 2|⁻¹) x| ≤ C / |x| ^ 2) := by
  rintro ⟨C, hC, hbound⟩
  let δ : ℝ := (C + 2)⁻¹
  have hC2 : 0 < C + 2 := by positivity
  have hδ : 0 < δ := inv_pos.mpr hC2
  let x : ℝ := 2 + δ
  have hx_gt2 : 2 < x := by dsimp [x]; linarith
  have hx_ne2 : x ∈ ({2} : Set ℝ)ᶜ := by
    simp only [mem_compl_iff, mem_singleton_iff, x]
    linarith
  have hx_gt1 : 1 < |x| := by
    rw [abs_of_pos (by dsimp [x]; linarith)]
    dsimp [x]; linarith
  have hle := hbound x hx_ne2 hx_gt1
  have hev : (fun t : ℝ ↦ |t - 2|⁻¹) =ᶠ[𝓝 x] fun t : ℝ ↦ (t - 2)⁻¹ := by
    filter_upwards [isOpen_Ioi.mem_nhds hx_gt2] with t ht
    rw [abs_of_pos (sub_pos.mpr ht)]
  have hderiv : _root_.deriv (fun t : ℝ ↦ |t - 2|⁻¹) x = -((x - 2) ^ 2)⁻¹ := by
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun t : ℝ ↦ (t - 2)⁻¹) (-((x - 2) ^ 2)⁻¹) x := by
      have hcomp := (hasDerivAt_inv (sub_pos.mpr hx_gt2).ne').comp x ((hasDerivAt_id x).sub_const 2)
      rw [mul_one] at hcomp
      exact hcomp
    exact hd.deriv
  have hval : |_root_.deriv (fun t : ℝ ↦ |t - 2|⁻¹) x| = (C + 2) ^ 2 := by
    rw [hderiv, abs_neg, abs_of_pos (by positivity : 0 < ((x - 2) ^ 2)⁻¹)]
    have hsub : x - 2 = δ := by dsimp [x]; ring
    rw [hsub]
    dsimp [δ]
    rw [inv_pow, inv_inv]
  have hdiv : C / |x| ^ 2 < C := by
    have h1x2 : 1 < |x| ^ 2 := one_lt_pow₀ hx_gt1 two_ne_zero
    rw [div_lt_iff₀ (zero_lt_one.trans h1x2)]
    exact lt_mul_of_one_lt_right hC h1x2
  have hlt : C < (C + 2) ^ 2 := by nlinarith
  linarith

/-- Counterexample for `\label{modulus2}` (unrestricted form): the derivative of
$f_2(x) = |x - 2|^{-1}$ fails `IsModerateDecrease1D`. -/
theorem not_isModerateDecrease1D_deriv_inv_abs_sub_two_global :
    ¬ IsModerateDecrease1D (_root_.deriv (fun x : ℝ ↦ |x - 2|⁻¹)) := by
  intro ⟨C, hC, hbound⟩
  exact not_isModerateDecrease1D_deriv_inv_abs_sub_two ⟨C, hC, fun x _ hx ↦ hbound x hx⟩

end Papers.arxiv_2403_09584
