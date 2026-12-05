module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subarna Bhattacharjee, S. M. Sunoj, Sabana
   Anwar, "On weighted failure rate, its means and associated quantile version",
   arXiv:2404.06909v1, https://arxiv.org/abs/2404.06909v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_06909.Defs
public import Papers.arxiv_2404_06909.Wijsman

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Bounds and Limiting Behavior for Weighted Aging Means

Formalization of `arXiv:2404.06909v1` (2024-04-10), Subsection 2.2 ("Bounds and Limiting behavior
of aging means"): unweighted AM–GM–HM chain, weighted vs. unweighted aging mean comparisons, global
lower/upper bounds, iterated weighted hazard means `iteratedHazard`, and errata counterexamples.

## Main declarations

- **Unweighted chain**: `unweightedAFR_pos`, `unweightedHFR_pos`, `unweightedGFR_le_unweightedAFR`,
  `unweightedHFR_le_unweightedGFR`, `unweightedHFR_le_unweightedAFR`.
- **Weighted vs. unweighted & global bounds**: `unweightedAFR_le_weightedAFR_of_monovaryOn`,
  `weightedAFR_le_unweightedAFR_of_antivaryOn`, `unweightedGFR_le_weightedGFR_of_monovaryOn`,
  `weightedGFR_le_unweightedGFR_of_antivaryOn`, `unweightedHFR_le_weightedHFR_of_monovaryOn`,
  `weightedHFR_le_unweightedHFR_of_antivaryOn`, `agingMeans_bounds_of_monovaryOn`,
  `agingMeans_bounds_of_antivaryOn`, `agingMeans_bounds_general`.
- **Iterated hazard & errata witnesses**: `iteratedHazard`,
  `div_pow_le_weightedAFR_iteratedHazard_div_of_monovaryOn`,
  `weightedAFR_iteratedHazard_div_le_div_pow_of_antivaryOn`,
  `exp_mul_integral_log_le_weightedGFR_iteratedHazard_div`,
  `tendsto_weightedGFR_iteratedHazard_atTop`, `weightedHFR_iteratedHazard_div_le_of_monovaryOn`,
  `le_weightedHFR_iteratedHazard_div_of_antivaryOn`,
  `unweightedAFR_le_weightedAFR_iteratedHazard_of_monovaryOn`,
  `unweightedHFR_le_weightedHFR_iteratedHazard_of_monovaryOn`,
  `weightedAFR_iteratedHazard_le_unweightedAFR_of_antivaryOn`,
  `weightedHFR_iteratedHazard_le_unweightedHFR_of_antivaryOn`,
  `unweightedGFR_le_weightedGFR_iteratedHazard_of_monovaryOn`,
  `erratum_theorem2_1_i_same_direction`, `erratum_theorem2_1_i_opposite_direction`,
  `erratum_theorem2_1_iii`, `erratum_theorem2_1_iv_le_one`, `erratum_theorem2_1_iv_one_le`.

## Source correspondence

- `main.tex` (lines 208–240): Proposition 2.3,
  Remark 2.2, and Theorem 2.1.

## Formalization Notes

- In `main.tex` (lines 230, 232–233, Theorem 2.1): (i) prints an inverted ratio and reversed
  inequality signs (`erratum_theorem2_1_i_same_direction`,
  `erratum_theorem2_1_i_opposite_direction`, repaired in
  `div_pow_le_weightedAFR_iteratedHazard_div_of_monovaryOn` and
  `weightedAFR_iteratedHazard_div_le_div_pow_of_antivaryOn`); (iii) swaps the `≥`/`≤` directions
  (`erratum_theorem2_1_iii`, repaired in `weightedHFR_iteratedHazard_div_le_of_monovaryOn` and
  `le_weightedHFR_iteratedHazard_div_of_antivaryOn`); and (iv) reverses the `w ≤ (≥) 1` threshold
  (`erratum_theorem2_1_iv_le_one`, `erratum_theorem2_1_iv_one_le`, repaired in
  `unweighted{AFR,HFR}_le_weighted{AFR,HFR}_iteratedHazard_of_monovaryOn` and
  `weighted{AFR,HFR}_iteratedHazard_le_unweighted{AFR,HFR}_of_antivaryOn`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2404_06909

/-! ### 1. Pointwise helpers and unweighted AM–GM–HM chain -/

section HelpersAndUnweighted
private theorem intervalIntegral_pos_of_pos_on {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hf : ∀ u ∈ Set.Ioc 0 x, 0 < f u) (hf_int : IntervalIntegrable f volume 0 x) :
    0 < ∫ u in (0 : ℝ)..x, f u := by
  have hnn : 0 ≤ ∫ u in (0 : ℝ)..x, f u := by
    rw [intervalIntegral.integral_of_le hx.le]
    exact setIntegral_nonneg measurableSet_Ioc fun u hu ↦ (hf u hu).le
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have hae : f =ᵐ[volume.restrict (Set.Ioc 0 x)] 0 := (integral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun u hu ↦ (hf u hu).le))
    hf_int.1).mp (by rwa [← intervalIntegral.integral_of_le hx.le, eq_comm])
  have : NeZero (volume.restrict (Set.Ioc (0 : ℝ) x)) :=
    ⟨by simpa [Measure.restrict_eq_zero, Real.volume_Ioc] using hx⟩
  obtain ⟨u, hu, hfu⟩ := ((ae_restrict_mem measurableSet_Ioc).and hae).exists
  exact (hf u hu).ne' hfu

private theorem monovaryOn_comp_log {w h : ℝ → ℝ} {s : Set ℝ} (hmono : MonovaryOn w h s)
    (hh : ∀ u ∈ s, 0 < h u) : MonovaryOn w (fun u ↦ Real.log (h u)) s :=
  fun _ hu _ hv huv ↦ hmono hu hv ((Real.log_lt_log_iff (hh _ hu) (hh _ hv)).mp huv)

private theorem antivaryOn_comp_log {w h : ℝ → ℝ} {s : Set ℝ} (hanti : AntivaryOn w h s)
    (hh : ∀ u ∈ s, 0 < h u) : AntivaryOn w (fun u ↦ Real.log (h u)) s :=
  fun _ hu _ hv huv ↦ hanti hu hv ((Real.log_lt_log_iff (hh _ hu) (hh _ hv)).mp huv)

private theorem monovaryOn_self_log {w : ℝ → ℝ} {s : Set ℝ} (hw : ∀ u ∈ s, 0 < w u) :
    MonovaryOn w (fun u ↦ Real.log (w u)) s :=
  fun _ hu _ hv huv ↦ ((Real.log_lt_log_iff (hw _ hu) (hw _ hv)).mp huv).le

/-- Strict positivity of `unweightedAFR` when `0 < x` and `h > 0` on `Ioc 0 x`. -/
theorem unweightedAFR_pos {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u)
    (hh_int : IntervalIntegrable h volume 0 x) : 0 < unweightedAFR h x := by
  rw [← weightedAFR_one]; exact weightedAFR_pos hx (fun _ _ ↦ zero_le_one)
    (by simpa using hx) hh (by simpa using hh_int)

/-- Strict positivity of `unweightedHFR` when `0 < x` and `h > 0` on `Ioc 0 x`. -/
theorem unweightedHFR_pos {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u)
    (hinv_int : IntervalIntegrable (fun u ↦ (h u)⁻¹) volume 0 x) : 0 < unweightedHFR h x := by
  rw [← weightedHFR_one]; exact weightedHFR_pos hx (fun _ _ ↦ zero_le_one)
    (by simpa using hx) hh (by simpa [one_div] using hinv_int)

/-- Unweighted geometric mean failure rate is at most unweighted arithmetic mean failure rate. -/
theorem unweightedGFR_le_unweightedAFR {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hh : ∀ u ∈ Set.Ioc 0 x,
    0 < h u) (hh_int : IntervalIntegrable h volume 0 x) (hlog_int : IntervalIntegrable
    (fun u ↦ Real.log (h u)) volume 0 x) : unweightedGFR h x ≤ unweightedAFR h x := by
  rw [← weightedGFR_one, ← weightedAFR_one]; exact weightedGFR_le_weightedAFR hx
    (fun _ _ ↦ zero_le_one) (by simpa using hx) hh intervalIntegrable_const
    (by simpa using hh_int) (by simpa using hlog_int)

/-- Unweighted harmonic mean failure rate is at most unweighted geometric mean failure rate. -/
theorem unweightedHFR_le_unweightedGFR {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hh : ∀ u ∈ Set.Ioc 0 x,
    0 < h u) (hlog_int : IntervalIntegrable (fun u ↦ Real.log (h u)) volume 0 x) (hinv_int :
    IntervalIntegrable (fun u ↦ (h u)⁻¹) volume 0 x) : unweightedHFR h x ≤ unweightedGFR h x := by
  rw [← weightedHFR_one, ← weightedGFR_one]; exact weightedHFR_le_weightedGFR hx
    (fun _ _ ↦ zero_le_one) (by simpa using hx) hh intervalIntegrable_const
    (by simpa using hlog_int) (by simpa [one_div] using hinv_int)

/-- Unweighted harmonic mean failure rate is at most unweighted arithmetic mean failure rate. -/
theorem unweightedHFR_le_unweightedAFR {h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hh : ∀ u ∈ Set.Ioc 0 x,
    0 < h u) (hh_int : IntervalIntegrable h volume 0 x) (hinv_int :
    IntervalIntegrable (fun u ↦ (h u)⁻¹) volume 0 x) : unweightedHFR h x ≤ unweightedAFR h x := by
  rw [← weightedHFR_one, ← weightedAFR_one]; exact weightedHFR_le_weightedAFR hx
    (fun _ _ ↦ zero_le_one) (by simpa using hx) hh intervalIntegrable_const
    (by simpa using hh_int) (by simpa [one_div] using hinv_int)
end HelpersAndUnweighted

/-! ### 2. Comparisons between unweighted and weighted means -/

section UnweightedVsWeighted
/-- Same-direction monotonicity yields $A(x) \le A^w(x)$. -/
theorem unweightedAFR_le_weightedAFR_of_monovaryOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hw_int : IntervalIntegrable w volume 0 x) (hh_int :
      IntervalIntegrable h volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u)
      volume 0 x) (hmono : MonovaryOn w h (Set.Ioc 0 x)) :
    unweightedAFR h x ≤ weightedAFR w h x := by
  rw [unweightedAFR_def, weightedAFR_def]; simpa using
    intervalIntegral_wijsman_div_le_div_of_monovaryOn (f₁ := w) (f₂ := fun _ ↦ 1) (g₁ := h)
      (g₂ := fun _ ↦ 1) hx.le (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) hmul_int
      (by simpa using hw_int) (by simpa using hh_int) intervalIntegrable_const
      (by simpa using hw_pos) (by simpa using hx) (by simpa using hmono)

/-- Opposite-direction monotonicity yields $A^w(x) \le A(x)$. -/
theorem weightedAFR_le_unweightedAFR_of_antivaryOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hw_int : IntervalIntegrable w volume 0 x) (hh_int :
      IntervalIntegrable h volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u)
      volume 0 x) (hanti : AntivaryOn w h (Set.Ioc 0 x)) :
    weightedAFR w h x ≤ unweightedAFR h x := by
  rw [unweightedAFR_def, weightedAFR_def]; simpa using
    intervalIntegral_wijsman_div_le_div_of_antivaryOn (f₁ := w) (f₂ := fun _ ↦ 1) (g₁ := h)
      (g₂ := fun _ ↦ 1) hx.le (fun _ _ ↦ zero_lt_one) (fun _ _ ↦ zero_lt_one) hmul_int
      (by simpa using hw_int) (by simpa using hh_int) intervalIntegrable_const
      (by simpa using hw_pos) (by simpa using hx) (by simpa using hanti)

/-- Both `w` and `h` monotone on `(0, x]` yields $A(x) \le A^w(x)$. -/
theorem unweightedAFR_le_weightedAFR_of_monotoneOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hw_pos :
    0 < ∫ u in (0 : ℝ)..x, w u) (hw_int : IntervalIntegrable w volume 0 x) (hh_int :
    IntervalIntegrable h volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hw_mono : MonotoneOn w (Set.Ioc 0 x)) (hh_mono : MonotoneOn h (Set.Ioc 0 x)) :
    unweightedAFR h x ≤ weightedAFR w h x := unweightedAFR_le_weightedAFR_of_monovaryOn hx hw_pos
  hw_int hh_int hmul_int (hw_mono.monovaryOn hh_mono)

/-- Both `w` and `h` antitone on `(0, x]` yields $A(x) \le A^w(x)$. -/
theorem unweightedAFR_le_weightedAFR_of_antitoneOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hw_pos :
    0 < ∫ u in (0 : ℝ)..x, w u) (hw_int : IntervalIntegrable w volume 0 x) (hh_int :
    IntervalIntegrable h volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hw_anti : AntitoneOn w (Set.Ioc 0 x)) (hh_anti : AntitoneOn h (Set.Ioc 0 x)) :
    unweightedAFR h x ≤ weightedAFR w h x := unweightedAFR_le_weightedAFR_of_monovaryOn hx hw_pos
  hw_int hh_int hmul_int (hw_anti.monovaryOn hh_anti)

/-- `w` monotone and `h` antitone on `(0, x]` yields $A^w(x) \le A(x)$. -/
theorem weightedAFR_le_unweightedAFR_of_monotoneOn_antitoneOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hw_int : IntervalIntegrable w volume 0 x) (hh_int :
    IntervalIntegrable h volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hw_mono : MonotoneOn w (Set.Ioc 0 x)) (hh_anti : AntitoneOn h (Set.Ioc 0 x)) :
    weightedAFR w h x ≤ unweightedAFR h x := weightedAFR_le_unweightedAFR_of_antivaryOn hx hw_pos
  hw_int hh_int hmul_int (hw_mono.antivaryOn hh_anti)

/-- `w` antitone and `h` monotone on `(0, x]` yields $A^w(x) \le A(x)$. -/
theorem weightedAFR_le_unweightedAFR_of_antitoneOn_monotoneOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hw_int : IntervalIntegrable w volume 0 x) (hh_int :
    IntervalIntegrable h volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hw_anti : AntitoneOn w (Set.Ioc 0 x)) (hh_mono : MonotoneOn h (Set.Ioc 0 x)) :
    weightedAFR w h x ≤ unweightedAFR h x := weightedAFR_le_unweightedAFR_of_antivaryOn hx hw_pos
  hw_int hh_int hmul_int (hw_anti.antivaryOn hh_mono)

/-- Same-direction monotonicity yields $G(x) \le G^w(x)$ for any positive hazard rate `h`. -/
theorem unweightedGFR_le_weightedGFR_of_monovaryOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hlog_int : IntervalIntegrable (fun u ↦ Real.log (h u))
      volume 0 x) (hwlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hmono : MonovaryOn w h (Set.Ioc 0 x)) : unweightedGFR h x ≤ weightedGFR w h x := by
  rw [unweightedGFR_def, weightedGFR_def, Real.exp_le_exp]; simpa using
    intervalIntegral_wijsman_div_le_div_of_monovaryOn (f₁ := w) (f₂ := fun _ ↦ 1)
      (g₁ := fun u ↦ Real.log (h u)) (g₂ := fun _ ↦ 1) hx.le (fun _ _ ↦ zero_lt_one)
      (fun _ _ ↦ zero_lt_one) hwlog_int (by simpa using hw_int) (by simpa using hlog_int)
      intervalIntegrable_const (by simpa using hw_pos) (by simpa using hx)
      (by simpa using monovaryOn_comp_log hmono hh)

/-- Opposite-direction monotonicity yields $G^w(x) \le G(x)$ for any positive hazard rate `h`. -/
theorem weightedGFR_le_unweightedGFR_of_antivaryOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hlog_int : IntervalIntegrable (fun u ↦ Real.log (h u))
      volume 0 x) (hwlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hanti : AntivaryOn w h (Set.Ioc 0 x)) : weightedGFR w h x ≤ unweightedGFR h x := by
  rw [unweightedGFR_def, weightedGFR_def, Real.exp_le_exp]; simpa using
    intervalIntegral_wijsman_div_le_div_of_antivaryOn (f₁ := w) (f₂ := fun _ ↦ 1)
      (g₁ := fun u ↦ Real.log (h u)) (g₂ := fun _ ↦ 1) hx.le (fun _ _ ↦ zero_lt_one)
      (fun _ _ ↦ zero_lt_one) hwlog_int (by simpa using hw_int) (by simpa using hlog_int)
      intervalIntegrable_const (by simpa using hw_pos) (by simpa using hx)
      (by simpa using antivaryOn_comp_log hanti hh)

/-- Same-direction monotonicity with $h \ge 1$ on `(0, x]` yields $G(x) \le G^w(x)$. -/
theorem unweightedGFR_le_weightedGFR_of_monovaryOn_of_one_le {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh1 : ∀ u ∈ Set.Ioc 0 x, 1 ≤ h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hlog_int : IntervalIntegrable (fun u ↦ Real.log (h u))
      volume 0 x) (hwlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hmono : MonovaryOn w h (Set.Ioc 0 x)) : unweightedGFR h x ≤ weightedGFR w h x :=
  unweightedGFR_le_weightedGFR_of_monovaryOn hx hw_pos (fun u hu ↦ zero_lt_one.trans_le (hh1 u hu))
    hw_int hlog_int hwlog_int hmono

/-- Opposite-direction monotonicity with $h \ge 1$ on `(0, x]` yields $G^w(x) \le G(x)$. -/
theorem weightedGFR_le_unweightedGFR_of_antivaryOn_of_one_le {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh1 : ∀ u ∈ Set.Ioc 0 x, 1 ≤ h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hlog_int : IntervalIntegrable (fun u ↦ Real.log (h u))
      volume 0 x) (hwlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hanti : AntivaryOn w h (Set.Ioc 0 x)) : weightedGFR w h x ≤ unweightedGFR h x :=
  weightedGFR_le_unweightedGFR_of_antivaryOn hx hw_pos (fun u hu ↦ zero_lt_one.trans_le (hh1 u hu))
    hw_int hlog_int hwlog_int hanti

private theorem hfr_wijsman_pos {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u)
    (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u)
    (hinv_int : IntervalIntegrable (fun u ↦ (h u)⁻¹) volume 0 x)
    (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    (0 < ∫ u in (0 : ℝ)..x, w u * (h u)⁻¹) ∧ (0 < ∫ u in (0 : ℝ)..x, (1 : ℝ) * (h u)⁻¹) :=
  ⟨by simpa [div_eq_mul_inv] using intervalIntegral_div_pos hx hw hw_pos hh hdiv_int,
   by simpa using intervalIntegral_pos_of_pos_on hx (fun u hu ↦ inv_pos.mpr (hh u hu)) hinv_int⟩

/-- Same-direction monotonicity yields $H(x) \le H^w(x)$. -/
theorem unweightedHFR_le_weightedHFR_of_monovaryOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u) (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈
      Set.Ioc 0 x, 0 < h u) (hw_int : IntervalIntegrable w volume 0 x) (hinv_int :
      IntervalIntegrable (fun u ↦ (h u)⁻¹) volume 0 x) (hdiv_int : IntervalIntegrable
      (fun u ↦ w u / h u) volume 0 x) (hmono : MonovaryOn w h (Set.Ioc 0 x)) :
    unweightedHFR h x ≤ weightedHFR w h x := by
  obtain ⟨h12, h22⟩ := hfr_wijsman_pos hx hw hw_pos hh hinv_int hdiv_int
  rw [unweightedHFR_def, weightedHFR_def]; simpa [div_eq_mul_inv] using
    intervalIntegral_wijsman_div_le_div_of_monovaryOn (f₁ := w) (f₂ := fun _ ↦ 1) (g₁ := fun _ ↦ 1)
      (g₂ := fun u ↦ (h u)⁻¹) hx.le (fun _ _ ↦ zero_lt_one) (fun u hu ↦ inv_pos.mpr (hh u hu))
      (by simpa using hw_int) (by simpa [div_eq_mul_inv] using hdiv_int) intervalIntegrable_const
      (by simpa using hinv_int) h12 h22 (by simpa [one_div] using hmono)

/-- Opposite-direction monotonicity yields $H^w(x) \le H(x)$. -/
theorem weightedHFR_le_unweightedHFR_of_antivaryOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 ≤ w u) (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈
      Set.Ioc 0 x, 0 < h u) (hw_int : IntervalIntegrable w volume 0 x) (hinv_int :
      IntervalIntegrable (fun u ↦ (h u)⁻¹) volume 0 x) (hdiv_int : IntervalIntegrable
      (fun u ↦ w u / h u) volume 0 x) (hanti : AntivaryOn w h (Set.Ioc 0 x)) :
    weightedHFR w h x ≤ unweightedHFR h x := by
  obtain ⟨h12, h22⟩ := hfr_wijsman_pos hx hw hw_pos hh hinv_int hdiv_int
  rw [unweightedHFR_def, weightedHFR_def]; simpa [div_eq_mul_inv] using
    intervalIntegral_wijsman_div_le_div_of_antivaryOn (f₁ := w) (f₂ := fun _ ↦ 1) (g₁ := fun _ ↦ 1)
      (g₂ := fun u ↦ (h u)⁻¹) hx.le (fun _ _ ↦ zero_lt_one) (fun u hu ↦ inv_pos.mpr (hh u hu))
      (by simpa using hw_int) (by simpa [div_eq_mul_inv] using hdiv_int) intervalIntegrable_const
      (by simpa using hinv_int) h12 h22 (by simpa [one_div] using hanti)
end UnweightedVsWeighted

/-! ### 3. Global lower and upper bounds across all six aging means -/

section GlobalBounds
private theorem agingMeans_chain {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x,
    0 ≤ w u) (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
    IntervalIntegrable w volume 0 x) (hh_int : IntervalIntegrable h volume 0 x) (hlog_int :
    IntervalIntegrable (fun u ↦ Real.log (h u)) volume 0 x) (hinv_int : IntervalIntegrable
    (fun u ↦ (h u)⁻¹) volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hwlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) (hdiv_int :
    IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    unweightedHFR h x ≤ unweightedGFR h x ∧ unweightedGFR h x ≤ unweightedAFR h x ∧
    weightedHFR w h x ≤ weightedGFR w h x ∧ weightedGFR w h x ≤ weightedAFR w h x :=
  ⟨unweightedHFR_le_unweightedGFR hx hh hlog_int hinv_int, unweightedGFR_le_unweightedAFR hx hh
    hh_int hlog_int, weightedHFR_le_weightedGFR hx hw hw_pos hh hw_int hwlog_int hdiv_int,
   weightedGFR_le_weightedAFR hx hw hw_pos hh hw_int hmul_int hwlog_int⟩

/-- Same-direction global bounds across all six aging means. -/
theorem agingMeans_bounds_of_monovaryOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x,
    0 ≤ w u) (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
    IntervalIntegrable w volume 0 x) (hh_int : IntervalIntegrable h volume 0 x) (hlog_int :
    IntervalIntegrable (fun u ↦ Real.log (h u)) volume 0 x) (hinv_int : IntervalIntegrable
    (fun u ↦ (h u)⁻¹) volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hwlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) (hdiv_int :
    IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) (hmono : MonovaryOn w h (Set.Ioc 0 x)) :
    (unweightedHFR h x ≤ unweightedHFR h x ∧ unweightedHFR h x ≤ unweightedGFR h x ∧
      unweightedHFR h x ≤ unweightedAFR h x ∧ unweightedHFR h x ≤ weightedHFR w h x ∧
      unweightedHFR h x ≤ weightedGFR w h x ∧ unweightedHFR h x ≤ weightedAFR w h x) ∧
    (unweightedHFR h x ≤ weightedAFR w h x ∧ unweightedGFR h x ≤ weightedAFR w h x ∧
      unweightedAFR h x ≤ weightedAFR w h x ∧ weightedHFR w h x ≤ weightedAFR w h x ∧
      weightedGFR w h x ≤ weightedAFR w h x ∧ weightedAFR w h x ≤ weightedAFR w h x) := by
  obtain ⟨hHG, hGA, hHwGw, hGwAw⟩ := agingMeans_chain hx hw hw_pos hh hw_int hh_int hlog_int
    hinv_int hmul_int hwlog_int hdiv_int
  have hHHw := unweightedHFR_le_weightedHFR_of_monovaryOn hx hw hw_pos hh hw_int hinv_int hdiv_int
    hmono
  have hAAw := unweightedAFR_le_weightedAFR_of_monovaryOn hx hw_pos hw_int hh_int hmul_int hmono
  exact ⟨⟨le_rfl, hHG, hHG.trans hGA, hHHw, hHHw.trans hHwGw, hHHw.trans (hHwGw.trans hGwAw)⟩,
    ⟨hHHw.trans (hHwGw.trans hGwAw), hGA.trans hAAw, hAAw, hHwGw.trans hGwAw, hGwAw, le_rfl⟩⟩

/-- Opposite-direction global bounds across all six aging means. -/
theorem agingMeans_bounds_of_antivaryOn {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x,
    0 ≤ w u) (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
    IntervalIntegrable w volume 0 x) (hh_int : IntervalIntegrable h volume 0 x) (hlog_int :
    IntervalIntegrable (fun u ↦ Real.log (h u)) volume 0 x) (hinv_int : IntervalIntegrable
    (fun u ↦ (h u)⁻¹) volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hwlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) (hdiv_int :
    IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) (hanti : AntivaryOn w h (Set.Ioc 0 x)) :
    (weightedHFR w h x ≤ unweightedHFR h x ∧ weightedHFR w h x ≤ unweightedGFR h x ∧
      weightedHFR w h x ≤ unweightedAFR h x ∧ weightedHFR w h x ≤ weightedHFR w h x ∧
      weightedHFR w h x ≤ weightedGFR w h x ∧ weightedHFR w h x ≤ weightedAFR w h x) ∧
    (unweightedHFR h x ≤ unweightedAFR h x ∧ unweightedGFR h x ≤ unweightedAFR h x ∧
      unweightedAFR h x ≤ unweightedAFR h x ∧ weightedHFR w h x ≤ unweightedAFR h x ∧
      weightedGFR w h x ≤ unweightedAFR h x ∧ weightedAFR w h x ≤ unweightedAFR h x) := by
  obtain ⟨hHG, hGA, hHwGw, hGwAw⟩ := agingMeans_chain hx hw hw_pos hh hw_int hh_int hlog_int
    hinv_int hmul_int hwlog_int hdiv_int
  have hHwH := weightedHFR_le_unweightedHFR_of_antivaryOn hx hw hw_pos hh hw_int hinv_int hdiv_int
    hanti
  have hAwA := weightedAFR_le_unweightedAFR_of_antivaryOn hx hw_pos hw_int hh_int hmul_int hanti
  exact ⟨⟨hHwH, hHwH.trans hHG, hHwH.trans (hHG.trans hGA), le_rfl, hHwGw, hHwGw.trans hGwAw⟩,
    ⟨hHG.trans hGA, hGA, le_rfl, (hHwGw.trans hGwAw).trans hAwA, hGwAw.trans hAwA, hAwA⟩⟩

/-- Unconditional global bounds: `min H H^w` below and `max A A^w` above across all six means. -/
theorem agingMeans_bounds_general {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x,
    0 ≤ w u) (hw_pos : 0 < ∫ u in (0 : ℝ)..x, w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
    IntervalIntegrable w volume 0 x) (hh_int : IntervalIntegrable h volume 0 x) (hlog_int :
    IntervalIntegrable (fun u ↦ Real.log (h u)) volume 0 x) (hinv_int : IntervalIntegrable
    (fun u ↦ (h u)⁻¹) volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x)
    (hwlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) (hdiv_int :
    IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) :
    let m := min (unweightedHFR h x) (weightedHFR w h x)
    let M := max (unweightedAFR h x) (weightedAFR w h x)
    (m ≤ unweightedHFR h x ∧ m ≤ unweightedGFR h x ∧ m ≤ unweightedAFR h x ∧
      m ≤ weightedHFR w h x ∧ m ≤ weightedGFR w h x ∧ m ≤ weightedAFR w h x) ∧
    (unweightedHFR h x ≤ M ∧ unweightedGFR h x ≤ M ∧ unweightedAFR h x ≤ M ∧
      weightedHFR w h x ≤ M ∧ weightedGFR w h x ≤ M ∧ weightedAFR w h x ≤ M) := by
  obtain ⟨hHG, hGA, hHwGw, hGwAw⟩ := agingMeans_chain hx hw hw_pos hh hw_int hh_int hlog_int
    hinv_int hmul_int hwlog_int hdiv_int
  exact ⟨⟨min_le_left _ _, (min_le_left _ _).trans hHG, (min_le_left _ _).trans (hHG.trans hGA),
      min_le_right _ _, (min_le_right _ _).trans hHwGw,
      (min_le_right _ _).trans (hHwGw.trans hGwAw)⟩,
    ⟨(hHG.trans hGA).trans (le_max_left _ _), hGA.trans (le_max_left _ _), le_max_left _ _,
      (hHwGw.trans hGwAw).trans (le_max_right _ _), hGwAw.trans (le_max_right _ _),
      le_max_right _ _⟩⟩
end GlobalBounds

/-! ### 4. Iterated weighted hazard means and repaired bounds -/

section IteratedHazard
/-- Iterated weighted hazard rate $h_k(x) = w(x)^k h(x)$. -/
noncomputable def iteratedHazard (w h : ℝ → ℝ) (k : ℕ) (x : ℝ) : ℝ := (w x) ^ k * h x

/-- Definitional expansion of `iteratedHazard`. -/
theorem iteratedHazard_def (w h : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    iteratedHazard w h k x = (w x) ^ k * h x := by rfl

/-- Zero-step iterated hazard reduces to `h`. -/
@[simp] theorem iteratedHazard_zero (w h : ℝ → ℝ) (x : ℝ) :
    iteratedHazard w h 0 x = h x := by simp [iteratedHazard_def]

/-- Inductive recurrence `iteratedHazard w h (k + 1) x = w x * iteratedHazard w h k x`. -/
theorem iteratedHazard_succ (w h : ℝ → ℝ) (k : ℕ) (x : ℝ) :
    iteratedHazard w h (k + 1) x = w x * iteratedHazard w h k x := by
  simp [iteratedHazard_def, pow_succ', mul_assoc]

private theorem weightedAFR_iteratedHazard_prep (k : ℕ) {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u)
      volume 0 x) (hkmul_int : IntervalIntegrable (fun u ↦ w u * iteratedHazard w h k u)
      volume 0 x) :
    (0 < ∫ u in (0 : ℝ)..x, w u) ∧ (0 < ∫ u in (0 : ℝ)..x, w u * h u) ∧
    (weightedAFR w (iteratedHazard w h k) x / weightedAFR w h x =
      (∫ u in (0 : ℝ)..x, (w u) ^ (k + 1) * h u) / (∫ u in (0 : ℝ)..x, w u * h u)) ∧
    IntervalIntegrable (fun u ↦ (w u) ^ (k + 1) * h u) volume 0 x := by
  have hw_pos := intervalIntegral_pos_of_pos_on hx hw hw_int
  refine ⟨hw_pos, intervalIntegral_pos_of_pos_on hx (fun u hu ↦ mul_pos (hw u hu) (hh u hu))
    hmul_int, ?_, hkmul_int.congr_ae (Eventually.of_forall fun u ↦ by
      dsimp only; rw [iteratedHazard_def, pow_succ']; ring)⟩
  rw [weightedAFR_def, weightedAFR_def, div_div_div_cancel_right₀ hw_pos.ne',
    intervalIntegral.integral_congr (g := fun u ↦ (w u) ^ (k + 1) * h u) fun u _ ↦ by
      dsimp only; rw [iteratedHazard_def, pow_succ']; ring]

/-- Repaired same-direction ratio bound for iterated weighted arithmetic mean failure rates. -/
theorem div_pow_le_weightedAFR_iteratedHazard_div_of_monovaryOn (k : ℕ) {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hpow_int : IntervalIntegrable (fun u ↦ (w u) ^ (k + 1))
      volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x) (hkmul_int :
      IntervalIntegrable (fun u ↦ w u * iteratedHazard w h k u) volume 0 x) (hmono : MonovaryOn w
      h (Set.Ioc 0 x)) : (∫ u in (0 : ℝ)..x, (w u) ^ (k + 1)) / (∫ u in (0 : ℝ)..x, w u) ≤
      weightedAFR w (iteratedHazard w h k) x / weightedAFR w h x := by
  obtain ⟨hw_pos, hwh_pos, hratio, hkmul'⟩ :=
    weightedAFR_iteratedHazard_prep k hx hw hh hw_int hmul_int hkmul_int
  rw [hratio, div_le_div_iff₀ hw_pos hwh_pos]; simpa using
    intervalIntegral_wijsman_mul_le_mul_of_monovaryOn (f₁ := fun u ↦ (w u) ^ (k + 1)) (f₂ := w)
      (g₁ := h) (g₂ := fun _ ↦ 1) hx.le hw (fun _ _ ↦ zero_lt_one) hkmul'
      (by simpa using hpow_int) hmul_int (by simpa using hw_int) fun u hu v hv huv ↦ by
        dsimp only; rw [pow_succ, mul_div_cancel_right₀ _ (hw u hu).ne', pow_succ,
          mul_div_cancel_right₀ _ (hw v hv).ne']
        exact pow_le_pow_left₀ (hw u hu).le (hmono hu hv (by simpa using huv)) k

/-- Repaired opposite-direction ratio bound for iterated weighted arithmetic mean failure rates. -/
theorem weightedAFR_iteratedHazard_div_le_div_pow_of_antivaryOn (k : ℕ) {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hpow_int : IntervalIntegrable (fun u ↦ (w u) ^ (k + 1))
      volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u) volume 0 x) (hkmul_int :
      IntervalIntegrable (fun u ↦ w u * iteratedHazard w h k u) volume 0 x) (hanti : AntivaryOn w
      h (Set.Ioc 0 x)) : weightedAFR w (iteratedHazard w h k) x / weightedAFR w h x ≤
      (∫ u in (0 : ℝ)..x, (w u) ^ (k + 1)) / (∫ u in (0 : ℝ)..x, w u) := by
  obtain ⟨hw_pos, hwh_pos, hratio, hkmul'⟩ :=
    weightedAFR_iteratedHazard_prep k hx hw hh hw_int hmul_int hkmul_int
  rw [hratio, div_le_div_iff₀ hwh_pos hw_pos]; simpa using
    intervalIntegral_wijsman_mul_le_mul_of_antivaryOn (f₁ := fun u ↦ (w u) ^ (k + 1)) (f₂ := w)
      (g₁ := h) (g₂ := fun _ ↦ 1) hx.le hw (fun _ _ ↦ zero_lt_one) hkmul'
      (by simpa using hpow_int) hmul_int (by simpa using hw_int) fun u hu v hv huv ↦ by
        dsimp only; rw [pow_succ, mul_div_cancel_right₀ _ (hw v hv).ne', pow_succ,
          mul_div_cancel_right₀ _ (hw u hu).ne']
        exact pow_le_pow_left₀ (hw v hv).le (hanti hu hv (by simpa using huv)) k

private theorem weightedGFR_iteratedHazard_eq (k : ℕ) {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hwlogw_int :
      IntervalIntegrable (fun u ↦ w u * Real.log (w u)) volume 0 x) (hwlogh_int :
      IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) :
    weightedGFR w (iteratedHazard w h k) x = weightedGFR w h x * Real.exp
      ((k : ℝ) * (∫ u in (0 : ℝ)..x, w u * Real.log (w u)) / (∫ u in (0 : ℝ)..x, w u)) := by
  have hcongr : ∫ u in (0 : ℝ)..x, w u * Real.log (iteratedHazard w h k u) =
      ∫ u in (0 : ℝ)..x, ((k : ℝ) * (w u * Real.log (w u)) + w u * Real.log (h u)) := by
    rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
    rw [iteratedHazard_def, Real.log_mul (pow_pos (hw u hu) k).ne' (hh u hu).ne', Real.log_pow]
    ring
  rw [weightedGFR_def, weightedGFR_def, hcongr, intervalIntegral.integral_add
    (hwlogw_int.const_mul (k : ℝ)) hwlogh_int, intervalIntegral.integral_const_mul, add_div,
    Real.exp_add, mul_comm (Real.exp _)]

/-- Lower bound for the ratio of iterated weighted geometric mean failure rates for any positive
weight function `w` and positive hazard rate `h`. -/
theorem exp_mul_integral_log_le_weightedGFR_iteratedHazard_div (k : ℕ) {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hlogw_int : IntervalIntegrable (fun u ↦ Real.log (w u))
      volume 0 x) (hwlogw_int : IntervalIntegrable (fun u ↦ w u * Real.log (w u)) volume 0 x)
    (hwlogh_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x) :
    Real.exp ((k : ℝ) / x * ∫ u in (0 : ℝ)..x, Real.log (w u)) ≤
      weightedGFR w (iteratedHazard w h k) x / weightedGFR w h x := by
  rw [weightedGFR_iteratedHazard_eq k hx hw hh hwlogw_int hwlogh_int,
    mul_div_cancel_left₀ _ (weightedGFR_pos w h x).ne', Real.exp_le_exp]
  have hwijs := intervalIntegral_wijsman_div_le_div_of_monovaryOn (f₁ := w) (f₂ := fun _ ↦ 1)
    (g₁ := fun u ↦ Real.log (w u)) (g₂ := fun _ ↦ 1) hx.le (fun _ _ ↦ zero_lt_one)
    (fun _ _ ↦ zero_lt_one) hwlogw_int (by simpa using hw_int) (by simpa using hlogw_int)
    intervalIntegrable_const (by simpa using intervalIntegral_pos_of_pos_on hx hw hw_int)
    (by simpa using hx) (by simpa using monovaryOn_self_log hw)
  simp only [mul_one, one_mul, intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hwijs
  calc (k : ℝ) / x * ∫ u in (0 : ℝ)..x, Real.log (w u)
      = (k : ℝ) * ((∫ u in (0 : ℝ)..x, Real.log (w u)) / x) := by ring
    _ ≤ (k : ℝ) * ((∫ u in (0 : ℝ)..x, w u * Real.log (w u)) / (∫ u in (0 : ℝ)..x, w u)) :=
        mul_le_mul_of_nonneg_left hwijs (Nat.cast_nonneg k)
    _ = (k : ℝ) * (∫ u in (0 : ℝ)..x, w u * Real.log (w u)) / (∫ u in (0 : ℝ)..x, w u) := by ring

/-- Limiting behavior: when `1 < w u` on `(0, x]`, `weightedGFR w (iteratedHazard w h k) x`
diverges to `+∞` as `k → ∞`. -/
theorem tendsto_weightedGFR_iteratedHazard_atTop {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 1 < w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hwlogw_int : IntervalIntegrable
      (fun u ↦ w u * Real.log (w u)) volume 0 x) (hwlogh_int : IntervalIntegrable
      (fun u ↦ w u * Real.log (h u)) volume 0 x) :
    Tendsto (fun k : ℕ ↦ weightedGFR w (iteratedHazard w h k) x) atTop atTop := by
  have hw_pos : ∀ u ∈ Set.Ioc 0 x, 0 < w u := fun u hu ↦ zero_lt_one.trans (hw u hu)
  have hwlogw_pos : ∀ u ∈ Set.Ioc 0 x, 0 < w u * Real.log (w u) := fun u hu ↦
    mul_pos (hw_pos u hu) (Real.log_pos (hw u hu))
  have hr_pos : 0 < (∫ u in (0 : ℝ)..x, w u * Real.log (w u)) / (∫ u in (0 : ℝ)..x, w u) :=
    div_pos (intervalIntegral_pos_of_pos_on hx hwlogw_pos hwlogw_int)
      (intervalIntegral_pos_of_pos_on hx hw_pos hw_int)
  rw [show (fun k : ℕ ↦ weightedGFR w (iteratedHazard w h k) x) = fun k : ℕ ↦
      weightedGFR w h x * Real.exp ((k : ℝ) * ((∫ u in (0 : ℝ)..x, w u * Real.log (w u)) /
        (∫ u in (0 : ℝ)..x, w u))) from funext fun k ↦ by
    rw [weightedGFR_iteratedHazard_eq k hx hw_pos hh hwlogw_int hwlogh_int, mul_div_assoc]]
  exact Filter.Tendsto.const_mul_atTop (weightedGFR_pos w h x)
    (Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hr_pos))

private theorem weightedHFR_iteratedHazard_prep {k : ℕ} (hk : 1 ≤ k) {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hpow_inv_int : IntervalIntegrable
      (fun u ↦ ((w u) ^ (k - 1))⁻¹) volume 0 x) (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u)
      volume 0 x) (hkdiv_int : IntervalIntegrable (fun u ↦ w u / iteratedHazard w h k u)
      volume 0 x) :
    (0 < ∫ u in (0 : ℝ)..x, w u / iteratedHazard w h k u) ∧ (0 < ∫ u in (0 : ℝ)..x,
      ((w u) ^ (k - 1))⁻¹) ∧ (weightedHFR w (iteratedHazard w h k) x / weightedHFR w h x =
      (∫ u in (0 : ℝ)..x, w u / h u) / (∫ u in (0 : ℝ)..x, w u / iteratedHazard w h k u)) ∧
    (∫ u in (0 : ℝ)..x, ((w u) ^ (k - 1))⁻¹ / h u = ∫ u in (0 : ℝ)..x,
      w u / iteratedHazard w h k u) ∧ IntervalIntegrable (fun u ↦ ((w u) ^ (k - 1))⁻¹ * (h u)⁻¹)
      volume 0 x := by
  have hD2_pos := intervalIntegral_pos_of_pos_on hx (fun u hu ↦ div_pos (hw u hu)
    (mul_pos (pow_pos (hw u hu) k) (hh u hu))) hkdiv_int
  have hpt : ∀ u ∈ Set.Ioc 0 x, ((w u) ^ (k - 1))⁻¹ * (h u)⁻¹ = w u / iteratedHazard w h k u := by
    intro u hu; rw [iteratedHazard_def, show (w u) ^ k = (w u) ^ (k - 1) * w u from by
      conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ]]
    field_simp [(hw u hu).ne', (hh u hu).ne', pow_ne_zero (k - 1) (hw u hu).ne']
  refine ⟨hD2_pos, intervalIntegral_pos_of_pos_on hx (fun u hu ↦ inv_pos.mpr (pow_pos (hw u hu) _))
    hpow_inv_int, ?_, ?_, ?_⟩
  · rw [weightedHFR_def, weightedHFR_def]; field_simp [(intervalIntegral_pos_of_pos_on hx hw
      hw_int).ne', (intervalIntegral_pos_of_pos_on hx (fun u hu ↦ div_pos (hw u hu) (hh u hu))
      hdiv_int).ne', hD2_pos.ne']
  · rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
    exact setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ by rw [div_eq_mul_inv]; exact hpt u hu
  · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx.le).mp hkdiv_int).congr_fun
      (fun u hu ↦ (hpt u hu).symm) measurableSet_Ioc

/-- Repaired same-direction ratio bound for iterated weighted harmonic mean failure rates. -/
theorem weightedHFR_iteratedHazard_div_le_of_monovaryOn {k : ℕ} (hk : 1 ≤ k) {w h : ℝ → ℝ}
    {x : ℝ} (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u)
    (hw_int : IntervalIntegrable w volume 0 x) (hpow_inv_int : IntervalIntegrable
      (fun u ↦ ((w u) ^ (k - 1))⁻¹) volume 0 x) (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u)
      volume 0 x) (hkdiv_int : IntervalIntegrable (fun u ↦ w u / iteratedHazard w h k u)
      volume 0 x) (hmono : MonovaryOn w h (Set.Ioc 0 x)) :
    weightedHFR w (iteratedHazard w h k) x / weightedHFR w h x ≤
      (∫ u in (0 : ℝ)..x, w u) / (∫ u in (0 : ℝ)..x, ((w u) ^ (k - 1))⁻¹) := by
  obtain ⟨hD2_pos, hP_pos, hratio, hcongr, hmul_int⟩ :=
    weightedHFR_iteratedHazard_prep hk hx hw hh hw_int hpow_inv_int hdiv_int hkdiv_int
  rw [hratio, div_le_div_iff₀ hD2_pos hP_pos, ← hcongr]; simpa [mul_one, ← div_eq_mul_inv] using
    intervalIntegral_wijsman_mul_le_mul_of_antivaryOn (f₁ := w) (f₂ := fun u ↦ ((w u) ^ (k - 1))⁻¹)
      (g₁ := fun u ↦ (h u)⁻¹) (g₂ := fun _ ↦ 1) hx.le
      (fun u hu ↦ inv_pos.mpr (pow_pos (hw u hu) _)) (fun _ _ ↦ zero_lt_one)
      (by simpa [div_eq_mul_inv] using hdiv_int) (by simpa using hw_int) hmul_int
      (by simpa using hpow_inv_int) fun u hu v hv huv ↦ by
        dsimp only; have hvu := (inv_lt_inv₀ (hh u hu) (hh v hv)).mp (by simpa using huv)
        rw [div_inv_eq_mul, ← pow_succ', Nat.sub_add_cancel hk, div_inv_eq_mul, ← pow_succ',
          Nat.sub_add_cancel hk]; exact pow_le_pow_left₀ (hw v hv).le (hmono hv hu hvu) k

/-- Repaired opposite-direction ratio bound for iterated weighted harmonic mean failure rates. -/
theorem le_weightedHFR_iteratedHazard_div_of_antivaryOn {k : ℕ} (hk : 1 ≤ k) {w h : ℝ → ℝ}
    {x : ℝ} (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u)
    (hw_int : IntervalIntegrable w volume 0 x) (hpow_inv_int : IntervalIntegrable
      (fun u ↦ ((w u) ^ (k - 1))⁻¹) volume 0 x) (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u)
      volume 0 x) (hkdiv_int : IntervalIntegrable (fun u ↦ w u / iteratedHazard w h k u)
      volume 0 x) (hanti : AntivaryOn w h (Set.Ioc 0 x)) :
    (∫ u in (0 : ℝ)..x, w u) / (∫ u in (0 : ℝ)..x, ((w u) ^ (k - 1))⁻¹) ≤
      weightedHFR w (iteratedHazard w h k) x / weightedHFR w h x := by
  obtain ⟨hD2_pos, hP_pos, hratio, hcongr, hmul_int⟩ :=
    weightedHFR_iteratedHazard_prep hk hx hw hh hw_int hpow_inv_int hdiv_int hkdiv_int
  rw [hratio, div_le_div_iff₀ hP_pos hD2_pos, ← hcongr]; simpa [mul_one, ← div_eq_mul_inv] using
    intervalIntegral_wijsman_mul_le_mul_of_monovaryOn (f₁ := w) (f₂ := fun u ↦ ((w u) ^ (k - 1))⁻¹)
      (g₁ := fun u ↦ (h u)⁻¹) (g₂ := fun _ ↦ 1) hx.le
      (fun u hu ↦ inv_pos.mpr (pow_pos (hw u hu) _)) (fun _ _ ↦ zero_lt_one)
      (by simpa [div_eq_mul_inv] using hdiv_int) (by simpa using hw_int) hmul_int
      (by simpa using hpow_inv_int) fun u hu v hv huv ↦ by
        dsimp only; have hvu := (inv_lt_inv₀ (hh u hu) (hh v hv)).mp (by simpa using huv)
        rw [div_inv_eq_mul, ← pow_succ', Nat.sub_add_cancel hk, div_inv_eq_mul, ← pow_succ',
          Nat.sub_add_cancel hk]; exact pow_le_pow_left₀ (hw u hu).le (hanti hv hu hvu) k

private theorem le_iteratedHazard {w h : ℝ → ℝ} {k : ℕ} {u : ℝ} (hw1 : 1 ≤ w u) (hh : 0 ≤ h u) :
    h u ≤ iteratedHazard w h k u := by
  rw [iteratedHazard_def]; exact le_mul_of_one_le_left hh (one_le_pow₀ hw1)

private theorem iteratedHazard_le {w h : ℝ → ℝ} {k : ℕ} {u : ℝ} (hw0 : 0 ≤ w u) (hw1 : w u ≤ 1)
    (hh : 0 ≤ h u) : iteratedHazard w h k u ≤ h u := by
  rw [iteratedHazard_def]; exact mul_le_of_le_one_left hh (pow_le_one₀ hw0 hw1)

/-- Pointwise `1 ≤ w` on `(0, x]` increases `weightedAFR` under iterated hazard. -/
theorem weightedAFR_le_weightedAFR_iteratedHazard (k : ℕ) {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw1 : ∀ u ∈ Set.Ioc 0 x, 1 ≤ w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u)
      volume 0 x) (hkmul_int : IntervalIntegrable (fun u ↦ w u * iteratedHazard w h k u)
      volume 0 x) : weightedAFR w h x ≤ weightedAFR w (iteratedHazard w h k) x := by
  have hpos : ∀ u ∈ Set.Ioc 0 x, 0 < w u := fun u hu ↦ zero_lt_one.trans_le (hw1 u hu)
  rw [weightedAFR_def, weightedAFR_def]; refine div_le_div_of_nonneg_right ?_
    (intervalIntegral_pos_of_pos_on hx hpos hw_int).le
  rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
  exact setIntegral_mono_on hmul_int.1 hkmul_int.1 measurableSet_Ioc fun u hu ↦
    mul_le_mul_of_nonneg_left (le_iteratedHazard (hw1 u hu) (hh u hu).le) (hpos u hu).le

/-- Pointwise `w ≤ 1` on `(0, x]` decreases `weightedAFR` under iterated hazard. -/
theorem weightedAFR_iteratedHazard_le_weightedAFR (k : ℕ) {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hw1 : ∀ u ∈ Set.Ioc 0 x, w u ≤ 1) (hh : ∀ u ∈ Set.Ioc 0 x,
      0 < h u) (hw_int : IntervalIntegrable w volume 0 x) (hmul_int : IntervalIntegrable
      (fun u ↦ w u * h u) volume 0 x) (hkmul_int : IntervalIntegrable
      (fun u ↦ w u * iteratedHazard w h k u) volume 0 x) :
    weightedAFR w (iteratedHazard w h k) x ≤ weightedAFR w h x := by
  rw [weightedAFR_def, weightedAFR_def]; refine div_le_div_of_nonneg_right ?_
    (intervalIntegral_pos_of_pos_on hx hw hw_int).le
  rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
  exact setIntegral_mono_on hkmul_int.1 hmul_int.1 measurableSet_Ioc fun u hu ↦
    mul_le_mul_of_nonneg_left (iteratedHazard_le (hw u hu).le (hw1 u hu) (hh u hu).le)
      (hw u hu).le

/-- Pointwise `1 ≤ w` on `(0, x]` increases `weightedHFR` under iterated hazard. -/
theorem weightedHFR_le_weightedHFR_iteratedHazard (k : ℕ) {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw1 : ∀ u ∈ Set.Ioc 0 x, 1 ≤ w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u)
      volume 0 x) (hkdiv_int : IntervalIntegrable (fun u ↦ w u / iteratedHazard w h k u)
      volume 0 x) : weightedHFR w h x ≤ weightedHFR w (iteratedHazard w h k) x := by
  have hpos : ∀ u ∈ Set.Ioc 0 x, 0 < w u := fun u hu ↦ zero_lt_one.trans_le (hw1 u hu)
  rw [weightedHFR_def, weightedHFR_def]; refine div_le_div_of_nonneg_left
    (intervalIntegral_pos_of_pos_on hx hpos hw_int).le (intervalIntegral_pos_of_pos_on hx
      (fun u hu ↦ div_pos (hpos u hu) (mul_pos (pow_pos (hpos u hu) k) (hh u hu))) hkdiv_int) ?_
  rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
  exact setIntegral_mono_on hkdiv_int.1 hdiv_int.1 measurableSet_Ioc fun u hu ↦
    div_le_div_of_nonneg_left (hpos u hu).le (hh u hu) (le_iteratedHazard (hw1 u hu) (hh u hu).le)

/-- Pointwise `w ≤ 1` on `(0, x]` decreases `weightedHFR` under iterated hazard. -/
theorem weightedHFR_iteratedHazard_le_weightedHFR (k : ℕ) {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hw1 : ∀ u ∈ Set.Ioc 0 x, w u ≤ 1) (hh : ∀ u ∈ Set.Ioc 0 x,
      0 < h u) (hw_int : IntervalIntegrable w volume 0 x) (hdiv_int : IntervalIntegrable
      (fun u ↦ w u / h u) volume 0 x) (hkdiv_int : IntervalIntegrable
      (fun u ↦ w u / iteratedHazard w h k u) volume 0 x) :
    weightedHFR w (iteratedHazard w h k) x ≤ weightedHFR w h x := by
  rw [weightedHFR_def, weightedHFR_def]; refine div_le_div_of_nonneg_left
    (intervalIntegral_pos_of_pos_on hx hw hw_int).le
    (intervalIntegral_pos_of_pos_on hx (fun u hu ↦ div_pos (hw u hu) (hh u hu)) hdiv_int) ?_
  rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
  exact setIntegral_mono_on hdiv_int.1 hkdiv_int.1 measurableSet_Ioc fun u hu ↦
    div_le_div_of_nonneg_left (hw u hu).le (mul_pos (pow_pos (hw u hu) k) (hh u hu))
      (iteratedHazard_le (hw u hu).le (hw1 u hu) (hh u hu).le)

/-- Repaired same-direction arithmetic mean bound for iterated hazard when `1 ≤ w` on `(0, x]`. -/
theorem unweightedAFR_le_weightedAFR_iteratedHazard_of_monovaryOn (k : ℕ) {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw1 : ∀ u ∈ Set.Ioc 0 x, 1 ≤ w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hh_int : IntervalIntegrable h volume 0 x) (hmul_int :
      IntervalIntegrable (fun u ↦ w u * h u) volume 0 x) (hkmul_int : IntervalIntegrable
      (fun u ↦ w u * iteratedHazard w h k u) volume 0 x) (hmono : MonovaryOn w h (Set.Ioc 0 x)) :
    unweightedAFR h x ≤ weightedAFR w (iteratedHazard w h k) x :=
  (unweightedAFR_le_weightedAFR_of_monovaryOn hx (intervalIntegral_pos_of_pos_on hx
      (fun u hu ↦ zero_lt_one.trans_le (hw1 u hu)) hw_int) hw_int hh_int hmul_int hmono).trans
    (weightedAFR_le_weightedAFR_iteratedHazard k hx hw1 hh hw_int hmul_int hkmul_int)

/-- Repaired same-direction harmonic mean bound for iterated hazard when `1 ≤ w` on `(0, x]`. -/
theorem unweightedHFR_le_weightedHFR_iteratedHazard_of_monovaryOn (k : ℕ) {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw1 : ∀ u ∈ Set.Ioc 0 x, 1 ≤ w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hinv_int : IntervalIntegrable (fun u ↦ (h u)⁻¹) volume 0 x)
    (hdiv_int : IntervalIntegrable (fun u ↦ w u / h u) volume 0 x) (hkdiv_int : IntervalIntegrable
      (fun u ↦ w u / iteratedHazard w h k u) volume 0 x) (hmono : MonovaryOn w h (Set.Ioc 0 x)) :
    unweightedHFR h x ≤ weightedHFR w (iteratedHazard w h k) x :=
  (unweightedHFR_le_weightedHFR_of_monovaryOn hx (fun u hu ↦ (zero_lt_one.trans_le (hw1 u hu)).le)
      (intervalIntegral_pos_of_pos_on hx (fun u hu ↦ zero_lt_one.trans_le (hw1 u hu)) hw_int) hh
      hw_int hinv_int hdiv_int hmono).trans
    (weightedHFR_le_weightedHFR_iteratedHazard k hx hw1 hh hw_int hdiv_int hkdiv_int)

/-- Repaired opposite-direction arithmetic mean bound for iterated hazard when `w ≤ 1`. -/
theorem weightedAFR_iteratedHazard_le_unweightedAFR_of_antivaryOn (k : ℕ) {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hw1 : ∀ u ∈ Set.Ioc 0 x, w u ≤ 1) (hh :
      ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int : IntervalIntegrable w volume 0 x) (hh_int :
      IntervalIntegrable h volume 0 x) (hmul_int : IntervalIntegrable (fun u ↦ w u * h u)
      volume 0 x) (hkmul_int : IntervalIntegrable (fun u ↦ w u * iteratedHazard w h k u)
      volume 0 x) (hanti : AntivaryOn w h (Set.Ioc 0 x)) :
    weightedAFR w (iteratedHazard w h k) x ≤ unweightedAFR h x :=
  (weightedAFR_iteratedHazard_le_weightedAFR k hx hw hw1 hh hw_int hmul_int hkmul_int).trans
    (weightedAFR_le_unweightedAFR_of_antivaryOn hx (intervalIntegral_pos_of_pos_on hx hw hw_int)
      hw_int hh_int hmul_int hanti)

/-- Repaired opposite-direction harmonic mean bound for iterated hazard when `w ≤ 1`. -/
theorem weightedHFR_iteratedHazard_le_unweightedHFR_of_antivaryOn (k : ℕ) {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw : ∀ u ∈ Set.Ioc 0 x, 0 < w u) (hw1 : ∀ u ∈ Set.Ioc 0 x, w u ≤ 1) (hh :
      ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int : IntervalIntegrable w volume 0 x) (hinv_int :
      IntervalIntegrable (fun u ↦ (h u)⁻¹) volume 0 x) (hdiv_int : IntervalIntegrable
      (fun u ↦ w u / h u) volume 0 x) (hkdiv_int : IntervalIntegrable
      (fun u ↦ w u / iteratedHazard w h k u) volume 0 x) (hanti : AntivaryOn w h (Set.Ioc 0 x)) :
    weightedHFR w (iteratedHazard w h k) x ≤ unweightedHFR h x :=
  (weightedHFR_iteratedHazard_le_weightedHFR k hx hw hw1 hh hw_int hdiv_int hkdiv_int).trans
    (weightedHFR_le_unweightedHFR_of_antivaryOn hx (fun u hu ↦ (hw u hu).le)
      (intervalIntegral_pos_of_pos_on hx hw hw_int) hh hw_int hinv_int hdiv_int hanti)

/-- Pointwise `1 ≤ w` on `(0, x]` increases `weightedGFR` under iterated hazard. -/
theorem weightedGFR_le_weightedGFR_iteratedHazard (k : ℕ) {w h : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hw1 : ∀ u ∈ Set.Ioc 0 x, 1 ≤ w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hwlog_int : IntervalIntegrable
      (fun u ↦ w u * Real.log (h u)) volume 0 x) (hwlogk_int : IntervalIntegrable
      (fun u ↦ w u * Real.log (iteratedHazard w h k u)) volume 0 x) :
    weightedGFR w h x ≤ weightedGFR w (iteratedHazard w h k) x := by
  have hpos : ∀ u ∈ Set.Ioc 0 x, 0 < w u := fun u hu ↦ zero_lt_one.trans_le (hw1 u hu)
  rw [weightedGFR_def, weightedGFR_def, Real.exp_le_exp]; refine div_le_div_of_nonneg_right ?_
    (intervalIntegral_pos_of_pos_on hx hpos hw_int).le
  rw [intervalIntegral.integral_of_le hx.le, intervalIntegral.integral_of_le hx.le]
  exact setIntegral_mono_on hwlog_int.1 hwlogk_int.1 measurableSet_Ioc fun u hu ↦
    mul_le_mul_of_nonneg_left (Real.log_le_log (hh u hu)
      (le_iteratedHazard (hw1 u hu) (hh u hu).le)) (hpos u hu).le

/-- Same-direction geometric mean bound for iterated hazard when `1 ≤ w` and `0 < h`. -/
theorem unweightedGFR_le_weightedGFR_iteratedHazard_of_monovaryOn (k : ℕ) {w h : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hw1 : ∀ u ∈ Set.Ioc 0 x, 1 ≤ w u) (hh : ∀ u ∈ Set.Ioc 0 x, 0 < h u) (hw_int :
      IntervalIntegrable w volume 0 x) (hlog_int : IntervalIntegrable (fun u ↦ Real.log (h u))
      volume 0 x) (hwlog_int : IntervalIntegrable (fun u ↦ w u * Real.log (h u)) volume 0 x)
    (hwlogk_int : IntervalIntegrable (fun u ↦ w u * Real.log (iteratedHazard w h k u)) volume 0 x)
    (hmono : MonovaryOn w h (Set.Ioc 0 x)) :
    unweightedGFR h x ≤ weightedGFR w (iteratedHazard w h k) x :=
  (unweightedGFR_le_weightedGFR_of_monovaryOn hx (intervalIntegral_pos_of_pos_on hx
      (fun u hu ↦ zero_lt_one.trans_le (hw1 u hu)) hw_int) hh hw_int hlog_int hwlog_int hmono).trans
    (weightedGFR_le_weightedGFR_iteratedHazard k hx hw1 hh hw_int hwlog_int hwlogk_int)

/-- Same-direction geometric mean bound for iterated hazard when `1 ≤ h` and `1 ≤ w`. -/
theorem unweightedGFR_le_weightedGFR_iteratedHazard_of_monovaryOn_of_one_le (k : ℕ) {w h : ℝ → ℝ}
    {x : ℝ} (hx : 0 < x) (hw1 : ∀ u ∈ Set.Ioc 0 x, 1 ≤ w u) (hh1 : ∀ u ∈ Set.Ioc 0 x, 1 ≤ h u)
    (hw_int : IntervalIntegrable w volume 0 x) (hlog_int : IntervalIntegrable
      (fun u ↦ Real.log (h u)) volume 0 x) (hwlog_int : IntervalIntegrable
      (fun u ↦ w u * Real.log (h u)) volume 0 x) (hwlogk_int : IntervalIntegrable
      (fun u ↦ w u * Real.log (iteratedHazard w h k u)) volume 0 x)
    (hmono : MonovaryOn w h (Set.Ioc 0 x)) :
    unweightedGFR h x ≤ weightedGFR w (iteratedHazard w h k) x :=
  unweightedGFR_le_weightedGFR_iteratedHazard_of_monovaryOn k hx hw1
    (fun u hu ↦ zero_lt_one.trans_le (hh1 u hu)) hw_int hlog_int hwlog_int hwlogk_int hmono
end IteratedHazard

/-! ### 5. Source discrepancy counterexamples on genuine probability measures -/

section ErrataCounterexamples
private theorem linearHazard_props :
    IsProbabilityMeasure (weightedSurvivalMeasure (fun _ ↦ (1 : ℝ)) (fun t ↦ 1 + t)) ∧
    (∀ t > 0, hazardRate (weightedSurvivalMeasure (fun _ ↦ (1 : ℝ)) (fun t ↦ 1 + t)) t = 1 + t) ∧
    StrictMonoOn (hazardRate (weightedSurvivalMeasure (fun _ ↦ (1 : ℝ)) (fun t ↦ 1 + t)))
      (Set.Ioc 0 1) := by
  have hc : ContinuousOn (fun u : ℝ ↦ (1 : ℝ) * (1 + u)) (Set.Ici 0) := by fun_prop
  have htop : Tendsto (fun x ↦ ∫ u in (0 : ℝ)..x, (1 : ℝ) * (1 + u)) atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    calc x = ∫ _ in (0 : ℝ)..x, (1 : ℝ) := by simp
      _ ≤ ∫ u in (0 : ℝ)..x, (1 : ℝ) * (1 + u) := intervalIntegral.integral_mono_on hx
        intervalIntegrable_const ((hc.mono Set.Icc_subset_Ici_self).intervalIntegrable_of_Icc hx)
        fun u hu ↦ by simp only [one_mul]; linarith [hu.1]
  have hh : ∀ t > 0, hazardRate (weightedSurvivalMeasure (fun _ ↦ (1 : ℝ)) (fun t ↦ 1 + t)) t =
      1 + t := by
    intro t ht; simpa using hazardRate_weightedSurvivalMeasure (fun _ _ ↦ zero_le_one)
      (fun u hu ↦ by linarith [Set.mem_Ici.mp hu]) hc htop ht
  exact ⟨isProbabilityMeasure_weightedSurvivalMeasure (fun _ _ ↦ zero_le_one)
    (fun u hu ↦ by linarith [Set.mem_Ici.mp hu]) hc htop, hh,
    fun _ hu _ hv huv ↦ by rw [hh _ hu.1, hh _ hv.1]; linarith⟩

private theorem integral_Ioc_01_const (f : ℝ → ℝ) (c₀ : ℝ)
    (hf : ∀ u ∈ Set.Ioc (0 : ℝ) 1, f u = c₀) : ∫ u in (0 : ℝ)..1, f u = c₀ := by
  rw [intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc hf]; simp

private theorem cont_int_01 {g : ℝ → ℝ} (hg : Continuous g) :
    IntervalIntegrable g volume 0 1 := hg.intervalIntegrable 0 1

private theorem integral_Ioc_01_poly3 (f : ℝ → ℝ) (a b c d : ℝ)
    (hf : ∀ u ∈ Set.Ioc (0 : ℝ) 1, f u = a + b * u + c * u ^ 2 + d * u ^ 3) :
    ∫ u in (0 : ℝ)..1, f u = a + b / 2 + c / 3 + d / 4 := by
  rw [intervalIntegral.integral_of_le zero_le_one,
    setIntegral_congr_fun measurableSet_Ioc hf, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun t ↦ a * t + b / 2 * t ^ 2 + c / 3 * t ^ 3 +
      d / 4 * t ^ 4) (a + b * u + c * u ^ 2 + d * u ^ 3) u := fun u _ ↦
    (((((hasDerivAt_id u).const_mul a).add ((hasDerivAt_pow 2 u).const_mul (b / 2))).add
      ((hasDerivAt_pow 3 u).const_mul (c / 3))).add
      ((hasDerivAt_pow 4 u).const_mul (d / 4))).congr_deriv (by simp; ring)
  have hev := intervalIntegral.integral_eq_sub_of_hasDerivAt hd (cont_int_01 (by fun_prop))
  norm_num at hev; linarith

private theorem integral_inv_sq_and_inv_01 :
    (∫ u in (0 : ℝ)..1, ((1 + u) ^ 2)⁻¹ = 1 / 2) ∧ (∫ u in (0 : ℝ)..1, (1 + u)⁻¹ = Real.log 2) := by
  have hd1 : ∀ u : ℝ, HasDerivAt (fun t : ℝ ↦ 1 + t) 1 u := fun u ↦ by
    simpa using (hasDerivAt_id u).const_add (1 : ℝ)
  have hu_pos : ∀ {u : ℝ}, u ∈ Set.uIcc (0 : ℝ) 1 → 0 < 1 + u := fun {u} hu ↦ by
    have hu0 : 0 ≤ u := (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hu).1; linarith
  have hc1 : ContinuousOn (fun u : ℝ ↦ ((1 + u) ^ 2)⁻¹) (Set.Icc 0 1) :=
    ((continuousOn_const.add continuousOn_id).pow 2).inv₀ fun u hu ↦
      pow_ne_zero 2 (by change 1 + u ≠ 0; linarith [hu.1])
  have hc2 : ContinuousOn (fun u : ℝ ↦ (1 + u)⁻¹) (Set.Icc 0 1) :=
    (continuousOn_const.add continuousOn_id).inv₀ fun u hu ↦ by change 1 + u ≠ 0; linarith [hu.1]
  have i1 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ((hd1 u).inv
    (hu_pos hu).ne').neg.congr_deriv (by ring)) (hc1.intervalIntegrable_of_Icc zero_le_one)
  have i2 := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u hu ↦ ((hd1 u).log
    (hu_pos hu).ne').congr_deriv (by simp)) (hc2.intervalIntegrable_of_Icc zero_le_one)
  exact ⟨by rw [i1]; norm_num, by rw [i2]; norm_num⟩

/-- Same-direction counterexample on `weightedSurvivalMeasure (fun _ ↦ 1) (fun t ↦ 1 + t)`
with `w u = 10 + u` (`k = 1, x = 1`), refuting the printed upper bound and inverted ratio. -/
theorem erratum_theorem2_1_i_same_direction :
    let μ := weightedSurvivalMeasure (fun _ ↦ (1 : ℝ)) (fun t ↦ 1 + t)
    let w : ℝ → ℝ := fun u ↦ 10 + u; let h : ℝ → ℝ := hazardRate μ
    IsProbabilityMeasure μ ∧ (∀ u ∈ Set.Ioc 0 1, 1 < w u) ∧ (∀ u ∈ Set.Ioc 0 1, 1 < h u) ∧
    StrictMonoOn w (Set.Ioc 0 1) ∧ StrictMonoOn h (Set.Ioc 0 1) ∧ MonovaryOn w h (Set.Ioc 0 1) ∧
    (∫ u in (0 : ℝ)..1, w u) / (∫ u in (0 : ℝ)..1, (w u) ^ 2) <
      weightedAFR w (iteratedHazard w h 1) 1 / weightedAFR w h 1 ∧
    ∀ n : ℕ, (∫ u in (0 : ℝ)..1, w u) / (∫ u in (0 : ℝ)..1, (w u) ^ (n + 1)) <
      weightedAFR w (iteratedHazard w h 1) 1 / weightedAFR w h 1 := by
  intro μ w h; obtain ⟨hμ, hh, hhs⟩ := linearHazard_props
  have hws : StrictMonoOn w (Set.Ioc 0 1) := fun _ _ _ _ huv ↦ by dsimp [w]; linarith
  have hw_int : ∫ u in (0 : ℝ)..1, w u = 21 / 2 := by
    rw [integral_Ioc_01_poly3 w 10 1 0 0 fun _ _ ↦ by dsimp [w]; ring]; norm_num
  have hLHS : weightedAFR w (iteratedHazard w h 1) 1 / weightedAFR w h 1 = 2007 / 190 := by
    rw [weightedAFR_def, weightedAFR_def, integral_Ioc_01_poly3
      (fun u ↦ w u * iteratedHazard w h 1 u) 100 120 21 1 (fun u hu ↦ by
        dsimp [w, h, μ]; rw [iteratedHazard_def, pow_one, hh _ hu.1]; ring),
      integral_Ioc_01_poly3 (fun u ↦ w u * h u) 10 11 1 0 (fun u hu ↦ by
        dsimp [w, h, μ]; rw [hh _ hu.1]; ring), hw_int]; norm_num
  refine ⟨hμ, fun u hu ↦ by dsimp [w]; linarith [hu.1], fun u hu ↦ ?_, hws, hhs,
    hws.monotoneOn.monovaryOn hhs.monotoneOn, ?_, fun n ↦ ?_⟩
  · dsimp [h, μ]; rw [hh _ hu.1]; linarith [hu.1]
  · rw [hLHS, hw_int, integral_Ioc_01_poly3 (fun u ↦ (w u) ^ 2) 100 20 1 0 fun _ _ ↦ by
      dsimp [w]; ring]; norm_num
  · have hn_le : ∫ u in (0 : ℝ)..1, w u ≤ ∫ u in (0 : ℝ)..1, (w u) ^ (n + 1) :=
      intervalIntegral.integral_mono_on zero_le_one (cont_int_01 (by fun_prop))
        (cont_int_01 (by fun_prop))
        fun u hu ↦ le_self_pow₀ (by dsimp [w]; linarith [hu.1]) (Nat.succ_ne_zero n)
    have hle1 := (div_le_one (by rw [hw_int] at hn_le; linarith)).mpr hn_le; rw [hLHS]; linarith

/-- Opposite-direction counterexample on `weightedSurvivalMeasure (fun _ ↦ 1) (fun t ↦ 1 + t)`
with `w u = 1 - u / 2` (`k = 1, x = 1`), refuting the printed opposite-direction lower bound. -/
theorem erratum_theorem2_1_i_opposite_direction :
    let μ := weightedSurvivalMeasure (fun _ ↦ (1 : ℝ)) (fun t ↦ 1 + t)
    let w : ℝ → ℝ := fun u ↦ 1 - u / 2; let h : ℝ → ℝ := hazardRate μ
    IsProbabilityMeasure μ ∧ (∀ u ∈ Set.Ioc 0 1, 0 < w u) ∧ (∀ u ∈ Set.Ioc 0 1, 1 < h u) ∧
    StrictAntiOn w (Set.Ioc 0 1) ∧ StrictMonoOn h (Set.Ioc 0 1) ∧ AntivaryOn w h (Set.Ioc 0 1) ∧
    weightedAFR w (iteratedHazard w h 1) 1 / weightedAFR w h 1 <
      (∫ u in (0 : ℝ)..1, w u) / (∫ u in (0 : ℝ)..1, (w u) ^ 2) ∧
    ∀ n : ℕ, weightedAFR w (iteratedHazard w h 1) 1 / weightedAFR w h 1 <
      (∫ u in (0 : ℝ)..1, w u) / (∫ u in (0 : ℝ)..1, (w u) ^ (n + 1)) := by
  intro μ w h; obtain ⟨hμ, hh, hhs⟩ := linearHazard_props
  have hwa : StrictAntiOn w (Set.Ioc 0 1) := fun _ _ _ _ huv ↦ by dsimp [w]; linarith
  have hw_int : ∫ u in (0 : ℝ)..1, w u = 3 / 4 := by
    rw [integral_Ioc_01_poly3 w 1 (-1 / 2) 0 0 fun _ _ ↦ by dsimp [w]; ring]; norm_num
  have hLHS : weightedAFR w (iteratedHazard w h 1) 1 / weightedAFR w h 1 = 3 / 4 := by
    rw [weightedAFR_def, weightedAFR_def, integral_Ioc_01_poly3
      (fun u ↦ w u * iteratedHazard w h 1 u) 1 0 (-3 / 4) (1 / 4) (fun u hu ↦ by
        dsimp [w, h, μ]; rw [iteratedHazard_def, pow_one, hh _ hu.1]; ring),
      integral_Ioc_01_poly3 (fun u ↦ w u * h u) 1 (1 / 2) (-1 / 2) 0 (fun u hu ↦ by
        dsimp [w, h, μ]; rw [hh _ hu.1]; ring), hw_int]; norm_num
  refine ⟨hμ, fun u hu ↦ by dsimp [w]; linarith [hu.2], fun u hu ↦ ?_, hwa, hhs,
    hwa.antitoneOn.antivaryOn hhs.monotoneOn, ?_, fun n ↦ ?_⟩
  · dsimp [h, μ]; rw [hh _ hu.1]; linarith [hu.1]
  · rw [hLHS, hw_int, integral_Ioc_01_poly3 (fun u ↦ (w u) ^ 2) 1 (-1) (1 / 4) 0 fun _ _ ↦ by
      dsimp [w]; ring]; norm_num
  · have hwn_le : ∫ u in (0 : ℝ)..1, (w u) ^ (n + 1) ≤ ∫ u in (0 : ℝ)..1, w u :=
      intervalIntegral.integral_mono_on zero_le_one (cont_int_01 (by fun_prop))
        (cont_int_01 (by fun_prop)) fun u hu ↦ pow_le_of_le_one
          (by dsimp [w]; linarith [hu.2]) (by dsimp [w]; linarith [hu.1]) (Nat.succ_ne_zero n)
    have h1_le := (one_le_div (intervalIntegral_pos_of_pos_on one_pos (fun u hu ↦ pow_pos
      (by dsimp [w]; linarith [hu.2]) _) (cont_int_01 (by fun_prop)))).mpr hwn_le
    rw [hLHS]; linarith

/-- Counterexample on `weightedSurvivalMeasure (fun _ ↦ 1) (fun t ↦ 1 + t)` with `w u = 1 + u`
(`k = 2, x = 1`), refuting the printed same-direction lower bound for iterated harmonic means. -/
theorem erratum_theorem2_1_iii :
    let μ := weightedSurvivalMeasure (fun _ ↦ (1 : ℝ)) (fun t ↦ 1 + t)
    let w : ℝ → ℝ := fun u ↦ 1 + u; let h : ℝ → ℝ := hazardRate μ
    IsProbabilityMeasure μ ∧ (∀ u ∈ Set.Ioc 0 1, 1 < w u) ∧ (∀ u ∈ Set.Ioc 0 1, 1 < h u) ∧
    StrictMonoOn w (Set.Ioc 0 1) ∧ StrictMonoOn h (Set.Ioc 0 1) ∧ MonovaryOn w h (Set.Ioc 0 1) ∧
    weightedHFR w (iteratedHazard w h 2) 1 / weightedHFR w h 1 = 2 ∧ (∫ u in (0 : ℝ)..1, w u) /
      (∫ u in (0 : ℝ)..1, ((w u) ^ (2 - 1))⁻¹) = 3 / (2 * Real.log 2) ∧
    weightedHFR w (iteratedHazard w h 2) 1 / weightedHFR w h 1 <
      (∫ u in (0 : ℝ)..1, w u) / (∫ u in (0 : ℝ)..1, ((w u) ^ (2 - 1))⁻¹) := by
  intro μ w h; obtain ⟨hμ, hh, hhs⟩ := linearHazard_props
  have hws : StrictMonoOn w (Set.Ioc 0 1) := fun _ _ _ _ huv ↦ by dsimp [w]; linarith
  have hw_val : ∫ u in (0 : ℝ)..1, w u = 3 / 2 := by
    rw [integral_Ioc_01_poly3 w 1 1 0 0 fun _ _ ↦ by dsimp [w]; ring]; norm_num
  have hLHS : weightedHFR w (iteratedHazard w h 2) 1 / weightedHFR w h 1 = 2 := by
    rw [weightedHFR_def, weightedHFR_def, hw_val, integral_Ioc_01_const (fun u ↦ w u / h u) 1
      (fun u hu ↦ by dsimp [w, h, μ]; rw [hh _ hu.1, div_self (by linarith [hu.1])]),
      intervalIntegral.integral_of_le zero_le_one, setIntegral_congr_fun measurableSet_Ioc
        fun u hu ↦ show w u / iteratedHazard w h 2 u = ((1 + u) ^ 2)⁻¹ by
          dsimp [w, h, μ]; rw [iteratedHazard_def, hh _ hu.1]
          field_simp [show 1 + u ≠ 0 by linarith [hu.1]],
      ← intervalIntegral.integral_of_le zero_le_one, integral_inv_sq_and_inv_01.1]; norm_num
  have hRHS : (∫ u in (0 : ℝ)..1, w u) / (∫ u in (0 : ℝ)..1, ((w u) ^ (2 - 1))⁻¹) =
      3 / (2 * Real.log 2) := by
    rw [hw_val, intervalIntegral.integral_congr fun u _ ↦ show ((w u) ^ (2 - 1))⁻¹ = (1 + u)⁻¹ by
      dsimp [w]; simp, integral_inv_sq_and_inv_01.2]; ring
  refine ⟨hμ, fun u hu ↦ by dsimp [w]; linarith [hu.1], fun u hu ↦ ?_, hws, hhs,
    hws.monotoneOn.monovaryOn hhs.monotoneOn, hLHS, hRHS, ?_⟩
  · dsimp [h, μ]; rw [hh _ hu.1]; linarith [hu.1]
  · rw [hLHS, hRHS, lt_div_iff₀ (mul_pos two_pos (Real.log_pos one_lt_two))]
    linarith [Real.log_two_lt_d9]

private theorem expMeasure_one_eval {c : ℝ} (hc : c ≠ 0) :
    unweightedAFR (hazardRate (expMeasure (1 : ℝ))) 1 = 1 ∧
    unweightedHFR (hazardRate (expMeasure (1 : ℝ))) 1 = 1 ∧
    weightedAFR (fun _ ↦ c) (iteratedHazard (fun _ ↦ c) (hazardRate (expMeasure (1 : ℝ))) 1) 1 = c ∧
    weightedHFR (fun _ ↦ c) (iteratedHazard (fun _ ↦ c) (hazardRate (expMeasure (1 : ℝ))) 1) 1 =
      c := by
  have hh_eq : ∀ u ∈ Set.Ioc (0 : ℝ) 1, hazardRate (expMeasure (1 : ℝ)) u = 1 :=
    fun u hu ↦ hazardRate_expMeasure one_pos hu.1.le
  refine ⟨by rw [unweightedAFR_def, div_one, integral_Ioc_01_const _ 1 hh_eq],
    by rw [unweightedHFR_def, integral_Ioc_01_const (fun u ↦ (hazardRate (expMeasure (1 : ℝ)) u)⁻¹)
      1 fun u hu ↦ by rw [hh_eq u hu, inv_one]]; simp,
    by rw [weightedAFR_def, integral_Ioc_01_const (fun u ↦ c * iteratedHazard (fun _ ↦ c)
      (hazardRate (expMeasure (1 : ℝ))) 1 u) (c * c) fun u hu ↦ by
        rw [iteratedHazard_def, pow_one, hh_eq u hu, mul_one]]; simp [mul_div_cancel_right₀ _ hc],
    by rw [weightedHFR_def, integral_Ioc_01_const (fun u ↦ c / iteratedHazard (fun _ ↦ c)
      (hazardRate (expMeasure (1 : ℝ))) 1 u) 1 fun u hu ↦ by
        rw [iteratedHazard_def, pow_one, hh_eq u hu, mul_one, div_self hc]]; simp⟩

/-- Counterexample on `expMeasure 1` with `w u = 1 / 2 ≤ 1` (`k = 1, x = 1`), refuting the printed
`w ≤ 1 → ≥` inequalities for iterated arithmetic and harmonic means. -/
theorem erratum_theorem2_1_iv_le_one :
    let μ := expMeasure (1 : ℝ); let w : ℝ → ℝ := fun _ ↦ 1 / 2; let h : ℝ → ℝ := hazardRate μ
    IsProbabilityMeasure μ ∧ (∀ u ∈ Set.Ioc 0 1, 0 < w u ∧ w u ≤ 1) ∧
    (∀ u ∈ Set.Ioc 0 1, 1 ≤ h u) ∧ MonotoneOn w (Set.Ioc 0 1) ∧ MonotoneOn h (Set.Ioc 0 1) ∧
    MonovaryOn w h (Set.Ioc 0 1) ∧
    weightedAFR w (iteratedHazard w h 1) 1 = 1 / 2 ∧ unweightedAFR h 1 = 1 ∧
    weightedHFR w (iteratedHazard w h 1) 1 = 1 / 2 ∧ unweightedHFR h 1 = 1 ∧
    weightedAFR w (iteratedHazard w h 1) 1 < unweightedAFR h 1 ∧
    weightedHFR w (iteratedHazard w h 1) 1 < unweightedHFR h 1 := by
  intro μ w h
  have hh_eq : ∀ u ∈ Set.Ioc (0 : ℝ) 1, h u = 1 := fun u hu ↦ hazardRate_expMeasure one_pos hu.1.le
  have hhm : MonotoneOn h (Set.Ioc 0 1) := fun u hu v hv _ ↦ by rw [hh_eq u hu, hh_eq v hv]
  obtain ⟨huAFR, huHFR, hwAFR, hwHFR⟩ := expMeasure_one_eval (c := 1 / 2) (by norm_num)
  refine ⟨isProbabilityMeasure_expMeasure one_pos, fun _ _ ↦ ⟨by norm_num, by norm_num⟩,
    fun u hu ↦ by rw [hh_eq u hu], monotoneOn_const, hhm, monotoneOn_const.monovaryOn hhm,
    hwAFR, huAFR, hwHFR, huHFR, ?_, ?_⟩ <;> linarith

/-- Counterexample on `expMeasure 1` with `w u = 2 ≥ 1` (`k = 1, x = 1`), refuting the printed
`w ≥ 1 → ≤` inequalities for iterated arithmetic and harmonic means. -/
theorem erratum_theorem2_1_iv_one_le :
    let μ := expMeasure (1 : ℝ); let w : ℝ → ℝ := fun _ ↦ 2; let h : ℝ → ℝ := hazardRate μ
    IsProbabilityMeasure μ ∧ (∀ u ∈ Set.Ioc 0 1, 1 ≤ w u) ∧ (∀ u ∈ Set.Ioc 0 1, 1 ≤ h u) ∧
    AntivaryOn w h (Set.Ioc 0 1) ∧
    weightedAFR w (iteratedHazard w h 1) 1 = 2 ∧ unweightedAFR h 1 = 1 ∧
    weightedHFR w (iteratedHazard w h 1) 1 = 2 ∧ unweightedHFR h 1 = 1 ∧
    unweightedAFR h 1 < weightedAFR w (iteratedHazard w h 1) 1 ∧
    unweightedHFR h 1 < weightedHFR w (iteratedHazard w h 1) 1 := by
  intro μ w h; obtain ⟨huAFR, huHFR, hwAFR, hwHFR⟩ := expMeasure_one_eval (c := 2) (by norm_num)
  refine ⟨isProbabilityMeasure_expMeasure one_pos, fun _ _ ↦ by dsimp [w]; norm_num,
    fun u hu ↦ by dsimp [h, μ]; rw [hazardRate_expMeasure one_pos hu.1.le], fun _ _ _ _ _ ↦ le_rfl,
    hwAFR, huAFR, hwHFR, huHFR, ?_, ?_⟩ <;> linarith
end ErrataCounterexamples

end Papers.arxiv_2404_06909
