module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco J. Perez-Reche, "Impact of
   heterogeneity on infection probability: Insights from single-hit dose-response models",
   arXiv:2404.00822 (v1), https://arxiv.org/abs/2404.00822. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Polygamma
public import Papers.arxiv_2404_00822.BetweenHostBetaModel

import PaperLib.Analysis.SpecialFunctions.ShiftedGammaRatio
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma

/-!
# Exact Median Dose, Digamma Slope, and Asymptotic Variance Antitonicity for Model `C₁`

This module establishes the exact median dose `n_{50}(α, β)` and exact digamma median-dose slope
of the between-host Beta dose-response model `P^{(C₁)}` (`betaModelInfectionProb`), proves their
small-infectivity, small-relative-variance (`μ_x = ε * m`, `v_x = ε ^ 2 * v`, `ε → 0⁺`) asymptotic
limits, and deduces Proposition `pro:slope_C1` directly on the exact Beta model `P^{(C₁)}` in
Section 4.4 of Francisco J. Perez-Reche, *Impact of heterogeneity on infection probability:
Insights from single-hit dose-response models* (`arXiv:2404.00822v1`), proved entirely under
standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2404.00822».hasDerivAt_betaModelInfectionProb_dose`,
  `Papers.«arxiv-2404.00822».tendsto_betaModelInfectionProb_dose_atTop`,
  `Papers.«arxiv-2404.00822».existsUnique_betaModelInfectionProb_eq_half`: exact digamma dose
  derivative, large-dose limit `n → +∞`, and existence/uniqueness of the median dose `n_{50} > 0`
  of `P^{(C₁)}`.
* `Papers.«arxiv-2404.00822».betaModelMedianDose`,
  `Papers.«arxiv-2404.00822».betaModelMedianDoseMV`,
  `Papers.«arxiv-2404.00822».betaModelMedianSlope`,
  `Papers.«arxiv-2404.00822».betaModelMedianSlopeMV`,
  `Papers.«arxiv-2404.00822».betaModelMedianDose_spec`: exact median dose and digamma median slope
  of `P^{(C₁)}` in both `(α, β)` and `(μ_x, v_x)` coordinates.
* `Papers.«arxiv-2404.00822».tendsto_eps_mul_betaModelMedianDoseMV`,
  `Papers.«arxiv-2404.00822».tendsto_betaModelMedianSlopeMV_div_eps`,
  `Papers.«arxiv-2404.00822».eventually_betaModelMedianSlopeMV_lt_of_var_lt`: rescaled median-dose
  limit `(m / v) * (2 ^ (v / m ^ 2) - 1)`, normalized median-slope limit
  `m * 2 ^ (-1 - v / m ^ 2)`, and eventual strict decrease in `v_x` (Proposition `pro:slope_C1` on
  `P^{(C₁)}`).

## Source correspondence

* Section 4.4 (`\label{sec:C1}`), Proposition `pro:slope_C1` and Eq. `eq:Pinf_C1` of
  `arXiv:2404.00822v1`.
-/

public section

noncomputable section

open MeasureTheory Filter

open scoped Topology

namespace Papers.arxiv_2404_00822

/-! ### Exact median dose, digamma slope, and asymptotic slope decay on `P^{(C₁)}` -/

/-- Exact derivative of `betaModelInfectionProb α β` with respect to real dose `n > -β`
(`0 < α`) expressed via `Real.digamma`. -/
theorem hasDerivAt_betaModelInfectionProb_dose {α β n : ℝ}
    (hα : 0 < α) (hn : -β < n) :
    HasDerivAt (fun t ↦ betaModelInfectionProb α β t)
      ((1 - betaModelInfectionProb α β n) *
        (Real.digamma (n + α + β) - Real.digamma (n + β))) n := by
  have hnb : 0 < β + n := by linarith
  have hnab : 0 < α + β + n := by linarith
  have hd_ratio : HasDerivAt (Real.shiftedGammaRatio β (α + β))
      (Real.shiftedGammaRatio β (α + β) n *
        (Real.digamma (β + n) - Real.digamma (α + β + n))) n :=
    Real.hasDerivAt_shiftedGammaRatio hnb hnab
  have hconst_mul := hd_ratio.const_mul (Real.Gamma (α + β) / Real.Gamma β)
  have hsub := (hasDerivAt_const n (1 : ℝ)).sub hconst_mul
  refine (hsub.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp only [Pi.sub_apply]
    rw [betaModelInfectionProb_def, Real.shiftedGammaRatio_def,
      add_comm β t, show α + β + t = t + α + β by ring]
    ring
  · rw [betaModelInfectionProb_def, Real.shiftedGammaRatio_def,
      add_comm β n, show α + β + n = n + α + β by ring]
    ring

/-- As the dose `n → +∞`, `betaModelInfectionProb α β n → 1` for `0 < α, 0 < β`. -/
theorem tendsto_betaModelInfectionProb_dose_atTop {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Tendsto (fun n ↦ betaModelInfectionProb α β n) atTop (𝓝 1) := by
  have hdiv : Tendsto (Real.shiftedGammaRatio (α + β) β) atTop atTop :=
    Real.tendsto_shiftedGammaRatio_atTop hβ (by linarith)
  have hinv : Tendsto (fun n ↦ (Real.shiftedGammaRatio (α + β) β n)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hdiv
  have hc : Tendsto (fun n ↦ (Real.Gamma (α + β) / Real.Gamma β) *
      (Real.shiftedGammaRatio (α + β) β n)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (Real.Gamma (α + β) / Real.Gamma β)
  have h1 : Tendsto (fun n ↦ 1 - (Real.Gamma (α + β) / Real.Gamma β) *
      (Real.shiftedGammaRatio (α + β) β n)⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with n _
  rw [← Real.shiftedGammaRatio_swap, Real.shiftedGammaRatio_def, betaModelInfectionProb_def,
    add_comm β n, show α + β + n = n + α + β by ring]
  ring

/-- Existence and uniqueness of the positive median dose `n_{50} > 0` solving
`betaModelInfectionProb α β n_{50} = 1 / 2` for `0 < α, 0 < β`. -/
theorem existsUnique_betaModelInfectionProb_eq_half {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃! n : ℝ, n ∈ Set.Ioi (0 : ℝ) ∧ betaModelInfectionProb α β n = 1 / 2 := by
  have hlim := tendsto_betaModelInfectionProb_dose_atTop hα hβ
  have hev : ∀ᶠ N : ℝ in atTop, 0 < N ∧ (1 / 2 : ℝ) < betaModelInfectionProb α β N :=
    (eventually_gt_atTop 0).and (hlim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)))
  obtain ⟨N, hN0, hNhalf⟩ := hev.exists
  have hcont : ContinuousOn (fun t ↦ betaModelInfectionProb α β t) (Set.Icc 0 N) :=
    fun t ht ↦ (hasDerivAt_betaModelInfectionProb_dose hα
      (by linarith [ht.1] : -β < t)).continuousAt.continuousWithinAt
  have h0 : betaModelInfectionProb α β 0 = 0 :=
    betaModelInfectionProb_zero_right hβ (add_pos hα hβ)
  have hivt : (1 / 2 : ℝ) ∈ (fun t ↦ betaModelInfectionProb α β t) '' Set.Icc 0 N :=
    intermediate_value_Icc hN0.le hcont ⟨by rw [h0]; norm_num, hNhalf.le⟩
  obtain ⟨n₀, hn₀_mem, hn₀_eq⟩ := hivt
  have hn₀_pos : 0 < n₀ := by
    rcases eq_or_lt_of_le hn₀_mem.1 with rfl | hpos
    · dsimp only at hn₀_eq
      rw [h0] at hn₀_eq
      norm_num at hn₀_eq
    · exact hpos
  refine ⟨n₀, ⟨hn₀_pos, hn₀_eq⟩, fun m ⟨hm_pos, hm_eq⟩ ↦ ?_⟩
  have hmono := betaModelInfectionProb_strictMonoOn_dose hα hβ
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hmono (Set.mem_Ici.mpr hm_pos.le) (Set.mem_Ici.mpr hn₀_pos.le) hlt
    linarith
  · have := hmono (Set.mem_Ici.mpr hn₀_pos.le) (Set.mem_Ici.mpr hm_pos.le) hgt
    linarith

/-- Exact median dose `n_{50}(α, β)` of `betaModelInfectionProb α β` (totalized to `0` outside
`α > 0, β > 0`). -/
def betaModelMedianDose (α β : ℝ) : ℝ :=
  if h : 0 < α ∧ 0 < β then
    (existsUnique_betaModelInfectionProb_eq_half h.1 h.2).choose
  else 0

/-- Unfolding lemma for `betaModelMedianDose` when `0 < α, 0 < β`. -/
theorem betaModelMedianDose_of_pos {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaModelMedianDose α β =
      (existsUnique_betaModelInfectionProb_eq_half hα hβ).choose := by
  simp [betaModelMedianDose, hα, hβ]

/-- Mean-variance parameterization of the exact median dose `betaModelMedianDose`. -/
def betaModelMedianDoseMV (μx vx : ℝ) : ℝ :=
  betaModelMedianDose (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)

/-- Unfolding lemma for `betaModelMedianDoseMV`. -/
theorem betaModelMedianDoseMV_def (μx vx : ℝ) :
    betaModelMedianDoseMV μx vx =
      betaModelMedianDose (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) := by
  rfl

/-- Exact median-dose slope `(1 / 2) * (ψ(n_{50} + α + β) - ψ(n_{50} + β))` of
`betaModelInfectionProb α β` at `betaModelMedianDose α β`. -/
def betaModelMedianSlope (α β : ℝ) : ℝ :=
  (1 / 2) * (Real.digamma (betaModelMedianDose α β + α + β) -
    Real.digamma (betaModelMedianDose α β + β))

/-- Unfolding lemma for `betaModelMedianSlope`. -/
theorem betaModelMedianSlope_def (α β : ℝ) :
    betaModelMedianSlope α β =
      (1 / 2) * (Real.digamma (betaModelMedianDose α β + α + β) -
        Real.digamma (betaModelMedianDose α β + β)) := by
  rfl

/-- Mean-variance parameterization of the exact median slope `betaModelMedianSlope`. -/
def betaModelMedianSlopeMV (μx vx : ℝ) : ℝ :=
  betaModelMedianSlope (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx)

/-- Unfolding lemma for `betaModelMedianSlopeMV`. -/
theorem betaModelMedianSlopeMV_def (μx vx : ℝ) :
    betaModelMedianSlopeMV μx vx =
      betaModelMedianSlope (betaAlphaOfMoments μx vx) (betaBetaOfMoments μx vx) := by
  rfl

/-- Specification of `betaModelMedianDose` and `betaModelMedianSlope`: for `0 < α, 0 < β`,
`0 < n_{50}`, `betaModelInfectionProb α β n_{50} = 1 / 2`, and `betaModelInfectionProb α β` has
derivative `betaModelMedianSlope α β` at `n_{50}`. -/
theorem betaModelMedianDose_spec {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    0 < betaModelMedianDose α β ∧
    betaModelInfectionProb α β (betaModelMedianDose α β) = 1 / 2 ∧
    HasDerivAt (fun t ↦ betaModelInfectionProb α β t)
      (betaModelMedianSlope α β) (betaModelMedianDose α β) := by
  have hchoose := (existsUnique_betaModelInfectionProb_eq_half hα hβ).choose_spec.1
  rw [← betaModelMedianDose_of_pos hα hβ] at hchoose
  obtain ⟨hpos, hmed⟩ := hchoose
  have hpos' : 0 < betaModelMedianDose α β := hpos
  refine ⟨hpos', hmed, ?_⟩
  have hd := hasDerivAt_betaModelInfectionProb_dose hα
    (by linarith : -β < betaModelMedianDose α β)
  refine hd.congr_deriv ?_
  rw [hmed, betaModelMedianSlope_def]
  ring

private lemma abs_log_one_add_sub_self_le {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have hu_bounds := abs_le.mp hu
  have h1u_half : 1 / 2 ≤ 1 + u := by linarith
  have h1u_pos : 0 < 1 + u := by linarith
  have h_upper : Real.log (1 + u) - u ≤ 2 * u ^ 2 := by
    have hlog := Real.log_le_sub_one_of_pos h1u_pos
    nlinarith [sq_nonneg u]
  have h_lower : -(2 * u ^ 2) ≤ Real.log (1 + u) - u := by
    have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)
    rw [Real.log_inv] at hlog_inv
    have hfrac : u - 1 + (1 + u)⁻¹ = u ^ 2 / (1 + u) := by
      field_simp [h1u_pos.ne']
      ring
    have hdiv_le : u ^ 2 / (1 + u) ≤ 2 * u ^ 2 := by
      rw [div_le_iff₀ h1u_pos]
      nlinarith [sq_nonneg u]
    linarith
  exact abs_le.mpr ⟨h_lower, h_upper⟩

private lemma abs_digamma_sub_log_add_inv_two_mul_le {x : ℝ} (hx : 0 < x) :
    |Real.digamma x - Real.log x + (2 * x)⁻¹| ≤ 2 / x ^ 2 := by
  have hs_arg : |(x : ℂ).arg| ≤ Real.pi - Real.pi / 2 := by
    rw [Complex.arg_ofReal_of_nonneg hx.le, abs_zero]
    linarith [Real.pi_pos]
  have hc := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    (s := (x : ℂ)) (δ := Real.pi / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos) hs_arg
  have hdig : Complex.digamma (x : ℂ) = (Real.digamma x : ℂ) := by
    rw [← Complex.polygamma_zero, ← Real.polygamma_zero, Real.ofReal_polygamma_of_pos 0 hx]
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
  have hinv : (2 * (x : ℂ))⁻¹ = (((2 * x)⁻¹ : ℝ) : ℂ) := by push_cast; ring
  have hlhs : ‖Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹‖ =
      |Real.digamma x - Real.log x + (2 * x)⁻¹| := by
    rw [hdig, hlog, hinv, ← Complex.ofReal_sub, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_eq_abs]
  rw [hlhs, Real.cos_pi_div_two, sub_zero, one_pow, one_mul, Complex.norm_real,
    Real.norm_of_nonneg hx.le] at hc
  exact hc

private lemma tendsto_mul_digamma_add_sub_digamma {ι : Type*} {l : Filter ι}
    {X a : ι → ℝ} {α₀ : ℝ}
    (hX : Tendsto X l atTop) (ha : Tendsto a l (𝓝 α₀)) :
    Tendsto (fun i ↦ X i * (Real.digamma (X i + a i) - Real.digamma (X i))) l (𝓝 α₀) := by
  have ha_bdd : ∀ᶠ i in l, |a i - α₀| < 1 :=
    (tendsto_iff_norm_sub_tendsto_zero.mp ha).eventually (gt_mem_nhds zero_lt_one)
  have hX_gt : ∀ᶠ i in l, max 2 (2 * (|α₀| + 1)) < X i :=
    hX.eventually_gt_atTop (max 2 (2 * (|α₀| + 1)))
  have hlog_part : Tendsto (fun i ↦ X i * Real.log (1 + a i / X i)) l (𝓝 α₀) := by
    have hrem : Tendsto (fun i ↦ X i * (Real.log (1 + a i / X i) - a i / X i)) l (𝓝 0) := by
      have hdom : Tendsto (fun i ↦ 2 * (|α₀| + 1) ^ 2 / X i) l (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_inv_atTop_zero.comp hX).const_mul (2 * (|α₀| + 1) ^ 2)
      refine tendsto_zero_iff_norm_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom)
      filter_upwards [ha_bdd, hX_gt] with i hai hXi
      have hX0 : 0 < X i := lt_of_lt_of_le (by positivity) (le_max_left 2 _ |>.trans hXi.le)
      have hai_bound : |a i| ≤ |α₀| + 1 := by
        have := abs_sub_abs_le_abs_sub (a i) α₀
        linarith [abs_le.mp hai.le]
      have hu_half : |a i / X i| ≤ 1 / 2 := by
        rw [abs_div, abs_of_pos hX0, div_le_iff₀ hX0]
        linarith [le_max_right 2 (2 * (|α₀| + 1)) |>.trans hXi.le]
      have h1 : |Real.log (1 + a i / X i) - a i / X i| ≤ 2 * (a i / X i) ^ 2 :=
        abs_log_one_add_sub_self_le hu_half
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hX0]
      calc X i * |Real.log (1 + a i / X i) - a i / X i|
          ≤ X i * (2 * (a i / X i) ^ 2) := mul_le_mul_of_nonneg_left h1 hX0.le
        _ = 2 * (a i) ^ 2 / X i := by field_simp [hX0.ne']
        _ ≤ 2 * (|α₀| + 1) ^ 2 / X i := by
          refine div_le_div_of_nonneg_right ?_ hX0.le
          have hsq : (a i) ^ 2 ≤ (|α₀| + 1) ^ 2 := by
            rw [← sq_abs (a i)]
            exact pow_le_pow_left₀ (abs_nonneg _) hai_bound 2
          linarith
    have hsum := ha.add hrem
    rw [add_zero] at hsum
    refine hsum.congr' ?_
    filter_upwards [hX_gt] with i hXi
    have hX0 : 0 < X i := lt_of_lt_of_le (by positivity) (le_max_left 2 _ |>.trans hXi.le)
    field_simp [hX0.ne']
    ring
  have herr_part : Tendsto (fun i ↦ X i *
      ((Real.digamma (X i + a i) - Real.digamma (X i)) - Real.log (1 + a i / X i))) l (𝓝 0) := by
    have hdom : Tendsto (fun i ↦ (|α₀| + 11) / X i) l (𝓝 0) := by
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hX).const_mul (|α₀| + 11)
    refine tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom)
    filter_upwards [ha_bdd, hX_gt] with i hai hXi
    have hX0 : 0 < X i := lt_of_lt_of_le (by positivity) (le_max_left 2 _ |>.trans hXi.le)
    have hai_bound : |a i| ≤ |α₀| + 1 := by
      have := abs_sub_abs_le_abs_sub (a i) α₀
      linarith [abs_le.mp hai.le]
    have hXa_half : X i / 2 ≤ X i + a i := by
      have : -(|α₀| + 1) ≤ a i := (neg_abs_le (a i)).trans' (neg_le_neg hai_bound)
      linarith [le_max_right 2 (2 * (|α₀| + 1)) |>.trans hXi.le]
    have hXa0 : 0 < X i + a i := by linarith
    have hd1 := abs_digamma_sub_log_add_inv_two_mul_le hXa0
    have hd2 := abs_digamma_sub_log_add_inv_two_mul_le hX0
    have hlog_eq : Real.log (X i + a i) - Real.log (X i) = Real.log (1 + a i / X i) := by
      rw [← Real.log_div hXa0.ne' hX0.ne']
      congr 1
      field_simp [hX0.ne']
    have hdecomp : (Real.digamma (X i + a i) - Real.digamma (X i)) - Real.log (1 + a i / X i) =
        (Real.digamma (X i + a i) - Real.log (X i + a i) + (2 * (X i + a i))⁻¹) -
        (Real.digamma (X i) - Real.log (X i) + (2 * X i)⁻¹) +
        ((2 * X i)⁻¹ - (2 * (X i + a i))⁻¹) := by
      rw [← hlog_eq]; ring
    have hinv_diff : |(2 * X i)⁻¹ - (2 * (X i + a i))⁻¹| ≤ (|α₀| + 1) / (X i) ^ 2 := by
      rw [show (2 * X i)⁻¹ - (2 * (X i + a i))⁻¹ = a i / (2 * X i * (X i + a i)) by
        field_simp [hX0.ne', hXa0.ne']; ring,
        abs_div, abs_of_pos (by positivity : 0 < 2 * X i * (X i + a i))]
      have hden_ge : (X i) ^ 2 ≤ 2 * X i * (X i + a i) := by nlinarith
      calc |a i| / (2 * X i * (X i + a i))
          ≤ (|α₀| + 1) / (2 * X i * (X i + a i)) :=
            div_le_div_of_nonneg_right hai_bound (by positivity)
        _ ≤ (|α₀| + 1) / (X i) ^ 2 :=
            div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hX0) hden_ge
    have hd1' : 2 / (X i + a i) ^ 2 ≤ 8 / (X i) ^ 2 := by
      have hsq : (X i) ^ 2 / 4 ≤ (X i + a i) ^ 2 := by nlinarith
      calc 2 / (X i + a i) ^ 2 ≤ 2 / ((X i) ^ 2 / 4) :=
            div_le_div_of_nonneg_left zero_le_two (by positivity) hsq
        _ = 8 / (X i) ^ 2 := by ring
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos hX0, hdecomp]
    have hsum_abs : |(Real.digamma (X i + a i) - Real.log (X i + a i) + (2 * (X i + a i))⁻¹) -
        (Real.digamma (X i) - Real.log (X i) + (2 * X i)⁻¹) +
        ((2 * X i)⁻¹ - (2 * (X i + a i))⁻¹)| ≤ (|α₀| + 11) / (X i) ^ 2 := by
      have ht1 := abs_add_le
        ((Real.digamma (X i + a i) - Real.log (X i + a i) + (2 * (X i + a i))⁻¹) -
          (Real.digamma (X i) - Real.log (X i) + (2 * X i)⁻¹))
        ((2 * X i)⁻¹ - (2 * (X i + a i))⁻¹)
      have ht2 := abs_sub
        (Real.digamma (X i + a i) - Real.log (X i + a i) + (2 * (X i + a i))⁻¹)
        (Real.digamma (X i) - Real.log (X i) + (2 * X i)⁻¹)
      have h11 : 8 / (X i) ^ 2 + 2 / (X i) ^ 2 + (|α₀| + 1) / (X i) ^ 2 =
          (|α₀| + 11) / (X i) ^ 2 := by ring
      linarith
    calc X i * _ ≤ X i * ((|α₀| + 11) / (X i) ^ 2) := mul_le_mul_of_nonneg_left hsum_abs hX0.le
      _ = (|α₀| + 11) / X i := by field_simp [hX0.ne']
  have htot := hlog_part.add herr_part
  rw [add_zero] at htot
  refine htot.congr fun i ↦ ?_
  ring

private lemma tendsto_betaMoments_small_infectivity {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    Tendsto (fun ε : ℝ ↦ betaAlphaOfMoments (ε * m) (ε ^ 2 * v)) (𝓝[>] 0) (𝓝 (m ^ 2 / v)) ∧
    Tendsto (fun ε : ℝ ↦ ε * betaBetaOfMoments (ε * m) (ε ^ 2 * v)) (𝓝[>] 0) (𝓝 (m / v)) ∧
    Tendsto (fun ε : ℝ ↦ betaBetaOfMoments (ε * m) (ε ^ 2 * v)) (𝓝[>] 0) atTop ∧
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * m ∈ Set.Ioo (0 : ℝ) 1 ∧
      ε ^ 2 * v ∈ Set.Ioo (0 : ℝ) (betaMaxVar (ε * m))) := by
  let δ : ℝ := min (1 / (2 * m)) (m / (2 * (v + m ^ 2)))
  have hδ : 0 < δ := lt_min (by positivity) (by positivity)
  have hadm : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε * m ∈ Set.Ioo (0 : ℝ) 1 ∧
      ε ^ 2 * v ∈ Set.Ioo (0 : ℝ) (betaMaxVar (ε * m)) := by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε hε
    have hε0 : 0 < ε := hε.1
    have hεm : ε < 1 / (2 * m) := hε.2.trans_le (min_le_left _ _)
    have hεv : ε < m / (2 * (v + m ^ 2)) := hε.2.trans_le (min_le_right _ _)
    have hm1 : ε * m < 1 := by
      have := (lt_div_iff₀ (by positivity : 0 < 2 * m)).mp hεm
      linarith
    have hvmax : ε ^ 2 * v < betaMaxVar (ε * m) := by
      rw [betaMaxVar_def]
      have h1 : ε * (v + m ^ 2) < m / 2 := by
        have := (lt_div_iff₀ (by positivity : 0 < 2 * (v + m ^ 2))).mp hεv
        linarith
      nlinarith
    exact ⟨⟨mul_pos hε0 hm, hm1⟩, ⟨by positivity, hvmax⟩⟩
  have hα : Tendsto (fun ε : ℝ ↦ betaAlphaOfMoments (ε * m) (ε ^ 2 * v))
      (𝓝[>] 0) (𝓝 (m ^ 2 / v)) := by
    have hpoly : ContinuousAt (fun ε : ℝ ↦ m * (m * (1 - ε * m) / v - ε)) 0 := by fun_prop
    have h0 : m * (m * (1 - 0 * m) / v - 0) = m ^ 2 / v := by ring
    have ht := hpoly.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [h0] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [betaAlphaOfMoments_def]
    field_simp [hε.ne', hv.ne']
  have hεβ : Tendsto (fun ε : ℝ ↦ ε * betaBetaOfMoments (ε * m) (ε ^ 2 * v))
      (𝓝[>] 0) (𝓝 (m / v)) := by
    have hpoly : ContinuousAt (fun ε : ℝ ↦ (1 - ε * m) * (m * (1 - ε * m) / v - ε)) 0 := by
      fun_prop
    have h0 : (1 - 0 * m) * (m * (1 - 0 * m) / v - 0) = m / v := by ring
    have ht := hpoly.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    rw [h0] at ht
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [betaBetaOfMoments_def]
    field_simp [hε.ne', hv.ne']
  have hβ_top : Tendsto (fun ε : ℝ ↦ betaBetaOfMoments (ε * m) (ε ^ 2 * v)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero
    have hprod : Tendsto (fun ε : ℝ ↦ (ε * betaBetaOfMoments (ε * m) (ε ^ 2 * v)) * ε⁻¹)
        (𝓝[>] 0) atTop := hεβ.pos_mul_atTop (div_pos hm hv) hinv
    refine hprod.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    field_simp [hε.ne']
  exact ⟨hα, hεβ, hβ_top, hadm⟩

/-- Asymptotic rescaled median dose of the exact Beta model `betaModelInfectionProb` under
`μ_x = ε * m, v_x = ε ^ 2 * v` (`0 < m, 0 < v`):
`ε * betaModelMedianDoseMV (ε * m) (ε ^ 2 * v) → (m / v) * (2 ^ (v / m ^ 2) - 1)` as `ε → 0⁺`. -/
theorem tendsto_eps_mul_betaModelMedianDoseMV {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    Tendsto (fun ε : ℝ ↦ ε * betaModelMedianDoseMV (ε * m) (ε ^ 2 * v))
      (𝓝[>] 0) (𝓝 ((m / v) * ((2 : ℝ) ^ (v / m ^ 2) - 1))) := by
  obtain ⟨hα_lim, hεβ_lim, hβ_top, hadm⟩ := tendsto_betaMoments_small_infectivity hm hv
  set α₀ : ℝ := m ^ 2 / v
  have hα₀ : 0 < α₀ := div_pos (sq_pos_of_pos hm) hv
  set c₀ : ℝ := (2 : ℝ) ^ (1 / α₀) - 1
  have hc₀ : 0 < c₀ := sub_pos.mpr (Real.one_lt_rpow one_lt_two (one_div_pos.mpr hα₀))
  have hrat_lim : Tendsto (fun ε : ℝ ↦
      betaModelMedianDoseMV (ε * m) (ε ^ 2 * v) /
        betaBetaOfMoments (ε * m) (ε ^ 2 * v)) (𝓝[>] 0) (𝓝 c₀) := by
    rw [Metric.tendsto_nhds]
    intro η hη
    let r_lo : ℝ := max (c₀ / 2) (c₀ - η / 2)
    let r_hi : ℝ := c₀ + η / 2
    have hr_lo_pos : 0 < r_lo := lt_of_lt_of_le (half_pos hc₀) (le_max_left _ _)
    have hr_lo_lt : r_lo < c₀ := max_lt (half_lt_self hc₀) (by linarith)
    have hr_hi_gt : c₀ < r_hi := by dsimp [r_hi]; linarith
    have hlim_at_scale : ∀ r : ℝ, 0 < r →
        Tendsto (fun ε : ℝ ↦ betaModelInfectionProb
          (betaAlphaOfMoments (ε * m) (ε ^ 2 * v))
          (betaBetaOfMoments (ε * m) (ε ^ 2 * v))
          (r * betaBetaOfMoments (ε * m) (ε ^ 2 * v)))
          (𝓝[>] 0) (𝓝 (1 - (1 + r) ^ (-α₀))) := by
      intro r hr
      have hr1 : 0 < 1 + r := by linarith
      have hlog_surv : Tendsto (fun ε : ℝ ↦
          Real.log (1 - betaModelInfectionProb
            (betaAlphaOfMoments (ε * m) (ε ^ 2 * v))
            (betaBetaOfMoments (ε * m) (ε ^ 2 * v))
            (r * betaBetaOfMoments (ε * m) (ε ^ 2 * v))))
          (𝓝[>] 0) (𝓝 (-α₀ * Real.log (1 + r))) := by
        have hmvt_log_gamma : ∀ X a : ℝ, 0 < X → 0 < a →
            a * Real.digamma X ≤ Real.log (Real.Gamma (X + a) / Real.Gamma X) ∧
            Real.log (Real.Gamma (X + a) / Real.Gamma X) ≤ a * Real.digamma (X + a) := by
          intro X a hX ha
          let g : ℝ → ℝ := fun t ↦ Real.log (Real.Gamma t)
          have hg_deriv : ∀ t ∈ Set.Icc X (X + a), HasDerivAt g (Real.digamma t) t := by
            intro t ht
            have ht0 : 0 < t := lt_of_lt_of_le hX ht.1
            have hreg : ∀ k : ℕ, t ≠ -(k : ℝ) := fun k ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]
            have hd :=
              (Real.differentiableAt_Gamma hreg).hasDerivAt.log (Real.Gamma_pos_of_pos ht0).ne'
            refine hd.congr_deriv ?_
            rw [Real.digamma_def, logDeriv_apply, div_eq_inv_mul, mul_comm]
          obtain ⟨ξ, hξ, hξ_eq⟩ := exists_hasDerivAt_eq_slope g Real.digamma
            (by linarith : X < X + a)
            (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
            (fun t ht ↦ hg_deriv t (Set.Ioo_subset_Icc_self ht))
          have hlog_div : Real.log (Real.Gamma (X + a) / Real.Gamma X) = a * Real.digamma ξ := by
            rw [Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne'
              (Real.Gamma_pos_of_pos hX).ne']
            have : (g (X + a) - g X) / (X + a - X) = Real.digamma ξ := hξ_eq.symm
            rw [add_sub_cancel_left] at this
            have := (div_eq_iff ha.ne').mp this
            dsimp [g] at this
            linarith
          rw [hlog_div]
          have hd_lo := Real.strictMonoOn_digamma_Ioi.monotoneOn
            (Set.mem_Ioi.mpr hX) (Set.mem_Ioi.mpr (lt_trans hX hξ.1)) hξ.1.le
          have hd_hi := Real.strictMonoOn_digamma_Ioi.monotoneOn
            (Set.mem_Ioi.mpr (lt_trans hX hξ.1)) (Set.mem_Ioi.mpr (by linarith)) hξ.2.le
          exact ⟨mul_le_mul_of_nonneg_left hd_lo ha.le, mul_le_mul_of_nonneg_left hd_hi ha.le⟩
        have hpsi_diff : ∀ {Y Z : ℝ → ℝ}, Tendsto Y (𝓝[>] 0) atTop → Tendsto Z (𝓝[>] 0) atTop →
            Tendsto (fun ε ↦ Y ε / Z ε) (𝓝[>] 0) (𝓝 (1 / (1 + r))) →
            Tendsto (fun ε ↦ Real.digamma (Y ε) - Real.digamma (Z ε))
              (𝓝[>] 0) (𝓝 (-Real.log (1 + r))) := by
          intro Y Z hY hZ hYZ
          have hlogYZ : Tendsto (fun ε ↦ Real.log (Y ε / Z ε))
              (𝓝[>] 0) (𝓝 (-Real.log (1 + r))) := by
            have hc := hYZ.log (one_div_pos.mpr hr1).ne'
            simpa [one_div, Real.log_inv] using hc
          have herrY : Tendsto (fun ε ↦ Real.digamma (Y ε) - Real.log (Y ε)) (𝓝[>] 0) (𝓝 0) := by
            have hdom : Tendsto (fun ε ↦ (2 * Y ε)⁻¹ + 2 / (Y ε) ^ 2) (𝓝[>] 0) (𝓝 0) := by
              have hi := tendsto_inv_atTop_zero.comp hY
              have h1 : Tendsto (fun ε ↦ (2 : ℝ)⁻¹ * (Y ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
                simpa using hi.const_mul (2 : ℝ)⁻¹
              have h2 : Tendsto (fun ε ↦ 2 * ((Y ε)⁻¹ * (Y ε)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
                simpa using (hi.mul hi).const_mul 2
              have hsum := h1.add h2
              rw [add_zero] at hsum
              exact hsum.congr fun ε ↦ by ring
            refine tendsto_zero_iff_norm_tendsto_zero.mpr
              (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom)
            filter_upwards [hY.eventually_gt_atTop 0] with ε hY0
            have hd := abs_digamma_sub_log_add_inv_two_mul_le hY0
            rw [Real.norm_eq_abs]
            have htri := abs_sub (Real.digamma (Y ε) - Real.log (Y ε) + (2 * Y ε)⁻¹) (2 * Y ε)⁻¹
            rw [add_sub_cancel_right, abs_of_pos (by positivity : 0 < (2 * Y ε)⁻¹)] at htri
            linarith
          have herrZ : Tendsto (fun ε ↦ Real.digamma (Z ε) - Real.log (Z ε)) (𝓝[>] 0) (𝓝 0) := by
            have hdom : Tendsto (fun ε ↦ (2 * Z ε)⁻¹ + 2 / (Z ε) ^ 2) (𝓝[>] 0) (𝓝 0) := by
              have hi := tendsto_inv_atTop_zero.comp hZ
              have h1 : Tendsto (fun ε ↦ (2 : ℝ)⁻¹ * (Z ε)⁻¹) (𝓝[>] 0) (𝓝 0) := by
                simpa using hi.const_mul (2 : ℝ)⁻¹
              have h2 : Tendsto (fun ε ↦ 2 * ((Z ε)⁻¹ * (Z ε)⁻¹)) (𝓝[>] 0) (𝓝 0) := by
                simpa using (hi.mul hi).const_mul 2
              have hsum := h1.add h2
              rw [add_zero] at hsum
              exact hsum.congr fun ε ↦ by ring
            refine tendsto_zero_iff_norm_tendsto_zero.mpr
              (squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom)
            filter_upwards [hZ.eventually_gt_atTop 0] with ε hZ0
            have hd := abs_digamma_sub_log_add_inv_two_mul_le hZ0
            rw [Real.norm_eq_abs]
            have htri := abs_sub (Real.digamma (Z ε) - Real.log (Z ε) + (2 * Z ε)⁻¹) (2 * Z ε)⁻¹
            rw [add_sub_cancel_right, abs_of_pos (by positivity : 0 < (2 * Z ε)⁻¹)] at htri
            linarith
          have htot := (hlogYZ.add herrY).sub herrZ
          rw [add_zero, sub_zero] at htot
          refine htot.congr' ?_
          filter_upwards [hY.eventually_gt_atTop 0, hZ.eventually_gt_atTop 0] with ε hY0 hZ0
          rw [Real.log_div hY0.ne' hZ0.ne']
          ring
        set αf := fun ε : ℝ ↦ betaAlphaOfMoments (ε * m) (ε ^ 2 * v)
        set βf := fun ε : ℝ ↦ betaBetaOfMoments (ε * m) (ε ^ 2 * v)
        have hα_over_β : Tendsto (fun ε ↦ αf ε / βf ε) (𝓝[>] 0) (𝓝 0) := by
          simpa [div_eq_mul_inv] using hα_lim.mul (tendsto_inv_atTop_zero.comp hβ_top)
        have hZ1_top : Tendsto (fun ε ↦ (1 + r) * βf ε + αf ε) (𝓝[>] 0) atTop := by
          have h1 := hβ_top.const_mul_atTop hr1
          have hα_gt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < αf ε :=
            hadm.mono fun ε h ↦ betaAlphaOfMoments_pos h.1.1 h.2.1 h.2.2
          exact tendsto_atTop_mono' _ (hα_gt.mono fun ε h ↦ by linarith) h1
        have hZ2_top : Tendsto (fun ε ↦ (1 + r) * βf ε) (𝓝[>] 0) atTop := hβ_top.const_mul_atTop hr1
        have hY2_top : Tendsto (fun ε ↦ βf ε + αf ε) (𝓝[>] 0) atTop := by
          have hα_gt : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < αf ε :=
            hadm.mono fun ε h ↦ betaAlphaOfMoments_pos h.1.1 h.2.1 h.2.2
          exact tendsto_atTop_mono' _ (hα_gt.mono fun ε h ↦ by linarith) hβ_top
        have hrat1 : Tendsto (fun ε ↦ βf ε / ((1 + r) * βf ε + αf ε))
            (𝓝[>] 0) (𝓝 (1 / (1 + r))) := by
          have hd : Tendsto (fun ε ↦ 1 / ((1 + r) + αf ε / βf ε)) (𝓝[>] 0)
              (𝓝 (1 / ((1 + r) + 0))) :=
            tendsto_const_nhds.div (tendsto_const_nhds.add hα_over_β) (by linarith)
          rw [add_zero] at hd
          refine hd.congr' ?_
          filter_upwards [hβ_top.eventually_gt_atTop 0] with ε hβ0
          field_simp [hβ0.ne']
        have hrat2 : Tendsto (fun ε ↦ (βf ε + αf ε) / ((1 + r) * βf ε))
            (𝓝[>] 0) (𝓝 (1 / (1 + r))) := by
          have hd : Tendsto (fun ε ↦ (1 + αf ε / βf ε) / (1 + r)) (𝓝[>] 0)
              (𝓝 ((1 + 0) / (1 + r))) :=
            (tendsto_const_nhds.add hα_over_β).div_const (1 + r)
          rw [add_zero] at hd
          refine hd.congr' ?_
          filter_upwards [hβ_top.eventually_gt_atTop 0] with ε hβ0
          field_simp [hβ0.ne', hr1.ne']
        have hlo : Tendsto (fun ε ↦ αf ε * (Real.digamma (βf ε) -
            Real.digamma ((1 + r) * βf ε + αf ε))) (𝓝[>] 0) (𝓝 (-α₀ * Real.log (1 + r))) := by
          simpa [neg_mul] using hα_lim.mul (hpsi_diff hβ_top hZ1_top hrat1)
        have hhi : Tendsto (fun ε ↦ αf ε * (Real.digamma (βf ε + αf ε) -
            Real.digamma ((1 + r) * βf ε))) (𝓝[>] 0) (𝓝 (-α₀ * Real.log (1 + r))) := by
          simpa [neg_mul] using hα_lim.mul (hpsi_diff hY2_top hZ2_top hrat2)
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
        · filter_upwards [hadm] with ε h
          have hαp := betaAlphaOfMoments_pos h.1.1 h.2.1 h.2.2
          have hβp := betaBetaOfMoments_pos h.1.2 h.2.1 h.2.2
          have h1 := (hmvt_log_gamma (βf ε) (αf ε) hβp hαp).1
          have h2 := (hmvt_log_gamma ((1 + r) * βf ε) (αf ε) (mul_pos hr1 hβp) hαp).2
          have hrew : 1 - betaModelInfectionProb (αf ε) (βf ε) (r * βf ε) =
              (Real.Gamma (βf ε + αf ε) / Real.Gamma (βf ε)) /
                (Real.Gamma ((1 + r) * βf ε + αf ε) / Real.Gamma ((1 + r) * βf ε)) := by
            rw [betaModelInfectionProb_def, sub_sub_cancel,
              show αf ε + βf ε = βf ε + αf ε by ring,
              show r * βf ε + βf ε = (1 + r) * βf ε by ring,
              show r * βf ε + αf ε + βf ε = (1 + r) * βf ε + αf ε by ring]
            have hG1 := (Real.Gamma_pos_of_pos hβp).ne'
            have hG2 := (Real.Gamma_pos_of_pos (mul_pos hr1 hβp)).ne'
            have hG3 := (Real.Gamma_pos_of_pos (by positivity : 0 < (1 + r) * βf ε + αf ε)).ne'
            field_simp [hG1, hG2, hG3]
          rw [hrew, Real.log_div
            (div_pos (Real.Gamma_pos_of_pos (add_pos hβp hαp)) (Real.Gamma_pos_of_pos hβp)).ne'
            (div_pos (Real.Gamma_pos_of_pos (by positivity))
              (Real.Gamma_pos_of_pos (mul_pos hr1 hβp))).ne']
          linarith
        · filter_upwards [hadm] with ε h
          have hαp := betaAlphaOfMoments_pos h.1.1 h.2.1 h.2.2
          have hβp := betaBetaOfMoments_pos h.1.2 h.2.1 h.2.2
          have h1 := (hmvt_log_gamma (βf ε) (αf ε) hβp hαp).2
          have h2 := (hmvt_log_gamma ((1 + r) * βf ε) (αf ε) (mul_pos hr1 hβp) hαp).1
          have hrew : 1 - betaModelInfectionProb (αf ε) (βf ε) (r * βf ε) =
              (Real.Gamma (βf ε + αf ε) / Real.Gamma (βf ε)) /
                (Real.Gamma ((1 + r) * βf ε + αf ε) / Real.Gamma ((1 + r) * βf ε)) := by
            rw [betaModelInfectionProb_def, sub_sub_cancel,
              show αf ε + βf ε = βf ε + αf ε by ring,
              show r * βf ε + βf ε = (1 + r) * βf ε by ring,
              show r * βf ε + αf ε + βf ε = (1 + r) * βf ε + αf ε by ring]
            have hG1 := (Real.Gamma_pos_of_pos hβp).ne'
            have hG2 := (Real.Gamma_pos_of_pos (mul_pos hr1 hβp)).ne'
            have hG3 := (Real.Gamma_pos_of_pos (by positivity : 0 < (1 + r) * βf ε + αf ε)).ne'
            field_simp [hG1, hG2, hG3]
          rw [hrew, Real.log_div
            (div_pos (Real.Gamma_pos_of_pos (add_pos hβp hαp)) (Real.Gamma_pos_of_pos hβp)).ne'
            (div_pos (Real.Gamma_pos_of_pos (by positivity))
              (Real.Gamma_pos_of_pos (mul_pos hr1 hβp))).ne']
          linarith
      have hexp := (tendsto_const_nhds (x := (1 : ℝ))).sub
        (Real.continuous_exp.continuousAt.tendsto.comp hlog_surv)
      have hrpow_eq : 1 - Real.exp (-α₀ * Real.log (1 + r)) = 1 - (1 + r) ^ (-α₀) := by
        rw [Real.rpow_def_of_pos hr1, mul_comm]
      rw [hrpow_eq] at hexp
      refine hexp.congr' ?_
      filter_upwards [hadm] with ε h
      have hαp := betaAlphaOfMoments_pos h.1.1 h.2.1 h.2.2
      have hβp := betaBetaOfMoments_pos h.1.2 h.2.1 h.2.2
      have hm_ioo := betaModelInfectionProb_mem_Ioo hαp hβp (mul_pos hr hβp)
      dsimp only [Function.comp_def]
      rw [Real.exp_log (sub_pos.mpr hm_ioo.2), sub_sub_cancel]
    have hc₀_eq : (1 + c₀) ^ (-α₀) = 1 / 2 := by
      have h1c : 1 + c₀ = (2 : ℝ) ^ (1 / α₀) := by dsimp [c₀]; ring
      rw [h1c, ← Real.rpow_mul zero_le_two, show (1 / α₀) * (-α₀) = -1 by field_simp [hα₀.ne']]
      norm_num
    have hval_lo : 1 - (1 + r_lo) ^ (-α₀) < 1 / 2 := by
      have hrpow_gt : (1 + c₀) ^ (-α₀) < (1 + r_lo) ^ (-α₀) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith) α₀)
          (Real.rpow_lt_rpow (by linarith) (by linarith) hα₀)
      linarith [hc₀_eq]
    have hval_hi : (1 / 2 : ℝ) < 1 - (1 + r_hi) ^ (-α₀) := by
      have hrpow_lt : (1 + r_hi) ^ (-α₀) < (1 + c₀) ^ (-α₀) := by
        rw [Real.rpow_neg (by linarith), Real.rpow_neg (by linarith)]
        exact inv_strictAnti₀ (Real.rpow_pos_of_pos (by linarith) α₀)
          (Real.rpow_lt_rpow (by linarith) (by linarith) hα₀)
      linarith [hc₀_eq]
    have hev_lo := (hlim_at_scale r_lo hr_lo_pos).eventually (gt_mem_nhds hval_lo)
    have hev_hi := (hlim_at_scale r_hi (hc₀.trans hr_hi_gt)).eventually (lt_mem_nhds hval_hi)
    filter_upwards [hadm, hev_lo, hev_hi] with ε h hlo hhi
    have hαp := betaAlphaOfMoments_pos h.1.1 h.2.1 h.2.2
    have hβp := betaBetaOfMoments_pos h.1.2 h.2.1 h.2.2
    obtain ⟨hn50_pos, hn50_med, _⟩ := betaModelMedianDose_spec hαp hβp
    rw [← betaModelMedianDoseMV_def] at hn50_pos hn50_med
    have hmono := betaModelInfectionProb_strictMonoOn_dose hαp hβp
    have hgt_lo : r_lo * betaBetaOfMoments (ε * m) (ε ^ 2 * v) <
        betaModelMedianDoseMV (ε * m) (ε ^ 2 * v) := by
      by_contra hle
      push Not at hle
      have := hmono.monotoneOn (Set.mem_Ici.mpr hn50_pos.le)
        (Set.mem_Ici.mpr (mul_pos hr_lo_pos hβp).le) hle
      linarith
    have hlt_hi : betaModelMedianDoseMV (ε * m) (ε ^ 2 * v) <
        r_hi * betaBetaOfMoments (ε * m) (ε ^ 2 * v) := by
      by_contra hge
      push Not at hge
      have := hmono.monotoneOn
        (Set.mem_Ici.mpr (mul_pos (hc₀.trans hr_hi_gt) hβp).le)
        (Set.mem_Ici.mpr hn50_pos.le) hge
      linarith
    have hdiv_lo : r_lo < betaModelMedianDoseMV (ε * m) (ε ^ 2 * v) /
        betaBetaOfMoments (ε * m) (ε ^ 2 * v) := (lt_div_iff₀ hβp).mpr hgt_lo
    have hdiv_hi : betaModelMedianDoseMV (ε * m) (ε ^ 2 * v) /
        betaBetaOfMoments (ε * m) (ε ^ 2 * v) < r_hi := (div_lt_iff₀ hβp).mpr hlt_hi
    rw [Real.dist_eq, abs_lt]
    refine ⟨?_, ?_⟩
    · linarith [le_max_right (c₀ / 2) (c₀ - η / 2)]
    · dsimp [r_hi] at hdiv_hi; linarith
  have hprod := hεβ_lim.mul hrat_lim
  have hlim_eq : (m / v) * c₀ = (m / v) * ((2 : ℝ) ^ (v / m ^ 2) - 1) := by
    dsimp [c₀, α₀]
    congr 2
    rw [one_div_div]
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [hadm] with ε h
  have hβp := betaBetaOfMoments_pos h.1.2 h.2.1 h.2.2
  field_simp [hβp.ne']

/-- Asymptotic normalized median-dose slope of the exact Beta model `betaModelInfectionProb`
under `μ_x = ε * m, v_x = ε ^ 2 * v` (`0 < m, 0 < v`):
`(1 / ε) * betaModelMedianSlopeMV (ε * m) (ε ^ 2 * v) → m * 2 ^ (-1 - v / m ^ 2)` as `ε → 0⁺`. -/
theorem tendsto_betaModelMedianSlopeMV_div_eps {m v : ℝ} (hm : 0 < m) (hv : 0 < v) :
    Tendsto (fun ε : ℝ ↦ (1 / ε) * betaModelMedianSlopeMV (ε * m) (ε ^ 2 * v))
      (𝓝[>] 0) (𝓝 (m * (2 : ℝ) ^ (-1 - v / m ^ 2))) := by
  obtain ⟨hα_lim, hεβ_lim, hβ_top, hadm⟩ := tendsto_betaMoments_small_infectivity hm hv
  have hεn50 := tendsto_eps_mul_betaModelMedianDoseMV hm hv
  set X : ℝ → ℝ := fun ε ↦
    betaModelMedianDoseMV (ε * m) (ε ^ 2 * v) + betaBetaOfMoments (ε * m) (ε ^ 2 * v)
  have hεX : Tendsto (fun ε ↦ ε * X ε) (𝓝[>] 0) (𝓝 ((m / v) * (2 : ℝ) ^ (v / m ^ 2))) := by
    have hsum := hεn50.add hεβ_lim
    have heq : (m / v) * ((2 : ℝ) ^ (v / m ^ 2) - 1) + m / v =
        (m / v) * (2 : ℝ) ^ (v / m ^ 2) := by ring
    rw [heq] at hsum
    refine hsum.congr fun ε ↦ ?_
    dsimp [X]; ring
  have hX_top : Tendsto X (𝓝[>] 0) atTop := by
    have hn50_pos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < betaModelMedianDoseMV (ε * m) (ε ^ 2 * v) := by
      filter_upwards [hadm] with ε h
      rw [betaModelMedianDoseMV_def]
      exact (betaModelMedianDose_spec (betaAlphaOfMoments_pos h.1.1 h.2.1 h.2.2)
        (betaBetaOfMoments_pos h.1.2 h.2.1 h.2.2)).1
    exact tendsto_atTop_mono' _ (hn50_pos.mono fun ε h ↦ by dsimp [X]; linarith) hβ_top
  have hpsi := tendsto_mul_digamma_add_sub_digamma hX_top hα_lim
  have hX_pos_lim : (m / v) * (2 : ℝ) ^ (v / m ^ 2) ≠ 0 :=
    (mul_pos (div_pos hm hv) (Real.rpow_pos_of_pos two_pos _)).ne'
  have hquot := (hpsi.div hεX hX_pos_lim).const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * ((m ^ 2 / v) / ((m / v) * (2 : ℝ) ^ (v / m ^ 2))) =
      m * (2 : ℝ) ^ (-1 - v / m ^ 2) := by
    have hpow : (2 : ℝ) ^ (-1 - v / m ^ 2) = (1 / 2) / (2 : ℝ) ^ (v / m ^ 2) := by
      rw [show -1 - v / m ^ 2 = (-1 : ℝ) - v / m ^ 2 by ring, Real.rpow_sub two_pos]
      norm_num
    rw [hpow]
    field_simp [hm.ne', hv.ne', (Real.rpow_pos_of_pos two_pos (v / m ^ 2)).ne']
  rw [hval] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin, hadm] with ε (hε : 0 < ε) h
  have hβp := betaBetaOfMoments_pos h.1.2 h.2.1 h.2.2
  have hn50p : 0 < betaModelMedianDoseMV (ε * m) (ε ^ 2 * v) := by
    rw [betaModelMedianDoseMV_def]
    exact (betaModelMedianDose_spec (betaAlphaOfMoments_pos h.1.1 h.2.1 h.2.2) hβp).1
  have hXp : 0 < X ε := add_pos hn50p hβp
  dsimp only [Pi.div_apply, X]
  rw [betaModelMedianSlopeMV_def, betaModelMedianSlope_def, ← betaModelMedianDoseMV_def,
    show betaModelMedianDoseMV (ε * m) (ε ^ 2 * v) +
        betaAlphaOfMoments (ε * m) (ε ^ 2 * v) +
        betaBetaOfMoments (ε * m) (ε ^ 2 * v) =
      (betaModelMedianDoseMV (ε * m) (ε ^ 2 * v) +
        betaBetaOfMoments (ε * m) (ε ^ 2 * v)) +
        betaAlphaOfMoments (ε * m) (ε ^ 2 * v) by ring]
  field_simp [hε.ne', hXp.ne']

/-- When `μ_x = ε * m` and `v_x = ε ^ 2 * v` (`0 < m`, so `μ_x ≪ 1` and `v_x ≪ μ_x` as
`ε → 0⁺`), for any `0 < v₁ < v₂`, the exact median-dose slope `betaModelMedianSlopeMV` eventually
strictly decreases with increasing variance (`betaModelMedianSlopeMV (ε * m) (ε ^ 2 * v₂) <
betaModelMedianSlopeMV (ε * m) (ε ^ 2 * v₁)` for all sufficiently small `ε > 0`). -/
theorem eventually_betaModelMedianSlopeMV_lt_of_var_lt {m v₁ v₂ : ℝ}
    (hm : 0 < m) (hv₁ : 0 < v₁) (hv : v₁ < v₂) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      betaModelMedianSlopeMV (ε * m) (ε ^ 2 * v₂) <
        betaModelMedianSlopeMV (ε * m) (ε ^ 2 * v₁) := by
  have hv₂ : 0 < v₂ := hv₁.trans hv
  have hl₁ := tendsto_betaModelMedianSlopeMV_div_eps hm hv₁
  have hl₂ := tendsto_betaModelMedianSlopeMV_div_eps hm hv₂
  have hlim_lt : m * (2 : ℝ) ^ (-1 - v₂ / m ^ 2) < m * (2 : ℝ) ^ (-1 - v₁ / m ^ 2) := by
    refine mul_lt_mul_of_pos_left (Real.rpow_lt_rpow_of_exponent_lt one_lt_two ?_) hm
    have hdiv : v₁ / m ^ 2 < v₂ / m ^ 2 := div_lt_div_of_pos_right hv (sq_pos_of_pos hm)
    linarith
  let mid : ℝ := (m * (2 : ℝ) ^ (-1 - v₂ / m ^ 2) + m * (2 : ℝ) ^ (-1 - v₁ / m ^ 2)) / 2
  have hev₁ := hl₁.eventually (lt_mem_nhds (by dsimp [mid]; linarith : mid < _))
  have hev₂ := hl₂.eventually (gt_mem_nhds (by dsimp [mid]; linarith : _ < mid))
  filter_upwards [self_mem_nhdsWithin, hev₁, hev₂] with ε (hε : 0 < ε) h₁ h₂
  have hdiv_lt : (1 / ε) * betaModelMedianSlopeMV (ε * m) (ε ^ 2 * v₂) <
      (1 / ε) * betaModelMedianSlopeMV (ε * m) (ε ^ 2 * v₁) := h₂.trans h₁
  exact lt_of_mul_lt_mul_left hdiv_lt (one_div_nonneg.mpr hε.le)

end Papers.arxiv_2404_00822
