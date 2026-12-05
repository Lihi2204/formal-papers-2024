module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gen Li, Changxiao Cai, "Provable
   Acceleration for Diffusion Models under Minimal Assumptions", arXiv:2410.23285 (v3),
   https://arxiv.org/abs/2410.23285. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2410_23285.Schedule
public import Papers.arxiv_2410_23285.GaussianSmoothing
public import Papers.arxiv_2410_23285.ScoreDerivatives
public import Papers.arxiv_2410_23285.TailAndCondBounds

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Intermediate Noiseless Point and Posterior Weight Comparison

Formalizes the noiseless intermediate point `yStarMid` (`eq:Y-star-defn-1/2`), intermediate
schedule estimates (`tauMid_ge_half_tau`, `tauMid_rpow_lb`, `one_sub_alpha_div_tau_ge_inv_T`),
the posterior weight comparison constant `compConst`, the posterior comparison bounds at
`yStarMid`, and the density lower bound `neg_log_tildeDensity_yStarMid_le` (`eq:Y-star-12-pdf`)
in `arXiv:2410.23285v3` under standard Lean axioms.

## Main declarations

* `yStarMid`, `yStarMid_def`, `continuous_yStarMid`
* `tauMid_ge_half_tau`, `tauMid_rpow_lb`, `one_sub_alpha_div_tau_ge_inv_T`,
  `abs_alpha_rpow_div_tauMid_sub_inv_tau_le`, `abs_sqrt_alpha_div_tauMid_sq_sub_inv_tau_sq_le`
* `compConst`, `compConst_def`, `compConst_pos`, `compConst_ge_400`, `step_le_of_small`
* `abs_postWeight_yStarMid_sub_le`, `abs_integral_postWeight_yStarMid_sub_le`,
  `tail_postWeight_moment_le`, `neg_log_tildeDensity_yStarMid_le`
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open scoped Papers.arxiv_2410_23285
open MeasureTheory ProbabilityTheory Real

/-! ### Noiseless intermediate point `Y_t^{\star,\mathrm{mid}}` -/

section YStarMid

/-- Noiseless intermediate point `Y_t^{\star,\mathrm{mid}}` (`eq:Y-star-defn-1/2`). -/
def yStarMid {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ) (t : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (√(alpha T C₀ C₁ t))⁻¹ •
    (x + ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)) • tildeScore P₀ (tau T C₀ C₁ t) x)

/-- Unfolding formula for `yStarMid`. -/
theorem yStarMid_def {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d))) (T : ℕ) (C₀ C₁ : ℝ)
    (t : ℕ) (x : EuclideanSpace ℝ (Fin d)) :
    yStarMid P₀ T C₀ C₁ t x =
      (√(alpha T C₀ C₁ t))⁻¹ •
        (x + ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)) •
          tildeScore P₀ (tau T C₀ C₁ t) x) := by
  rw [yStarMid]

/-- Continuity of `yStarMid P₀ T C₀ C₁ t` when `tau T C₀ C₁ t ∈ (0, 1)`. -/
theorem continuous_yStarMid {d : ℕ} (P₀ : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P₀] {T : ℕ} {C₀ C₁ : ℝ} {t : ℕ}
    (hτ : tau T C₀ C₁ t ∈ Set.Ioo 0 1) :
    Continuous (yStarMid P₀ T C₀ C₁ t) := by
  rw [show yStarMid P₀ T C₀ C₁ t = fun x ↦ (√(alpha T C₀ C₁ t))⁻¹ •
      (x + ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)) • tildeScore P₀ (tau T C₀ C₁ t) x)
      from funext (yStarMid_def P₀ T C₀ C₁ t)]
  exact ((continuous_id.add ((contDiff_tildeScore P₀ hτ).continuous.const_smul
    ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)))).const_smul (√(alpha T C₀ C₁ t))⁻¹)

end YStarMid

/-! ### Schedule and exponential inequalities -/

section ScheduleAux

/-- Lower bound `1/2 ≤ log T` for `2 ≤ T`. -/
theorem log_ge_half {T : ℕ} (hT : 2 ≤ T) : (1 / 2 : ℝ) ≤ Real.log T := by
  have h2 : (2 : ℝ) ≤ T := by exact_mod_cast hT
  linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]

private lemma exp_sub_one_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp x - 1 ≤ 2 * x := by
  have h := Real.exp_bound (x := x) (n := 2) (by rw [abs_of_nonneg hx0]; linarith) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat, abs_of_nonneg hx0] at h
  have hle := (abs_le.mp h).2
  nlinarith

private lemma one_sub_exp_neg_le (x : ℝ) : 1 - Real.exp (-x) ≤ x := by
  have h := Real.add_one_le_exp (-x)
  linarith

/-- Derive `C₁ log T / T ≤ 2 c` from `C₁ d (log T)^2 / T ≤ c` when `1 ≤ d` and `2 ≤ T`. -/
theorem step_le_of_dlog_le {d T : ℕ} {C₁ c : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₁ : 0 ≤ C₁)
    (h : C₁ * d * Real.log T ^ 2 / T ≤ c) : C₁ * Real.log T / T ≤ 2 * c := by
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hT_pos : (0 : ℝ) < T := by positivity
  have hmul : C₁ * Real.log T ≤ 2 * (C₁ * d * Real.log T ^ 2) := by
    have h1 : (1 : ℝ) ≤ 2 * d * Real.log T := by nlinarith
    have h2 : C₁ * Real.log T * 1 ≤ C₁ * Real.log T * (2 * d * Real.log T) :=
      mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show C₁ * Real.log T * (2 * d * Real.log T) = 2 * (C₁ * d * Real.log T ^ 2) by ring]
  calc C₁ * Real.log T / T ≤ 2 * (C₁ * d * Real.log T ^ 2) / T :=
        div_le_div_of_nonneg_right hmul hT_pos.le
    _ = 2 * (C₁ * d * Real.log T ^ 2 / T) := by ring
    _ ≤ 2 * c := by linarith

/-- Product identity `α_t τ_t^{mid} = τ_t - (1 - α_t)` for `t ≥ 2`. -/
theorem alpha_mul_tauMid_eq {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht : 2 ≤ t) :
    alpha T C₀ C₁ t * tauMid T C₀ C₁ t = tau T C₀ C₁ t - (1 - alpha T C₀ C₁ t) := by
  rw [tauMid_def, tau_def, alpha_of_two_le T C₀ C₁ ht]
  have hne := (alphaBar_pos hT hC₀ hC₁ hStep (t - 1)).ne'
  field_simp [hne]; ring

/-- Lower bound `T⁻¹ ≤ (1 - α_t) / τ_t` for `2 ≤ t ≤ T`. -/
theorem one_sub_alpha_div_tau_ge_inv_T {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t)
    (ht₂ : t ≤ T) :
    (T : ℝ)⁻¹ ≤ (1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  have hbar_pos := alphaBar_pos hT hC₀_pos hC₁ hStep t
  have hbar_lt := alphaBar_lt_one hT hC₀_pos hC₁ hStep t
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hT_pos : (0 : ℝ) < T := by positivity
  set c : ℝ := C₁ * Real.log T / T
  have hc_pos : 0 < c := by dsimp only [c]; positivity
  have hstep_eq : alphaBar T C₀ C₁ (t - 1) =
      alphaBar T C₀ C₁ t * (1 + c * (1 - alphaBar T C₀ C₁ t)) := by
    rw [alphaBar_step C₀ C₁ (by omega : 1 ≤ t) ht₂]; dsimp only [c]; ring
  have hden_pos : 0 < 1 + c * (1 - alphaBar T C₀ C₁ t) := by nlinarith
  have hdiv : (1 - alpha T C₀ C₁ t) / tau T C₀ C₁ t =
      c / (1 + c * (1 - alphaBar T C₀ C₁ t)) := by
    rw [tau_def, alpha_of_two_le T C₀ C₁ ht₁, hstep_eq, div_mul_eq_div_div, div_self hbar_pos.ne',
      one_div, div_eq_div_iff (sub_pos.mpr hbar_lt).ne' hden_pos.ne', sub_mul, one_mul,
      inv_mul_cancel₀ hden_pos.ne']; ring
  rw [hdiv, inv_eq_one_div, div_le_div_iff₀ hT_pos hden_pos]
  have hden_le : 1 + c * (1 - alphaBar T C₀ C₁ t) ≤ 2 := by
    have : c * (1 - alphaBar T C₀ C₁ t) ≤ 1 := by
      nlinarith
    linarith
  have hcT : 2 ≤ c * T := by
    dsimp only [c]; rw [div_mul_cancel₀ _ hT_pos.ne']; nlinarith
  linarith

private lemma alpha_mul_tauMid_ge_half_tau {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht : 2 ≤ t) :
    (1 / 2) * tau T C₀ C₁ t ≤ alpha T C₀ C₁ t * tauMid T C₀ C₁ t := by
  rw [alpha_mul_tauMid_eq hT hC₀ hC₁ hStep ht]
  have htau_pos := tau_pos hT hC₀ hC₁ hStep t
  have hq := one_sub_alpha_div_one_sub_alphaBar_le hT hC₀ hC₁ hStep ht
  rw [← tau_def, div_le_iff₀ htau_pos] at hq
  nlinarith

/-- Lower bound `(1 / 2) τ_t ≤ τ_t^{mid}` for `t ≥ 2`. -/
theorem tauMid_ge_half_tau {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht : 2 ≤ t) :
    (1 / 2) * tau T C₀ C₁ t ≤ tauMid T C₀ C₁ t := by
  have h1 := alpha_mul_tauMid_ge_half_tau hT hC₀ hC₁ hStep ht
  have ha_le := alpha_le_one hT hC₀ hC₁ hStep t
  have htm_pos : 0 < tauMid T C₀ C₁ t := by
    rw [tauMid_def]; exact sub_pos.mpr (alphaBar_lt_one hT hC₀ hC₁ hStep (t - 1))
  nlinarith

/-- Polynomial noise-level lower bound `T^{-(2 C₁ + 2)} ≤ τ_t^{mid}` for `t ≥ 2`. -/
theorem tauMid_rpow_lb {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht : 2 ≤ t) :
    (T : ℝ) ^ (-(2 * C₁ + 2)) ≤ tauMid T C₀ C₁ t := by
  have hT_pos : (0 : ℝ) < T := by positivity
  have hhalf : (T : ℝ) ^ (-1 : ℝ) ≤ 1 / 2 := by
    rw [Real.rpow_neg_one, one_div, inv_le_inv₀ hT_pos zero_lt_two]; exact_mod_cast hT
  calc (T : ℝ) ^ (-(2 * C₁ + 2)) = (T : ℝ) ^ (-1 : ℝ) * (T : ℝ) ^ (-(2 * C₁ + 1)) := by
        rw [← Real.rpow_add hT_pos]; congr 1; ring
    _ ≤ (1 / 2) * tau T C₀ C₁ t :=
        mul_le_mul hhalf (tau_rpow_lb hT hC₀ hC₁ hStep t) (by positivity) (by norm_num)
    _ ≤ tauMid T C₀ C₁ t := tauMid_ge_half_tau hT (by linarith) hC₁ hStep ht

/-- Bound `|α_t^{3/2} / τ_t^{mid} - τ_t⁻¹| ≤ 6 (1 - α_t) / τ_t²`. -/
theorem abs_alpha_rpow_div_tauMid_sub_inv_tau_le {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T)
    (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2)
    {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    |(alpha T C₀ C₁ t) ^ ((3 : ℝ) / 2) / tauMid T C₀ C₁ t - (tau T C₀ C₁ t)⁻¹| ≤
      6 * (1 - alpha T C₀ C₁ t) / (tau T C₀ C₁ t) ^ 2 := by
  set a := alpha T C₀ C₁ t; set τ := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have ha_lt : a < 1 := alpha_lt_one hT hC₀ hC₁ hStep ht₂
  have h1a : 0 ≤ 1 - a := by linarith
  have hτ_pos : 0 < τ := tau_pos hT hC₀ hC₁ hStep t
  have hτ_lt : τ < 1 := tau_lt_one hT hC₀ hC₁ hStep t
  have hτm_ge : (1 / 2) * τ ≤ τm := tauMid_ge_half_tau hT hC₀ hC₁ hStep ht₁
  have hτm_pos : 0 < τm := by linarith
  have hτm_lt : τm < τ := tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂
  have ha32_le : a ^ ((3 : ℝ) / 2) ≤ 1 := Real.rpow_le_one ha_pos.le ha_lt.le (by positivity)
  have ha32_ge : a ^ 2 ≤ a ^ ((3 : ℝ) / 2) := by
    rw [← Real.rpow_natCast a 2]
    exact Real.rpow_le_rpow_of_exponent_ge ha_pos ha_lt.le (by norm_num)
  have h1a32 : 1 - a ^ ((3 : ℝ) / 2) ≤ 2 * (1 - a) := by nlinarith
  have hdiff1 : |a ^ ((3 : ℝ) / 2) / τm - τm⁻¹| ≤ 4 * (1 - a) / τ := by
    rw [show a ^ ((3 : ℝ) / 2) / τm - τm⁻¹ = -((1 - a ^ ((3 : ℝ) / 2)) / τm) by ring, abs_neg,
      abs_of_nonneg (div_nonneg (by linarith) hτm_pos.le)]
    calc (1 - a ^ ((3 : ℝ) / 2)) / τm ≤ (2 * (1 - a)) / ((1 / 2) * τ) :=
          div_le_div₀ (by linarith) h1a32 (by positivity) hτm_ge
      _ = 4 * (1 - a) / τ := by field_simp [hτ_pos.ne']; ring
  have hdiff2 : |τm⁻¹ - τ⁻¹| ≤ 2 * (1 - a) / τ ^ 2 := by
    rw [abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ hτ_pos hτm_pos).mpr hτm_lt.le)),
      show τm⁻¹ - τ⁻¹ = (τ - τm) / (τm * τ) by field_simp [hτm_pos.ne', hτ_pos.ne'],
      tau_sub_tauMid_eq hT hC₀ hC₁ hStep ht₁]
    have hbar_lt : alphaBar T C₀ C₁ (t - 1) < 1 := alphaBar_lt_one hT hC₀ hC₁ hStep (t - 1)
    calc alphaBar T C₀ C₁ (t - 1) * (1 - a) / (τm * τ)
        ≤ (1 - a) / ((1 / 2) * τ * τ) :=
          div_le_div₀ h1a (by nlinarith) (by positivity)
            (mul_le_mul_of_nonneg_right hτm_ge hτ_pos.le)
      _ = 2 * (1 - a) / τ ^ 2 := by field_simp [hτ_pos.ne']
  have hτ_inv : 4 * (1 - a) / τ ≤ 4 * (1 - a) / τ ^ 2 :=
    div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hτ_pos) (by nlinarith)
  calc |a ^ ((3 : ℝ) / 2) / τm - τ⁻¹|
      ≤ |a ^ ((3 : ℝ) / 2) / τm - τm⁻¹| + |τm⁻¹ - τ⁻¹| := abs_sub_le _ _ _
    _ ≤ 4 * (1 - a) / τ ^ 2 + 2 * (1 - a) / τ ^ 2 := add_le_add (hdiff1.trans hτ_inv) hdiff2
    _ = 6 * (1 - a) / τ ^ 2 := by ring

/-- Bound `|√α_t / (τ_t^{mid})² - τ_t⁻²| ≤ 12 (1 - α_t) / τ_t³`. -/
theorem abs_sqrt_alpha_div_tauMid_sq_sub_inv_tau_sq_le {T : ℕ} {C₀ C₁ : ℝ} (hT : 2 ≤ T)
    (hC₀ : 0 < C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2)
    {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) :
    |√(alpha T C₀ C₁ t) / (tauMid T C₀ C₁ t) ^ 2 - ((tau T C₀ C₁ t) ^ 2)⁻¹| ≤
      12 * (1 - alpha T C₀ C₁ t) / (tau T C₀ C₁ t) ^ 3 := by
  set a := alpha T C₀ C₁ t; set τ := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have ha_lt : a < 1 := alpha_lt_one hT hC₀ hC₁ hStep ht₂
  have h1a : 0 ≤ 1 - a := by linarith
  have hτ_pos : 0 < τ := tau_pos hT hC₀ hC₁ hStep t
  have hτ_lt : τ < 1 := tau_lt_one hT hC₀ hC₁ hStep t
  have hτm_ge : (1 / 2) * τ ≤ τm := tauMid_ge_half_tau hT hC₀ hC₁ hStep ht₁
  have hτm_pos : 0 < τm := by linarith
  have hτm_lt : τm < τ := tauMid_lt_tau hT hC₀ hC₁ hStep ht₁ ht₂
  have hsq_le : √a ≤ 1 := Real.sqrt_le_one.mpr ha_lt.le
  have h1sq : 1 - √a ≤ 1 - a := by
    have : a ≤ √a := by
      nth_rw 1 [← Real.sq_sqrt ha_pos.le]; nlinarith [Real.sqrt_nonneg a]
    linarith
  have hdiff1 : |√a / τm ^ 2 - (τm ^ 2)⁻¹| ≤ 4 * (1 - a) / τ ^ 2 := by
    rw [show √a / τm ^ 2 - (τm ^ 2)⁻¹ = -((1 - √a) / τm ^ 2) by ring, abs_neg,
      abs_of_nonneg (div_nonneg (by linarith) (sq_nonneg τm))]
    calc (1 - √a) / τm ^ 2 ≤ (1 - a) / (((1 / 2) * τ) ^ 2) :=
          div_le_div₀ h1a h1sq (by positivity) (pow_le_pow_left₀ (by positivity) hτm_ge 2)
      _ = 4 * (1 - a) / τ ^ 2 := by field_simp [hτ_pos.ne']; ring
  have hdiff2 : |(τm ^ 2)⁻¹ - (τ ^ 2)⁻¹| ≤ 8 * (1 - a) / τ ^ 3 := by
    have hsq_lt : τm ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hτm_pos.le hτm_lt.le 2
    rw [abs_of_nonneg (sub_nonneg.mpr ((inv_le_inv₀ (sq_pos_of_pos hτ_pos)
        (sq_pos_of_pos hτm_pos)).mpr hsq_lt)),
      show (τm ^ 2)⁻¹ - (τ ^ 2)⁻¹ = (τ - τm) * (τ + τm) / (τm ^ 2 * τ ^ 2) by
        field_simp [hτm_pos.ne', hτ_pos.ne']; ring,
      tau_sub_tauMid_eq hT hC₀ hC₁ hStep ht₁]
    have hbar_lt : alphaBar T C₀ C₁ (t - 1) < 1 := alphaBar_lt_one hT hC₀ hC₁ hStep (t - 1)
    have h1 : alphaBar T C₀ C₁ (t - 1) * (1 - a) ≤ 1 - a := mul_le_of_le_one_left h1a hbar_lt.le
    have hsum : τ + τm ≤ 2 * τ := by linarith
    have hnum : alphaBar T C₀ C₁ (t - 1) * (1 - a) * (τ + τm) ≤ (1 - a) * (2 * τ) :=
      mul_le_mul h1 hsum (by positivity) h1a
    have hden : ((1 / 2) * τ) ^ 2 * τ ^ 2 ≤ τm ^ 2 * τ ^ 2 :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hτm_ge 2) (sq_nonneg τ)
    calc alphaBar T C₀ C₁ (t - 1) * (1 - a) * (τ + τm) / (τm ^ 2 * τ ^ 2)
        ≤ (1 - a) * (2 * τ) / (((1 / 2) * τ) ^ 2 * τ ^ 2) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = 8 * (1 - a) / τ ^ 3 := by field_simp [hτ_pos.ne']; ring
  have hτ_inv : 4 * (1 - a) / τ ^ 2 ≤ 4 * (1 - a) / τ ^ 3 :=
    div_le_div_of_nonneg_left (by linarith) (pow_pos hτ_pos 3) (by nlinarith)
  calc |√a / τm ^ 2 - (τ ^ 2)⁻¹|
      ≤ |√a / τm ^ 2 - (τm ^ 2)⁻¹| + |(τm ^ 2)⁻¹ - (τ ^ 2)⁻¹| := abs_sub_le _ _ _
    _ ≤ 4 * (1 - a) / τ ^ 3 + 8 * (1 - a) / τ ^ 3 := add_le_add (hdiff1.trans hτ_inv) hdiff2
    _ = 12 * (1 - a) / τ ^ 3 := by ring

end ScheduleAux

/-! ### Posterior weight comparison and density at `yStarMid` -/

section PosteriorComparison

/-- Explicit weight-comparison constant `compConst C₁ C₂` governing the posterior ratio
between `(tauMid t, yStarMid x)` and `(tau t, x)`. -/
def compConst (C₁ C₂ : ℝ) : ℝ :=
  2 * (8 * C₁ + 8 * C₂ + 200) + 2 * (√(2 * (2 * C₁ + 1) + 6) + 2 * √8) ^ 2 * C₂

/-- Unfolding formula for `compConst`. -/
theorem compConst_def (C₁ C₂ : ℝ) : compConst C₁ C₂ =
    2 * (8 * C₁ + 8 * C₂ + 200) + 2 * (√(2 * (2 * C₁ + 1) + 6) + 2 * √8) ^ 2 * C₂ := by
  rw [compConst]

/-- Positivity of `compConst C₁ C₂` for `0 ≤ C₁, C₂`. -/
theorem compConst_pos {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    0 < compConst C₁ C₂ := by
  rw [compConst_def]; positivity

/-- Universal lower bound `400 ≤ compConst C₁ C₂` for `0 ≤ C₁, C₂`. -/
theorem compConst_ge_400 {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) :
    (400 : ℝ) ≤ compConst C₁ C₂ := by
  rw [compConst_def]; nlinarith [sq_nonneg (√(2 * (2 * C₁ + 1) + 6) + 2 * √8)]

/-- Derive `C₁ log T / T ≤ 1/2` from `C₁ d (log T)^2 / T ≤ (k * compConst C₁ C₂)⁻¹`
for `k ≥ 4`. -/
theorem step_le_of_small {d T : ℕ} {C₁ C₂ k : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T)
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hk : 4 ≤ k)
    (hSmall : C₁ * d * Real.log T ^ 2 / T ≤ (k * compConst C₁ C₂)⁻¹) :
    C₁ * Real.log T / T ≤ 1 / 2 := by
  have hcc_pos := compConst_pos hC₁ hC₂
  have hcc_ge := compConst_ge_400 hC₁ hC₂
  have h1 := step_le_of_dlog_le hd hT hC₁ hSmall
  have h2 : (k * compConst C₁ C₂)⁻¹ ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num, inv_le_inv₀ (by positivity) (by norm_num)]
    nlinarith
  linarith

/-- Exponent identity `yStarMid x - √(1 - τm) x₀ = (√α)⁻¹ (x - √(1 - τ) x₀ + ((1 - α)/(2α)) s)`. -/
theorem postWeight_yStarMid_exponent_eq {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht : 2 ≤ t)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    yStarMid P₀ T C₀ C₁ t x - √(1 - tauMid T C₀ C₁ t) • x₀ =
      (√(alpha T C₀ C₁ t))⁻¹ •
        ((x - √(1 - tau T C₀ C₁ t) • x₀) +
          ((1 - alpha T C₀ C₁ t) / (2 * alpha T C₀ C₁ t)) •
            tildeScore P₀ (tau T C₀ C₁ t) x) := by
  have ha_pos : 0 < alpha T C₀ C₁ t := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have hbar_pos : 0 < alphaBar T C₀ C₁ (t - 1) := alphaBar_pos hT hC₀ hC₁ hStep (t - 1)
  have hprod : alpha T C₀ C₁ t * alphaBar T C₀ C₁ (t - 1) = alphaBar T C₀ C₁ t := by
    rw [alpha_of_two_le T C₀ C₁ ht, div_mul_cancel₀ _ hbar_pos.ne']
  have hsq : √(alpha T C₀ C₁ t) * √(alphaBar T C₀ C₁ (t - 1)) = √(alphaBar T C₀ C₁ t) := by
    rw [← Real.sqrt_mul ha_pos.le, hprod]
  rw [yStarMid_def, tauMid_def, tau_def, sub_sub_cancel, sub_sub_cancel]
  conv_rhs =>
    rw [smul_add, smul_sub, smul_smul, ← hsq,
      show (√(alpha T C₀ C₁ t))⁻¹ * (√(alpha T C₀ C₁ t) * √(alphaBar T C₀ C₁ (t - 1))) =
        √(alphaBar T C₀ C₁ (t - 1)) by field_simp [(Real.sqrt_pos.mpr ha_pos).ne']]
  rw [smul_add]; abel

private lemma postWeight_yStarMid_exp_diff {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) {C₀ C₁ : ℝ} (hT : 2 ≤ T) (hC₀ : 0 < C₀)
    (hC₁ : 8 * C₀ + 8 ≤ C₁) (hStep : C₁ * Real.log T / T ≤ 1 / 2) {t : ℕ} (ht₁ : 2 ≤ t)
    (x x₀ : EuclideanSpace ℝ (Fin d)) :
    let a := alpha T C₀ C₁ t
    let τ := tau T C₀ C₁ t
    let τm := tauMid T C₀ C₁ t
    let q := (1 - a) / τ
    let a₁ := (2 * a * τm)⁻¹
    let v := x - √(1 - τ) • x₀
    let w := ((1 - a) / (2 * a)) • tildeScore P₀ τ x
    postWeight τm (yStarMid P₀ T C₀ C₁ t x) x₀ =
      postWeight τ x x₀ * Real.exp (-(a₁ * (q * ‖v‖ ^ 2 + 2 * ⟪v, w⟫ + ‖w‖ ^ 2))) := by
  intro a τ τm q a₁ v w
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀ hC₁ hStep t]
  have hτ_pos : 0 < τ := tau_pos hT hC₀ hC₁ hStep t
  have hτm_pos : 0 < τm := by linarith [tauMid_ge_half_tau hT hC₀ hC₁ hStep ht₁]
  have hsub : yStarMid P₀ T C₀ C₁ t x - √(1 - τm) • x₀ = (√a)⁻¹ • (v + w) :=
    postWeight_yStarMid_exponent_eq P₀ hT hC₀ hC₁ hStep ht₁ x x₀
  have hnorm_sq : ‖yStarMid P₀ T C₀ C₁ t x - √(1 - τm) • x₀‖ ^ 2 = a⁻¹ * ‖v + w‖ ^ 2 := by
    rw [hsub, norm_smul, norm_inv, Real.norm_of_nonneg (Real.sqrt_nonneg a), mul_pow, inv_pow,
      Real.sq_sqrt ha_pos.le]
  have h_a1_sub : a₁ - (2 * τ)⁻¹ = a₁ * q := by
    have hprod : a * τm = τ - (1 - a) := alpha_mul_tauMid_eq hT hC₀ hC₁ hStep ht₁
    have haτm_ne : a * τm ≠ 0 := mul_ne_zero ha_pos.ne' hτm_pos.ne'
    dsimp only [a₁, q]
    field_simp [haτm_ne, hτ_pos.ne']
    linarith [hprod]
  rw [postWeight_def, postWeight_def, ← Real.exp_add, hnorm_sq, norm_add_sq_real]
  congr 1
  have h1 : -(a⁻¹ * (‖v‖ ^ 2 + 2 * ⟪v, w⟫ + ‖w‖ ^ 2)) / (2 * τm) =
      -(a₁ * (‖v‖ ^ 2 + 2 * ⟪v, w⟫ + ‖w‖ ^ 2)) := by
    dsimp only [a₁]; field_simp [ha_pos.ne', hτm_pos.ne']
  rw [h1]
  have h2 : -‖v‖ ^ 2 / (2 * τ) = -((2 * τ)⁻¹ * ‖v‖ ^ 2) := by ring
  rw [h2]
  have h3 : (2 * τ)⁻¹ = a₁ - a₁ * q := by linarith [h_a1_sub]
  rw [h3]; ring

private lemma postWeight_yStarMid_bounds {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (hC₂ : 1 ≤ C₂) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    (x : EuclideanSpace ℝ (Fin d))
    (hx : -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T)
    (R_G : ℝ) :
    let a := alpha T C₀ C₁ t
    let τ := tau T C₀ C₁ t
    let τm := tauMid T C₀ C₁ t
    let q := (1 - a) / τ
    let K_s := √(2 * (2 * C₁ + 1) + 6) + 2 * √8
    let M_w := K_s ^ 2 * C₂ * q * d * Real.log T
    let B_G := 2 * q * R_G ^ 2 / τ + 2 * M_w
    (∀ x₀, postWeight τm (yStarMid P₀ T C₀ C₁ t x) x₀ ≤
      Real.exp M_w * postWeight τ x x₀) ∧
    (∀ x₀, ‖x - √(1 - τ) • x₀‖ ≤ R_G →
      Real.exp (-B_G) * postWeight τ x x₀ ≤ postWeight τm (yStarMid P₀ T C₀ C₁ t x) x₀) := by
  intro a τ τm q K_s M_w B_G
  have hC₀_pos : 0 < C₀ := by linarith
  have ha_pos : 0 < a := by linarith [alpha_gt_half hT hC₀_pos hC₁ hStep t]
  have ha_lt : a < 1 := alpha_lt_one hT hC₀_pos hC₁ hStep ht₂
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτ_pos : 0 < τ := hτ.1
  have hτm_ge : (1 / 2) * τ ≤ a * τm := alpha_mul_tauMid_ge_half_tau hT hC₀_pos hC₁ hStep ht₁
  have hq_pos : 0 < q := div_pos (sub_pos.mpr ha_lt) hτ_pos
  have hq_le : q ≤ 1 / 2 := by
    dsimp only [q, τ]; rw [tau_def]
    exact (one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep ht₁).trans hStep
  set a₁ : ℝ := (2 * a * τm)⁻¹
  have ha₁_pos : 0 < a₁ := inv_pos.mpr (by linarith)
  have ha₁_le : a₁ ≤ τ⁻¹ := by
    dsimp only [a₁]; rw [inv_le_inv₀ (by linarith) hτ_pos]; linarith
  set w : EuclideanSpace ℝ (Fin d) := ((1 - a) / (2 * a)) • tildeScore P₀ τ x
  have hsc := norm_tildeScore_le_of_neg_log_density P₀ hd hT (by linarith : 0 ≤ 2 * C₁ + 1) hC₂
    hτ (tau_rpow_lb hT hC₀ hC₁ hStep t) hx
  have hlog_pos : 0 < Real.log T := by linarith [log_ge_half hT]
  have hw_sq : a₁ * q⁻¹ * ‖w‖ ^ 2 ≤ M_w := by
    have h4a : 1 ≤ 4 * a ^ 2 := by have := alpha_gt_half hT hC₀_pos hC₁ hStep t; nlinarith
    have hsc_sq : ‖tildeScore P₀ τ x‖ ^ 2 ≤ K_s ^ 2 * (C₂ * d * Real.log T / τ) := by
      have h1 := pow_le_pow_left₀ (norm_nonneg _) hsc 2
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at h1
    have hwn : ‖w‖ ^ 2 = ((1 - a) ^ 2 / (4 * a ^ 2)) * ‖tildeScore P₀ τ x‖ ^ 2 := by
      dsimp only [w]
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg (by linarith) (by positivity)), mul_pow,
        div_pow]; ring
    have ha1q : a₁ * q⁻¹ * ((1 - a) ^ 2 / (4 * a ^ 2)) ≤ 1 - a := by
      have hprod : a₁ * q⁻¹ * ((1 - a) ^ 2 / (4 * a ^ 2)) ≤ τ⁻¹ * q⁻¹ * ((1 - a) ^ 2 / 1) := by
        refine mul_le_mul (mul_le_mul_of_nonneg_right ha₁_le (inv_nonneg.mpr hq_pos.le))
          (div_le_div_of_nonneg_left (sq_nonneg _) zero_lt_one h4a) (by positivity) (by positivity)
      refine hprod.trans_eq ?_
      dsimp only [q]; field_simp [hτ_pos.ne', (sub_pos.mpr ha_lt).ne']
    calc a₁ * q⁻¹ * ‖w‖ ^ 2
        = (a₁ * q⁻¹ * ((1 - a) ^ 2 / (4 * a ^ 2))) * ‖tildeScore P₀ τ x‖ ^ 2 := by rw [hwn]; ring
      _ ≤ (1 - a) * (K_s ^ 2 * (C₂ * d * Real.log T / τ)) :=
          mul_le_mul ha1q hsc_sq (sq_nonneg _) (by linarith)
      _ = M_w := by dsimp only [M_w, q]; ring
  have hw_sq2 : a₁ * ‖w‖ ^ 2 ≤ M_w := by
    have h1 : 1 ≤ q⁻¹ := (one_le_inv₀ hq_pos).mpr (by linarith)
    have : a₁ * ‖w‖ ^ 2 ≤ a₁ * q⁻¹ * ‖w‖ ^ 2 := by
      rw [mul_assoc, mul_comm q⁻¹, ← mul_assoc]
      exact le_mul_of_one_le_right (by positivity) h1
    linarith
  have hinner_amgm (v : EuclideanSpace ℝ (Fin d)) :
      |2 * ⟪v, w⟫| ≤ q * ‖v‖ ^ 2 + q⁻¹ * ‖w‖ ^ 2 := by
    have hcs : |2 * ⟪v, w⟫| ≤ 2 * (‖v‖ * ‖w‖) := by
      rw [abs_mul, abs_of_pos two_pos]
      exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v w) zero_le_two
    have hmul : 2 * (√q * ‖v‖) * ((√q)⁻¹ * ‖w‖) = 2 * (‖v‖ * ‖w‖) := by
      field_simp [(Real.sqrt_pos.mpr hq_pos).ne']
    have hq1 : (√q * ‖v‖) ^ 2 = q * ‖v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hq_pos.le]
    have hq2 : ((√q)⁻¹ * ‖w‖) ^ 2 = q⁻¹ * ‖w‖ ^ 2 := by
      rw [mul_pow, inv_pow, Real.sq_sqrt hq_pos.le]
    nlinarith [sq_nonneg (√q * ‖v‖ - (√q)⁻¹ * ‖w‖)]
  constructor
  · intro x₀
    set v := x - √(1 - τ) • x₀
    rw [postWeight_yStarMid_exp_diff P₀ hT hC₀_pos hC₁ hStep ht₁ x x₀, mul_comm]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (postWeight_pos τ x x₀).le
    have hlb : -(q * ‖v‖ ^ 2 + q⁻¹ * ‖w‖ ^ 2) ≤ 2 * ⟪v, w⟫ := (abs_le.mp (hinner_amgm v)).1
    have h1 : -q⁻¹ * ‖w‖ ^ 2 ≤ q * ‖v‖ ^ 2 + 2 * ⟪v, w⟫ + ‖w‖ ^ 2 := by
      nlinarith [sq_nonneg ‖w‖]
    have h2 := mul_le_mul_of_nonneg_left h1 ha₁_pos.le
    linarith [show a₁ * (-q⁻¹ * ‖w‖ ^ 2) = -(a₁ * q⁻¹ * ‖w‖ ^ 2) by ring]
  · intro x₀ hx₀
    set v := x - √(1 - τ) • x₀
    rw [postWeight_yStarMid_exp_diff P₀ hT hC₀_pos hC₁ hStep ht₁ x x₀,
      mul_comm (postWeight _ _ _)]
    refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (postWeight_pos τ x x₀).le
    have hub : 2 * ⟪v, w⟫ ≤ q * ‖v‖ ^ 2 + q⁻¹ * ‖w‖ ^ 2 := (abs_le.mp (hinner_amgm v)).2
    have hv_sq : ‖v‖ ^ 2 ≤ R_G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hx₀ 2
    have h1 : a₁ * (q * ‖v‖ ^ 2 + 2 * ⟪v, w⟫ + ‖w‖ ^ 2) ≤
        2 * a₁ * q * R_G ^ 2 + (a₁ * q⁻¹ * ‖w‖ ^ 2 + a₁ * ‖w‖ ^ 2) := by
      have : q * ‖v‖ ^ 2 + 2 * ⟪v, w⟫ + ‖w‖ ^ 2 ≤ 2 * q * R_G ^ 2 + q⁻¹ * ‖w‖ ^ 2 + ‖w‖ ^ 2 := by
        nlinarith
      have hmul := mul_le_mul_of_nonneg_left this ha₁_pos.le
      linarith [show a₁ * (2 * q * R_G ^ 2 + q⁻¹ * ‖w‖ ^ 2 + ‖w‖ ^ 2) =
        2 * a₁ * q * R_G ^ 2 + (a₁ * q⁻¹ * ‖w‖ ^ 2 + a₁ * ‖w‖ ^ 2) by ring]
    have h2 : 2 * a₁ * q * R_G ^ 2 ≤ 2 * q * R_G ^ 2 / τ := by
      have := mul_le_mul_of_nonneg_right ha₁_le (show 0 ≤ 2 * q * R_G ^ 2 by positivity)
      linarith [show τ⁻¹ * (2 * q * R_G ^ 2) = 2 * q * R_G ^ 2 / τ by ring,
        show a₁ * (2 * q * R_G ^ 2) = 2 * a₁ * q * R_G ^ 2 by ring]
    dsimp only [B_G]; linarith

/-- Tail bound for normalized `postWeight` `k`-th residual moments outside `R_G`. -/
theorem tail_postWeight_moment_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hStep : C₁ * Real.log T / T ≤ 1 / 2) (hC₂ : 1 ≤ C₂) {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T)
    {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T) (k : ℕ) :
    let τ := tau T C₀ C₁ t
    let R_G := √((8 * C₁ + 8 * C₂ + 200) * τ * d * Real.log T)
    let G : Set (EuclideanSpace ℝ (Fin d)) := {x₀ | ‖x - √(1 - τ) • x₀‖ ≤ R_G}
    (∫ u, postWeight τ x u ∂P₀)⁻¹ *
        ∫ x₀ in Gᶜ, postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k ∂P₀ ≤
      ((1 - alpha T C₀ C₁ t) / τ) * (2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2)) := by
  intro τ R_G G
  have hC₀_pos : 0 < C₀ := by linarith
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτ_pos : 0 < τ := hτ.1
  have hT_pos : (0 : ℝ) < T := by positivity
  have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  set Z₀ : ℝ := ∫ u, postWeight τ x u ∂P₀
  have hZ₀_pos : 0 < Z₀ := integral_postWeight_pos P₀ hτ_pos x
  have hZ₀_lb : (T : ℝ) ^ (-((C₁ + 1 / 2 + C₂) * d)) ≤ Z₀ := by
    have hden_lb : (T : ℝ) ^ (-(C₂ * d)) ≤ tildeDensity P₀ τ x := by
      rw [Real.rpow_def_of_pos hT_pos, ← Real.exp_log (tildeDensity_pos P₀ hτ x), Real.exp_le_exp]
      nlinarith
    have h2piτ : (T : ℝ) ^ (-(2 * C₁ + 1)) ≤ 2 * π * τ :=
      (tau_rpow_lb hT hC₀ hC₁ hStep t).trans
        (le_mul_of_one_le_left hτ_pos.le (by linarith [Real.pi_gt_three]))
    have hpre_lb : (T : ℝ) ^ (-((C₁ + 1 / 2) * d)) ≤ (2 * π * τ) ^ ((d : ℝ) / 2) := by
      have h1 : (T : ℝ) ^ (-((C₁ + 1 / 2) * d)) = ((T : ℝ) ^ (-(2 * C₁ + 1))) ^ ((d : ℝ) / 2) := by
        rw [← Real.rpow_mul hT_pos.le]; congr 1; ring
      rw [h1]; exact Real.rpow_le_rpow (by positivity) h2piτ (by positivity)
    have hZ_mul : Z₀ = (2 * π * τ) ^ ((d : ℝ) / 2) * tildeDensity P₀ τ x := by
      rw [tildeDensity_eq_integral_gaussian P₀ hτ x]; simp_rw [← postWeight_def]
      rw [← mul_assoc, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
        ← Real.rpow_add (by positivity : 0 < 2 * π * τ), add_neg_cancel, Real.rpow_zero, one_mul]
    rw [hZ_mul, show -((C₁ + 1 / 2 + C₂) * d) = -((C₁ + 1 / 2) * d) + -(C₂ * d) by ring,
      Real.rpow_add hT_pos]
    exact mul_le_mul hpre_lb hden_lb (by positivity) (by positivity)
  have hG_meas : MeasurableSet G := measurableSet_le (by fun_prop) measurable_const
  have hC₁_nn : 0 ≤ C₁ := by linarith
  have hRG_sq : R_G ^ 2 = (8 * C₁ + 8 * C₂ + 200) * τ * d * Real.log T :=
    Real.sq_sqrt (by positivity)
  set B_poly : ℝ := 2 ^ k * (1 + (Nat.factorial k : ℝ)) * τ ^ ((k : ℝ) / 2)
  have hpoly_le (u : ℝ) (hu : 0 ≤ u) : u ^ k * Real.exp (-u ^ 2 / (4 * τ)) ≤ B_poly := by
    set v : ℝ := u / (2 * √τ)
    have hsq : u ^ 2 / (4 * τ) = v ^ 2 := by
      simp only [v, div_pow, mul_pow, Real.sq_sqrt hτ_pos.le]; ring
    have hv_bd : v ^ k * Real.exp (-v ^ 2) ≤ 1 + (Nat.factorial k : ℝ) := by
      rcases le_total v 1 with hv1 | hv1
      · have h1 : v ^ k * Real.exp (-v ^ 2) ≤ 1 * 1 := mul_le_mul
          (pow_le_one₀ (div_nonneg hu (by positivity)) hv1)
          (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg v))) (Real.exp_pos _).le zero_le_one
        linarith [Nat.cast_nonneg (α := ℝ) k.factorial]
      · have h1 : v ^ k ≤ (v ^ 2) ^ k := by
          rw [← pow_mul]; exact pow_le_pow_right₀ hv1 (by omega)
        have h2 := Real.pow_div_factorial_le_exp (v ^ 2) (sq_nonneg v) k
        rw [div_le_iff₀ (Nat.cast_pos.mpr k.factorial_pos)] at h2
        have h3 : (v ^ 2) ^ k * Real.exp (-v ^ 2) ≤ (Nat.factorial k : ℝ) := by
          rw [Real.exp_neg, mul_inv_le_iff₀ (Real.exp_pos _)]; linarith
        exact ((mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le).trans h3).trans
          (le_add_of_nonneg_left zero_le_one)
    have hpow : (2 * √τ) ^ k = 2 ^ k * τ ^ ((k : ℝ) / 2) := by
      rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast (τ ^ (1 / 2 : ℝ)),
        ← Real.rpow_mul hτ_pos.le]; congr 2; ring
    have hu_eq : u = 2 * √τ * v := by simp only [v]; field_simp [(Real.sqrt_pos.mpr hτ_pos).ne']
    calc u ^ k * Real.exp (-u ^ 2 / (4 * τ))
        = (2 * √τ * v) ^ k * Real.exp (-v ^ 2) := by rw [neg_div, hsq]; nth_rw 1 [hu_eq]
      _ = (2 * √τ) ^ k * (v ^ k * Real.exp (-v ^ 2)) := by rw [mul_pow]; ring
      _ ≤ (2 * √τ) ^ k * (1 + (Nat.factorial k : ℝ)) :=
          mul_le_mul_of_nonneg_left hv_bd (by positivity)
      _ = B_poly := by dsimp only [B_poly]; rw [hpow]; ring
  have hpt : ∀ x₀ ∈ Gᶜ,
      postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k ≤
        Z₀ * ((1 - alpha T C₀ C₁ t) / τ) * B_poly := fun x₀ hx₀ ↦ by
    set u := ‖x - √(1 - τ) • x₀‖
    have hu_gt : R_G < u := not_le.mp hx₀
    have hu2 : R_G ^ 2 < u ^ 2 := pow_lt_pow_left₀ hu_gt (Real.sqrt_nonneg _) (by norm_num)
    have harg : -u ^ 2 / (4 * τ) ≤ -((2 * C₁ + 2 * C₂ + 50) * d * Real.log T) := by
      have hR_div : R_G ^ 2 / (4 * τ) = (2 * C₁ + 2 * C₂ + 50) * d * Real.log T := by
        rw [hRG_sq]; field_simp [hτ_pos.ne']; ring
      rw [neg_div, neg_le_neg_iff, ← hR_div]
      exact div_le_div_of_nonneg_right hu2.le (by positivity)
    have hexp_le : Real.exp (-u ^ 2 / (4 * τ)) ≤ Z₀ * (T : ℝ)⁻¹ := by
      have h1 : Real.exp (-u ^ 2 / (4 * τ)) ≤ (T : ℝ) ^ (-((2 * C₁ + 2 * C₂ + 50) * d)) := by
        refine (Real.exp_le_exp.mpr harg).trans_eq ?_
        rw [Real.rpow_def_of_pos hT_pos]; congr 1; ring
      have h2 : (T : ℝ) ^ (-((2 * C₁ + 2 * C₂ + 50) * d)) ≤
          (T : ℝ) ^ (-((C₁ + 1 / 2 + C₂) * d)) * (T : ℝ)⁻¹ := by
        rw [← Real.rpow_neg_one, ← Real.rpow_add hT_pos]
        exact Real.rpow_le_rpow_of_exponent_le hT_ge1 (by nlinarith)
      exact h1.trans (h2.trans (mul_le_mul_of_nonneg_right hZ₀_lb (by positivity)))
    have hsplit : postWeight τ x x₀ =
        Real.exp (-u ^ 2 / (4 * τ)) * Real.exp (-u ^ 2 / (4 * τ)) := by
      rw [postWeight_def, ← Real.exp_add]; congr 1; ring
    have hq_lb := one_sub_alpha_div_tau_ge_inv_T hT hC₀ hC₁ hStep ht₁ ht₂
    calc postWeight τ x x₀ * u ^ k
        = Real.exp (-u ^ 2 / (4 * τ)) * (u ^ k * Real.exp (-u ^ 2 / (4 * τ))) := by
          rw [hsplit]; ring
      _ ≤ (Z₀ * (T : ℝ)⁻¹) * B_poly :=
          mul_le_mul hexp_le (hpoly_le u (norm_nonneg _)) (by positivity) (by positivity)
      _ ≤ Z₀ * ((1 - alpha T C₀ C₁ t) / τ) * B_poly := by
          rw [mul_assoc, mul_assoc]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hq_lb (by positivity)) hZ₀_pos.le
  have hint_f : Integrable (fun x₀ ↦ postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k) P₀ :=
    Integrable.of_bound
      ((continuous_postWeight_snd τ x).mul (by fun_prop)).aestronglyMeasurable
      (1 + (Nat.factorial k : ℝ) * (2 * τ) ^ k) (ae_of_all _ fun x₀ ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (postWeight_pos τ x x₀).le (by positivity)),
          postWeight_def, mul_comm]
        exact norm_pow_mul_exp_neg_sq_le hτ_pos k _)
  have hq_nn : 0 ≤ (1 - alpha T C₀ C₁ t) / τ :=
    div_nonneg (sub_nonneg.mpr (alpha_le_one hT hC₀_pos hC₁ hStep t)) hτ_pos.le
  have hmono : ∫ x₀ in Gᶜ, postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k ∂P₀ ≤
      Z₀ * ((1 - alpha T C₀ C₁ t) / τ) * B_poly := by
    refine (setIntegral_mono_on hint_f.integrableOn (integrable_const _).integrableOn
      hG_meas.compl hpt).trans ?_
    rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (by positivity)
      ((measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ)
  calc Z₀⁻¹ * ∫ x₀ in Gᶜ, postWeight τ x x₀ * ‖x - √(1 - τ) • x₀‖ ^ k ∂P₀
      ≤ Z₀⁻¹ * (Z₀ * ((1 - alpha T C₀ C₁ t) / τ) * B_poly) :=
        mul_le_mul_of_nonneg_left hmono (inv_nonneg.mpr hZ₀_pos.le)
    _ = ((1 - alpha T C₀ C₁ t) / τ) * B_poly := by field_simp [hZ₀_pos.ne']

/-- Pointwise comparison of `postWeight` between `(tauMid t, yStarMid x)` and `(tau t, x)`. -/
theorem abs_postWeight_yStarMid_sub_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hC₂ : 1 ≤ C₂)
    (hSmall : C₁ * d * Real.log T ^ 2 / T ≤ (4 * compConst C₁ C₂)⁻¹)
    {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T) :
    let τ := tau T C₀ C₁ t
    let τm := tauMid T C₀ C₁ t
    let y := yStarMid P₀ T C₀ C₁ t x
    let q := (1 - alpha T C₀ C₁ t) / τ
    let ε := compConst C₁ C₂ * q * d * Real.log T
    let R_G := √((8 * C₁ + 8 * C₂ + 200) * τ * d * Real.log T)
    let G : Set (EuclideanSpace ℝ (Fin d)) := {x₀ | ‖x - √(1 - τ) • x₀‖ ≤ R_G}
    ε ≤ 1 / 2 ∧
    (∀ x₀ ∈ G, |postWeight τm y x₀ - postWeight τ x x₀| ≤ 2 * ε * postWeight τ x x₀) ∧
    (∀ x₀, |postWeight τm y x₀ - postWeight τ x x₀| ≤ 2 * postWeight τ x x₀) := by
  intro τ τm y q ε R_G G
  have hC₀_pos : 0 < C₀ := by linarith
  have hcc_pos := compConst_pos (by linarith : 0 ≤ C₁) (by linarith : 0 ≤ C₂)
  have hStep := step_le_of_small hd hT (by linarith) (by linarith) le_rfl hSmall
  have hτ_pos : 0 < τ := tau_pos hT hC₀_pos hC₁ hStep t
  have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
  have hq_le : q ≤ C₁ * Real.log T / T := by
    dsimp only [q, τ]; rw [tau_def]
    exact one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep ht₁
  have hε_le : ε ≤ 1 / 2 := by
    have hqd : q * d * Real.log T ≤ C₁ * d * Real.log T ^ 2 / T := by
      have h1 := mul_le_mul_of_nonneg_right hq_le (show 0 ≤ (d : ℝ) * Real.log T by positivity)
      linarith [show C₁ * Real.log T / T * (d * Real.log T) =
        C₁ * d * Real.log T ^ 2 / T by ring, show q * (d * Real.log T) = q * d * Real.log T by ring]
    calc ε = compConst C₁ C₂ * (q * d * Real.log T) := by dsimp only [ε]; ring
      _ ≤ compConst C₁ C₂ * (4 * compConst C₁ C₂)⁻¹ :=
          mul_le_mul_of_nonneg_left (hqd.trans hSmall) hcc_pos.le
      _ = 1 / 4 := by field_simp [hcc_pos.ne']
      _ ≤ 1 / 2 := by norm_num
  have hbd := postWeight_yStarMid_bounds P₀ hd hT hC₀ hC₁ hStep hC₂ ht₁ ht₂ x hx R_G
  set K_s := √(2 * (2 * C₁ + 1) + 6) + 2 * √8
  set M_w := K_s ^ 2 * C₂ * q * d * Real.log T
  have hC₁_nn : 0 ≤ C₁ := by linarith
  have hRG_sq : R_G ^ 2 = (8 * C₁ + 8 * C₂ + 200) * τ * d * Real.log T :=
    Real.sq_sqrt (by positivity)
  have hBG_eq : 2 * q * R_G ^ 2 / τ + 2 * M_w = ε := by
    rw [hRG_sq, show ε = compConst C₁ C₂ * q * d * Real.log T by rfl, compConst_def]
    dsimp only [M_w, K_s]; field_simp [hτ_pos.ne']
  have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr (alpha_le_one hT hC₀_pos hC₁ hStep t)) hτ_pos.le
  have hε_nn : 0 ≤ ε := by dsimp only [ε]; positivity
  have hMw_le : M_w ≤ ε := by
    rw [← hBG_eq]; have : 0 ≤ M_w := by dsimp only [M_w]; positivity
    linarith [show 0 ≤ 2 * q * R_G ^ 2 / τ by positivity]
  refine ⟨hε_le, fun x₀ hx₀ ↦ ?_, fun x₀ ↦ ?_⟩
  · have hup := (hbd.1 x₀).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hMw_le)
      (postWeight_pos τ x x₀).le)
    have hlo : Real.exp (-ε) * postWeight τ x x₀ ≤ postWeight τm y x₀ := by
      rw [← hBG_eq]; exact hbd.2 x₀ hx₀
    have hw0 := postWeight_pos τ x x₀
    rw [abs_le]
    exact ⟨by have h1 := one_sub_exp_neg_le ε; nlinarith,
      by have h2 := exp_sub_one_le_two_mul hε_nn hε_le; nlinarith⟩
  · have hup := (hbd.1 x₀).trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hMw_le)
      (postWeight_pos τ x x₀).le)
    have hexp2 : Real.exp ε ≤ 2 := by linarith [exp_sub_one_le_two_mul hε_nn hε_le]
    have hw0 := postWeight_pos τ x x₀
    have hw1 := postWeight_pos τm y x₀
    rw [abs_le]; constructor <;> nlinarith

/-- Partition-function comparison between `(tauMid t, yStarMid x)` and `(tau t, x)`. -/
theorem abs_integral_postWeight_yStarMid_sub_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hC₂ : 1 ≤ C₂)
    (hSmall : C₁ * d * Real.log T ^ 2 / T ≤ (16 * compConst C₁ C₂)⁻¹)
    {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T) :
    let τ := tau T C₀ C₁ t
    let τm := tauMid T C₀ C₁ t
    let y := yStarMid P₀ T C₀ C₁ t x
    let Z₀ := ∫ u, postWeight τ x u ∂P₀
    let Z₁ := ∫ u, postWeight τm y u ∂P₀
    |Z₁ - Z₀| ≤ 4 * compConst C₁ C₂ * ((1 - alpha T C₀ C₁ t) / τ) * d * Real.log T * Z₀ ∧
    (1 / 2) * Z₀ ≤ Z₁ := by
  intro τ τm y Z₀ Z₁
  have hC₀_pos : 0 < C₀ := by linarith
  have hcc_pos := compConst_pos (by linarith : 0 ≤ C₁) (by linarith : 0 ≤ C₂)
  have hcc_ge := compConst_ge_400 (by linarith : 0 ≤ C₁) (by linarith : 0 ≤ C₂)
  have hSmall4 : C₁ * d * Real.log T ^ 2 / T ≤ (4 * compConst C₁ C₂)⁻¹ :=
    hSmall.trans (by rw [inv_le_inv₀ (by positivity) (by positivity)]; linarith)
  have hStep := step_le_of_small hd hT (by linarith) (by linarith) (by norm_num) hSmall
  have hτ_pos : 0 < τ := tau_pos hT hC₀_pos hC₁ hStep t
  have hτm_pos : 0 < τm := by linarith [tauMid_ge_half_tau hT hC₀_pos hC₁ hStep ht₁]
  have hZ₀_pos : 0 < Z₀ := integral_postWeight_pos P₀ hτ_pos x
  have hpw := abs_postWeight_yStarMid_sub_le P₀ hd hT hC₀ hC₁ hC₂ hSmall4 ht₁ ht₂ hx
  set q := (1 - alpha T C₀ C₁ t) / τ
  set ε := compConst C₁ C₂ * q * d * Real.log T
  set R_G := √((8 * C₁ + 8 * C₂ + 200) * τ * d * Real.log T)
  set G : Set (EuclideanSpace ℝ (Fin d)) := {x₀ | ‖x - √(1 - τ) • x₀‖ ≤ R_G}
  have hG_meas : MeasurableSet G := measurableSet_le (by fun_prop) measurable_const
  have hint_w0 := integrable_postWeight P₀ hτ_pos x
  have hint_w1 := integrable_postWeight P₀ hτm_pos y
  have hdiff_int : Integrable (fun u ↦ |postWeight τm y u - postWeight τ x u|) P₀ :=
    (hint_w1.sub hint_w0).abs
  have hq_nn : 0 ≤ q := div_nonneg (sub_nonneg.mpr (alpha_le_one hT hC₀_pos hC₁ hStep t)) hτ_pos.le
  have hG_bd : ∫ u in G, |postWeight τm y u - postWeight τ x u| ∂P₀ ≤ 2 * ε * Z₀ := by
    calc ∫ u in G, |postWeight τm y u - postWeight τ x u| ∂P₀
        ≤ ∫ u in G, 2 * ε * postWeight τ x u ∂P₀ :=
          setIntegral_mono_on hdiff_int.integrableOn (hint_w0.const_mul (2 * ε)).integrableOn
            hG_meas fun u hu ↦ hpw.2.1 u hu
      _ ≤ ∫ u, 2 * ε * postWeight τ x u ∂P₀ :=
          setIntegral_le_integral (hint_w0.const_mul (2 * ε)) (ae_of_all _ fun u ↦
            mul_nonneg (by positivity) (postWeight_pos τ x u).le)
      _ = 2 * ε * Z₀ := integral_const_mul _ _
  have hGc_bd : ∫ u in Gᶜ, |postWeight τm y u - postWeight τ x u| ∂P₀ ≤ 4 * q * Z₀ := by
    have htail := tail_postWeight_moment_le P₀ hd hT hC₀ hC₁ hStep hC₂ ht₁ ht₂ hx 0
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, Nat.cast_zero, zero_div,
      Real.rpow_zero] at htail
    have htail_mul : ∫ x₀ in Gᶜ, postWeight τ x x₀ ∂P₀ ≤ 2 * q * Z₀ := by
      have h1 := mul_le_mul_of_nonneg_left htail hZ₀_pos.le
      rw [← mul_assoc, mul_inv_cancel₀ hZ₀_pos.ne', one_mul] at h1
      linarith
    calc ∫ u in Gᶜ, |postWeight τm y u - postWeight τ x u| ∂P₀
        ≤ ∫ u in Gᶜ, 2 * postWeight τ x u ∂P₀ :=
          setIntegral_mono_on hdiff_int.integrableOn (hint_w0.const_mul 2).integrableOn
            hG_meas.compl fun u _ ↦ hpw.2.2 u
      _ = 2 * ∫ u in Gᶜ, postWeight τ x u ∂P₀ := integral_const_mul _ _
      _ ≤ 4 * q * Z₀ := by linarith
  have h4q_le : 4 * q ≤ 2 * ε := by
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog : 1 / 2 ≤ Real.log T := log_ge_half hT
    have h1 : (4 : ℝ) ≤ 2 * compConst C₁ C₂ * d * Real.log T := by
      have h2 : 400 * 1 * (1 / 2 : ℝ) ≤ compConst C₁ C₂ * d * Real.log T :=
        mul_le_mul (mul_le_mul hcc_ge hd1 zero_le_one hcc_pos.le) hlog (by norm_num) (by positivity)
      linarith
    calc 4 * q ≤ (2 * compConst C₁ C₂ * d * Real.log T) * q :=
          mul_le_mul_of_nonneg_right h1 hq_nn
      _ = 2 * ε := by dsimp only [ε]; ring
  have hZ_diff : |Z₁ - Z₀| ≤ 4 * ε * Z₀ := by
    have h1 : |Z₁ - Z₀| ≤ ∫ u, |postWeight τm y u - postWeight τ x u| ∂P₀ := by
      dsimp only [Z₁, Z₀]; rw [← integral_sub hint_w1 hint_w0]
      exact abs_integral_le_integral_abs
    rw [← integral_add_compl hG_meas hdiff_int] at h1
    nlinarith
  have h4ε_le : 4 * ε ≤ 1 / 2 := by
    have hq_le : q ≤ C₁ * Real.log T / T := by
      dsimp only [q, τ]; rw [tau_def]
      exact one_sub_alpha_div_one_sub_alphaBar_le hT hC₀_pos hC₁ hStep ht₁
    have hqd : q * d * Real.log T ≤ C₁ * d * Real.log T ^ 2 / T := by
      have h1 := mul_le_mul_of_nonneg_right hq_le (show 0 ≤ (d : ℝ) * Real.log T by positivity)
      linarith [show C₁ * Real.log T / T * (d * Real.log T) =
        C₁ * d * Real.log T ^ 2 / T by ring, show q * (d * Real.log T) = q * d * Real.log T by ring]
    calc 4 * ε = 4 * compConst C₁ C₂ * (q * d * Real.log T) := by dsimp only [ε]; ring
      _ ≤ 4 * compConst C₁ C₂ * (16 * compConst C₁ C₂)⁻¹ :=
          mul_le_mul_of_nonneg_left (hqd.trans hSmall) (by positivity)
      _ = 1 / 4 := by field_simp [hcc_pos.ne']; ring
      _ ≤ 1 / 2 := by norm_num
  refine ⟨by simpa [ε, mul_assoc] using hZ_diff, ?_⟩
  have hlo := (abs_le.mp hZ_diff).1
  nlinarith

/-- Density lower bound at the noiseless intermediate point `yStarMid` (`eq:Y-star-12-pdf`):
`-log p̃_{τ_t^{mid}}(Y_t^{\star,mid}) ≤ 2 C₂ d log T` whenever `-log p̃_{τ_t}(x) ≤ C₂ d log T`. -/
theorem neg_log_tildeDensity_yStarMid_le {d T : ℕ}
    (P₀ : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P₀]
    {C₀ C₁ C₂ : ℝ} (hd : 1 ≤ d) (hT : 2 ≤ T) (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁)
    (hC₂ : 1 ≤ C₂)
    (hSmall : C₁ * d * Real.log T ^ 2 / T ≤ (16 * compConst C₁ C₂)⁻¹)
    {t : ℕ} (ht₁ : 2 ≤ t) (ht₂ : t ≤ T) {x : EuclideanSpace ℝ (Fin d)}
    (hx : -Real.log (tildeDensity P₀ (tau T C₀ C₁ t) x) ≤ C₂ * d * Real.log T) :
    -Real.log (tildeDensity P₀ (tauMid T C₀ C₁ t) (yStarMid P₀ T C₀ C₁ t x)) ≤
      2 * C₂ * d * Real.log T := by
  have hC₀_pos : 0 < C₀ := by linarith
  have hStep := step_le_of_small hd hT (by linarith) (by linarith) (by norm_num) hSmall
  set τ := tau T C₀ C₁ t; set τm := tauMid T C₀ C₁ t; set y := yStarMid P₀ T C₀ C₁ t x
  have hτ : τ ∈ Set.Ioo 0 1 := ⟨tau_pos hT hC₀_pos hC₁ hStep t, tau_lt_one hT hC₀_pos hC₁ hStep t⟩
  have hτm_lt : τm < τ := tauMid_lt_tau hT hC₀_pos hC₁ hStep ht₁ ht₂
  have hτm_pos : 0 < τm := by linarith [tauMid_ge_half_tau hT hC₀_pos hC₁ hStep ht₁]
  have hτm : τm ∈ Set.Ioo 0 1 := ⟨hτm_pos, hτm_lt.trans hτ.2⟩
  have hZ := (abs_integral_postWeight_yStarMid_sub_le P₀ hd hT hC₀ hC₁ hC₂ hSmall ht₁ ht₂ hx).2
  have hpre : (2 * π * τ) ^ (-(d : ℝ) / 2) ≤ (2 * π * τm) ^ (-(d : ℝ) / 2) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [Real.pi_gt_three])
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg d)) zero_le_two)
  have hdens_ge : (1 / 2) * tildeDensity P₀ τ x ≤ tildeDensity P₀ τm y := by
    rw [tildeDensity_eq_integral_gaussian P₀ hτ x, tildeDensity_eq_integral_gaussian P₀ hτm y]
    simp_rw [← postWeight_def]
    calc (1 / 2) * ((2 * π * τ) ^ (-(d : ℝ) / 2) * ∫ u, postWeight τ x u ∂P₀)
        = (2 * π * τ) ^ (-(d : ℝ) / 2) * ((1 / 2) * ∫ u, postWeight τ x u ∂P₀) := by ring
      _ ≤ (2 * π * τm) ^ (-(d : ℝ) / 2) * ∫ u, postWeight τm y u ∂P₀ :=
          mul_le_mul hpre hZ (mul_nonneg (by norm_num)
            (integral_nonneg fun _ ↦ (postWeight_pos _ _ _).le)) (by positivity)
  have hlog_ge : Real.log ((1 / 2) * tildeDensity P₀ τ x) ≤ Real.log (tildeDensity P₀ τm y) :=
    Real.log_le_log (mul_pos (by norm_num) (tildeDensity_pos P₀ hτ x)) hdens_ge
  rw [Real.log_mul (by norm_num) (tildeDensity_pos P₀ hτ x).ne', one_div, Real.log_inv] at hlog_ge
  have hlog2_le : Real.log 2 ≤ C₂ * d * Real.log T := by
    have h1 : Real.log 2 ≤ Real.log T := Real.log_le_log (by norm_num) (by exact_mod_cast hT)
    have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
    have hlog_nn : 0 ≤ Real.log T := (log_ge_half hT).trans' (by norm_num)
    nlinarith [mul_le_mul hC₂ hd1 zero_le_one (by linarith)]
  linarith

end PosteriorComparison

end

end Papers.arxiv_2410_23285
