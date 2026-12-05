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
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2410_23285.DiscretizationMap

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.L2
import Papers.arxiv_2410_23285.JacobianDensityRatio
import Papers.arxiv_2410_23285.ProbabilityFlowODE
import Papers.arxiv_2410_23285.ScoreFlowCalc

/-!
# Sharpness of the `(1 - α_t)⁴` Exponent in `eq:psi-Y-star-dist` (`lem:outlier`)

Formalizes the sharpness lower bound for the `(1 - α_t)⁴` exponent in Lemma `lem:outlier`
(`eq:psi-Y-star-dist`, `analysis.tex:219`) in `arXiv:2410.23285v3` under standard Lean axioms:

* `sharpness_psi_Y_star_dist`: on the standard Gaussian `P₀ = N(0, 1)` in dimension `d = 1`,
  the `(1 - α_t)⁴` exponent in `eq:psi-Y-star-dist` (`analysis.tex:219`) is sharp and cannot be
  improved to `(1 - α_t)⁶` uniformly as `T → ∞` (unlike `‖Φ_t(X_t) - Y_{t-1}^⋆‖²` in
  `eq:psi-Y-star-dist-strong`, `proof-lemma-disc.tex:82`), violating any bound of the form
  `C * (1 - α_t)⁶ * (1 - ᾱ_t)⁻⁵` for every `C > 0` and every smallness threshold `c_small > 0`.
-/

public section

namespace Papers.arxiv_2410_23285

noncomputable section

open scoped ENNReal NNReal RealInnerProductSpace Topology
open MeasureTheory ProbabilityTheory Real

/-! ### Exact Gaussian formulas and sharpness of the `(1 - α_t)⁴` exponent -/

section Sharpness

private lemma heatConv_stdGaussian {d : ℕ} {s : ℝ} (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin d)) :
    heatConv (stdGaussian (EuclideanSpace ℝ (Fin d))) s y =
      TauCeti.heatKernel (s + 1 / 2) y := by
  have hdens : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      volume.withDensity (fun x ↦ ENNReal.ofReal (TauCeti.heatKernel (1 / 2) x)) := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    refine withDensity_congr_ae (.of_forall fun x ↦ congrArg ENNReal.ofReal ?_)
    rw [TauCeti.heatKernel_apply, finrank_euclideanSpace_fin, Fintype.card_fin]
    congr 2 <;> ring
  rw [heatConv_def, hdens,
    integral_withDensity_eq_integral_toReal_smul
      (f := fun x ↦ ENNReal.ofReal (TauCeti.heatKernel (1 / 2) x))
      (ENNReal.measurable_ofReal.comp
        (TauCeti.contDiff_heatKernel (k := 0) (1 / 2)).continuous.measurable)
      (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hconv := congrFun (TauCeti.heatKernel_convolution_heatKernel
    (E := EuclideanSpace ℝ (Fin d)) (by norm_num : (0 : ℝ) < 1 / 2) hs) y
  rw [add_comm (1 / 2 : ℝ) s] at hconv
  rw [← hconv, convolution_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x₀ ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (TauCeti.heatKernel_pos (by norm_num) x₀).le, smul_eq_mul,
    ContinuousLinearMap.lsmul_apply, smul_eq_mul]

private lemma tildeDensity_stdGaussian {d : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    tildeDensity (stdGaussian (EuclideanSpace ℝ (Fin d))) τ x =
      (2 * π) ^ (-(d : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2) := by
  have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr h1τ
  have ht : heatTime τ + 1 / 2 = (2 * (1 - τ))⁻¹ := by
    rw [heatTime_def]; field_simp [h1τ.ne']; ring
  rw [tildeDensity_def, heatConv_stdGaussian (heatTime_pos hτ), ht, TauCeti.heatKernel_apply,
    finrank_euclideanSpace_fin, norm_smul, norm_inv, Real.norm_of_nonneg hs1τ.le, mul_pow, inv_pow,
    Real.sq_sqrt h1τ.le, ← mul_assoc]
  congr 1
  · rw [show 4 * π * (2 * (1 - τ))⁻¹ = (2 * π) / (1 - τ) by field_simp [h1τ.ne']; ring,
      Real.div_rpow (by positivity) h1τ.le, mul_div_cancel₀ _ (Real.rpow_pos_of_pos h1τ _).ne']
  · congr 1; field_simp [h1τ.ne']; ring

private lemma tildeLaw_stdGaussian {d : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1) :
    tildeLaw (stdGaussian (EuclideanSpace ℝ (Fin d))) τ =
      stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [tildeLaw_eq_withDensity _ hτ]
  nth_rw 2 [TauCeti.Probability.stdGaussian_eq_withDensity]
  refine withDensity_congr_ae (.of_forall fun x ↦ congrArg ENNReal.ofReal ?_)
  rw [tildeDensity_stdGaussian hτ x, Fintype.card_fin]

private lemma tildeScore_stdGaussian {d : ℕ} {τ : ℝ} (hτ : τ ∈ Set.Ioo 0 1)
    (x : EuclideanSpace ℝ (Fin d)) :
    tildeScore (stdGaussian (EuclideanSpace ℝ (Fin d))) τ x = -x := by
  have hlog : (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.log (tildeDensity (stdGaussian (EuclideanSpace ℝ (Fin d))) τ y)) =
      fun y ↦ -(d : ℝ) / 2 * Real.log (2 * π) - (1 / 2 : ℝ) * inner ℝ y y := by
    funext y
    rw [tildeDensity_stdGaussian hτ y,
      Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne',
      Real.log_rpow (by positivity), Real.log_exp, real_inner_self_eq_norm_sq]
    ring
  have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ inner ℝ y y)
      ((2 : ℝ) • innerSL ℝ x) x :=
    (HasFDerivAt.inner ℝ (hasFDerivAt_id x) (hasFDerivAt_id x)).congr_fderiv
      (by ext v; simp [two_smul, real_inner_comm])
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      -(d : ℝ) / 2 * Real.log (2 * π) - (1 / 2 : ℝ) * inner ℝ y y)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) (-x)) x :=
    ((hasFDerivAt_const (-(d : ℝ) / 2 * Real.log (2 * π)) x).sub
      (hinner.const_mul (1 / 2 : ℝ))).congr_fderiv
      (by ext v; simp [InnerProductSpace.toDual_apply_apply])
  rw [tildeScore_def, hlog, hd.fderiv, LinearIsometryEquiv.symm_apply_apply]

private lemma gradLogHeatConv_stdGaussian {d : ℕ} {s : ℝ} (hs : 0 < s)
    (y : EuclideanSpace ℝ (Fin d)) :
    gradLogHeatConv (stdGaussian (EuclideanSpace ℝ (Fin d))) s y = -(1 + 2 * s)⁻¹ • y := by
  set τ : ℝ := 2 * s / (1 + 2 * s)
  have hτ : τ ∈ Set.Ioo 0 1 :=
    ⟨div_pos (by positivity) (by positivity), by rw [div_lt_one (by positivity)]; linarith⟩
  have h1τ : 1 - τ = (1 + 2 * s)⁻¹ := by dsimp only [τ]; field_simp; ring
  have hs1τ : 0 < √(1 - τ) := Real.sqrt_pos.mpr (sub_pos.mpr hτ.2)
  have hheat : heatTime τ = s := by rw [heatTime_def, h1τ]; dsimp only [τ]; field_simp
  have h := tildeScore_eq_gradLogHeatConv (stdGaussian (EuclideanSpace ℝ (Fin d))) hτ
    (√(1 - τ) • y)
  rw [smul_smul, inv_mul_cancel₀ hs1τ.ne', one_smul, hheat, tildeScore_stdGaussian hτ] at h
  have h' := congrArg (fun v ↦ √(1 - τ) • v) h
  rw [smul_smul, mul_inv_cancel₀ hs1τ.ne', one_smul, smul_neg, smul_smul,
    Real.mul_self_sqrt (sub_pos.mpr hτ.2).le, h1τ] at h'
  rw [← h', neg_smul]

private lemma probFlowHeat_stdGaussian {d : ℕ} {s₀ s : ℝ} (hs₀ : 0 < s₀) (hs : 0 < s)
    (y₀ : EuclideanSpace ℝ (Fin d)) :
    probFlowHeat (stdGaussian (EuclideanSpace ℝ (Fin d))) s₀ s y₀ =
      (√(1 + 2 * s) / √(1 + 2 * s₀)) • y₀ := by
  set a := min s₀ s / 2; set b := max s₀ s + 1
  have ha : 0 < a := half_pos (lt_min hs₀ hs)
  have hs₀_m : s₀ ∈ Set.Icc a b :=
    ⟨(half_lt_self (lt_min hs₀ hs)).le.trans (min_le_left _ _),
      (le_max_left _ _).trans (by linarith)⟩
  have hs_m : s ∈ Set.Icc a b :=
    ⟨(half_lt_self (lt_min hs₀ hs)).le.trans (min_le_right _ _),
      (le_max_right _ _).trans (by linarith)⟩
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ (√(1 + 2 * t) / √(1 + 2 * s₀)) • y₀
  have hγ_cont : ContinuousOn γ (Set.Icc a b) :=
    (((Real.continuous_sqrt.comp (continuous_const.add
      (continuous_const.mul continuous_id))).div_const _).smul continuous_const).continuousOn
  have hγ_init : γ s₀ = y₀ := by
    simp [γ, div_self (Real.sqrt_pos.mpr (by linarith : 0 < 1 + 2 * s₀)).ne']
  have hγ_deriv : ∀ t ∈ Set.Ioo a b,
      HasDerivAt γ (-gradLogHeatConv (stdGaussian (EuclideanSpace ℝ (Fin d))) t (γ t)) t := by
    intro t ht; have ht0 : 0 < t := lt_trans ha ht.1; have h12t : 0 < 1 + 2 * t := by linarith
    rw [gradLogHeatConv_stdGaussian ht0, neg_smul, neg_neg]
    have hlin : HasDerivAt (fun r : ℝ ↦ 1 + 2 * r) 2 t := by
      simpa using ((hasDerivAt_id t).const_mul 2).const_add (1 : ℝ)
    refine (((hlin.sqrt h12t.ne').div_const (√(1 + 2 * s₀))).smul_const y₀).congr_deriv ?_
    simp only [γ, smul_smul]; congr 1
    have hsq := Real.mul_self_sqrt h12t.le
    field_simp [(Real.sqrt_pos.mpr (by linarith : 0 < 1 + 2 * s₀)).ne',
      (Real.sqrt_pos.mpr h12t).ne', h12t.ne']
    linarith
  exact (eq_probFlowHeat_of_hasDerivAt _ ha hs₀_m hγ_cont hγ_init hγ_deriv hs_m).symm

private lemma probFlow_stdGaussian {d : ℕ} {τ₀ τ : ℝ} (hτ₀ : τ₀ ∈ Set.Ioo 0 1)
    (hτ : τ ∈ Set.Ioo 0 1) (x : EuclideanSpace ℝ (Fin d)) :
    probFlow (stdGaussian (EuclideanSpace ℝ (Fin d))) τ₀ τ x = x := by
  have h1τ₀ : 0 < 1 - τ₀ := sub_pos.mpr hτ₀.2; have h1τ : 0 < 1 - τ := sub_pos.mpr hτ.2
  have h12 : ∀ r ∈ Set.Ioo (0 : ℝ) 1, 1 + 2 * heatTime r = (1 - r)⁻¹ := fun r hr ↦ by
    rw [heatTime_def]; field_simp [(sub_pos.mpr hr.2).ne']; ring
  rw [probFlow_def, probFlowHeat_stdGaussian (heatTime_pos hτ₀) (heatTime_pos hτ),
    h12 τ hτ, h12 τ₀ hτ₀, Real.sqrt_inv, Real.sqrt_inv, smul_smul, smul_smul]
  have hs : √(1 - τ) * ((√(1 - τ))⁻¹ / (√(1 - τ₀))⁻¹) * (√(1 - τ₀))⁻¹ = 1 := by
    field_simp [(Real.sqrt_pos.mpr h1τ).ne', (Real.sqrt_pos.mpr h1τ₀).ne']
  rw [hs, one_smul]

private lemma inv_sqrt_one_add_two_mul_le {h : ℝ} (hh0 : 0 < h) (hh8 : h ≤ 1 / 8) :
    (√(1 + 2 * h))⁻¹ ≤ 1 - h + (3 / 2 : ℝ) * h ^ 2 - 2 * h ^ 3 := by
  set p := 1 - h + (3 / 2 : ℝ) * h ^ 2 - 2 * h ^ 3
  have hp_pos : 0 < p := by dsimp only [p]; nlinarith [sq_nonneg h]
  have h12 : 0 < 1 + 2 * h := by linarith
  rw [inv_le_iff_one_le_mul₀ (Real.sqrt_pos.mpr h12)]
  have hsq : 1 ≤ (1 + 2 * h) * p ^ 2 := by
    have hid : (1 + 2 * h) * p ^ 2 - 1 =
        h ^ 3 * (1 - (31 / 4 : ℝ) * h + (13 / 2 : ℝ) * h ^ 2 - 8 * h ^ 3 + 8 * h ^ 4) := by
      dsimp only [p]; ring
    have hpoly : 0 ≤ 1 - (31 / 4 : ℝ) * h + (13 / 2 : ℝ) * h ^ 2 - 8 * h ^ 3 + 8 * h ^ 4 := by
      have h2 : 0 ≤ h ^ 2 * ((13 / 2 : ℝ) - 8 * h) := mul_nonneg (sq_nonneg h) (by linarith)
      have h3 : 0 ≤ 8 * h ^ 4 := by positivity
      linarith
    linarith [mul_nonneg (pow_nonneg hh0.le 3) hpoly]
  have hsq_p : (√(1 + 2 * h) * p) ^ 2 = (1 + 2 * h) * p ^ 2 := by
    rw [mul_pow, Real.sq_sqrt h12.le]
  nlinarith [sq_nonneg (√(1 + 2 * h) * p - 1), mul_pos (Real.sqrt_pos.mpr h12) hp_pos]

/-- Sharpness lower bound for the `(1 - α_t)⁴` exponent in `eq:psi-Y-star-dist`
(`analysis.tex:219`, `lem:outlier`) in `arXiv:2410.23285v3`: on `d = 1` and `P₀ = stdGaussian`,
for every admissible constant tuple `(C₀, C₁, C₂, C₃, C_R, c_R)` (with `1 ≤ C₀`,
`8 * C₀ + 8 ≤ C₁`, `1 ≤ C₂`, `1 ≤ C₃`, `0 < C_R`) and every `C > 0` and `c_small > 0`, there
exists `T ≥ 2` satisfying all schedule, smallness, and moment assumptions such that at `t = T`
the `L²` discrepancy strictly exceeds `C * (1 - α_t)⁶ * (1 / (1 - ᾱ_t))⁵`, showing that
the `(1 - α_t)⁴` rate cannot be sharpened to `(1 - α_t)⁶` uniformly as `T → ∞` (in contrast
to `‖Φ_t(X_t) - Y_{t-1}^⋆‖²` in `eq:psi-Y-star-dist-strong`, `proof-lemma-disc.tex:82`). -/
theorem sharpness_psi_Y_star_dist {C₀ C₁ C₂ C₃ C_R c_R : ℝ}
    (hC₀ : 1 ≤ C₀) (hC₁ : 8 * C₀ + 8 ≤ C₁) (hC₂ : 1 ≤ C₂) (hC₃ : 1 ≤ C₃)
    (hCR : 0 < C_R) :
    let P₀ : Measure (EuclideanSpace ℝ (Fin 1)) := stdGaussian (EuclideanSpace ℝ (Fin 1))
    ∀ (C : ℝ), 0 < C → ∀ (c_small : ℝ), 0 < c_small →
      ∃ T : ℕ, 2 ≤ T ∧
        MomentAssumption P₀ T C_R ∧
        C₁ * Real.log T / T ≤ 1 / 4 ∧
        (1 - alpha T C₀ C₁ T) * (1 : ℝ) * Real.log T / tau T C₀ C₁ T ≤ c_small ∧
        (1 : ℝ) * (Real.log T) ^ 2 / T ≤ c_small ∧
        C * (1 - alpha T C₀ C₁ T) ^ 6 * ((1 : ℝ) / (1 - alphaBar T C₀ C₁ T)) ^ 5 <
          ∫ x, (typicalSet P₀ T C₀ C₁ C₂ C₃ c_R T).indicator
            (fun x ↦ ‖(alpha T C₀ C₁ T) ^ ((3 : ℝ) / 2) •
                tildeScore P₀ (tauMid T C₀ C₁ T) (yStarMid P₀ T C₀ C₁ T x) -
              tildeScore P₀ (tau T C₀ C₁ T) x -
              psiMap P₀ T C₀ C₁ T x‖ ^ 2) x
            ∂(forwardLaw P₀ (alpha T C₀ C₁) T) := by
  intro P₀ C hC c_small hc_small
  have hC₀_pos : 0 < C₀ := by linarith
  have hC₁_ge16 : (16 : ℝ) ≤ C₁ := by linarith
  have hC₁_pos : 0 < C₁ := by linarith
  set c_gauss : ℝ := (1 / 4 : ℝ) * ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-2))
  set M : ℝ :=
    max (max (256 * C₁) (32 * C₁ / c_small + 1)) (32 * C₁ * √(32 * C / c_gauss) + 1)
  have hM_pos : 0 < M := lt_of_lt_of_le (by positivity)
    (le_trans (le_max_left _ _) (le_max_left _ _))
  set T : ℕ := max 65536 (Nat.ceil (M ^ 2))
  have hT65536 : 65536 ≤ T := le_max_left _ _
  have hT : 2 ≤ T := by omega
  have hT_pos : (0 : ℝ) < T := by positivity
  have hsT_pos : 0 < √(T : ℝ) := Real.sqrt_pos.mpr hT_pos
  have hM_le_sqrt : M ≤ √(T : ℝ) :=
    (Real.sqrt_sq hM_pos.le).symm.trans_le (Real.sqrt_le_sqrt
      ((Nat.le_ceil (M ^ 2)).trans (by exact_mod_cast le_max_right 65536 _)))
  have hlog_nn : 0 ≤ Real.log T := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ T))
  have hlog_ge_eight : (8 : ℝ) ≤ Real.log T := by
    have hpow : (2 : ℝ) ^ (16 : ℕ) ≤ T := by exact_mod_cast hT65536
    have hlog_pow : Real.log ((2 : ℝ) ^ (16 : ℕ)) ≤ Real.log T := Real.log_le_log (by norm_num) hpow
    rw [Real.log_pow] at hlog_pow
    norm_num at hlog_pow
    linarith [Real.log_two_gt_d9]
  have hlog_ge_half : (1 / 2 : ℝ) ≤ Real.log T := by linarith
  have hlog2_div : (Real.log T) ^ 2 / T ≤ 16 / √(T : ℝ) := by
    have hlog_le : Real.log T ≤ 4 * (T : ℝ) ^ ((1 : ℝ) / 4) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hT_pos ((1 : ℝ) / 4))
      rw [Real.log_rpow hT_pos] at h1; linarith
    have h1 : (Real.log T) ^ 2 ≤ 16 * √(T : ℝ) :=
      (pow_le_pow_left₀ hlog_nn hlog_le 2).trans_eq (by
        rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((T : ℝ) ^ ((1 : ℝ) / 4)) 2,
          ← Real.rpow_mul hT_pos.le]; norm_num)
    rw [div_le_div_iff₀ hT_pos hsT_pos]
    exact (mul_le_mul_of_nonneg_right h1 hsT_pos.le).trans_eq
      (by rw [mul_assoc, Real.mul_self_sqrt hT_pos.le])
  have hlog_div : Real.log T / T ≤ 32 / √(T : ℝ) := by
    have h1 : Real.log T ≤ 2 * (Real.log T) ^ 2 := by nlinarith only [hlog_ge_half]
    calc Real.log T / T ≤ 2 * ((Real.log T) ^ 2 / T) := by
            rw [← mul_div_assoc]; exact div_le_div_of_nonneg_right h1 hT_pos.le
      _ ≤ 2 * (16 / √(T : ℝ)) := mul_le_mul_of_nonneg_left hlog2_div (by norm_num)
      _ = 32 / √(T : ℝ) := by ring
  have hM1 : 256 * C₁ ≤ √(T : ℝ) := ((le_max_left _ _).trans (le_max_left _ _)).trans hM_le_sqrt
  have hM2 : 32 * C₁ / c_small + 1 ≤ √(T : ℝ) :=
    ((le_max_right _ _).trans (le_max_left _ _)).trans hM_le_sqrt
  have hM3 : 32 * C₁ * √(32 * C / c_gauss) + 1 ≤ √(T : ℝ) := (le_max_right _ _).trans hM_le_sqrt
  have hC1log_le : C₁ * Real.log T / T ≤ 32 * C₁ / √(T : ℝ) := by
    calc C₁ * Real.log T / T = C₁ * (Real.log T / T) := by ring
      _ ≤ C₁ * (32 / √(T : ℝ)) := mul_le_mul_of_nonneg_left hlog_div hC₁_pos.le
      _ = 32 * C₁ / √(T : ℝ) := by ring
  have hStep8 : C₁ * Real.log T / T ≤ 1 / 8 := by
    have hdiv : 32 * C₁ / √(T : ℝ) ≤ 1 / 8 := by
      rw [div_le_iff₀ hsT_pos]; linarith only [hM1]
    exact hC1log_le.trans hdiv
  have hStep4 : C₁ * Real.log T / T ≤ 1 / 4 := by linarith only [hStep8]
  have hStep : C₁ * Real.log T / T ≤ 1 / 2 := by linarith only [hStep8]
  have hMom : MomentAssumption P₀ T C_R := by
    rw [momentAssumption_iff]; refine ⟨integrable_norm_pow_stdGaussian 1 2, ?_⟩
    set e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    have hnorm_eq : ∀ x : EuclideanSpace ℝ (Fin 1), ‖x‖ ^ 2 = (inner ℝ e₀ x) ^ 2 := fun x ↦ by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one]
      have hin : inner ℝ e₀ x = x 0 := by simp [e₀, PiLp.inner_apply, PiLp.single_apply]
      rw [hin, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_eq]
    rw [TauCeti.Probability.integral_sq_inner_stdGaussian e₀, show ‖e₀‖ = 1 by simp [e₀], one_pow]
    exact Real.one_lt_rpow (by exact_mod_cast (by omega : 1 < T)) hCR
  have hbar_T : alphaBar T C₀ C₁ T ≤ 1 / 2 := by
    rw [alphaBar_top]
    have hT_ge1 : (1 : ℝ) ≤ T := by exact_mod_cast (by omega : 1 ≤ T)
    calc (T : ℝ) ^ (-C₀) ≤ (T : ℝ) ^ (-1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hT_ge1 (by linarith)
      _ = (T : ℝ)⁻¹ := Real.rpow_neg_one _
      _ ≤ 1 / 2 := by
          rw [inv_le_comm₀ hT_pos (by norm_num), one_div, inv_inv]; exact_mod_cast hT
  have htau_ge : (1 / 2 : ℝ) ≤ tau T C₀ C₁ T := by rw [tau_def]; linarith
  have h32_c : 32 * C₁ / √(T : ℝ) ≤ c_small := by
    rw [div_le_iff₀ hsT_pos]
    have hlt : 32 * C₁ / c_small < √(T : ℝ) := by linarith only [hM2]
    linarith only [(div_lt_iff₀ hc_small).mp hlt]
  have hsmall2 : (1 : ℝ) * (Real.log T) ^ 2 / T ≤ c_small := by
    rw [one_mul]
    have h16_le : 16 / √(T : ℝ) ≤ 32 * C₁ / √(T : ℝ) :=
      div_le_div_of_nonneg_right (by linarith only [hC₁_ge16]) hsT_pos.le
    linarith only [hlog2_div, h16_le, h32_c]
  have hh_le_step := one_sub_alpha_le hT hC₀_pos hC₁ hStep T
  have hsmall1 : (1 - alpha T C₀ C₁ T) * (1 : ℝ) * Real.log T / tau T C₀ C₁ T ≤ c_small := by
    rw [mul_one, div_le_iff₀ (by linarith only [htau_ge] : 0 < tau T C₀ C₁ T)]
    have h1 : (1 - alpha T C₀ C₁ T) * Real.log T ≤ C₁ * ((Real.log T) ^ 2 / T) :=
      (mul_le_mul_of_nonneg_right hh_le_step hlog_nn).trans_eq (by ring)
    have h2 : C₁ * ((Real.log T) ^ 2 / T) ≤ (1 / 2 : ℝ) * (32 * C₁ / √(T : ℝ)) := by
      have h16 := mul_le_mul_of_nonneg_left hlog2_div hC₁_pos.le
      have : C₁ * (16 / √(T : ℝ)) = (1 / 2 : ℝ) * (32 * C₁ / √(T : ℝ)) := by ring
      linarith only [h16, this]
    nlinarith only [hc_small, htau_ge, h32_c, h1, h2]
  set a := alpha T C₀ C₁ T; set h := 1 - a
  set τt := tau T C₀ C₁ T; set τm := tauMid T C₀ C₁ T; set τp := tauPrev T C₀ C₁ T
  set E := typicalSet P₀ T C₀ C₁ C₂ C₃ c_R T
  have ha_pos : 0 < a := by linarith only [alpha_gt_half hT hC₀_pos hC₁ hStep T]
  have hh_pos : 0 < h := sub_pos.mpr (alpha_lt_one hT hC₀_pos hC₁ hStep le_rfl)
  have hh_le_32C1 : h ≤ 32 * C₁ / √(T : ℝ) := hh_le_step.trans hC1log_le
  have hh_le8 : h ≤ 1 / 8 := hh_le_step.trans hStep8
  have hτt : τt ∈ Set.Ioo 0 1 :=
    ⟨tau_pos hT hC₀_pos hC₁ hStep T, tau_lt_one hT hC₀_pos hC₁ hStep T⟩
  have hτp_pos : 0 < τp := tauPrev_pos hT hC₀_pos hC₁ hStep hT
  have hτp_lt_τm : τp < τm := tauPrev_lt_tauMid hT hC₀_pos hC₁ hStep hT le_rfl
  have hτm_lt_τt : τm < τt := tauMid_lt_tau hT hC₀_pos hC₁ hStep hT le_rfl
  have hτm : τm ∈ Set.Ioo 0 1 := ⟨hτp_pos.trans hτp_lt_τm, hτm_lt_τt.trans hτt.2⟩
  have hτp : τp ∈ Set.Ioo 0 1 := ⟨hτp_pos, (hτp_lt_τm.trans hτm_lt_τt).trans hτt.2⟩
  have hvec : ∀ x : EuclideanSpace ℝ (Fin 1),
      a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ T x) -
        tildeScore P₀ τt x - psiMap P₀ T C₀ C₁ T x =
        ((1 - h + (3 / 2 : ℝ) * h ^ 2 - (√(1 + 2 * h))⁻¹) / h) • x := by
    intro x
    have h1τt : 0 < 1 - τt := sub_pos.mpr hτt.2
    have h1τp : 1 - τp = (1 - τt) * (1 + 2 * h) := by
      have h1 : τt - τp = 2 * (1 - τt) * h := by
        dsimp only [τt, τp, h]; rw [tau_sub_tauPrev_eq, tau_def, sub_sub_cancel]
      linarith only [h1]
    have hdisc : discretizationMap P₀ T C₀ C₁ T x = (√(1 + 2 * h))⁻¹ • x := by
      rw [discretizationMap_def, varphiStar_def, probFlow_stdGaussian hτt hτp, h1τp,
        div_mul_cancel_left₀ h1τt.ne', Real.sqrt_inv]
    have hpsi : psiMap P₀ T C₀ C₁ T x = (h⁻¹ * ((√(1 + 2 * h))⁻¹ - 1 + h)) • x := by
      rw [psiMap_def, hdisc, tildeScore_stdGaussian hτt, smul_neg, sub_neg_eq_add,
        show (√(1 + 2 * h))⁻¹ • x - x + h • x = ((√(1 + 2 * h))⁻¹ - 1 + h) • x by module,
        smul_smul]
    have hmid : yStarMid P₀ T C₀ C₁ T x = ((√a)⁻¹ * (1 - h / (2 * a))) • x := by
      rw [yStarMid_def, tildeScore_stdGaussian hτt, smul_neg, ← smul_smul]; module
    have ha32 : a ^ ((3 : ℝ) / 2) * (√a)⁻¹ = a := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg ha_pos.le, ← Real.rpow_add ha_pos]; norm_num
    have hscore_diff : a ^ ((3 : ℝ) / 2) • tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ T x) -
        tildeScore P₀ τt x = ((3 / 2 : ℝ) * h) • x := by
      rw [tildeScore_stdGaussian hτm, tildeScore_stdGaussian hτt, hmid, smul_neg, smul_smul,
        ← mul_assoc, ha32, sub_neg_eq_add,
        show -((a * (1 - h / (2 * a))) • x) + x = (1 - a * (1 - h / (2 * a))) • x by module]
      congr 1; dsimp only [h]; field_simp [ha_pos.ne']; ring
    rw [hscore_diff, hpsi, ← sub_smul]; congr 1
    field_simp [hh_pos.ne']; ring
  have hcoef_ge : (1 / 2 : ℝ) * h ^ 2 ≤
      (1 - h + (3 / 2 : ℝ) * h ^ 2 - (√(1 + 2 * h))⁻¹) / h := by
    have hnum : 2 * h ^ 3 ≤ 1 - h + (3 / 2 : ℝ) * h ^ 2 - (√(1 + 2 * h))⁻¹ := by
      linarith only [inv_sqrt_one_add_two_mul_le hh_pos hh_le8]
    rw [le_div_iff₀ hh_pos]
    calc (1 / 2 : ℝ) * h ^ 2 * h = (1 / 2 : ℝ) * h ^ 3 := by ring
      _ ≤ 2 * h ^ 3 := by linarith only [pow_nonneg hh_pos.le 3]
      _ ≤ 1 - h + (3 / 2 : ℝ) * h ^ 2 - (√(1 + 2 * h))⁻¹ := hnum
  set S : Set (EuclideanSpace ℝ (Fin 1)) := {x | 1 ≤ x 0 ∧ x 0 ≤ 2}
  have hS_meas : MeasurableSet S := by
    have hproj : Measurable (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) :=
      (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable
    exact (measurableSet_le measurable_const hproj).inter (measurableSet_le hproj measurable_const)
  have hnorm_S : ∀ x ∈ S, ‖x‖ = x 0 := fun x hx ↦ by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq (by linarith only [hx.1])]
  have hS_sub : S ⊆ E := fun x hx ↦ by
    rw [mem_typicalSet_iff]; refine ⟨?_, ?_⟩
    · rw [tildeDensity_stdGaussian hτt x,
        Real.log_mul (Real.rpow_pos_of_pos (by positivity) _).ne' (Real.exp_pos _).ne',
        Real.log_rpow (by positivity), Real.log_exp, hnorm_S x hx]
      have hlog2pi : Real.log (2 * π) ≤ 3 := by
        have h2pi : 2 * π ≤ (2 : ℝ) ^ 3 := by linarith [Real.pi_lt_four]
        refine (Real.log_le_log (by positivity) h2pi).trans ?_
        rw [Real.log_pow]; push_cast
        linarith [Real.log_two_lt_d9]
      have h1_le_C2 : Real.log T ≤ C₂ * (1 : ℝ) * Real.log T := by
        rw [mul_one]
        exact le_mul_of_one_le_left hlog_nn hC₂
      have hx_sq : x 0 ^ 2 ≤ 4 := by nlinarith only [hx.1, hx.2]
      push_cast
      nlinarith only [hx_sq, hlog_ge_eight, hlog2pi, h1_le_C2]
    · rw [hnorm_S x hx]
      have hsq : (2 : ℝ) ≤ √((1 - alphaBar T C₀ C₁ T) * (1 : ℕ) * Real.log T) := by
        rw [show (2 : ℝ) = √4 by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        refine Real.sqrt_le_sqrt ?_
        have h1 : (1 / 2 : ℝ) ≤ 1 - alphaBar T C₀ C₁ T := by rw [← tau_def]; exact htau_ge
        rw [Nat.cast_one, mul_one]
        nlinarith only [h1, hlog_ge_eight]
      have hnn : 0 ≤ √(alphaBar T C₀ C₁ T) * (T : ℝ) ^ (2 * c_R) := by positivity
      have hx2 : x 0 ≤ 2 := hx.2
      have hcomb : (2 : ℝ) ≤ C₃ * (√(alphaBar T C₀ C₁ T) * (T : ℝ) ^ (2 * c_R) +
          √((1 - alphaBar T C₀ C₁ T) * (1 : ℕ) * Real.log T)) := by
        calc (2 : ℝ) = 1 * (0 + 2) := by norm_num
          _ ≤ C₃ * (√(alphaBar T C₀ C₁ T) * (T : ℝ) ^ (2 * c_R) +
              √((1 - alphaBar T C₀ C₁ T) * (1 : ℕ) * Real.log T)) :=
            mul_le_mul hC₃ (add_le_add hnn hsq) (by norm_num) (by positivity)
      linarith only [hx2, hcomb]
  have hlaw : forwardLaw P₀ (alpha T C₀ C₁) T = P₀ := by
    rw [forwardLaw_eq_tildeLaw P₀ hT hC₀_pos hC₁ hStep (by omega) le_rfl,
      tildeLaw_stdGaussian hτt]
  have hvol_S : (1 : ℝ≥0∞) ≤ volume S := by
    have hpre : S = (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) ''
        (Set.pi Set.univ fun _ : Fin 1 ↦ Set.Icc (1 : ℝ) 2) := by
      ext x; exact ⟨fun hx ↦ ⟨fun _ ↦ x 0, fun i _ ↦ by fin_cases i; exact hx,
        by ext i; fin_cases i; rfl⟩, fun ⟨_, hy, h⟩ ↦ h ▸ hy 0 trivial⟩
    rw [← (PiLp.volume_preserving_toLp (Fin 1)).map_eq,
      show (WithLp.toLp 2 : (Fin 1 → ℝ) → EuclideanSpace ℝ (Fin 1)) =
        ⇑(MeasurableEquiv.toLp 2 (Fin 1 → ℝ)) from rfl,
      Measure.map_apply (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).measurable hS_meas,
      hpre, Set.preimage_image_eq _ (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).injective,
      volume_pi, Measure.pi_pi]
    simp; norm_num
  have hP₀_S : ENNReal.ofReal ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-2)) ≤ P₀ S := by
    dsimp only [P₀]
    rw [TauCeti.Probability.stdGaussian_eq_withDensity, withDensity_apply _ hS_meas]
    calc ENNReal.ofReal ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-2))
        ≤ ENNReal.ofReal ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-2)) * volume S := by
          simpa using mul_le_mul_right hvol_S _
      _ = ∫⁻ _ in S, ENNReal.ofReal ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-2)) ∂volume := by
          rw [setLIntegral_const]
      _ ≤ ∫⁻ x in S, ENNReal.ofReal ((2 * π) ^ (-(Fintype.card (Fin 1) : ℝ) / 2) *
            Real.exp (-‖x‖ ^ 2 / 2)) ∂volume := by
          refine setLIntegral_mono' hS_meas fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          rw [Fintype.card_fin, Nat.cast_one]
          exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
            (by rw [hnorm_S x hx]; nlinarith only [hx.1, hx.2])) (by positivity)
  have hint_lb : c_gauss * h ^ 4 ≤
      ∫ x, E.indicator (fun x ↦ ‖a ^ ((3 : ℝ) / 2) •
          tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ T x) -
        tildeScore P₀ τt x - psiMap P₀ T C₀ C₁ T x‖ ^ 2) x
        ∂(forwardLaw P₀ (alpha T C₀ C₁) T) := by
    rw [hlaw]
    let g := fun x : EuclideanSpace ℝ (Fin 1) ↦ E.indicator (fun x ↦ ‖a ^ ((3 : ℝ) / 2) •
        tildeScore P₀ τm (yStarMid P₀ T C₀ C₁ T x) -
      tildeScore P₀ τt x - psiMap P₀ T C₀ C₁ T x‖ ^ 2) x
    have hg_int : Integrable g P₀ := by
      have hEq : g = E.indicator (fun x ↦
          (((1 - h + (3 / 2 : ℝ) * h ^ 2 - (√(1 + 2 * h))⁻¹) / h) ^ 2) * ‖x‖ ^ 2) :=
        funext fun x ↦ by
          dsimp only [g]; by_cases hx : x ∈ E
          · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, hvec x, norm_smul,
              Real.norm_eq_abs, mul_pow, sq_abs]
          · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]
      rw [hEq]
      exact ((integrable_norm_pow_stdGaussian 1 2).const_mul _).indicator
        (measurableSet_typicalSet P₀ T C₀ C₁ C₂ C₃ c_R T)
    have hpt_lb : ∀ x, S.indicator (fun _ ↦ (1 / 4 : ℝ) * h ^ 4) x ≤ g x := fun x ↦ by
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]; dsimp only [g]
        rw [Set.indicator_of_mem (hS_sub hx), hvec x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have hsq_c := (by ring : (1 / 4 : ℝ) * h ^ 4 = ((1 / 2 : ℝ) * h ^ 2) ^ 2).trans_le
          (pow_le_pow_left₀ (by positivity) hcoef_ge 2)
        have hnorm : 1 ≤ ‖x‖ := (hnorm_S x hx).symm ▸ hx.1
        calc (1 / 4 : ℝ) * h ^ 4 = (1 / 4 : ℝ) * h ^ 4 * 1 := (mul_one _).symm
          _ ≤ _ * ‖x‖ ^ 2 :=
            mul_le_mul hsq_c (by nlinarith only [hnorm]) zero_le_one (by positivity)
      · rw [Set.indicator_of_notMem hx]; exact Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) x
    have h1 := integral_mono ((integrable_const ((1 / 4 : ℝ) * h ^ 4)).indicator hS_meas) hg_int
      hpt_lb
    rw [integral_indicator hS_meas, setIntegral_const, smul_eq_mul] at h1
    have hreal_S : (2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-2) ≤ P₀.real S := by
      rw [Measure.real_def]
      exact (ENNReal.toReal_ofReal (by positivity)).symm.trans_le
        (ENNReal.toReal_mono (measure_ne_top P₀ S) hP₀_S)
    exact (by dsimp only [c_gauss]; ring : c_gauss * h ^ 4 =
      ((2 * π) ^ (-(1 : ℝ) / 2) * Real.exp (-2)) * ((1 / 4 : ℝ) * h ^ 4)).trans_le
      ((mul_le_mul_of_nonneg_right hreal_S (by positivity)).trans h1)
  refine ⟨T, hT, hMom, hStep4, hsmall1, hsmall2, ?_⟩
  have hden : ((1 : ℝ) / (1 - alphaBar T C₀ C₁ T)) ^ 5 ≤ 32 := by
    have h1 : (1 / 2 : ℝ) ≤ 1 - alphaBar T C₀ C₁ T := by rw [← tau_def]; exact htau_ge
    have h2 : (1 : ℝ) / (1 - alphaBar T C₀ C₁ T) ≤ 2 := by
      rw [div_le_iff₀ (by linarith only [h1])]; linarith only [h1]
    exact (pow_le_pow_left₀ (by positivity) h2 5).trans_eq (by norm_num)
  have hh2_lt : 32 * C * h ^ 2 < c_gauss := by
    have hquot : 32 * C₁ / √(T : ℝ) < (√(32 * C / c_gauss))⁻¹ := by
      rw [div_lt_iff₀ hsT_pos, inv_mul_eq_div,
        lt_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]
      linarith only [hM3]
    have hsq : (32 * C₁ / √(T : ℝ)) ^ 2 < c_gauss / (32 * C) := by
      have h1 := pow_lt_pow_left₀ hquot (by positivity) (by norm_num : 2 ≠ 0)
      rw [inv_pow, Real.sq_sqrt (by positivity), inv_div] at h1; exact h1
    have hh2 := (pow_le_pow_left₀ hh_pos.le hh_le_32C1 2).trans_lt hsq
    rwa [lt_div_iff₀' (by positivity)] at hh2
  calc C * h ^ 6 * ((1 : ℝ) / (1 - alphaBar T C₀ C₁ T)) ^ 5
      ≤ C * h ^ 6 * 32 := mul_le_mul_of_nonneg_left hden (by positivity)
    _ = (32 * C * h ^ 2) * h ^ 4 := by ring
    _ < c_gauss * h ^ 4 := mul_lt_mul_of_pos_right hh2_lt (pow_pos hh_pos 4)
    _ ≤ _ := hint_lb

end Sharpness

end

end Papers.arxiv_2410_23285
