module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gleb Smirnov,
   "Detecting adversarial attacks on random samples", arXiv:2408.06166 (v1),
   https://arxiv.org/abs/2408.06166. Original paper copyright (c) 2024 Gleb Smirnov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2408_06166.ThetaThreshold

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.SpecialFunctions.Gaussian.LatticeSum

/-!
# Regularity, Monotonicity, and Hypercube Scaling Asymptotics of $G(a)$

This module establishes the analytical properties and scaling asymptotics of the sparsity threshold
function `thresholdG` in Gleb Smirnov, *Detecting adversarial attacks on random samples*
(`arXiv:2408.06166v1`):

- Smoothness ($C^\infty$) and strict monotonicity of `thresholdG` on $(0, \infty)$;
- Boundary limits $\lim_{a \to 0^+} G(a) = 0$ and $\lim_{a \to +\infty} G(a) = 1$;
- Supercritical and subcritical scaling bounds along $a_n = c / \sqrt{\ln n}$ governing the
  hypercube vertex phase transition at $c = \pi$ vs. $c = \pi / \sqrt{2}$.

## Main declarations

- `Papers.«arxiv-2408.06166».contDiffOn_thresholdG`: $C^\infty$ smoothness of `thresholdG` on
  $(0, \infty)$.
- `Papers.«arxiv-2408.06166».strictMonoOn_thresholdG`: strict monotonicity of `thresholdG` on
  $(0, \infty)$.
- `Papers.«arxiv-2408.06166».tendsto_thresholdG_nhdsGT_zero` and
  `Papers.«arxiv-2408.06166».tendsto_thresholdG_atTop`: boundary limits at $0^+$ and $+\infty$.
- `Papers.«arxiv-2408.06166».eventually_rpow_lt_thresholdG_div_sqrt_log` and
  `Papers.«arxiv-2408.06166».tendsto_sqrt_mul_thresholdG_div_sqrt_log_atTop`: supercritical
  asymptotic bounds for $c > \pi$.
- `Papers.«arxiv-2408.06166».one_sub_four_div_pi_mul_rpow_lt_one_sub_thresholdG_pow`: subcritical
  quantitative bound $(1 - G(c / \sqrt{\ln n}))^n > 1 - \frac{4}{\pi} n^{1 - \pi^2 / (2 c^2)}$ for
  $0 < c < \pi / \sqrt{2}$ and $n \ge 2$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2408.06166v1`):

- Section 1 (`\label{intro}`, lines 201–205):
  `Papers.«arxiv-2408.06166».contDiffOn_thresholdG`,
  `Papers.«arxiv-2408.06166».strictMonoOn_thresholdG`,
  `Papers.«arxiv-2408.06166».tendsto_thresholdG_nhdsGT_zero`,
  `Papers.«arxiv-2408.06166».tendsto_thresholdG_atTop`.
- Section 4 (`\label{g_testing}`, lines 496–513):
  `Papers.«arxiv-2408.06166».eventually_rpow_lt_thresholdG_div_sqrt_log`,
  `Papers.«arxiv-2408.06166».tendsto_sqrt_mul_thresholdG_div_sqrt_log_atTop`.
- Section 5 (`\label{generator}`), Equation (`\label{cube_O}`, lines 645–665):
  `Papers.«arxiv-2408.06166».one_sub_four_div_pi_mul_rpow_lt_one_sub_thresholdG_pow`
  (sharp repaired bound with exponent $1 - \pi^2 / (2 c^2)$).
-/

@[expose] public section

namespace Papers.arxiv_2408_06166

open Complex Filter MeasureTheory Set Topology
open ProbabilityTheory
open scoped ENNReal NNReal Real

private lemma neg_one_zpow_neg_asymp (k : ℤ) : (-1 : ℝ) ^ (-k) = (-1 : ℝ) ^ k := by
  rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]

private lemma neg_one_zpow_add_one_asymp (k : ℤ) : (-1 : ℝ) ^ (k + 1) = -((-1 : ℝ) ^ k) := by
  rw [zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
  ring

private lemma gaussianPDFReal_std_eq_asymp (y : ℝ) :
    gaussianPDFReal 0 1 y = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) := by
  rw [gaussianPDFReal_def]
  simp

private lemma summable_thresholdG_exp_abs_asymp {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦
      1 / (1 + 2 * (k : ℝ)) * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * t)) := by
  have hexp : Summable (fun k : ℕ ↦ Real.exp (-t * (k : ℝ))) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg (-t))
      (Real.exp_lt_one_iff.mpr (by linarith))).congr fun k ↦ by
        rw [← Real.exp_nat_mul]; ring_nf
  refine hexp.of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hsq : (k : ℝ) ≤ (1 + 2 * (k : ℝ)) ^ 2 := by nlinarith
  have hdiv : 1 / (1 + 2 * (k : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  calc
    1 / (1 + 2 * (k : ℝ)) * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * t)
      ≤ 1 * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * t) :=
        mul_le_mul_of_nonneg_right hdiv (Real.exp_nonneg _)
    _ ≤ Real.exp (-t * (k : ℝ)) := by
        rw [one_mul, Real.exp_le_exp]; nlinarith

/-! ### Smoothness, Strict Monotonicity, and Boundary Limits of `thresholdG` -/

private noncomputable def thetaThresholdAuxC (w : ℂ) : ℂ :=
  ∑' k : ℕ, (-1 : ℂ) ^ k / (1 + 2 * (k : ℂ)) * cexp (-(1 + 2 * (k : ℂ)) ^ 2 * w)

private lemma summable_odd_mul_exp {t : ℝ} (ht : 0 < t) :
    Summable (fun k : ℕ ↦ (1 + 2 * (k : ℝ)) * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * t)) := by
  have hb : 0 < 1 / (4 * t) := by positivity
  have h1 := (Real.summable_abs_pow_mul_exp_neg_sub_sq_div 1 (-1 / 2) hb).comp_injective
    Nat.cast_injective
  have h0 := (Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-1 / 2) hb).comp_injective
    Nat.cast_injective
  refine (h0.add (h1.mul_left 2)).of_nonneg_of_le (fun _ ↦ by positivity) fun k ↦ ?_
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  simp only [Function.comp_apply, Int.cast_natCast, pow_zero, pow_one, one_mul,
    abs_of_nonneg hk0]
  rw [show -((k : ℝ) - (-1 / 2)) ^ 2 / (1 / (4 * t)) = -(1 + 2 * (k : ℝ)) ^ 2 * t by
    field_simp [ht.ne']; ring]
  linarith [Real.exp_pos (-(1 + 2 * (k : ℝ)) ^ 2 * t)]

private lemma norm_cexp_neg_odd_sq (k : ℕ) (z : ℂ) :
    ‖cexp (-(1 + 2 * (k : ℂ)) ^ 2 * z)‖ = Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * z.re) := by
  rw [Complex.norm_exp]
  congr 1
  rw [show -(1 + 2 * (k : ℂ)) ^ 2 * z = ((-(1 + 2 * (k : ℝ)) ^ 2 : ℝ) : ℂ) * z by
    push_cast; ring, Complex.re_ofReal_mul]

private lemma hasDerivAt_thetaThresholdAuxC {w : ℂ} (hw : 0 < w.re) :
    HasDerivAt thetaThresholdAuxC
      (-(∑' k : ℕ, (-1 : ℂ) ^ k * (1 + 2 * (k : ℂ)) * cexp (-(1 + 2 * (k : ℂ)) ^ 2 * w))) w := by
  let U : Set ℂ := {z : ℂ | w.re / 2 < z.re}
  have hUo : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hUp : IsPreconnected U := (convex_halfSpace_re_gt (w.re / 2)).isPreconnected
  have hwU : w ∈ U := by simp only [U, mem_ofPred_eq]; linarith
  let f : ℕ → ℂ → ℂ := fun k z ↦
    (-1 : ℂ) ^ k / (1 + 2 * (k : ℂ)) * cexp (-(1 + 2 * (k : ℂ)) ^ 2 * z)
  let f' : ℕ → ℂ → ℂ := fun k z ↦
    -((-1 : ℂ) ^ k * (1 + 2 * (k : ℂ)) * cexp (-(1 + 2 * (k : ℂ)) ^ 2 * z))
  let u : ℕ → ℝ := fun k ↦
    (1 + 2 * (k : ℝ)) * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * (w.re / 2))
  have hf_deriv : ∀ (k : ℕ) (z : ℂ), z ∈ U → HasDerivAt (f k) (f' k z) z := by
    intro k z _
    have hoddk : (1 + 2 * (k : ℂ)) ≠ 0 := by exact_mod_cast (by positivity : (1 + 2 * (k : ℝ)) ≠ 0)
    have hlin : HasDerivAt (fun ζ : ℂ ↦ -(1 + 2 * (k : ℂ)) ^ 2 * ζ)
        (-(1 + 2 * (k : ℂ)) ^ 2) z := by
      simpa only [id_eq, mul_one] using (hasDerivAt_id z).const_mul (-(1 + 2 * (k : ℂ)) ^ 2)
    refine (hlin.cexp.const_mul ((-1 : ℂ) ^ k / (1 + 2 * (k : ℂ)))).congr_deriv ?_
    simp only [f']; field_simp [hoddk]
  have hf'_le : ∀ (k : ℕ) (z : ℂ), z ∈ U → ‖f' k z‖ ≤ u k := by
    intro k z hz
    have hz' : w.re / 2 < z.re := hz
    have hpos : 0 < 1 + 2 * (k : ℝ) := by positivity
    have hnorm : ‖f' k z‖ = (1 + 2 * (k : ℝ)) * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * z.re) := by
      simp only [f', norm_neg, norm_mul, norm_pow, norm_one, one_pow, one_mul]
      rw [norm_cexp_neg_odd_sq,
        show (1 + 2 * (k : ℂ)) = ((1 + 2 * (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hnorm]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (1 + 2 * (k : ℝ))])) hpos.le
  have hf_sum : Summable (fun k : ℕ ↦ f k w) := by
    refine (summable_thresholdG_exp_abs_asymp hw).of_norm_bounded fun k ↦ ?_
    have hpos : 0 < 1 + 2 * (k : ℝ) := by positivity
    have hnorm : ‖f k w‖ =
        1 / (1 + 2 * (k : ℝ)) * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * w.re) := by
      simp only [f, norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow]
      rw [norm_cexp_neg_odd_sq,
        show (1 + 2 * (k : ℂ)) = ((1 + 2 * (k : ℝ) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hpos.le]
    rw [hnorm]
  have htsum : HasDerivAt (fun z ↦ ∑' k : ℕ, f k z) (∑' k : ℕ, f' k w) w :=
    hasDerivAt_tsum_of_isPreconnected (summable_odd_mul_exp (half_pos hw)) hUo hUp
      hf_deriv hf'_le hwU hf_sum hwU
  unfold thetaThresholdAuxC
  simpa only [f, f', tsum_neg] using htsum

private lemma thresholdG_eq_re_thetaThresholdAuxC {a : ℝ} (ha : 0 < a) :
    thresholdG a =
      (4 / Real.pi) * (thetaThresholdAuxC ((Real.pi ^ 2 / (2 * a ^ 2) : ℝ) : ℂ)).re := by
  rw [thresholdG_eq_tsum_exp ha]
  congr 1
  have hcast :
      thetaThresholdAuxC ((Real.pi ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) =
        ((∑' k : ℕ, (-1 : ℝ) ^ k / (1 + 2 * (k : ℝ)) *
          Real.exp (-((1 + 2 * (k : ℝ)) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2)) : ℝ) : ℂ) := by
    rw [thetaThresholdAuxC, Complex.ofReal_tsum]
    refine tsum_congr fun k ↦ ?_
    rw [show -(1 + 2 * (k : ℂ)) ^ 2 * ((Real.pi ^ 2 / (2 * a ^ 2) : ℝ) : ℂ) =
        ((-((1 + 2 * (k : ℝ)) ^ 2 * Real.pi ^ 2) / (2 * a ^ 2) : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp]
    push_cast
    rfl
  rw [hcast, Complex.ofReal_re]

/-- Smoothness ($C^\infty$) of `thresholdG` on $(0, \infty)$. -/
theorem contDiffOn_thresholdG : ContDiffOn ℝ ⊤ thresholdG (Set.Ioi 0) := by
  let W : Set ℂ := {w : ℂ | 0 < w.re}
  have hWo : IsOpen W := isOpen_lt continuous_const Complex.continuous_re
  have hdiff : DifferentiableOn ℂ thetaThresholdAuxC W :=
    fun _ hw ↦ (hasDerivAt_thetaThresholdAuxC hw).differentiableAt.differentiableWithinAt
  have hsmoothC : ContDiffOn ℝ ⊤ thetaThresholdAuxC W := (hdiff.contDiffOn hWo).restrict_scalars ℝ
  let φ : ℝ → ℂ := fun a ↦ ((Real.pi ^ 2 / (2 * a ^ 2) : ℝ) : ℂ)
  have hφ : ContDiffOn ℝ ⊤ φ (Ioi 0) :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn
      (contDiffOn_const.div (contDiffOn_const.mul (contDiffOn_id.pow 2))
        fun a ha ↦ by have : 0 < a := ha; positivity)
  have hmaps : MapsTo φ (Ioi 0) W := fun a ha ↦ by
    have : 0 < a := ha; simp only [W, φ, mem_ofPred_eq, Complex.ofReal_re]; positivity
  have hre : ContDiffOn ℝ ⊤ (fun a ↦ (thetaThresholdAuxC (φ a)).re) (Ioi 0) :=
    Complex.reCLM.contDiff.comp_contDiffOn (hsmoothC.comp hφ hmaps)
  exact (contDiffOn_const.mul hre).congr fun _ ha ↦ thresholdG_eq_re_thetaThresholdAuxC ha

private noncomputable def oddWeightSeries (t : ℝ) : ℝ :=
  ∑' k : ℕ, (-1 : ℝ) ^ k * ((1 + 2 * (k : ℝ)) * Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * t))

private lemma oddWeightSeries_pos_of_three_div_four_le {t : ℝ} (ht : 3 / 4 ≤ t) :
    0 < oddWeightSeries t := by
  have ht0 : 0 < t := by linarith
  refine alternating_tsum_pos_of_strictAnti (strictAnti_nat_of_succ_lt fun k ↦ ?_)
    (summable_odd_mul_exp ht0)
  have hk0 : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  rw [show Real.exp (-(1 + 2 * (k : ℝ)) ^ 2 * t) =
      Real.exp (((1 + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 - (1 + 2 * (k : ℝ)) ^ 2) * t) *
        Real.exp (-(1 + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 * t) by rw [← Real.exp_add]; congr 1; ring,
    ← mul_assoc]
  refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
  have h6 : 6 ≤ ((1 + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 - (1 + 2 * (k : ℝ)) ^ 2) * t := by
    rw [show (1 + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 - (1 + 2 * (k : ℝ)) ^ 2 = 8 * ((k : ℝ) + 1) by
      push_cast; ring]
    nlinarith
  have hexp6 : (7 : ℝ) <
      Real.exp (((1 + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 - (1 + 2 * (k : ℝ)) ^ 2) * t) := by
    have h7 : (7 : ℝ) < Real.exp 6 := by linarith [Real.add_one_lt_exp (by norm_num : (6 : ℝ) ≠ 0)]
    exact h7.trans_le (Real.exp_le_exp.mpr h6)
  calc
    1 + 2 * ((k + 1 : ℕ) : ℝ) < (1 + 2 * (k : ℝ)) * 7 := by push_cast; linarith
    _ < (1 + 2 * (k : ℝ)) *
        Real.exp (((1 + 2 * ((k + 1 : ℕ) : ℝ)) ^ 2 - (1 + 2 * (k : ℝ)) ^ 2) * t) :=
      mul_lt_mul_of_pos_left hexp6 (by linarith)

private lemma hasDerivAt_thresholdG_small {a : ℝ} (ha : 0 < a) :
    HasDerivAt thresholdG
      ((4 * Real.pi / a ^ 3) * oddWeightSeries (Real.pi ^ 2 / (2 * a ^ 2))) a := by
  let φ : ℝ → ℝ := fun y ↦ Real.pi ^ 2 / (2 * y ^ 2)
  have hφ : HasDerivAt φ (-Real.pi ^ 2 / a ^ 3) a := by
    have hpow : HasDerivAt (fun y : ℝ ↦ 2 * y ^ 2) (4 * a) a :=
      ((hasDerivAt_pow 2 a).const_mul 2).congr_deriv (by ring)
    refine ((hasDerivAt_const a (Real.pi ^ 2)).div hpow (by positivity)).congr_deriv ?_
    field_simp [ha.ne']; ring
  have hw : 0 < (((φ a : ℝ) : ℂ)).re := by simp only [φ, Complex.ofReal_re]; positivity
  have hre : HasDerivAt (fun t : ℝ ↦ (thetaThresholdAuxC (t : ℂ)).re)
      (-(oddWeightSeries (φ a))) (φ a) := by
    refine (Complex.reCLM.hasFDerivAt.comp_hasDerivAt (φ a)
      (hasDerivAt_thetaThresholdAuxC hw).comp_ofReal).congr_deriv ?_
    simp only [Complex.reCLM_apply, map_neg, neg_inj]
    have hcast :
        (∑' k : ℕ, (-1 : ℂ) ^ k * (1 + 2 * (k : ℂ)) *
            cexp (-(1 + 2 * (k : ℂ)) ^ 2 * ((φ a : ℝ) : ℂ))) =
          ((oddWeightSeries (φ a) : ℝ) : ℂ) := by
      rw [oddWeightSeries, Complex.ofReal_tsum]
      refine tsum_congr fun k ↦ ?_
      rw [show -(1 + 2 * (k : ℂ)) ^ 2 * ((φ a : ℝ) : ℂ) =
          ((-(1 + 2 * (k : ℝ)) ^ 2 * φ a : ℝ) : ℂ) by push_cast; ring,
        ← Complex.ofReal_exp]
      push_cast
      exact mul_assoc _ _ _
    rw [hcast, Complex.ofReal_re]
  have heq : thresholdG =ᶠ[𝓝 a]
      fun y : ℝ ↦ (4 / Real.pi) * (thetaThresholdAuxC ((φ y : ℝ) : ℂ)).re := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with _ hy using thresholdG_eq_re_thetaThresholdAuxC hy
  refine (((hre.comp a hφ).const_mul (4 / Real.pi)).congr_of_eventuallyEq heq).congr_deriv ?_
  dsimp only [φ]
  field_simp [Real.pi_ne_zero, ha.ne']

private lemma summable_half_shift_pdf {c : ℝ} (hc : 0 < c) (δ : ℝ) :
    Summable (fun k : ℤ ↦ |(k : ℝ) + δ| * gaussianPDFReal 0 1 (((k : ℝ) + δ) * c)) := by
  have hb : 0 < 2 / c ^ 2 := by positivity
  have h1 := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 1 (-δ) hb
  have h0 := Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 (-δ) hb
  refine (((h1.add (h0.mul_left |δ|)).mul_left (Real.sqrt (2 * Real.pi))⁻¹)).of_nonneg_of_le
    (fun k ↦ mul_nonneg (abs_nonneg _) (gaussianPDFReal_nonneg 0 1 _)) fun k ↦ ?_
  rw [gaussianPDFReal_std_eq_asymp, ← mul_assoc, mul_comm |(k : ℝ) + δ|, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have habs : |(k : ℝ) + δ| ≤ |(k : ℝ)| ^ 1 + |δ| * |(k : ℝ)| ^ 0 := by
    rw [pow_one, pow_zero, mul_one]; exact abs_add_le _ _
  rw [show Real.exp (-(((k : ℝ) + δ) * c) ^ 2 / 2) =
      Real.exp (-((k : ℝ) - -δ) ^ 2 / (2 / c ^ 2)) by congr 1; field_simp [hc.ne']; ring]
  nlinarith [Real.exp_pos (-((k : ℝ) - -δ) ^ 2 / (2 / c ^ 2))]

private lemma hasDerivAt_thresholdG_large {a : ℝ} (ha : 0 < a) :
    HasDerivAt thresholdG
      ((2 / Real.sqrt (2 * Real.pi)) * oddWeightSeries (a ^ 2 / 8)) a := by
  have hpdf_cont : Continuous (gaussianPDFReal 0 1) := by
    rw [funext gaussianPDFReal_std_eq_asymp]; fun_prop
  let F : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, gaussianPDFReal 0 1 x
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (gaussianPDFReal 0 1 t) t :=
    fun t ↦ (intervalIntegral.integral_hasStrictDerivAt_right
      (hpdf_cont.intervalIntegrable 0 t) (hpdf_cont.stronglyMeasurableAtFilter _ _)
      hpdf_cont.continuousAt).hasDerivAt
  let g : ℤ → ℝ → ℝ := fun k y ↦
    (-1 : ℝ) ^ k * (F (((k : ℝ) + 1 / 2) * y) - F (((k : ℝ) - 1 / 2) * y))
  let g' : ℤ → ℝ → ℝ := fun k y ↦
    (-1 : ℝ) ^ k *
      (((k : ℝ) + 1 / 2) * gaussianPDFReal 0 1 (((k : ℝ) + 1 / 2) * y) -
        ((k : ℝ) - 1 / 2) * gaussianPDFReal 0 1 (((k : ℝ) - 1 / 2) * y))
  let u : ℤ → ℝ := fun k ↦
    |(k : ℝ) + 1 / 2| * gaussianPDFReal 0 1 (((k : ℝ) + 1 / 2) * (a / 2)) +
      |(k : ℝ) - 1 / 2| * gaussianPDFReal 0 1 (((k : ℝ) - 1 / 2) * (a / 2))
  have hu : Summable u :=
    (summable_half_shift_pdf (half_pos ha) (1 / 2)).add
      ((summable_half_shift_pdf (half_pos ha) (-(1 / 2))).congr fun k ↦ by
        simp only [sub_eq_add_neg])
  have hg_deriv : ∀ (k : ℤ) (y : ℝ), y ∈ Ioi (a / 2) → HasDerivAt (g k) (g' k y) y := by
    intro k y _
    have hc1 := (hF_deriv (((k : ℝ) + 1 / 2) * y)).comp y
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul ((k : ℝ) + 1 / 2))
    have hc2 := (hF_deriv (((k : ℝ) - 1 / 2) * y)).comp y
      (by simpa only [id_eq, mul_one] using (hasDerivAt_id y).const_mul ((k : ℝ) - 1 / 2))
    exact ((hc1.sub hc2).const_mul ((-1 : ℝ) ^ k)).congr_deriv (by simp only [g']; ring)
  have hpdf_mono : ∀ (r : ℝ) {y : ℝ}, a / 2 ≤ y →
      gaussianPDFReal 0 1 (r * y) ≤ gaussianPDFReal 0 1 (r * (a / 2)) := by
    intro r y hy
    rw [gaussianPDFReal_std_eq_asymp, gaussianPDFReal_std_eq_asymp]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hr2 : 0 ≤ r ^ 2 := sq_nonneg r
    have hy2 : (a / 2) ^ 2 ≤ y ^ 2 := by nlinarith
    nlinarith
  have hg'_le : ∀ (k : ℤ) (y : ℝ), y ∈ Ioi (a / 2) → ‖g' k y‖ ≤ u k := by
    intro k y hy
    simp only [g', u, Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _),
      abs_mul, abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _)]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (hpdf_mono _ (le_of_lt hy)) (abs_nonneg _))
      (mul_le_mul_of_nonneg_left (hpdf_mono _ (le_of_lt hy)) (abs_nonneg _))
  have hg_eq_bin : ∀ {y : ℝ}, 0 < y → ∀ k : ℤ,
      g k y = (-1 : ℝ) ^ k *
        (gaussianReal 0 1).real (Ico ((k : ℝ) * y - y / 2) ((k : ℝ) * y + y / 2)) := by
    intro y hy k
    rw [gaussianReal_real_eq_integral, setIntegral_congr_set Ico_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le (by linarith)]
    simp only [g, F]
    congr 1
    rw [show ((k : ℝ) + 1 / 2) * y = (k : ℝ) * y + y / 2 by ring,
      show ((k : ℝ) - 1 / 2) * y = (k : ℝ) * y - y / 2 by ring,
      intervalIntegral.integral_interval_sub_left
        (hpdf_cont.intervalIntegrable _ _) (hpdf_cont.intervalIntegrable _ _)]
  have hg_sum : Summable (fun k : ℤ ↦ g k a) :=
    (hasSum_bin_prob_thresholdG ha).summable.congr fun k ↦ (hg_eq_bin ha k).symm
  have ha_mem : a ∈ Ioi (a / 2) := by simp only [mem_Ioi]; linarith
  have htsum_deriv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    hg_deriv hg'_le ha_mem hg_sum ha_mem
  have heq : thresholdG =ᶠ[𝓝 a] fun y : ℝ ↦ ∑' k : ℤ, g k y := by
    filter_upwards [isOpen_Ioi.mem_nhds ha] with y hy
    rw [← thresholdG_eq_tsum_bin_prob hy]
    exact tsum_congr fun k ↦ (hg_eq_bin hy k).symm
  refine (htsum_deriv.congr_of_eventuallyEq heq).congr_deriv ?_
  let q₁ : ℤ → ℝ := fun k ↦
    (-1 : ℝ) ^ k * (((k : ℝ) + 1 / 2) * gaussianPDFReal 0 1 (((k : ℝ) + 1 / 2) * a))
  let q₂ : ℤ → ℝ := fun k ↦
    (-1 : ℝ) ^ k * (((k : ℝ) - 1 / 2) * gaussianPDFReal 0 1 (((k : ℝ) - 1 / 2) * a))
  have hq₁_sum : Summable q₁ :=
    (summable_half_shift_pdf ha (1 / 2)).of_norm_bounded fun k ↦ by
      simp only [q₁, Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), le_rfl]
  have hq₂_sum : Summable q₂ :=
    (summable_half_shift_pdf ha (-(1 / 2))).of_norm_bounded fun k ↦ by
      simp only [q₂, Real.norm_eq_abs, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
        abs_of_nonneg (gaussianPDFReal_nonneg 0 1 _), sub_eq_add_neg, le_rfl]
  have hg'_split : (∑' k : ℤ, g' k a) = (∑' k : ℤ, q₁ k) - (∑' k : ℤ, q₂ k) := by
    rw [← hq₁_sum.tsum_sub hq₂_sum]
    exact tsum_congr fun k ↦ by simp only [g', q₁, q₂]; ring
  have hq₂_eq : (∑' k : ℤ, q₂ k) = -(∑' k : ℤ, q₁ k) := by
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq, ← tsum_neg]
    refine tsum_congr fun k ↦ ?_
    simp only [Equiv.coe_addRight, q₂, q₁, neg_one_zpow_add_one_asymp, Int.cast_add, Int.cast_one]
    rw [show (k : ℝ) + 1 - 1 / 2 = (k : ℝ) + 1 / 2 by ring]
    ring
  have hq₁_nat : Summable (fun n : ℕ ↦ q₁ n) := hq₁_sum.comp_injective Nat.cast_injective
  have hq₁_neg : Summable (fun n : ℕ ↦ q₁ (-((n : ℤ) + 1))) :=
    hq₁_sum.comp_injective fun _ _ hmn ↦ Int.ofNat.inj (add_right_cancel (neg_inj.mp hmn))
  have hq₁_symm : ∀ n : ℕ, q₁ (-((n : ℤ) + 1)) = q₁ n := by
    intro n
    simp only [q₁, neg_one_zpow_neg_asymp, neg_one_zpow_add_one_asymp, zpow_natCast, Int.cast_neg,
      Int.cast_add, Int.cast_natCast, Int.cast_one, gaussianPDFReal_std_eq_asymp]
    rw [show (-((n : ℝ) + 1) + 1 / 2) = -((n : ℝ) + 1 / 2) by ring,
      show (-((n : ℝ) + 1 / 2) * a) ^ 2 = (((n : ℝ) + 1 / 2) * a) ^ 2 by ring]
    ring
  rw [hg'_split, hq₂_eq, sub_neg_eq_add, ← two_mul,
    tsum_of_nat_of_neg_add_one hq₁_nat hq₁_neg, tsum_congr hq₁_symm, ← two_mul,
    ← tsum_mul_left, ← tsum_mul_left]
  have hterm_nat : ∀ n : ℕ,
      (2 : ℝ) * (2 * q₁ n) =
        (2 / Real.sqrt (2 * Real.pi)) *
          ((-1 : ℝ) ^ n * ((1 + 2 * (n : ℝ)) *
            Real.exp (-(1 + 2 * (n : ℝ)) ^ 2 * (a ^ 2 / 8)))) := by
    intro n
    simp only [q₁, zpow_natCast, Int.cast_natCast, gaussianPDFReal_std_eq_asymp]
    rw [show -(((n : ℝ) + 1 / 2) * a) ^ 2 / 2 = -(1 + 2 * (n : ℝ)) ^ 2 * (a ^ 2 / 8) by ring]
    ring
  rw [tsum_congr hterm_nat, tsum_mul_left, oddWeightSeries]

/-- Strict monotonicity of `thresholdG` on $(0, \infty)$. -/
theorem strictMonoOn_thresholdG : StrictMonoOn thresholdG (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) contDiffOn_thresholdG.continuousOn ?_
  intro a ha
  rw [interior_Ioi] at ha
  have ha0 : 0 < a := ha
  rcases le_total a (Real.sqrt (2 * Real.pi)) with hsmall | hlarge
  · rw [(hasDerivAt_thresholdG_small ha0).deriv]
    have hsq : a ^ 2 ≤ 2 * Real.pi := by
      calc
        a ^ 2 ≤ (Real.sqrt (2 * Real.pi)) ^ 2 := sq_le_sq' (by linarith) hsmall
        _ = 2 * Real.pi := Real.sq_sqrt (by positivity)
    have ht : 3 / 4 ≤ Real.pi ^ 2 / (2 * a ^ 2) := by
      have h1 : Real.pi / 4 ≤ Real.pi ^ 2 / (2 * a ^ 2) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [Real.pi_pos]
      linarith [Real.pi_gt_three]
    exact mul_pos (by positivity) (oddWeightSeries_pos_of_three_div_four_le ht)
  · rw [(hasDerivAt_thresholdG_large ha0).deriv]
    have hsq : 2 * Real.pi ≤ a ^ 2 := by
      calc
        2 * Real.pi = (Real.sqrt (2 * Real.pi)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
        _ ≤ a ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg (2 * Real.pi)]) hlarge
    exact mul_pos (by positivity)
      (oddWeightSeries_pos_of_three_div_four_le (by linarith [Real.pi_gt_three]))

/-- Right-hand limit $\lim_{a \to 0^+} G(a) = 0$. -/
theorem tendsto_thresholdG_nhdsGT_zero :
    Filter.Tendsto thresholdG (𝓝[>] 0) (𝓝 0) := by
  have hsq : Tendsto (fun a : ℝ ↦ 2 * a ^ 2) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using ((by fun_prop : Continuous fun a : ℝ ↦ 2 * a ^ 2).tendsto 0).mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact mul_pos two_pos (sq_pos_of_pos ha)
  have hneg : Tendsto (fun a : ℝ ↦ -Real.pi ^ 2 / (2 * a ^ 2)) (𝓝[>] 0) atBot := by
    simpa only [Function.comp_def, div_eq_mul_inv] using
      (tendsto_inv_nhdsGT_zero.comp hsq).const_mul_atTop_of_neg
        (by linarith [sq_pos_of_pos Real.pi_pos] : -Real.pi ^ 2 < 0)
  have hexp : Tendsto (fun a : ℝ ↦ (4 / Real.pi) * Real.exp (-Real.pi ^ 2 / (2 * a ^ 2)))
      (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (Real.tendsto_exp_atBot.comp hneg).const_mul (4 / Real.pi)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with _ ha using (thresholdG_pos ha).le
  · filter_upwards [self_mem_nhdsWithin] with _ ha using (thresholdG_lt_four_div_pi_mul_exp ha).le

/-- Upper-tail limit $\lim_{a \to +\infty} G(a) = 1$. -/
theorem tendsto_thresholdG_atTop :
    Filter.Tendsto thresholdG Filter.atTop (𝓝 1) := by
  have hlower : ∀ {a : ℝ}, 0 < a →
      2 * (gaussianReal 0 1).real (Ico (-a / 2) (a / 2)) - 1 ≤ thresholdG a := by
    intro a ha
    let p : ℤ → ℝ := fun k ↦
      (gaussianReal 0 1).real (Ico ((k : ℝ) * a - a / 2) ((k : ℝ) * a + a / 2))
    let q : ℤ → ℝ := fun k ↦ (-1 : ℝ) ^ k * p k
    have hp_sum : Summable p := (hasSum_bin_prob_one ha).summable
    have hq_sum : Summable q := (hasSum_bin_prob_thresholdG ha).summable
    have hp_split : (∑' n : ℕ, p ((n : ℤ) + 1)) + p 0 + (∑' n : ℕ, p (-((n : ℤ) + 1))) = 1 := by
      rw [← tsum_int_split_zero hp_sum, (hasSum_bin_prob_one ha).tsum_eq]
    have hq_split : thresholdG a =
        (∑' n : ℕ, q ((n : ℤ) + 1)) + q 0 + (∑' n : ℕ, q (-((n : ℤ) + 1))) := by
      rw [← thresholdG_eq_tsum_bin_prob ha, ← tsum_int_split_zero hq_sum]
    have hbound : ∀ s : ℕ → ℤ, Function.Injective s →
        -(∑' n : ℕ, p (s n)) ≤ ∑' n : ℕ, q (s n) := by
      intro s hs
      rw [← tsum_neg]
      refine (hp_sum.comp_injective hs).neg.tsum_le_tsum (fun n ↦ ?_) (hq_sum.comp_injective hs)
      have hle := neg_abs_le (q (s n))
      have hp_nonneg : 0 ≤ p (s n) := measureReal_nonneg
      have habs : |q (s n)| = p (s n) := by
        simp only [q, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
        exact abs_of_nonneg hp_nonneg
      linarith
    have h1 := hbound (fun n : ℕ ↦ (n : ℤ) + 1)
      fun _ _ hmn ↦ Int.ofNat.inj (add_right_cancel hmn)
    have h2 := hbound (fun n : ℕ ↦ -((n : ℤ) + 1))
      fun _ _ hmn ↦ Int.ofNat.inj (add_right_cancel (neg_inj.mp hmn))
    have hq0 : q 0 = p 0 := by simp [q]
    have hp0 : p 0 = (gaussianReal 0 1).real (Ico (-a / 2) (a / 2)) := by
      simp only [p, Int.cast_zero, zero_mul, zero_sub, zero_add]; congr 2; ring
    linarith
  have hp0_tendsto :
      Tendsto (fun a : ℝ ↦ (gaussianReal 0 1).real (Ico (-a / 2) (a / 2))) atTop (𝓝 1) := by
    have hmono : Monotone (fun a : ℝ ↦ Ico (-a / 2) (a / 2)) :=
      fun _ _ hab ↦ Ico_subset_Ico (by linarith) (by linarith)
    have hunion : (⋃ n : ℕ, Ico (-(n : ℝ) / 2) ((n : ℝ) / 2)) = univ := by
      ext x
      simp only [mem_iUnion, mem_Ico, mem_univ, iff_true]
      obtain ⟨n, hn⟩ := exists_nat_gt (2 * |x|)
      obtain ⟨hx1, hx2⟩ := abs_lt.mp (show |x| < (n : ℝ) / 2 by linarith)
      exact ⟨n, by linarith, hx2⟩
    have hseq_enn := MeasureTheory.tendsto_measure_iUnion_atTop (μ := gaussianReal 0 1)
      (fun _ _ hmn ↦ hmono (Nat.cast_le.mpr hmn))
    rw [hunion, measure_univ] at hseq_enn
    have hseq : Tendsto (fun n : ℕ ↦ (gaussianReal 0 1).real (Ico (-(n : ℝ) / 2) ((n : ℝ) / 2)))
        atTop (𝓝 1) := by
      simpa only [Function.comp_def, measureReal_def, ENNReal.toReal_one] using
        (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hseq_enn
    have hreal_mono : Monotone (fun a : ℝ ↦ (gaussianReal 0 1).real (Ico (-a / 2) (a / 2))) :=
      fun _ _ hab ↦ measureReal_mono (hmono hab) (measure_ne_top _ _)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hseq.comp tendsto_nat_floor_atTop)
      tendsto_const_nhds ?_ (Eventually.of_forall fun _ ↦ measureReal_le_one)
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with a ha
    exact hreal_mono (Nat.floor_le ha)
  have hlow_tendsto :
      Tendsto (fun a : ℝ ↦ 2 * (gaussianReal 0 1).real (Ico (-a / 2) (a / 2)) - 1)
        atTop (𝓝 1) := by
    have h := (hp0_tendsto.const_mul 2).sub_const 1
    norm_num at h
    exact h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_tendsto tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ ha using hlower ha
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with _ ha using (thresholdG_lt_one ha).le

/-! ### Hypercube Scaling Asymptotics for $a_n = c / \sqrt{\ln n}$ -/

private lemma exp_neg_pi_sq_div_two_sq_eq_rpow {c : ℝ} (hc0 : 0 < c) {n : ℕ} (hn : 2 ≤ n) :
    Real.exp (-Real.pi ^ 2 / (2 * (c / Real.sqrt (Real.log (n : ℝ))) ^ 2)) =
      (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  rw [div_pow, Real.sq_sqrt hlog.le, Real.rpow_def_of_pos (by linarith)]
  congr 1
  field_simp [hc0.ne', hlog.ne']

/-- Eventual power-law lower bound on $G(c / \sqrt{\ln n})$ for any $c > 0$:
for all sufficiently large $n$, $n^{-\pi^2 / (2 c^2)} < G(c / \sqrt{\ln n})$. -/
theorem eventually_rpow_lt_thresholdG_div_sqrt_log {c : ℝ} (hc0 : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) <
        thresholdG (c / Real.sqrt (Real.log n)) := by
  have hlog_atTop : Tendsto (fun n : ℕ ↦ Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hexp_zero : Tendsto
      (fun n : ℕ ↦ Real.exp ((-4 * Real.pi ^ 2 / c ^ 2) * Real.log (n : ℝ))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      (hlog_atTop.const_mul_atTop_of_neg
        (div_neg_of_neg_of_pos (by nlinarith [sq_pos_of_pos Real.pi_pos]) (sq_pos_of_pos hc0)))
  have hfactor : Tendsto
      (fun n : ℕ ↦ (4 / Real.pi) *
        (1 - (1 / 3) * Real.exp ((-4 * Real.pi ^ 2 / c ^ 2) * Real.log (n : ℝ))))
      atTop (𝓝 (4 / Real.pi)) := by
    convert ((hexp_zero.const_mul (1 / 3)).const_sub 1).const_mul (4 / Real.pi) using 2
    ring
  have h4pi : (1 : ℝ) < 4 / Real.pi := (one_lt_div Real.pi_pos).mpr Real.pi_lt_four
  filter_upwards [(tendsto_order.mp hfactor).1 1 h4pi, eventually_ge_atTop 2] with n hgt hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  set a : ℝ := c / Real.sqrt (Real.log (n : ℝ))
  have ha : 0 < a := div_pos hc0 (Real.sqrt_pos.mpr hlog)
  have hexp4 : Real.exp (-4 * Real.pi ^ 2 / a ^ 2) =
      Real.exp ((-4 * Real.pi ^ 2 / c ^ 2) * Real.log (n : ℝ)) := by
    congr 1
    simp only [a, div_pow, Real.sq_sqrt hlog.le]
    field_simp [hc0.ne', hlog.ne']
  have hlow := four_div_pi_mul_exp_mul_lt_thresholdG ha
  rw [exp_neg_pi_sq_div_two_sq_eq_rpow hc0 hn, hexp4] at hlow
  calc
    (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))
      < ((4 / Real.pi) *
          (1 - (1 / 3) * Real.exp ((-4 * Real.pi ^ 2 / c ^ 2) * Real.log (n : ℝ)))) *
          (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) :=
        lt_mul_of_one_lt_left (Real.rpow_pos_of_pos (by linarith) _) hgt
    _ = (4 / Real.pi) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) *
          (1 - (1 / 3) * Real.exp ((-4 * Real.pi ^ 2 / c ^ 2) * Real.log (n : ℝ))) := by ring
    _ < thresholdG a := hlow

/-- Divergence $\sqrt{n}\, G(c / \sqrt{\ln n}) \to +\infty$ as $n \to \infty$ for $c > \pi$. -/
theorem tendsto_sqrt_mul_thresholdG_div_sqrt_log_atTop {c : ℝ} (hc : Real.pi < c) :
    Filter.Tendsto
      (fun n : ℕ ↦ Real.sqrt n * thresholdG (c / Real.sqrt (Real.log n)))
      Filter.atTop Filter.atTop := by
  have hc0 : 0 < c := Real.pi_pos.trans hc
  have hexp_pos : 0 < 1 / 2 - Real.pi ^ 2 / (2 * c ^ 2) := by
    have hsq : Real.pi ^ 2 < c ^ 2 := sq_lt_sq' (by linarith [Real.pi_pos]) hc
    have hdiv : Real.pi ^ 2 / (2 * c ^ 2) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  refine tendsto_atTop_mono' atTop ?_
    ((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_rpow_lt_thresholdG_div_sqrt_log hc0, eventually_ge_atTop 1]
    with n hlt hn
  have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  calc
    (n : ℝ) ^ (1 / 2 - Real.pi ^ 2 / (2 * c ^ 2))
      = (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) := by
          rw [sub_eq_add_neg, Real.rpow_add hn0, neg_div]
    _ = Real.sqrt (n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) := by rw [← Real.sqrt_eq_rpow]
    _ ≤ Real.sqrt (n : ℝ) * thresholdG (c / Real.sqrt (Real.log (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hlt.le (Real.sqrt_nonneg _)

/-- Explicit quantitative lower bound on $(1 - G(c / \sqrt{\ln n}))^n$ for $0 < c < \pi / \sqrt{2}$
and $n \ge 2$:
$1 - \frac{4}{\pi} n^{1 - \pi^2 / (2 c^2)} < (1 - G(c / \sqrt{\ln n}))^n$. -/
theorem one_sub_four_div_pi_mul_rpow_lt_one_sub_thresholdG_pow {c : ℝ} (hc0 : 0 < c)
    (hc : c < Real.pi / Real.sqrt 2) {n : ℕ} (hn : 2 ≤ n) :
    1 - (4 / Real.pi) * (n : ℝ) ^ (1 - Real.pi ^ 2 / (2 * c ^ 2)) <
      (1 - thresholdG (c / Real.sqrt (Real.log n))) ^ n := by
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hn1 : (1 : ℝ) < (n : ℝ) := by linarith
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  set a : ℝ := c / Real.sqrt (Real.log (n : ℝ))
  have ha : 0 < a := div_pos hc0 (Real.sqrt_pos.mpr hlog)
  set x : ℝ := (4 / Real.pi) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2))
  have hG_lt_x : thresholdG a < x := by
    have h := thresholdG_lt_four_div_pi_mul_exp ha
    rwa [exp_neg_pi_sq_div_two_sq_eq_rpow hc0 hn] at h
  have h2c : 2 * c ^ 2 < Real.pi ^ 2 := by
    have hmul : c * Real.sqrt 2 < Real.pi := (lt_div_iff₀ (Real.sqrt_pos.mpr two_pos)).mp hc
    have hsq : (c * Real.sqrt 2) ^ 2 < Real.pi ^ 2 :=
      sq_lt_sq' (by nlinarith [Real.sqrt_nonneg 2, Real.pi_pos]) hmul
    rw [mul_pow, Real.sq_sqrt zero_le_two] at hsq
    linarith
  have hexp_lt : -Real.pi ^ 2 / (2 * c ^ 2) < -1 := by
    rw [neg_div]
    linarith [(one_lt_div (by positivity : 0 < 2 * c ^ 2)).mpr h2c]
  have hrpow_lt : (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) < 1 / 2 := by
    calc
      (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) < (n : ℝ) ^ (-1 : ℝ) :=
        Real.rpow_lt_rpow_of_exponent_lt hn1 hexp_lt
      _ = ((n : ℝ))⁻¹ := Real.rpow_neg_one (n : ℝ)
      _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ two_pos hn2
      _ = 1 / 2 := by norm_num
  have hx_lt_one : x < 1 := by
    calc
      x < (4 / Real.pi) * (1 / 2) := mul_lt_mul_of_pos_left hrpow_lt (by positivity)
      _ = 2 / Real.pi := by ring
      _ < 1 := (div_lt_one Real.pi_pos).mpr (by linarith [Real.pi_gt_three])
  have hpow_lt : (1 - x) ^ n < (1 - thresholdG a) ^ n :=
    pow_lt_pow_left₀ (by linarith) (by linarith) (by omega)
  have hbern : 1 + (n : ℝ) * (-x) ≤ (1 + (-x)) ^ n :=
    one_add_mul_le_pow (by linarith) n
  have hnx : 1 + (n : ℝ) * (-x) =
      1 - (4 / Real.pi) * (n : ℝ) ^ (1 - Real.pi ^ 2 / (2 * c ^ 2)) := by
    simp only [x]
    have hpow : (n : ℝ) * (n : ℝ) ^ (-Real.pi ^ 2 / (2 * c ^ 2)) =
        (n : ℝ) ^ (1 - Real.pi ^ 2 / (2 * c ^ 2)) := by
      rw [sub_eq_add_neg, Real.rpow_add hn0, Real.rpow_one, neg_div]
    linear_combination -(4 / Real.pi) * hpow
  rw [← hnx]
  exact hbern.trans_lt (by simpa only [sub_eq_add_neg] using hpow_lt)

end Papers.arxiv_2408_06166

end
