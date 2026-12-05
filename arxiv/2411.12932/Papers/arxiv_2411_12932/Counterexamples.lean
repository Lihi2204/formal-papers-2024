module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander G. Ramm, "On the Laplace
   transform", arXiv:2411.12932v1, https://arxiv.org/abs/2411.12932v1. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12932.Defs
public import PaperLib.Analysis.LaplaceTransform.BromwichHalfPlane
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Analysis.Complex.HalfPlaneHardy.HardySpace
import PaperLib.Analysis.Complex.HalfPlaneHardy.SzegoJensen
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2411_12932.BoundaryTransforms
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.LpSpace

/-!
# Counterexamples Refuting Theorem 1 and Lemma 1 (`arXiv:2411.12932`)

Formalizes counterexamples refuting Theorem 1 and Lemma 1 of Alexander G. Ramm, "On the Laplace
transform" (`arXiv:2411.12932`), and non-vacuity witnesses on `positiveWitnessFunc σ₀`, using
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
`counterexampleFunc_theorem1Hypotheses`, `counterexampleFunc_verticalIntegrable`,
`theorem1_disproof`, `theorem1_statement_disproof`, `theorem1_eq2_only_disproof_literal`,
`theorem1_zero_neg_disproof`, `lemma1_disproof`, `theorem1_hypotheses_nonvacuous`,
`lemma1_hypotheses_nonvacuous`, `theorem1_repaired_nonvacuous`, `lemma1_repaired_nonvacuous`.

## Source correspondence

In `main.tex` (`arXiv:2411.12932`):
- Section 1 (`\label{S:1}`, Theorem 1, `\label{e1}`–`\label{e3}`, `\label{e15}`):
  `theorem1_disproof`, `theorem1_statement_disproof`, `theorem1_eq2_only_disproof_literal`,
  `theorem1_zero_neg_disproof`, `theorem1_hypotheses_nonvacuous`,
  `theorem1_repaired_nonvacuous`.
- Section 2(c) (`\label{S:2}`, Lemma 1): `lemma1_disproof`, `lemma1_hypotheses_nonvacuous`,
  `lemma1_repaired_nonvacuous`.

## Formalization notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2411_12932

noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped FourierTransform Real

/-! ### Auxiliary Estimates for the Counterexample Function -/

private lemma vertical_point_ne (σ₀ : ℝ) {s : ℝ} (hs : s ≠ 0) (σ : ℝ) :
    (σ : ℂ) + (s : ℂ) * I ≠ (σ₀ : ℂ) := fun h ↦ hs (by simpa using congrArg Complex.im h)

private lemma add_one_mul_I_sq_ne_zero {σ₀ σ : ℝ} (_ : σ₀ ≤ σ) (s : ℝ) :
    ((σ : ℂ) + (s : ℂ) * I - (σ₀ : ℂ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 fun h ↦ by
  have hre := congrArg Complex.re h
  simp only [add_re, sub_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
    sub_self, add_zero, one_re, zero_re] at hre; linarith

private lemma counterexampleFunc_shift (σ₀ : ℝ) (p : ℂ) :
    counterexampleFunc σ₀ p = counterexampleFunc 0 (p - (σ₀ : ℂ)) := by
  by_cases hp : p = (σ₀ : ℂ)
  · subst hp; rw [sub_self, ← Complex.ofReal_zero]; simp only [counterexampleFunc_at_abscissa]
  · rw [counterexampleFunc_of_ne hp, counterexampleFunc_of_ne
      (by simpa [sub_eq_zero] using hp : p - (σ₀ : ℂ) ≠ ((0 : ℝ) : ℂ))]; simp

private lemma counterexampleFunc_vertical_shift (σ₀ s : ℝ) :
    counterexampleFunc σ₀ ((σ₀ : ℂ) + (s : ℂ) * I) = counterexampleFunc 0 ((s : ℂ) * I) := by
  rw [counterexampleFunc_shift]; simp

private lemma counterexampleFunc_vertical_of_ne (σ₀ : ℝ) {s : ℝ} (hs : s ≠ 0) :
    counterexampleFunc σ₀ ((σ₀ : ℂ) + (s : ℂ) * I) =
      ((Real.exp (-(s ^ 2)⁻¹) : ℝ) : ℂ) / ((1 : ℂ) + (s : ℂ) * I) ^ 2 := by
  rw [counterexampleFunc_of_ne (vertical_point_ne σ₀ hs σ₀)]
  have hsq : (((s : ℂ) * I) ^ 2)⁻¹ = ((-(s ^ 2)⁻¹ : ℝ) : ℂ) := by
    rw [mul_pow, Complex.I_sq, mul_neg_one]; push_cast; ring
  rw [show ((σ₀ : ℂ) + (s : ℂ) * I) - (σ₀ : ℂ) = (s : ℂ) * I by ring, hsq,
    ← Complex.ofReal_exp, add_comm ((s : ℂ) * I) 1]

private lemma norm_one_add_mul_I_sq (s : ℝ) : ‖(1 : ℂ) + (s : ℂ) * I‖ ^ 2 = 1 + s ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; simp [sq]

private lemma norm_counterexampleFunc_vertical_le (σ₀ s : ℝ) :
    ‖counterexampleFunc σ₀ ((σ₀ : ℂ) + (s : ℂ) * I)‖ ≤ (1 + s ^ 2)⁻¹ := by
  by_cases hs : s = 0
  · subst hs; simp [counterexampleFunc_at_abscissa]
  · rw [counterexampleFunc_vertical_of_ne σ₀ hs, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_one_add_mul_I_sq, ← one_div (1 + s ^ 2)]
    exact div_le_div_of_nonneg_right (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (inv_nonneg.mpr (sq_nonneg s)))) (add_nonneg zero_le_one (sq_nonneg s))

private lemma norm_counterexampleFunc_vertical_sq_le (s : ℝ) :
    ‖counterexampleFunc 0 ((s : ℂ) * I)‖ ^ 2 ≤ (1 + s ^ 2)⁻¹ := by
  have h1 := norm_counterexampleFunc_vertical_le 0 s; simp only [ofReal_zero, zero_add] at h1
  have hle1 : (1 + s ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [sq_nonneg s])
  exact (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    (by nlinarith [show (0 : ℝ) ≤ (1 + s ^ 2)⁻¹ by positivity])

private lemma continuous_counterexampleFunc_vertical (σ₀ : ℝ) :
    Continuous (fun s : ℝ ↦ counterexampleFunc σ₀ ((σ₀ : ℂ) + (s : ℂ) * I)) := by
  rw [continuous_iff_continuousAt]; intro s₀; by_cases hs₀ : s₀ = 0
  · subst hs₀; rw [ContinuousAt, show counterexampleFunc σ₀ ((σ₀ : ℂ) + ((0 : ℝ) : ℂ) * I) = 0 by
      simp [counterexampleFunc_at_abscissa], Metric.tendsto_nhds_nhds]
    have hexp : Tendsto (fun s : ℝ ↦ Real.exp (-(s ^ 2)⁻¹)) (𝓝[≠] 0) (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (tendsto_inv_nhdsGT_zero.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
          (by simpa using ((continuous_pow 2 (M := ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds)
          (eventually_nhdsWithin_of_forall fun _ hs ↦ sq_pos_of_ne_zero hs))))
    intro ε hε; obtain ⟨δ, hδ, h⟩ := Metric.tendsto_nhdsWithin_nhds.mp hexp ε hε
    refine ⟨δ, hδ, fun {s} hs ↦ ?_⟩; rw [dist_zero_right]; rcases eq_or_ne s 0 with rfl | hne
    · simpa [counterexampleFunc_at_abscissa] using hε
    · have hbd : ‖counterexampleFunc σ₀ ((σ₀ : ℂ) + (s : ℂ) * I)‖ ≤ Real.exp (-(s ^ 2)⁻¹) := by
        rw [counterexampleFunc_vertical_of_ne σ₀ hne, norm_div, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le, norm_one_add_mul_I_sq]
        exact div_le_self (Real.exp_pos _).le (by linarith [sq_nonneg s])
      exact hbd.trans_lt (by
        simpa [Real.dist_0_eq_abs, abs_of_pos (Real.exp_pos _)] using h hne hs)
  · refine ContinuousAt.congr ?_ (eventually_nhds_iff.mpr ⟨{0}ᶜ, fun s hs ↦
        (counterexampleFunc_vertical_of_ne σ₀ hs).symm, isOpen_ne, hs₀⟩)
    have hden_ne : ((1 : ℂ) + (s₀ : ℂ) * I) ^ 2 ≠ 0 := by
      convert add_one_mul_I_sq_ne_zero (le_rfl : (0 : ℝ) ≤ 0) s₀ using 2; ring
    exact (Complex.continuous_ofReal.continuousAt.comp
      (((continuousAt_id.pow 2).inv₀ (pow_ne_zero 2 hs₀)).neg.rexp)).div (by fun_prop) hden_ne

private lemma counterexampleFunc_analyticOnNhd (σ₀ : ℝ) :
    AnalyticOnNhd ℂ (counterexampleFunc σ₀) {p : ℂ | σ₀ < p.re} := fun p hp ↦ by
  have hp_ne : p ≠ (σ₀ : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp only [ofReal_re] at this; linarith [show σ₀ < p.re from hp]
  have hplus_ne : (p - (σ₀ : ℂ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 fun h ↦ by
    have hre := congrArg Complex.re h
    simp only [add_re, sub_re, ofReal_re, one_re, zero_re] at hre; linarith [show σ₀ < p.re from hp]
  have hsub : AnalyticAt ℂ (fun q : ℂ ↦ q - (σ₀ : ℂ)) p := analyticAt_id.sub analyticAt_const
  refine ((((hsub.pow 2).inv (pow_ne_zero 2 (sub_ne_zero.mpr hp_ne))).cexp).div
    ((hsub.add analyticAt_const).pow 2) hplus_ne).congr ?_
  filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds hp] with q hq
  exact (counterexampleFunc_of_ne fun h ↦ by
    have := congrArg Complex.re h; simp only [ofReal_re] at this
    linarith [show σ₀ < q.re from hq]).symm

private lemma counterexampleFunc_norm_le_of_dist_ge (σ₀ : ℝ) {p : ℂ} (hp : 2 ≤ ‖p - (σ₀ : ℂ)‖) :
    ‖counterexampleFunc σ₀ p‖ ≤ Real.exp 1 / (‖p - (σ₀ : ℂ)‖ - 1) ^ 2 := by
  have hp_ne : p ≠ (σ₀ : ℂ) := fun h ↦ by rw [h, sub_self, norm_zero] at hp; linarith
  rw [counterexampleFunc_of_ne hp_ne, norm_div, norm_pow, Complex.norm_exp]
  have hexp_le : Real.exp (((p - (σ₀ : ℂ)) ^ 2)⁻¹).re ≤ Real.exp 1 := by
    refine Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans ?_)
    rw [norm_inv, norm_pow]; exact inv_le_one_of_one_le₀ (by nlinarith)
  have hden_ge : ‖p - (σ₀ : ℂ)‖ - 1 ≤ ‖p - (σ₀ : ℂ) + 1‖ := by
    simpa only [sub_neg_eq_add, norm_neg, norm_one] using norm_sub_norm_le (p - (σ₀ : ℂ)) (-1 : ℂ)
  exact div_le_div₀ (Real.exp_pos 1).le hexp_le (sq_pos_of_pos (by linarith))
    (pow_le_pow_left₀ (by linarith) hden_ge 2)

private lemma tendsto_rpow_three_halves_mul_zero {F : ℂ → ℂ} (C : ℝ)
    (hb : ∀ p : ℂ, 0 < p.re → 2 ≤ ‖p‖ → ‖F p‖ ≤ C * (‖p‖ ^ (2 : ℝ))⁻¹) :
    Tendsto (fun p : ℂ ↦ ‖p‖ ^ (3 / 2 : ℝ) * ‖F p‖)
      (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hnorm : Tendsto (fun p : ℂ ↦ ‖p‖) (cocompact ℂ ⊓ 𝓟 {p : ℂ | 0 < p.re}) atTop :=
    (tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left
  refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa using (tendsto_const_nhds (x := C)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2⁻¹)).comp hnorm))
  filter_upwards [hnorm.eventually (eventually_ge_atTop 2),
    eventually_inf_principal.mpr (.of_forall fun _ hp ↦ hp)] with p hp2 hpre
  rw [norm_mul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg p) _), Real.norm_eq_abs,
    abs_norm]; have hp0 : 0 < ‖p‖ := by linarith
  have hrpow : ‖p‖ ^ (3 / 2 : ℝ) * (‖p‖ ^ (2 : ℝ))⁻¹ = ‖p‖ ^ (-(2⁻¹ : ℝ)) := by
    rw [← Real.rpow_neg hp0.le, ← Real.rpow_add hp0]; norm_num
  calc ‖p‖ ^ (3 / 2 : ℝ) * ‖F p‖ ≤ ‖p‖ ^ (3 / 2 : ℝ) * (C * (‖p‖ ^ (2 : ℝ))⁻¹) :=
        mul_le_mul_of_nonneg_left (hb p hpre hp2) (Real.rpow_nonneg (norm_nonneg p) _)
    _ = C * ‖p‖ ^ (-(2⁻¹ : ℝ)) := by rw [← hrpow]; ring

/-! ### Hypotheses and Vertical Integrability of `counterexampleFunc` -/

/-- `counterexampleFunc σ₀` enjoys analyticity on $\mathrm{Re}(p) > \sigma_0$, vertical
boundary limits for almost every $s \in \mathbb{R}$, and uniform decay at infinity on
$\mathrm{Re}(p) \ge \sigma_0$ for every $\sigma_0 \ge 0$. -/
theorem counterexampleFunc_theorem1Hypotheses (σ₀ : ℝ) (hσ₀ : 0 ≤ σ₀) :
    Theorem1Hypotheses σ₀ (counterexampleFunc σ₀) := by
  rw [theorem1Hypotheses_iff]; refine ⟨hσ₀, counterexampleFunc_analyticOnNhd σ₀, ?_, ?_⟩
  · rw [hasBoundaryLimitsAE_iff]
    filter_upwards [show ∀ᵐ s : ℝ ∂volume, s ≠ 0 by rw [ae_iff]; simp] with s hs
    rw [show (fun σ : ℝ ↦ counterexampleFunc σ₀ ((σ : ℂ) + (s : ℂ) * I)) = fun σ : ℝ ↦
        Complex.exp ((((σ : ℂ) + (s : ℂ) * I - (σ₀ : ℂ)) ^ 2)⁻¹) /
          ((σ : ℂ) + (s : ℂ) * I - (σ₀ : ℂ) + 1) ^ 2 from
      funext fun σ ↦ counterexampleFunc_of_ne (vertical_point_ne σ₀ hs σ),
      counterexampleFunc_of_ne (vertical_point_ne σ₀ hs σ₀)]
    have hdiff_ne : (((σ₀ : ℂ) + (s : ℂ) * I - (σ₀ : ℂ)) ^ 2) ≠ 0 := by
      rw [show (σ₀ : ℂ) + (s : ℂ) * I - (σ₀ : ℂ) = (s : ℂ) * I by ring]
      exact pow_ne_zero 2 (mul_ne_zero (Complex.ofReal_ne_zero.mpr hs) I_ne_zero)
    have hsub : ContinuousAt (fun σ : ℝ ↦ (σ : ℂ) + (s : ℂ) * I - (σ₀ : ℂ)) σ₀ := by fun_prop
    exact ((((hsub.pow 2).inv₀ hdiff_ne).cexp).div ((hsub.add continuousAt_const).pow 2)
      (add_one_mul_I_sq_ne_zero le_rfl s)).tendsto.mono_left nhdsWithin_le_nhds
  · rw [hasUniformHalfPlaneDecay_iff]; refine Tendsto.mono_left ?_ inf_le_left
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm_top : Tendsto (fun p : ℂ ↦ ‖p‖) (cocompact ℂ) atTop :=
      tendsto_norm_cocompact_atTop (E := ℂ)
    have hinv : Tendsto (fun p : ℂ ↦ ((‖p‖ - |σ₀| - 1) ^ 2)⁻¹) (cocompact ℂ) (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp (by
        simpa only [sub_eq_add_neg, add_assoc] using (hnorm_top.atTop_add tendsto_const_nhds)))
    refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _) ?_ (by
      simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := Real.exp 1)).mul hinv)
    filter_upwards [hnorm_top.eventually (eventually_ge_atTop (|σ₀| + 2))] with p hp
    have htri : ‖p‖ - |σ₀| ≤ ‖p - (σ₀ : ℂ)‖ := by
      simpa [Complex.norm_real, Real.norm_eq_abs] using norm_sub_norm_le p (σ₀ : ℂ)
    have hsub_pos : 0 < ‖p‖ - |σ₀| - 1 := by linarith
    exact (counterexampleFunc_norm_le_of_dist_ge σ₀ (by linarith)).trans
      (div_le_div_of_nonneg_left (Real.exp_pos 1).le (sq_pos_of_pos hsub_pos)
        (pow_le_pow_left₀ hsub_pos.le (by linarith) 2))

/-- `counterexampleFunc σ₀` is Lebesgue-integrable along the vertical line
$\mathrm{Re}(p) = \sigma_0$ for every $\sigma_0 \in \mathbb{R}$. -/
theorem counterexampleFunc_verticalIntegrable (σ₀ : ℝ) :
    Complex.VerticalIntegrable (counterexampleFunc σ₀) σ₀ :=
  integrable_inv_one_add_sq.mono' (continuous_counterexampleFunc_vertical σ₀).aestronglyMeasurable
    (.of_forall fun s ↦ norm_counterexampleFunc_vertical_le σ₀ s)

/-! ### Fourier Representation of the Bromwich Limit and Half-Plane Disproofs -/

private def counterexampleFourier (ξ : ℝ) : ℂ :=
  counterexampleFunc 0 (((2 * Real.pi * ξ : ℝ) : ℂ) * I)

private lemma integrable_counterexampleFourier : Integrable counterexampleFourier volume :=
  ((integrable_comp_mul_left_iff (fun s : ℝ ↦ counterexampleFunc 0 ((s : ℂ) * I))
    Real.two_pi_pos.ne').mpr ((counterexampleFunc_verticalIntegrable 0).congr
      (.of_forall fun s ↦ by simp))).congr (.of_forall fun _ ↦ rfl)

private lemma memLp_two_counterexampleFourier : MemLp counterexampleFourier 2 volume :=
  (memLp_two_iff_integrable_sq_norm integrable_counterexampleFourier.aestronglyMeasurable).mpr <|
    (integrable_inv_one_add_sq.comp_mul_left' Real.two_pi_pos.ne').mono'
      (integrable_counterexampleFourier.aestronglyMeasurable.norm.pow 2) (.of_forall fun ξ ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_counterexampleFunc_vertical_sq_le _)

private lemma cexp_neg_add_mul_I (σ s t : ℝ) :
    Complex.exp (((-2 * Real.pi * t * (s / (2 * Real.pi)) : ℝ) : ℂ) * I) *
      ((Real.exp (-σ * t) : ℝ) : ℂ) = Complex.exp (-((σ : ℂ) + (s : ℂ) * I) * (t : ℂ)) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1
  field_simp [Real.pi_ne_zero]; push_cast; ring

private lemma bromwichHalfPlane_counterexampleFunc_eq_mul_fourierInv (σ₀ t : ℝ) :
    bromwichHalfPlane σ₀ (counterexampleFunc σ₀) t =
      ((Real.exp (σ₀ * t) : ℝ) : ℂ) * 𝓕⁻ counterexampleFourier t := by
  rw [bromwichHalfPlane_def, verticalLineIntegral_def, Real.fourierInv_eq_fourier_neg,
    Real.fourier_real_eq_integral_exp_smul]
  have hcexp (s : ℝ) : Complex.exp (((σ₀ : ℂ) + (s : ℂ) * I) * (t : ℂ)) =
      ((Real.exp (σ₀ * t) : ℝ) : ℂ) * Complex.exp (((s * t : ℝ) : ℂ) * I) := by
    rw [Complex.ofReal_exp, ← Complex.exp_add]; congr 1; push_cast; ring
  have hpt : (fun s : ℝ ↦ Complex.exp (((σ₀ : ℂ) + (s : ℂ) * I) * (t : ℂ)) *
      counterexampleFunc σ₀ ((σ₀ : ℂ) + (s : ℂ) * I)) = fun s : ℝ ↦ ((Real.exp (σ₀ * t) : ℝ) : ℂ)
        * (Complex.exp (((s * t : ℝ) : ℂ) * I) * counterexampleFunc 0 ((s : ℂ) * I)) :=
    funext fun s ↦ by rw [counterexampleFunc_vertical_shift σ₀ s, hcexp s, mul_assoc]
  have hinner : (fun ξ : ℝ ↦ Complex.exp (((-2 * Real.pi * ξ * (-t) : ℝ) : ℂ) * I) •
      counterexampleFourier ξ) = fun ξ : ℝ ↦ (fun s : ℝ ↦ Complex.exp (((s * t : ℝ) : ℂ) * I) *
        counterexampleFunc 0 ((s : ℂ) * I)) (2 * Real.pi * ξ) := by
    ext ξ; simp only [smul_eq_mul, counterexampleFourier]; congr 3; push_cast; ring
  rw [hpt, integral_const_mul, hinner, Measure.integral_comp_mul_left
    (fun s : ℝ ↦ Complex.exp (((s * t : ℝ) : ℂ) * I) * counterexampleFunc 0 ((s : ℂ) * I))
    (2 * Real.pi), abs_of_pos (inv_pos.mpr Real.two_pi_pos), Complex.real_smul]; push_cast; ring

private lemma continuous_bromwichHalfPlane_counterexampleFunc (σ₀ : ℝ) :
    Continuous (bromwichHalfPlane σ₀ (counterexampleFunc σ₀)) := by
  rw [show bromwichHalfPlane σ₀ (counterexampleFunc σ₀) =
      fun t : ℝ ↦ ((Real.exp (σ₀ * t) : ℝ) : ℂ) * 𝓕⁻ counterexampleFourier t from
    funext (bromwichHalfPlane_counterexampleFunc_eq_mul_fourierInv σ₀)]
  exact (Complex.continuous_ofReal.comp (by fun_prop)).mul
    integrable_counterexampleFourier.continuous_fourierInv

private lemma norm_bromwichHalfPlane_counterexampleFunc_le (σ₀ t : ℝ) :
    ‖bromwichHalfPlane σ₀ (counterexampleFunc σ₀) t‖ ≤ (1 / 2 : ℝ) * Real.exp (σ₀ * t) := by
  rw [bromwichHalfPlane_def, verticalLineIntegral_def, norm_mul, one_div, norm_inv,
    ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]
  have hint_le : ‖∫ s : ℝ, Complex.exp (((σ₀ : ℂ) + (s : ℂ) * I) * (t : ℂ)) *
        counterexampleFunc σ₀ ((σ₀ : ℂ) + (s : ℂ) * I)‖ ≤ Real.exp (σ₀ * t) * Real.pi := by
    refine (norm_integral_le_of_norm_le (integrable_inv_one_add_sq.const_mul _)
      (.of_forall fun s ↦ ?_)).trans_eq (by rw [integral_const_mul, integral_univ_inv_one_add_sq])
    rw [norm_mul, Complex.norm_exp, show (((σ₀ : ℂ) + (s : ℂ) * I) * (t : ℂ)).re = σ₀ * t by simp]
    exact mul_le_mul_of_nonneg_left (norm_counterexampleFunc_vertical_le σ₀ s) (Real.exp_pos _).le
  exact (mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq (by
    field_simp [Real.pi_ne_zero])

/-- **Refutation of the bilateral Laplace--Bromwich inversion claim**: for every $\sigma_0 \ge 0$,
`counterexampleFunc σ₀` fulfills `Theorem1Hypotheses σ₀`, yet there is no function
$f : \mathbb{R} \to \mathbb{C}$ representing `counterexampleFunc σ₀` as a Laplace integral on
$\mathrm{Re}(p) > \sigma_0$ and simultaneously given by the sequential Bromwich limit along
$\mathrm{Re}(q) = \sigma_0$. -/
theorem theorem1_disproof (σ₀ : ℝ) (hσ₀ : 0 ≤ σ₀) :
    Theorem1Hypotheses σ₀ (counterexampleFunc σ₀) ∧
      ¬ ∃ f : ℝ → ℂ,
        (∀ p : ℂ, σ₀ < p.re → counterexampleFunc σ₀ p = LaplaceTransform.complexLaplace f p) ∧
        HasBromwichSeqLimit σ₀ (counterexampleFunc σ₀) f := by
  refine ⟨counterexampleFunc_theorem1Hypotheses σ₀ hσ₀, ?_⟩; rintro ⟨f, hlap, hbrom⟩
  have hf_eq := hbrom.eq_bromwichHalfPlane (counterexampleFunc_verticalIntegrable σ₀)
  let p : ℂ := ((σ₀ + 1 / 2 : ℝ) : ℂ); have hp_val := hlap p (by simp [p])
  have hp_ne : p ≠ (σ₀ : ℂ) := fun h ↦ by have hre := congrArg Complex.re h; simp [p] at hre
  have hnorm_lhs : 1 < ‖counterexampleFunc σ₀ p‖ := by
    rw [counterexampleFunc_of_ne hp_ne, show p - (σ₀ : ℂ) = ((1 / 2 : ℝ) : ℂ) by simp [p],
      show ((1 / 2 : ℝ) : ℂ) + 1 = ((3 / 2 : ℝ) : ℂ) by push_cast; norm_num, norm_div, norm_pow,
      Complex.norm_exp, show ((((1 / 2 : ℝ) : ℂ) ^ 2)⁻¹).re = (4 : ℝ) by norm_num,
      Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h4 : (2 : ℝ) ^ 4 ≤ (Real.exp 1) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 4
    rw [← Real.exp_nat_mul] at h4; norm_num at h4 ⊢; linarith
  have hpt_bd (t : ℝ) :
      ‖Complex.exp (-p * (t : ℂ)) * bromwichHalfPlane σ₀ (counterexampleFunc σ₀) t‖ ≤
        (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t) := by
    rw [norm_mul, Complex.norm_exp, show (-p * (t : ℂ)).re = -(σ₀ + 1 / 2) * t by simp [p]]
    exact (mul_le_mul_of_nonneg_left (norm_bromwichHalfPlane_counterexampleFunc_le σ₀ t)
      (Real.exp_pos _).le).trans_eq (by rw [mul_left_comm, ← Real.exp_add]; congr 2; ring)
  have hnorm_rhs : ‖LaplaceTransform.complexLaplace f p‖ ≤ 1 := by
    rw [LaplaceTransform.complexLaplace_def, hf_eq]
    have hdom : IntegrableOn (fun t : ℝ ↦ (1 / 2 : ℝ) * Real.exp (-(1 / 2 : ℝ) * t))
        (Ioi 0) volume := (integrableOn_exp_mul_Ioi (by norm_num) 0).const_mul (1 / 2)
    have hint_f : IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) *
        bromwichHalfPlane σ₀ (counterexampleFunc σ₀) t) (Ioi 0) volume := hdom.mono'
      (((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-p * (t : ℂ))).mul
        (continuous_bromwichHalfPlane_counterexampleFunc σ₀)).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ hpt_bd t)
    exact ((norm_integral_le_integral_norm _).trans (setIntegral_mono_on hint_f.norm hdom
      measurableSet_Ioi fun t _ ↦ hpt_bd t)).trans_eq
      (by rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num) 0]; norm_num)
  rw [hp_val] at hnorm_lhs; linarith

/-- Corollary refuting `Theorem1Conclusions` under the sequential decay hypothesis. -/
theorem theorem1_statement_disproof (σ₀ : ℝ) (hσ₀ : 0 ≤ σ₀) :
    LiteralTheorem1Hypotheses σ₀ (counterexampleFunc σ₀) ∧
      ¬ ∃ f : ℝ → ℂ, Theorem1Conclusions σ₀ (counterexampleFunc σ₀) f := by
  have hmain := theorem1_disproof σ₀ hσ₀; refine ⟨hmain.1.toLiteral, fun ⟨f, hf⟩ ↦ ?_⟩
  rw [theorem1Conclusions_iff] at hf; exact hmain.2 ⟨f, fun p hp ↦ (hf.1 p hp).2, hf.2⟩

/-- **Refutation of unilateral Laplace representation under sequential decay**:
`fun p ↦ Complex.exp (-p)` fulfills `LiteralTheorem1Hypotheses 0`, yet is not the
unilateral Laplace integral of any function $f : \mathbb{R} \to \mathbb{C}$. -/
theorem theorem1_eq2_only_disproof_literal :
    LiteralTheorem1Hypotheses 0 (fun p : ℂ ↦ Complex.exp (-p)) ∧
      ¬ ∃ f : ℝ → ℂ, ∀ p : ℂ, 0 < p.re →
        IntegrableOn (fun t : ℝ ↦ Complex.exp (-p * (t : ℂ)) * f t) (Ioi 0) volume ∧
        Complex.exp (-p) = LaplaceTransform.complexLaplace f p := by
  refine ⟨literalTheorem1Hypotheses_iff.mpr ⟨le_rfl, fun _ _ ↦ analyticAt_id.neg.cexp, ?_, ?_⟩,
    ?_⟩
  · rw [hasBoundaryLimitsAE_iff]; exact .of_forall fun s ↦ by
      simpa using ((by fun_prop : Continuous fun σ : ℝ ↦
        Complex.exp (-((σ : ℂ) + (s : ℂ) * I))).tendsto 0).mono_left nhdsWithin_le_nhds
  · rw [hasSeqDecayAtInfinity_iff]
    refine ⟨fun n : ℕ ↦ (n : ℂ), fun n ↦ by simp, by simpa using tendsto_natCast_atTop_atTop, ?_⟩
    rw [show (fun n : ℕ ↦ Complex.exp (-(n : ℂ))) =
        fun n : ℕ ↦ ((Real.exp (-(n : ℝ)) : ℝ) : ℂ) from
      funext fun n ↦ by rw [Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_natCast]]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp tendsto_natCast_atTop_atTop))
  · rintro ⟨f, hf⟩
    let g : ℝ → ℂ := Set.indicator (Ioi 0) (fun t : ℝ ↦ Complex.exp (-(t : ℂ)) * f t)
    have hfourier_eq (s : ℝ) :
        Complex.exp (-((1 : ℂ) + (s : ℂ) * I)) = 𝓕 g (s / (2 * Real.pi)) := by
      rw [(hf _ (by simp : 0 < ((1 : ℂ) + (s : ℂ) * I).re)).2,
        LaplaceTransform.complexLaplace_def, Real.fourier_real_eq_integral_exp_smul,
        ← integral_indicator measurableSet_Ioi]
      refine integral_congr_ae (.of_forall fun t ↦ ?_); dsimp only
      by_cases ht : t ∈ Ioi (0 : ℝ)
      · have hcexp : Complex.exp (-((1 : ℂ) + (s : ℂ) * I) * (t : ℂ)) =
            Complex.exp (((-2 * Real.pi * t * (s / (2 * Real.pi)) : ℝ) : ℂ) * I) *
              Complex.exp (-(t : ℂ)) := by
          simpa [Complex.ofReal_exp] using (cexp_neg_add_mul_I 1 s t).symm
        rw [Set.indicator_of_mem ht, smul_eq_mul, hcexp, mul_assoc]
        simp only [g, Set.indicator_of_mem ht]
      · simp [g, Set.indicator_of_notMem ht]
    have hzero : Tendsto (fun s : ℝ ↦ Complex.exp (-((1 : ℂ) + (s : ℂ) * I))) atTop (𝓝 0) :=
      ((Real.zero_at_infty_fourier g).mono_left atTop_le_cocompact).comp
        (tendsto_id.atTop_div_const Real.two_pi_pos) |>.congr fun s ↦ (hfourier_eq s).symm
    exact (Real.exp_pos (-1)).ne' (tendsto_nhds_unique
      (tendsto_const_nhds (f := (atTop : Filter ℝ)))
      (by simpa [Complex.norm_exp] using hzero.norm))

/-! ### Failure of Negative-Time Vanishing at Abscissa Zero via Szegő--Jensen -/

private lemma integral_norm_sq_eq_lp_sq {φ : ℝ → ℂ} {u : Lp ℂ 2 (volume : Measure ℝ)}
    (h : ⇑u =ᵐ[volume] φ) : ∫ x : ℝ, ‖φ x‖ ^ 2 = ‖u‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]; simp_rw [real_inner_self_eq_norm_sq]
  exact integral_congr_ae (h.symm.mono fun x hx ↦ by dsimp only; rw [hx])

private lemma integral_norm_sq_comp_two_pi {φ ψ : ℝ → ℂ}
    (hφ : ∀ ξ : ℝ, φ ξ = ψ (2 * Real.pi * ξ)) :
    ∫ s : ℝ, ‖ψ s‖ ^ 2 = 2 * Real.pi * ∫ ξ : ℝ, ‖φ ξ‖ ^ 2 := by
  have h : ∫ ξ : ℝ, ‖φ ξ‖ ^ 2 = (2 * Real.pi)⁻¹ * ∫ s : ℝ, ‖ψ s‖ ^ 2 := by
    rw [show (fun ξ : ℝ ↦ ‖φ ξ‖ ^ 2) = fun ξ : ℝ ↦ (fun s : ℝ ↦ ‖ψ s‖ ^ 2) (2 * Real.pi * ξ) from
        funext fun ξ ↦ by rw [hφ ξ], Measure.integral_comp_mul_left
      (fun s : ℝ ↦ ‖ψ s‖ ^ 2) (2 * Real.pi), abs_of_pos (inv_pos.mpr Real.two_pi_pos), smul_eq_mul]
  rw [h, ← mul_assoc, mul_inv_cancel₀ Real.two_pi_pos.ne', one_mul]

private lemma bromwich_zero_neg_hardy_contradiction
    (hneg : ∀ t : ℝ, t < 0 → bromwichHalfPlane 0 (counterexampleFunc 0) t = 0) : False := by
  let f₀ : ℝ → ℂ := bromwichHalfPlane 0 (counterexampleFunc 0)
  let G : ℂ → ℂ := LaplaceTransform.complexLaplace f₀
  let u : ℝ → ℂ := fun s ↦ counterexampleFunc 0 ((s : ℂ) * I)
  have hf₀_eq_fourierInv : f₀ = 𝓕⁻ counterexampleFourier :=
    funext fun t ↦ by simpa [f₀] using bromwichHalfPlane_counterexampleFunc_eq_mul_fourierInv 0 t
  have hf₀_cont : Continuous f₀ := continuous_bromwichHalfPlane_counterexampleFunc 0
  have hf₀_bd (t : ℝ) : ‖f₀ t‖ ≤ 1 / 2 := by
    simpa [f₀] using norm_bromwichHalfPlane_counterexampleFunc_le 0 t
  have hf₀_mem : MemLp f₀ 2 volume := by
    have hF2 := integrable_counterexampleFourier.memLp_fourier_two memLp_two_counterexampleFourier
    rw [show f₀ = fun t ↦ 𝓕 counterexampleFourier (-t) from
      funext fun t ↦ by rw [hf₀_eq_fourierInv, Real.fourierInv_eq_fourier_neg]]
    exact hF2.comp_measurePreserving (Measure.measurePreserving_neg volume)
  let V : Lp ℂ 2 (volume : Measure ℝ) := memLp_two_counterexampleFourier.toLp counterexampleFourier
  let W : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ V
  have hW_ae : (W : ℝ → ℂ) =ᵐ[volume] f₀ := by
    refine Lp.ae_eq_of_toTemperedDistribution_apply_eq W hf₀_cont.locallyIntegrable fun φ ↦ ?_
    rw [← Lp.fourierInv_toTemperedDistribution_eq V]
    simpa [hf₀_eq_fourierInv] using Lp.fourierInv_toTemperedDistribution_apply V
      integrable_counterexampleFourier memLp_two_counterexampleFourier.coeFn_toLp φ
  have hF_f₀ : 𝓕 (hf₀_mem.toLp f₀) = V := by
    rw [← Lp.ext (hW_ae.trans hf₀_mem.coeFn_toLp.symm)]
    exact FourierInvPair.fourier_fourierInv_eq V
  have hG_diff : DifferentiableOn ℂ G {p : ℂ | 0 < p.re} := fun p₀ hp₀ ↦ by
    let r : ℝ := p₀.re / 2; have hr : 0 < r := half_pos hp₀
    let K : ℂ → ℝ → ℂ := fun p t ↦ Complex.exp (-p * (t : ℂ)) * f₀ t
    let K' : ℂ → ℝ → ℂ := fun p t ↦ -(t : ℂ) * Complex.exp (-p * (t : ℂ)) * f₀ t
    have hmeas_K (p : ℂ) : AEStronglyMeasurable (K p) (volume.restrict (Ioi 0)) :=
      ((by fun_prop : Continuous fun t : ℝ ↦ Complex.exp (-p * (t : ℂ))).mul
        hf₀_cont).aestronglyMeasurable.restrict
    have hK_int : Integrable (K p₀) (volume.restrict (Ioi 0)) :=
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hp₀) 0).const_mul (1 / 2)).mono'
        (hmeas_K p₀) (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
          rw [norm_mul, Complex.norm_exp, show (-p₀ * (t : ℂ)).re = -p₀.re * t by simp, mul_comm]
          exact mul_le_mul_of_nonneg_right (hf₀_bd t) (Real.exp_pos _).le)
    have hmeas_K' : AEStronglyMeasurable (K' p₀) (volume.restrict (Ioi 0)) :=
      (continuous_mul.comp ((by fun_prop : Continuous fun t : ℝ ↦
        -(t : ℂ) * Complex.exp (-p₀ * (t : ℂ))).prodMk hf₀_cont)).aestronglyMeasurable.restrict
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℂ) (F := K) (F' := K')
      (μ := volume.restrict (Ioi 0)) (Metric.ball_mem_nhds p₀ hr) (.of_forall hmeas_K) hK_int
      hmeas_K' ?_ ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr (half_pos hr)) 0).const_mul r⁻¹) ?_
    · rw [show G = fun p : ℂ ↦ ∫ t in Ioi (0 : ℝ), K p t from
        funext fun p ↦ LaplaceTransform.complexLaplace_def f₀ p]
      exact hd.2.differentiableAt.differentiableWithinAt
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht p hp
      have htre : r ≤ p.re := by
        rw [Metric.mem_ball, dist_eq_norm] at hp
        linarith [(abs_le.mp ((by simpa using Complex.abs_re_le_norm (p - p₀) :
          |p.re - p₀.re| ≤ ‖p - p₀‖).trans hp.le)).1, show r = p₀.re / 2 from rfl]
      have ht0 : 0 < t := ht
      have ht_le : (1 / 2 : ℝ) * t ≤ r⁻¹ * Real.exp ((r / 2) * t) := by
        rw [← div_eq_inv_mul, le_div_iff₀ hr]; nlinarith [Real.add_one_le_exp ((r / 2) * t)]
      dsimp [K']; rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht0.le,
        Complex.norm_exp, show (-p * (t : ℂ)).re = -p.re * t by simp]
      calc t * Real.exp (-p.re * t) * ‖f₀ t‖ ≤ t * Real.exp (-r * t) * (1 / 2) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) ht0.le)
              (hf₀_bd t) (norm_nonneg _) (by positivity)
        _ = (1 / 2 : ℝ) * t * Real.exp (-r * t) := by ring
        _ ≤ (r⁻¹ * Real.exp ((r / 2) * t)) * Real.exp (-r * t) :=
            mul_le_mul_of_nonneg_right ht_le (Real.exp_pos _).le
        _ = r⁻¹ * Real.exp (-(r / 2) * t) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ p _
      exact ((((hasDerivAt_id p).neg.mul_const (t : ℂ)).cexp).mul_const (f₀ t)).congr_deriv
        (by dsimp [K']; ring)
  have hG_anal : AnalyticOnNhd ℂ G {p : ℂ | 0 < p.re} :=
    hG_diff.analyticOnNhd (isOpen_lt continuous_const Complex.continuous_re)
  let g : ℝ → ℝ → ℂ := fun σ t ↦ if 0 < t then ((Real.exp (-σ * t) : ℝ) : ℂ) * f₀ t else 0
  have hg_int (σ : ℝ) (hσ : 0 < σ) : Integrable (g σ) volume := by
    rw [show g σ = Set.indicator (Ioi 0) (fun t : ℝ ↦ ((Real.exp (-σ * t) : ℝ) : ℂ) * f₀ t) from
        funext fun t ↦ by by_cases ht : 0 < t <;> simp [g, ht],
      integrable_indicator_iff measurableSet_Ioi]
    refine ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hσ) 0).const_mul (1 / 2)).mono'
      (((Complex.continuous_ofReal.comp (by fun_prop)).mul hf₀_cont).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_comm]
        exact mul_le_mul_of_nonneg_right (hf₀_bd t) (Real.exp_pos _).le)
  have hg_mem (σ : ℝ) (hσ : 0 < σ) : MemLp (g σ) 2 volume :=
    hf₀_mem.mono (hg_int σ hσ).aestronglyMeasurable (.of_forall fun t ↦ by
      dsimp [g]; split_ifs with ht
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) ht.le))
      · simp)
  have hG_eq_fourier (σ : ℝ) (_ : 0 < σ) (s : ℝ) :
      G ((σ : ℂ) + (s : ℂ) * I) = 𝓕 (g σ) (s / (2 * Real.pi)) := by
    rw [show G ((σ : ℂ) + (s : ℂ) * I) =
          LaplaceTransform.complexLaplace f₀ ((σ : ℂ) + (s : ℂ) * I) from rfl,
      LaplaceTransform.complexLaplace_def, Real.fourier_real_eq_integral_exp_smul]
    have heq : (fun t : ℝ ↦ Complex.exp (((-2 * Real.pi * t * (s / (2 * Real.pi)) : ℝ) : ℂ) * I) •
        g σ t) = Set.indicator (Ioi 0)
          (fun t : ℝ ↦ Complex.exp (-((σ : ℂ) + (s : ℂ) * I) * (t : ℂ)) * f₀ t) := by
      ext t; by_cases ht : t ∈ Ioi (0 : ℝ)
      · have ht0 : 0 < t := ht; rw [Set.indicator_of_mem ht, smul_eq_mul]
        simp only [g, ht0, ↓reduceIte, ← mul_assoc, cexp_neg_add_mul_I]
      · have hnot : ¬ 0 < t := ht; rw [Set.indicator_of_notMem ht]; simp [g, hnot]
    rw [heq, integral_indicator measurableSet_Ioi]
  have hL2_eq_time (σ : ℝ) (hσ : 0 < σ) :
      ∫ s : ℝ, ‖G ((σ : ℂ) + (s : ℂ) * I) - u s‖ ^ 2 =
        2 * Real.pi * ∫ t : ℝ, ‖g σ t - f₀ t‖ ^ 2 := by
    let Gσ : Lp ℂ 2 (volume : Measure ℝ) := (hg_mem σ hσ).toLp (g σ)
    let FGσ : Lp ℂ 2 (volume : Measure ℝ) := 𝓕 Gσ
    have hnorm_freq : ∫ ξ : ℝ, ‖𝓕 (g σ) ξ - counterexampleFourier ξ‖ ^ 2 = ‖FGσ - V‖ ^ 2 :=
      integral_norm_sq_eq_lp_sq (by
        filter_upwards [(hg_int σ hσ).coeFn_fourier_toLp (hg_mem σ hσ),
          memLp_two_counterexampleFourier.coeFn_toLp, Lp.coeFn_sub FGσ V] with ξ h1 h2 h3
        rw [h3, Pi.sub_apply, h1, h2])
    have hnorm_time : ∫ t : ℝ, ‖g σ t - f₀ t‖ ^ 2 = ‖Gσ - hf₀_mem.toLp f₀‖ ^ 2 :=
      integral_norm_sq_eq_lp_sq (by
        filter_upwards [(hg_mem σ hσ).coeFn_toLp, hf₀_mem.coeFn_toLp,
          Lp.coeFn_sub Gσ (hf₀_mem.toLp f₀)] with t h1 h2 h3
        rw [h3, Pi.sub_apply, h1, h2])
    have hplanch : ‖FGσ - V‖ = ‖Gσ - hf₀_mem.toLp f₀‖ := by
      have hsub : FGσ - V = 𝓕 (Gσ - hf₀_mem.toLp f₀) := by
        rw [show FGσ = 𝓕 Gσ from rfl, ← hF_f₀]
        exact ((Lp.fourierTransformₗᵢ ℝ ℂ).map_sub Gσ (hf₀_mem.toLp f₀)).symm
      rw [hsub, Lp.norm_fourier_eq]
    rw [integral_norm_sq_comp_two_pi (φ := fun ξ ↦ 𝓕 (g σ) ξ - counterexampleFourier ξ)
      (fun ξ ↦ by
        rw [hG_eq_fourier σ hσ (2 * Real.pi * ξ), mul_div_cancel_left₀ ξ Real.two_pi_pos.ne']; rfl),
      hnorm_freq, hplanch, ← hnorm_time]
  have hL2_norm_le (σ : ℝ) (hσ : 0 < σ) :
      ∫ s : ℝ, ‖G ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2 ≤ ∫ s : ℝ, ‖u s‖ ^ 2 := by
    let Gσ : Lp ℂ 2 (volume : Measure ℝ) := (hg_mem σ hσ).toLp (g σ)
    have hnorm_G : ∫ s : ℝ, ‖G ((σ : ℂ) + (s : ℂ) * I)‖ ^ 2 = 2 * Real.pi * ‖Gσ‖ ^ 2 := by
      rw [integral_norm_sq_comp_two_pi (fun ξ ↦ by
        rw [hG_eq_fourier σ hσ (2 * Real.pi * ξ), mul_div_cancel_left₀ ξ Real.two_pi_pos.ne']),
        integral_norm_sq_eq_lp_sq ((hg_int σ hσ).coeFn_fourier_toLp (hg_mem σ hσ)),
        Lp.norm_fourier_eq]
    have hnorm_u : ∫ s : ℝ, ‖u s‖ ^ 2 = 2 * Real.pi * ‖hf₀_mem.toLp f₀‖ ^ 2 := by
      rw [integral_norm_sq_comp_two_pi (φ := counterexampleFourier) (fun _ ↦ rfl),
        integral_norm_sq_eq_lp_sq memLp_two_counterexampleFourier.coeFn_toLp,
        show memLp_two_counterexampleFourier.toLp counterexampleFourier = V from rfl,
        ← hF_f₀, Lp.norm_fourier_eq]
    have hG_le_f0 : ‖Gσ‖ ^ 2 ≤ ‖hf₀_mem.toLp f₀‖ ^ 2 := by
      rw [← integral_norm_sq_eq_lp_sq (hg_mem σ hσ).coeFn_toLp,
        ← integral_norm_sq_eq_lp_sq hf₀_mem.coeFn_toLp]
      refine integral_mono
        ((memLp_two_iff_integrable_sq_norm (hg_int σ hσ).aestronglyMeasurable).mp (hg_mem σ hσ))
        ((memLp_two_iff_integrable_sq_norm hf₀_cont.aestronglyMeasurable).mp hf₀_mem) fun t ↦ ?_
      dsimp [g]; split_ifs with ht
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
        have hexp : Real.exp (-σ * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hσ.le) ht.le)
        exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith [Real.exp_pos (-σ * t)])
      · simp
    rw [hnorm_G, hnorm_u]; exact mul_le_mul_of_nonneg_left hG_le_f0 (by positivity)
  have hfreq_lim : Tendsto (fun σ : ℝ ↦ ∫ s : ℝ, ‖G ((σ : ℂ) + (s : ℂ) * I) - u s‖ ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hg_sub {σ t : ℝ} (ht : 0 < t) :
        ‖g σ t - f₀ t‖ ^ 2 = (Real.exp (-σ * t) - 1) ^ 2 * ‖f₀ t‖ ^ 2 := by
      simp only [g, ht, ↓reduceIte]
      rw [show ((Real.exp (-σ * t) : ℝ) : ℂ) * f₀ t - f₀ t =
          ((Real.exp (-σ * t) - 1 : ℝ) : ℂ) * f₀ t by push_cast; ring,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hlim_int : Tendsto (fun σ : ℝ ↦ ∫ t : ℝ, ‖g σ t - f₀ t‖ ^ 2)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ _ : ℝ, (0 : ℝ))) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ ‖f₀ t‖ ^ 2)
        (eventually_nhdsWithin_of_forall fun σ hσ ↦
          (((hg_int σ hσ).aestronglyMeasurable.sub hf₀_cont.aestronglyMeasurable).norm).pow 2)
        ?_ ((memLp_two_iff_integrable_sq_norm hf₀_cont.aestronglyMeasurable).mp hf₀_mem) ?_
      · filter_upwards [self_mem_nhdsWithin] with σ hσ; filter_upwards with t
        rw [Real.norm_of_nonneg (sq_nonneg _)]; by_cases ht : 0 < t
        · rw [hg_sub ht]
          have ha : 0 < Real.exp (-σ * t) := Real.exp_pos _
          have hb : Real.exp (-σ * t) ≤ 1 := Real.exp_le_one_iff.mpr
            (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (show (0 : ℝ) < σ from hσ).le) ht.le)
          exact mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)
        · simp [g, ht]
      · filter_upwards [show ∀ᵐ t : ℝ ∂volume, t ≠ 0 by rw [ae_iff]; simp] with t ht
        rcases lt_or_gt_of_ne ht with ht_neg | ht_pos
        · refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun σ _ ↦ ?_)
          simp [g, not_lt.mpr ht_neg.le, show f₀ t = 0 from hneg t ht_neg]
        · have ht_lim : Tendsto (fun σ : ℝ ↦ (Real.exp (-σ * t) - 1) ^ 2 * ‖f₀ t‖ ^ 2)
              (𝓝[>] 0) (𝓝 0) := by
            simpa using ((by fun_prop : Continuous fun σ : ℝ ↦
              (Real.exp (-σ * t) - 1) ^ 2 * ‖f₀ t‖ ^ 2).tendsto 0).mono_left nhdsWithin_le_nhds
          exact ht_lim.congr' (eventually_nhdsWithin_of_forall fun σ _ ↦ (hg_sub ht_pos).symm)
    rw [integral_zero] at hlim_int
    simpa using (hlim_int.const_mul (2 * Real.pi)).congr'
      (eventually_nhdsWithin_of_forall fun σ hσ ↦ (hL2_eq_time σ hσ).symm)
  have hu_cont : Continuous u :=
    (continuous_counterexampleFunc_vertical 0).congr fun _ ↦ by simp [u]
  have hu_sq_int : Integrable (fun s : ℝ ↦ ‖u s‖ ^ 2) volume :=
    integrable_inv_one_add_sq.mono' (hu_cont.norm.pow 2).aestronglyMeasurable (.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact norm_counterexampleFunc_vertical_sq_le s)
  have hG_sq' (ε : ℝ) (hε : 0 < ε) :
      Integrable (fun s : ℝ ↦ ‖G (((0 + ε : ℝ) : ℂ) + (s : ℂ) * I)‖ ^ 2) volume :=
    (integrable_comp_mul_left_iff
      (fun s : ℝ ↦ ‖G (((0 + ε : ℝ) : ℂ) + (s : ℂ) * I)‖ ^ 2) Real.two_pi_pos.ne').mp
      (((memLp_two_iff_integrable_sq_norm (hg_int ε hε).continuous_fourier.aestronglyMeasurable).mp
        ((hg_int ε hε).memLp_fourier_two (hg_mem ε hε))).congr (.of_forall fun ξ ↦ by
          dsimp only; rw [zero_add, hG_eq_fourier ε hε (2 * Real.pi * ξ),
            mul_div_cancel_left₀ ξ Real.two_pi_pos.ne']))
  have hG_hardy : Complex.IsRightHalfPlaneHardy G u 0 := by
    rw [Complex.isRightHalfPlaneHardy_iff]
    refine ⟨hG_anal, hu_cont.aestronglyMeasurable, ?_, ∫ s : ℝ, ‖u s‖ ^ 2,
      integral_nonneg fun _ ↦ sq_nonneg _, ?_, ?_⟩
    · intro a b hab
      refine squeeze_zero' (eventually_nhdsWithin_of_forall fun _ _ ↦
        intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _) ?_ hfreq_lim
      filter_upwards [self_mem_nhdsWithin] with ε hε
      have hcont_G : Continuous (fun s : ℝ ↦ G (((0 + ε : ℝ) : ℂ) + (s : ℂ) * I)) :=
        hG_anal.continuousOn.comp_continuous (by fun_prop) fun s ↦ by
          change 0 < (((0 + ε : ℝ) : ℂ) + (s : ℂ) * I).re; simpa using hε
      have hint_diff : Integrable (fun s : ℝ ↦
          ‖G (((0 + ε : ℝ) : ℂ) + (s : ℂ) * I) - u s‖ ^ 2) volume := by
        refine (((hG_sq' ε hε).const_mul 2).add (hu_sq_int.const_mul 2)).mono'
          ((hcont_G.sub hu_cont).norm.pow 2).aestronglyMeasurable (.of_forall fun s ↦ ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
        nlinarith [norm_sub_le (G (((0 + ε : ℝ) : ℂ) + (s : ℂ) * I)) (u s),
          sq_nonneg (‖G (((0 + ε : ℝ) : ℂ) + (s : ℂ) * I)‖ - ‖u s‖),
          norm_nonneg (G (((0 + ε : ℝ) : ℂ) + (s : ℂ) * I) - u s)]
      rw [intervalIntegral.integral_of_le hab]
      exact (setIntegral_le_integral hint_diff (.of_forall fun _ ↦ sq_nonneg _)).trans_eq
        (by simp only [zero_add])
    · intro a; rw [intervalIntegral.integral_of_le (by linarith)]
      exact ⟨hu_sq_int.integrableOn, setIntegral_le_integral hu_sq_int
        (.of_forall fun _ ↦ sq_nonneg _)⟩
    · intro ε hε a; rw [intervalIntegral.integral_of_le (by linarith)]
      have h1 := setIntegral_le_integral (s := Ioc a (a + 1)) (hG_sq' ε hε)
        (.of_forall fun _ ↦ sq_nonneg _)
      simp only [zero_add] at h1 ⊢; exact h1.trans (hL2_norm_le ε hε)
  have hu_norm_eq {t : ℝ} (ht : t ≠ 0) : ‖u t‖ = Real.exp (-(t ^ 2)⁻¹) / (1 + t ^ 2) := by
    dsimp [u]; rw [← zero_add ((t : ℂ) * I), ← Complex.ofReal_zero,
      counterexampleFunc_vertical_of_ne 0 ht, norm_div, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, norm_one_add_mul_I_sq]
  have hu_pos_int : 0 < ∫ t in (0 : ℝ)..2, ‖u t‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num)]
    let c : ℝ := (Real.exp (-1) / 5) ^ 2; have hc_pos : 0 < c := by positivity
    have hint_02 : IntegrableOn (fun t : ℝ ↦ ‖u t‖ ^ 2) (Ioc 0 2) volume :=
      (hu_cont.norm.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hmono1 : ∫ _ in Ioc (1 : ℝ) 2, c ≤ ∫ t in Ioc (1 : ℝ) 2, ‖u t‖ ^ 2 := by
      refine setIntegral_mono_on (integrableOn_const (by simp))
        (hint_02.mono_set (Ioc_subset_Ioc_left (by norm_num))) measurableSet_Ioc fun t ht ↦ ?_
      have hinv : (t ^ 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by nlinarith [ht.1.le])
      rw [hu_norm_eq (by linarith [ht.1])]; exact pow_le_pow_left₀ (by positivity) (div_le_div₀
        (Real.exp_pos _).le (Real.exp_le_exp.mpr (by linarith)) (by positivity)
        (by nlinarith [ht.1.le, ht.2])) 2
    have hmono2 : ∫ t in Ioc (1 : ℝ) 2, ‖u t‖ ^ 2 ≤ ∫ t in Ioc (0 : ℝ) 2, ‖u t‖ ^ 2 :=
      setIntegral_mono_set hint_02 (.of_forall fun _ ↦ sq_nonneg _)
        (Ioc_subset_Ioc_left (b := 2) (by norm_num : (0 : ℝ) ≤ 1)).eventuallySubset
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)] at hmono1
    linarith
  obtain ⟨D, hD_lt, hD⟩ := (((hG_hardy.tendsto_intervalIntegral_norm_sub_sq (a := 0) (b := 2)
    (by norm_num)).eventually (gt_mem_nhds hu_pos_int)).and self_mem_nhdsWithin).exists
  have hex_y₀ : ∃ y₀ : ℝ, G (((0 + D : ℝ) : ℂ) + (y₀ : ℂ) * I) ≠ 0 := by
    by_contra! hall
    have heq : (∫ t in (0 : ℝ)..2, ‖G (((0 + D : ℝ) : ℂ) + (t : ℂ) * I) - u t‖ ^ 2) =
        ∫ t in (0 : ℝ)..2, ‖u t‖ ^ 2 :=
      intervalIntegral.integral_congr fun t _ ↦ by rw [hall t, zero_sub, norm_neg]
    linarith
  obtain ⟨y₀, hy₀⟩ := hex_y₀
  obtain ⟨_, _, hnegLog_int, _⟩ := hG_hardy.szego_jensen_inequality hD y₀ hy₀
  let c₀ : ℝ := D / (Real.pi * (D ^ 2 + (1 + |y₀|) ^ 2)); have hc₀ : 0 < c₀ := by positivity
  have hint_inv : IntervalIntegrable (fun t : ℝ ↦ t⁻¹) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    refine ((hnegLog_int.integrableOn (s := Ioc 0 1)).div_const c₀).mono'
      ((measurable_id.inv).aestronglyMeasurable.restrict)
      (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ ?_)
    have ht0 : 0 < t := ht.1; have ht1 : t ≤ 1 := ht.2
    rw [Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    have hnorm_u_pos : 0 < ‖u t‖ := by rw [hu_norm_eq ht0.ne']; positivity
    have hnorm_u_le : ‖u t‖ ≤ Real.exp (-(t ^ 2)⁻¹) := by
      rw [hu_norm_eq ht0.ne']; exact div_le_self (Real.exp_pos _).le (by linarith [sq_nonneg t])
    have hnegLog_ge : t⁻¹ ≤ Real.negLog ‖u t‖ := by
      rw [Real.negLog_of_pos hnorm_u_pos, min_eq_right (hnorm_u_le.trans
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))))]
      have hlog_le := (Real.log_le_log hnorm_u_pos hnorm_u_le).trans_eq (Real.log_exp _)
      have hinv_le : t⁻¹ ≤ (t ^ 2)⁻¹ := by rw [inv_le_inv₀ ht0 (sq_pos_of_pos ht0)]; nlinarith
      linarith
    have hker_ge : c₀ ≤ Real.poissonKernelRight D (t - y₀) := by
      rw [Real.poissonKernelRight_apply]
      refine div_le_div_of_nonneg_left (show 0 < D from hD).le (by positivity)
        (mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le)
      have hsub : |t - y₀| ≤ 1 + |y₀| := (abs_sub t y₀).trans (by rw [abs_of_pos ht0]; linarith)
      linarith [sq_abs (t - y₀), pow_le_pow_left₀ (abs_nonneg _) hsub 2]
    rw [le_div_iff₀ hc₀]; exact mul_le_mul hnegLog_ge hker_ge hc₀.le (Real.negLog_nonneg _)
  exact (intervalIntegrable_inv_iff.mp hint_inv).resolve_left zero_ne_one
    (by rw [uIcc_of_le zero_le_one]; exact ⟨le_rfl, zero_le_one⟩)

/-- **Failure of negative-time vanishing at abscissa zero**: the continuous-parameter Bromwich
limit $f_0$ of `counterexampleFunc 0` along $\mathrm{Re}(q) = 0$ exists everywhere, yet fails to
vanish for all $t < 0$. -/
theorem theorem1_zero_neg_disproof :
    ∃ f₀ : ℝ → ℂ, HasBromwichLimit 0 (counterexampleFunc 0) f₀ ∧ ¬ (∀ t : ℝ, t < 0 → f₀ t = 0) :=
  ⟨bromwichHalfPlane 0 (counterexampleFunc 0),
    hasBromwichLimit_bromwichHalfPlane_of_verticalIntegrable
      (counterexampleFunc_verticalIntegrable 0),
    bromwich_zero_neg_hardy_contradiction⟩

/-! ### Non-Vanishing of the Bromwich Limit at Zero -/

private lemma integral_re_counterexample_neg :
    ∫ s : ℝ, (counterexampleFunc 0 ((s : ℂ) * I)).re < 0 := by
  let h : ℝ → ℝ := fun s ↦ (counterexampleFunc 0 ((s : ℂ) * I)).re
  let q : ℝ → ℝ := fun s ↦ if s = 0 then 0 else 2 * Real.exp (-(s ^ 2)⁻¹) / (s ^ 2 * (1 + s ^ 2))
  have hh_eq {s : ℝ} (hs : s ≠ 0) :
      h s = Real.exp (-(s ^ 2)⁻¹) * (1 - s ^ 2) / (1 + s ^ 2) ^ 2 := by
    dsimp [h]; have heq := counterexampleFunc_vertical_of_ne 0 hs
    simp only [Complex.ofReal_zero, zero_add] at heq
    have hden : ((1 : ℂ) + (s : ℂ) * I) ^ 2 = ((1 - s ^ 2 : ℝ) : ℂ) + ((2 * s : ℝ) : ℂ) * I := by
      push_cast; ring_nf; rw [Complex.I_sq]; ring
    have hinv_re : ((((1 : ℂ) + (s : ℂ) * I) ^ 2)⁻¹).re = (1 - s ^ 2) / (1 + s ^ 2) ^ 2 := by
      rw [hden, Complex.inv_re, Complex.normSq_apply]; simp [sq]; ring
    rw [heq, div_eq_mul_inv, Complex.re_ofReal_mul, hinv_re]; ring
  have hh_int : Integrable h volume := Complex.reCLM.integrable_comp
    ((counterexampleFunc_verticalIntegrable 0).congr (.of_forall fun s ↦ by simp))
  have hsplit : ∫ s : ℝ, h s = 2 * ∫ s in Ioi (0 : ℝ), h s := by
    have h1 := integral_add_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi hh_int
    have h2 : ∫ s in (Ioi (0 : ℝ))ᶜ, h s = ∫ s in Ioi (0 : ℝ), h s := by
      have hc := integral_comp_neg_Ioi (c := (0 : ℝ)) h; simp only [neg_zero] at hc
      rw [compl_Ioi, ← hc]; refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      by_cases hs : s = 0
      · subst hs; simp [h]
      · rw [hh_eq (neg_ne_zero.mpr hs), hh_eq hs, neg_sq]
    linarith
  have hq_le (s : ℝ) : 0 ≤ q s ∧ q s ≤ 2 * (1 + s ^ 2)⁻¹ := by
    dsimp [q]; split_ifs with hs
    · exact ⟨le_rfl, by positivity⟩
    · have hs2 : 0 < s ^ 2 := sq_pos_of_ne_zero hs
      have h1 : (s ^ 2)⁻¹ ≤ Real.exp ((s ^ 2)⁻¹) := by linarith [Real.add_one_le_exp ((s ^ 2)⁻¹)]
      have hexp_le : Real.exp (-(s ^ 2)⁻¹) ≤ s ^ 2 := by
        rw [Real.exp_neg]; exact (inv_anti₀ (by positivity) h1).trans_eq (inv_inv _)
      refine ⟨by positivity, ?_⟩
      rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hq_int : Integrable q volume := (integrable_inv_one_add_sq.const_mul 2).mono'
    ((Measurable.ite (measurableSet_singleton 0) measurable_const
      ((((measurable_id.pow_const 2).inv.neg.exp).const_mul 2).div ((measurable_id.pow_const 2).mul
        (measurable_const.add (measurable_id.pow_const 2))))).aestronglyMeasurable)
    (.of_forall fun s ↦ by rw [Real.norm_of_nonneg (hq_le s).1]; exact (hq_le s).2)
  let g : ℝ → ℝ := fun s ↦ s / (1 + s ^ 2) * Real.exp (-(s ^ 2)⁻¹)
  have hg_cont : ContinuousWithinAt g (Ici 0) 0 := by
    rw [ContinuousWithinAt, show g 0 = 0 by simp [g]]
    refine squeeze_zero' (eventually_nhdsWithin_of_forall fun s (_ : 0 ≤ s) ↦ by
      dsimp [g]; positivity) (eventually_nhdsWithin_of_forall fun s (hs : 0 ≤ s) ↦ by
      dsimp [g]; exact (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr
        (neg_nonpos.mpr (by positivity)))).trans (div_le_self hs (by linarith [sq_nonneg s])))
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hg_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivAt g (h s + q s) s := fun s hs ↦ by
    have hs_ne : s ≠ 0 := (hs : 0 < s).ne'; have h1s : 1 + s ^ 2 ≠ 0 := by positivity
    have hd1 : HasDerivAt (fun x : ℝ ↦ x / (1 + x ^ 2)) ((1 - s ^ 2) / (1 + s ^ 2) ^ 2) s :=
      ((hasDerivAt_id s).div ((hasDerivAt_pow 2 s).const_add 1) h1s).congr_deriv (by simp; ring)
    have hd2 : HasDerivAt (fun x : ℝ ↦ Real.exp (-(x ^ 2)⁻¹))
        (Real.exp (-(s ^ 2)⁻¹) * (2 / s ^ 3)) s :=
      (Real.hasDerivAt_exp _).comp s (((hasDerivAt_pow 2 s).inv (pow_ne_zero 2 hs_ne)).neg
        |>.congr_deriv (by field_simp [hs_ne]; ring))
    refine (hd1.mul hd2).congr_deriv ?_
    rw [hh_eq hs_ne]; simp only [q, hs_ne, ↓reduceIte]; field_simp [hs_ne, h1s]
  have hg_top : Tendsto g atTop (𝓝 0) := by
    refine squeeze_zero' (eventually_gt_atTop 0 |>.mono fun s hs ↦ by dsimp [g]; positivity)
      (eventually_gt_atTop 0 |>.mono fun s hs ↦ ?_) tendsto_inv_atTop_zero
    dsimp [g]; have h1 : s / (1 + s ^ 2) ≤ s⁻¹ := by
      rw [← one_div, div_le_div_iff₀ (by positivity) hs, ← sq]; linarith
    exact (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))).trans h1
  have hint_sum_split : (∫ s in Ioi (0 : ℝ), h s) + ∫ s in Ioi (0 : ℝ), q s = 0 := by
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto hg_cont hg_deriv
      (hh_int.add hq_int).integrableOn hg_top
    rwa [show g 0 = 0 by simp [g], sub_zero,
      integral_add hh_int.integrableOn hq_int.integrableOn] at hI
  have hq_pos_int : 0 < ∫ s in Ioi (0 : ℝ), q s := by
    have hsub : Ioc (1 / 2 : ℝ) 2 ⊆ Ioi (0 : ℝ) := fun s hs ↦ lt_of_lt_of_le (by norm_num) hs.1.le
    have hq_sub := setIntegral_mono_set hq_int.integrableOn (.of_forall fun s ↦ (hq_le s).1)
      hsub.eventuallySubset
    have hq_lb : ∀ s ∈ Ioc (1 / 2 : ℝ) 2, (2 * Real.exp (-4) / 20 : ℝ) ≤ q s :=
      fun s ⟨hs1, hs2⟩ ↦ by
        have hs_ne : s ≠ 0 := by linarith
        simp only [q, hs_ne, ↓reduceIte]; have hsq_le : s ^ 2 ≤ 4 := by nlinarith
        have hinv : (s ^ 2)⁻¹ ≤ 4 :=
          (inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 4) (by nlinarith : 1 / 4 ≤ s ^ 2)).trans_eq
            (by norm_num)
        have hexp : Real.exp (-4) ≤ Real.exp (-(s ^ 2)⁻¹) := Real.exp_le_exp.mpr (by linarith)
        exact div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
    have hmono := setIntegral_mono_on (integrableOn_const (by simp))
      (hq_int.integrableOn.mono_set hsub) measurableSet_Ioc hq_lb
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le (by norm_num)] at hmono
    linarith [mul_pos (by norm_num : (0 : ℝ) < 2 - 1 / 2)
      (by positivity : 0 < 2 * Real.exp (-4) / 20)]
  linarith [hsplit, hint_sum_split]

/-- **Refutation of the zero-value vanishing claim under stronger vertical decay**:
`counterexampleFunc 0` fulfills `Lemma1Hypotheses (3 / 2)`, yet every function $f$ given
by the sequential Bromwich limit along $\mathrm{Re}(q) = 0$ satisfies $f(0) \ne 0$. -/
theorem lemma1_disproof :
    Lemma1Hypotheses (3 / 2) (counterexampleFunc 0) ∧
      ∀ f : ℝ → ℂ, HasBromwichSeqLimit 0 (counterexampleFunc 0) f → f 0 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [lemma1Hypotheses_iff]
    refine ⟨by norm_num, counterexampleFunc_theorem1Hypotheses 0 le_rfl,
      (counterexampleFunc_verticalIntegrable 0).congr (.of_forall fun s ↦ by simp),
      tendsto_rpow_three_halves_mul_zero (Real.exp 1 * 4) fun p _ hp2 ↦ ?_⟩
    have hle := counterexampleFunc_norm_le_of_dist_ge 0 (by simpa using hp2)
    simp only [Complex.ofReal_zero, sub_zero] at hle
    have hden : (‖p‖ / 2) ^ 2 ≤ (‖p‖ - 1) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
    exact hle.trans ((div_le_div_of_nonneg_left (Real.exp_pos 1).le (by positivity) hden).trans_eq
      (by rw [Real.rpow_two]; ring))
  · intro f hbrom hf0
    have hval : (bromwichHalfPlane 0 (counterexampleFunc 0) 0).re = 0 := by
      rw [← hbrom.eq_bromwichHalfPlane (counterexampleFunc_verticalIntegrable 0), hf0, zero_re]
    rw [bromwichHalfPlane_def, verticalLineIntegral_def] at hval
    have hint_u : Integrable (fun s : ℝ ↦ counterexampleFunc 0 ((s : ℂ) * I)) volume :=
      (counterexampleFunc_verticalIntegrable 0).congr (.of_forall fun s ↦ by simp)
    rw [show (∫ s : ℝ, Complex.exp ((((0 : ℝ) : ℂ) + (s : ℂ) * I) * ((0 : ℝ) : ℂ)) *
          counterexampleFunc 0 (((0 : ℝ) : ℂ) + (s : ℂ) * I)) =
          ∫ s : ℝ, counterexampleFunc 0 ((s : ℂ) * I) from
        integral_congr_ae (.of_forall fun s ↦ by simp),
      show (1 / (2 * (Real.pi : ℂ))) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; simp,
      Complex.re_ofReal_mul, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_u,
      mul_eq_zero] at hval
    rcases hval with hpi | hint0
    · exact (inv_ne_zero Real.two_pi_pos.ne') hpi
    · exact integral_re_counterexample_neg.ne hint0

/-! ### Joint Non-Vacuity Witnesses (`positiveWitnessFunc`) -/

private lemma hasHalfPlaneDecay_positiveWitnessFunc (σ₀ : ℝ) :
    HasHalfPlaneDecay (σ₀ - 1 / 2) 0 (positiveWitnessFunc σ₀) := by
  rw [hasHalfPlaneDecay_iff]; refine ⟨fun p hp ↦ ?_, fun σ₁ hσ₁ ↦ ?_⟩
  · have hre : (0 : ℝ) < (p - (σ₀ : ℂ) + 1).re := by
      simp only [add_re, sub_re, ofReal_re, one_re]; linarith [show σ₀ - 1 / 2 < p.re from hp]
    have hne : (p - (σ₀ : ℂ) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 fun h ↦ by
      have h0 := congrArg Complex.re h; simp only [zero_re] at h0; linarith
    rw [show positiveWitnessFunc σ₀ = fun q : ℂ ↦ ((q - (σ₀ : ℂ) + 1) ^ 2)⁻¹ from
      funext (positiveWitnessFunc_def σ₀)]
    exact ((by fun_prop : DifferentiableAt ℂ (fun q : ℂ ↦ (q - (σ₀ : ℂ) + 1) ^ 2) p).inv
      hne).differentiableWithinAt
  · let K : ℝ := 2 * (1 + |σ₀ - 1|) + 1; refine ⟨K ^ 2, sq_nonneg K, fun p hp ↦ ?_⟩
    rw [positiveWitnessFunc_def, norm_inv, norm_pow]
    have hlow : 1 / 2 ≤ ‖p - (σ₀ : ℂ) + 1‖ := (by
      simp only [add_re, sub_re, ofReal_re, one_re]
      linarith [show σ₁ ≤ p.re from hp] : 1 / 2 ≤ (p - (σ₀ : ℂ) + 1).re).trans
        (Complex.re_le_norm _)
    have htri : ‖p‖ ≤ ‖p - (σ₀ : ℂ) + 1‖ + |σ₀ - 1| := by
      calc ‖p‖ = ‖(p - (σ₀ : ℂ) + 1) + ((σ₀ - 1 : ℝ) : ℂ)‖ := by congr 1; push_cast; ring
        _ ≤ ‖p - (σ₀ : ℂ) + 1‖ + |σ₀ - 1| := (norm_add_le _ _).trans_eq
          (by rw [Complex.norm_real, Real.norm_eq_abs])
    have hK_sq : (1 + ‖p‖) ^ 2 ≤ K ^ 2 * ‖p - (σ₀ : ℂ) + 1‖ ^ 2 :=
      (pow_le_pow_left₀ (by positivity) (by dsimp [K]; nlinarith [abs_nonneg (σ₀ - 1)] :
        1 + ‖p‖ ≤ K * ‖p - (σ₀ : ℂ) + 1‖) 2).trans_eq (by ring)
    rw [← one_div, div_le_div_iff₀ (by positivity) (by positivity)]; simpa [one_mul] using hK_sq

/-- **Joint non-vacuity of the Laplace--Bromwich inversion hypotheses and conclusions**: for
every $\sigma_0 \ge 0$, `positiveWitnessFunc σ₀` fulfills `Theorem1Hypotheses σ₀` and
is represented by `bromwichHalfPlane σ₀ (positiveWitnessFunc σ₀)`. -/
theorem theorem1_hypotheses_nonvacuous (σ₀ : ℝ) (hσ₀ : 0 ≤ σ₀) :
    Theorem1Hypotheses σ₀ (positiveWitnessFunc σ₀) ∧
      ∃ f : ℝ → ℂ, Theorem1Conclusions σ₀ (positiveWitnessFunc σ₀) f := by
  have hdec := hasHalfPlaneDecay_positiveWitnessFunc σ₀; have hσ_gt : σ₀ - 1 / 2 < σ₀ := by linarith
  obtain ⟨C, _, hb⟩ := hdec.bound hσ_gt
  refine ⟨?_, bromwichHalfPlane σ₀ (positiveWitnessFunc σ₀), ?_⟩
  · rw [theorem1Hypotheses_iff]
    refine ⟨hσ₀, (hdec.differentiableOn.analyticOnNhd
      (isOpen_lt continuous_const Complex.continuous_re)).mono fun _ hp ↦ hσ_gt.trans hp, ?_, ?_⟩
    · rw [hasBoundaryLimitsAE_iff]; refine .of_forall fun s ↦ ?_
      rw [show positiveWitnessFunc σ₀ = fun q : ℂ ↦ ((q - (σ₀ : ℂ) + 1) ^ 2)⁻¹ from
        funext (positiveWitnessFunc_def σ₀)]
      exact ((by fun_prop : ContinuousAt (fun σ : ℝ ↦
        ((σ : ℂ) + (s : ℂ) * I - (σ₀ : ℂ) + 1) ^ 2) σ₀).inv₀
          (add_one_mul_I_sq_ne_zero le_rfl s)).tendsto.mono_left nhdsWithin_le_nhds
    · rw [hasUniformHalfPlaneDecay_iff, tendsto_zero_iff_norm_tendsto_zero]
      have hinv : Tendsto (fun p : ℂ ↦ ((1 + ‖p‖) ^ 2)⁻¹)
          (cocompact ℂ ⊓ 𝓟 {p : ℂ | σ₀ ≤ p.re}) (𝓝 0) :=
        tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop two_ne_zero).comp
          (tendsto_const_nhds.add_atTop
            ((tendsto_norm_cocompact_atTop (E := ℂ)).mono_left inf_le_left)))
      refine squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
        (eventually_inf_principal.mpr (.of_forall fun p hp ↦ hb p hp))
        (by simpa only [div_eq_mul_inv, mul_zero] using (tendsto_const_nhds (x := C)).mul hinv)
  · rw [theorem1Conclusions_iff]
    refine ⟨fun p hp ↦ ⟨(integrableOn_cexp_neg_mul_bromwichHalfPlane hdec hσ_gt
        (hσ_gt.trans hp)).mono_set Ioi_subset_Ici_self,
      (LaplaceTransform.complexLaplace_def _ p).symm ▸
        (integral_Ioi_cexp_neg_mul_bromwichHalfPlane_eq hdec hσ_gt (hσ_gt.trans hp)).symm⟩,
      (hasBromwichLimit_bromwichHalfPlane_of_verticalIntegrable
        (hdec.verticalIntegrable hσ_gt)).hasBromwichSeqLimit⟩

/-- **Joint non-vacuity of the stronger vertical-decay hypotheses and zero-value vanishing**: at
$\sigma_0 = 0$, `positiveWitnessFunc 0` fulfills `Lemma1Hypotheses (3 / 2)` and its
sequential Bromwich limit $f$ satisfies $f(0) = 0$. -/
theorem lemma1_hypotheses_nonvacuous :
    Lemma1Hypotheses (3 / 2) (positiveWitnessFunc 0) ∧
      ∃ f : ℝ → ℂ, HasBromwichSeqLimit 0 (positiveWitnessFunc 0) f ∧ f 0 = 0 := by
  have hdec := hasHalfPlaneDecay_positiveWitnessFunc 0
  have hint := hdec.verticalIntegrable (by norm_num : (0 : ℝ) - 1 / 2 < 0)
  obtain ⟨C, hC, hb⟩ := hdec.bound (by norm_num : (0 : ℝ) - 1 / 2 < 0)
  refine ⟨?_, bromwichHalfPlane 0 (positiveWitnessFunc 0),
    (hasBromwichLimit_bromwichHalfPlane_of_verticalIntegrable hint).hasBromwichSeqLimit,
    bromwichHalfPlane_eq_zero_of_nonpos hdec (by norm_num) le_rfl⟩
  rw [lemma1Hypotheses_iff]
  refine ⟨by norm_num, (theorem1_hypotheses_nonvacuous 0 le_rfl).1,
    hint.congr (.of_forall fun s ↦ by simp),
    tendsto_rpow_three_halves_mul_zero C fun p hpre _ ↦ ?_⟩
  have hden : ‖p‖ ^ (2 : ℝ) ≤ (1 + ‖p‖) ^ 2 :=
    Real.rpow_two ‖p‖ ▸ pow_le_pow_left₀ (norm_nonneg p) (by linarith) 2
  exact (hb p hpre.le).trans ((div_le_div_of_nonneg_left hC (by positivity) hden).trans_eq
    (div_eq_mul_inv _ _))

/-- Joint non-vacuity of `theorem1_repaired`: for every `σ₀ ≥ 0`, `positiveWitnessFunc σ₀`
satisfies both `Theorem1Hypotheses σ₀` and uniform vertical `L¹` domination by `(1 + y^2)⁻¹`,
and fulfills all conclusions of `theorem1_repaired`. -/
theorem theorem1_repaired_nonvacuous (σ₀ : ℝ) (hσ₀ : 0 ≤ σ₀) :
    Theorem1Hypotheses σ₀ (positiveWitnessFunc σ₀) ∧
    (∃ dom : ℝ → ℝ, Integrable dom volume ∧
      ∀ {x y : ℝ}, σ₀ ≤ x → y ≠ 0 →
        ‖positiveWitnessFunc σ₀ ((x : ℂ) + (y : ℂ) * I)‖ ≤ dom y) ∧
    (Theorem1Conclusions σ₀ (positiveWitnessFunc σ₀)
        (bromwichHalfPlane σ₀ (positiveWitnessFunc σ₀)) ∧
      HasBromwichLimit σ₀ (positiveWitnessFunc σ₀)
        (bromwichHalfPlane σ₀ (positiveWitnessFunc σ₀)) ∧
      (∀ t : ℝ, t ≤ 0 → bromwichHalfPlane σ₀ (positiveWitnessFunc σ₀) t = 0) ∧
      (∃ M : ℝ, ∀ t : ℝ,
        ‖bromwichHalfPlane σ₀ (positiveWitnessFunc σ₀) t‖ ≤ M * Real.exp (σ₀ * t))) := by
  have hT1 := (theorem1_hypotheses_nonvacuous σ₀ hσ₀).1
  have hdom : ∃ dom : ℝ → ℝ, Integrable dom volume ∧
      ∀ {x y : ℝ}, σ₀ ≤ x → y ≠ 0 →
        ‖positiveWitnessFunc σ₀ ((x : ℂ) + (y : ℂ) * I)‖ ≤ dom y := by
    refine ⟨fun y : ℝ ↦ (1 + y ^ 2)⁻¹, integrable_inv_one_add_sq, fun {x y} hx _ ↦ ?_⟩
    rw [positiveWitnessFunc_def, norm_inv, norm_pow]
    have hsq : 1 + y ^ 2 ≤ ‖((x : ℂ) + (y : ℂ) * I) - (σ₀ : ℂ) + 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      have hre : (((x : ℂ) + (y : ℂ) * I) - (σ₀ : ℂ) + 1).re = x - σ₀ + 1 := by simp
      have him : (((x : ℂ) + (y : ℂ) * I) - (σ₀ : ℂ) + 1).im = y := by simp
      rw [hre, him, ← sq, ← sq]
      nlinarith [show (1 : ℝ) ≤ x - σ₀ + 1 by linarith]
    exact inv_anti₀ (by positivity) hsq
  exact ⟨hT1, hdom, theorem1_repaired hT1 hdom⟩

/-- Joint non-vacuity of `lemma1_repaired` and `lemma1_zero_of_continuousOn`:
`positiveWitnessFunc 0` fulfills `Lemma1Hypotheses (3 / 2)`, uniform vertical `L¹` domination,
and closed-half-plane continuity `ContinuousOn (positiveWitnessFunc 0) {p : ℂ | 0 ≤ p.re}`, and
satisfies `bromwichHalfPlane 0 (positiveWitnessFunc 0) 0 = 0`. -/
theorem lemma1_repaired_nonvacuous :
    Lemma1Hypotheses (3 / 2) (positiveWitnessFunc 0) ∧
    ContinuousOn (positiveWitnessFunc 0) {p : ℂ | 0 ≤ p.re} ∧
    (∃ dom : ℝ → ℝ, Integrable dom volume ∧
      ∀ {x y : ℝ}, 0 ≤ x → y ≠ 0 →
        ‖positiveWitnessFunc 0 ((x : ℂ) + (y : ℂ) * I)‖ ≤ dom y) ∧
    Theorem1Conclusions 0 (positiveWitnessFunc 0)
      (bromwichHalfPlane 0 (positiveWitnessFunc 0)) ∧
    HasBromwichLimit 0 (positiveWitnessFunc 0) (bromwichHalfPlane 0 (positiveWitnessFunc 0)) ∧
    HasBromwichSeqLimit 0 (positiveWitnessFunc 0)
      (bromwichHalfPlane 0 (positiveWitnessFunc 0)) ∧
    bromwichHalfPlane 0 (positiveWitnessFunc 0) 0 = 0 := by
  have hL1 := lemma1_hypotheses_nonvacuous.1
  have hcont : ContinuousOn (positiveWitnessFunc 0) {p : ℂ | 0 ≤ p.re} := by
    rw [show positiveWitnessFunc 0 = fun q : ℂ ↦ ((q - ((0 : ℝ) : ℂ) + 1) ^ 2)⁻¹ from
      funext (positiveWitnessFunc_def 0)]
    refine ContinuousOn.inv₀ (by fun_prop) fun p hp ↦ pow_ne_zero 2 fun h0 ↦ ?_
    have hre := congrArg Complex.re h0
    simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.zero_re, Complex.one_re,
      Complex.zero_re] at hre
    linarith [show (0 : ℝ) ≤ p.re from hp]
  have hdom := (theorem1_repaired_nonvacuous 0 le_rfl).2.1
  have hrep := lemma1_repaired hL1 hdom
  have hcont_zero := lemma1_zero_of_continuousOn hL1 hcont
  exact ⟨hL1, hcont, hdom, hrep.1, hcont_zero.1, hcont_zero.2.1, hcont_zero.2.2⟩

end

end Papers.arxiv_2411_12932
