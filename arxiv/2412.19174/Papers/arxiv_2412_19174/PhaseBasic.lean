module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Asymptotic expansions for the
   generalised trigonometric integral and its zeros", arXiv:2412.19174,
   https://arxiv.org/abs/2412.19174, DOI: https://doi.org/10.1016/j.jmaa.2025.129463. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ComplexIncompleteGammaExt
public import PaperLib.Analysis.SpecialFunctions.CosineIntegral.Zeros
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2412_19174.Defs

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Analytic Phase Function `φ(a, z)`, Shifted Phase `Φ(a, z)`, and Lemma 3.1

Constructs the analytic and continuous phase `phase a z` (`φ(a, z)`) and shifted phase
`shiftedPhase a z` (`Φ(a, z) = φ(a, z) - π / 2`) for real `a < 1` in `arXiv:2412.19174`
(`paper.tex:100-113, 179-181, 334-407, 477-494, 592-606`), under standard Lean axioms.

## Main declarations

- `phaseRatioSheet`, `phaseLogDeriv`, `phaseAnchor`, `phaseSheet`: path-integral sheet from an
  anchor `R₀ ≤ 0` with `phaseSheet_eq_log_of_re_le` and `phaseSheet_eq_of_valid_anchor`.
- `phase`, `shiftedPhase`: principal-branch phase with `exp_two_I_mul_phase`,
  `exp_I_mul_phase_mul_modulus`, `ti_eq_modulus_mul_cos_phase`, `si_eq_modulus_mul_sin_phase`,
  `ci_eq_modulus_mul_cos_phase`, `hasDerivAt_phase`, and `strictMonoOn_phase_Ioi`.
- `differentiableOn_phase_re_pos`, `exists_analyticAt_phase_extension`,
  `continuousOn_phase_re_nonneg` (and `shiftedPhase` counterparts): Lemma 3.1.
- `re_one_div_two_I_mul_log_le_pi_div_two`, `phase_zero_cosineIntegralZero`,
  `exists_counterexample_phiexpr2_log`: refutation of global `(3.2)` and `(3.6)` at `a = 0, 2π`.
- `shiftedPhase_imaginary_axis_eq`, `re_shiftedPhase_imaginary_axis_mem_Ioo` (Lemma 3.2(iii)),
  and `strictMonoOn_im_shiftedPhase_imaginary_axis` (closing `paper.tex:487` negative-`A(s)` gap
  via `Complex.strictMonoOn_norm_scaledUpperGammaSheet`).
-/

public section

namespace Papers.arxiv_2412_19174

open Complex Filter MeasureTheory Metric Set Topology
open scoped Interval Real

/-! ### 1. Sheet-level phase ratio, logarithmic derivative, and path-integral sheet -/

section PhaseSheetConstruction

/-- Exponential phase ratio `e^(πia) Γ(a, e^w e^(-πi/2)) / Γ(a, e^w e^(πi/2))` on the
logarithmic sheet (`paper.tex:339`). -/
noncomputable def phaseRatioSheet (a : ℝ) (w : ℂ) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (a : ℂ)) *
      Complex.upperGammaSheet (a : ℂ) (w - Real.pi / 2 * Complex.I) /
    Complex.upperGammaSheet (a : ℂ) (w + Real.pi / 2 * Complex.I)

/-- Unfolding lemma for `phaseRatioSheet`. -/
theorem phaseRatioSheet_def (a : ℝ) (w : ℂ) :
    phaseRatioSheet a w = Complex.exp (Real.pi * Complex.I * (a : ℂ)) *
      Complex.upperGammaSheet (a : ℂ) (w - Real.pi / 2 * Complex.I) /
      Complex.upperGammaSheet (a : ℂ) (w + Real.pi / 2 * Complex.I) := by
  with_unfolding_all rfl

/-- Logarithmic derivative `(1 / (2i)) d/dw log(phaseRatioSheet a w) = e^(aw) f(a, e^w) / M^2`
on the logarithmic sheet (`paper.tex:180`). -/
noncomputable def phaseLogDeriv (a : ℝ) (w : ℂ) : ℂ :=
  Complex.exp ((a : ℂ) * w) * Complex.genTrigAuxFSheet (a : ℂ) w / modulusSqSheet (a : ℂ) w

/-- Unfolding lemma for `phaseLogDeriv`. -/
theorem phaseLogDeriv_def (a : ℝ) (w : ℂ) :
    phaseLogDeriv a w = Complex.exp ((a : ℂ) * w) * Complex.genTrigAuxFSheet (a : ℂ) w /
      modulusSqSheet (a : ℂ) w := by
  with_unfolding_all rfl

private lemma abs_im_pm_pi_div_two_le {w : ℂ} (hw : |w.im| ≤ Real.pi / 2) :
    |(w - Real.pi / 2 * Complex.I).im| ≤ Real.pi ∧
      |(w + Real.pi / 2 * Complex.I).im| ≤ Real.pi := by
  have him : ((Real.pi / 2 : ℂ) * Complex.I).im = Real.pi / 2 := by simp
  rw [abs_le] at hw
  exact ⟨by rw [Complex.sub_im, him, abs_le]; constructor <;> linarith,
    by rw [Complex.add_im, him, abs_le]; constructor <;> linarith⟩

/-- Non-vanishing of `phaseRatioSheet a w` on `|w.im| ≤ π / 2` for `a < 1`. -/
theorem phaseRatioSheet_ne_zero {a : ℝ} (ha : a < 1) {w : ℂ} (hw : |w.im| ≤ Real.pi / 2) :
    phaseRatioSheet a w ≠ 0 := by
  obtain ⟨hw1, hw2⟩ := abs_im_pm_pi_div_two_le hw; rw [phaseRatioSheet_def]
  exact div_ne_zero (mul_ne_zero (Complex.exp_ne_zero _)
    (Complex.upperGammaSheet_ne_zero_of_lt_one ha hw1))
    (Complex.upperGammaSheet_ne_zero_of_lt_one ha hw2)

private lemma hasDerivAt_phaseRatioSheet_of_modulusSq_ne {a : ℝ} {w : ℂ}
    (hw : modulusSqSheet (a : ℂ) w ≠ 0) :
    HasDerivAt (phaseRatioSheet a)
      (2 * Complex.I * phaseLogDeriv a w * phaseRatioSheet a w) w := by
  have hprod := modulusSqSheet_eq_upperGammaSheet_mul (a : ℂ) w
  let N := Complex.upperGammaSheet (a : ℂ) (w - Real.pi / 2 * Complex.I)
  let D := Complex.upperGammaSheet (a : ℂ) (w + Real.pi / 2 * Complex.I)
  let E := Complex.exp (Real.pi * Complex.I * (a : ℂ))
  have hN0 : N ≠ 0 := left_ne_zero_of_mul (hprod ▸ hw)
  have hD0 : D ≠ 0 := right_ne_zero_of_mul (hprod ▸ hw)
  have hN := ((Complex.hasDerivAt_upperGammaSheet (a : ℂ) (w - Real.pi / 2 * Complex.I)).comp w
    ((hasDerivAt_id w).sub_const _)).congr_deriv (mul_one _)
  have hD := ((Complex.hasDerivAt_upperGammaSheet (a : ℂ) (w + Real.pi / 2 * Complex.I)).comp w
    ((hasDerivAt_id w).add_const _)).congr_deriv (mul_one _)
  rw [show phaseRatioSheet a = fun u : ℂ ↦ E * Complex.upperGammaSheet (a : ℂ)
      (u - Real.pi / 2 * Complex.I) / Complex.upperGammaSheet (a : ℂ)
      (u + Real.pi / 2 * Complex.I) from funext (phaseRatioSheet_def a)]
  refine ((hN.const_mul E).div hD hD0).congr_deriv ?_
  have hF2 : 2 * Complex.I * Complex.genTrigAuxFSheet (a : ℂ) w =
      Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ) - Complex.exp w * Complex.I) * N -
        Complex.exp (-(Real.pi / 2 * Complex.I * (a : ℂ)) + Complex.exp w * Complex.I) * D := by
    rw [Complex.genTrigAuxFSheet_def, ← mul_assoc, mul_one_div_cancel (by simp), one_mul]
  have hexp_p : Complex.exp (w + Real.pi / 2 * Complex.I) = Complex.I * Complex.exp w := by
    rw [Complex.exp_add, Complex.exp_pi_div_two_mul_I]; ring
  have hexp_m : Complex.exp (w - Real.pi / 2 * Complex.I) = -Complex.I * Complex.exp w := by
    rw [sub_eq_add_neg, show -(Real.pi / 2 * Complex.I) = -((Real.pi / 2 : ℂ) * Complex.I) by
      ring, Complex.exp_add, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, inv_I]; ring
  have h1 : E * Complex.exp ((a : ℂ) * (w + Real.pi / 2 * Complex.I) -
        Complex.exp (w + Real.pi / 2 * Complex.I)) = Complex.exp ((a : ℂ) * w) * E *
      Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ) - Complex.exp w * Complex.I) := by
    rw [hexp_p]; dsimp only [E]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have h2 : E * Complex.exp ((a : ℂ) * (w - Real.pi / 2 * Complex.I) -
        Complex.exp (w - Real.pi / 2 * Complex.I)) = Complex.exp ((a : ℂ) * w) * E *
      Complex.exp (-(Real.pi / 2 * Complex.I * (a : ℂ)) + Complex.exp w * Complex.I) := by
    rw [hexp_m]; dsimp only [E]; rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    congr 1; ring
  have hnum : E * -Complex.exp ((a : ℂ) * (w - Real.pi / 2 * Complex.I) -
        Complex.exp (w - Real.pi / 2 * Complex.I)) * D - E * N * -Complex.exp
        ((a : ℂ) * (w + Real.pi / 2 * Complex.I) - Complex.exp (w + Real.pi / 2 * Complex.I)) =
      2 * Complex.I * (Complex.exp ((a : ℂ) * w) * Complex.genTrigAuxFSheet (a : ℂ) w) * E := by
    linear_combination N * h1 - D * h2 - Complex.exp ((a : ℂ) * w) * E * hF2
  dsimp only; rw [phaseLogDeriv_def, hprod]
  change (E * -Complex.exp _ * D - E * N * -Complex.exp _) / D ^ 2 = 2 * Complex.I *
    (Complex.exp ((a : ℂ) * w) * Complex.genTrigAuxFSheet (a : ℂ) w / (N * D)) * (E * N / D)
  rw [hnum]; field_simp [hN0, hD0]

private lemma tendsto_shift_comap_re_atBot {c : ℝ} (hc : |c| ≤ Real.pi / 2) :
    Tendsto (fun w : ℂ ↦ w + (c : ℂ) * Complex.I)
      (comap Complex.re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ Real.pi / 2})
      (comap Complex.re atBot ⊓ 𝓟 {u : ℂ | |u.im| ≤ Real.pi}) := by
  refine tendsto_inf.mpr ⟨tendsto_comap_iff.mpr ((tendsto_comap.mono_left inf_le_left).congr
    fun _ ↦ by simp), tendsto_principal.mpr ?_⟩
  filter_upwards [mem_inf_of_right (mem_principal_self _)] with w (hw : |w.im| ≤ Real.pi / 2)
  rw [show (w + (c : ℂ) * Complex.I).im = w.im + c by simp]
  exact (abs_add_le w.im c).trans (by linarith)

/-- Small-argument limit of `phaseRatioSheet a w` as `w.re → -∞` with `|w.im| ≤ π / 2`:
converges to `exp (i * π / 2 * (a + |a|))` (`paper.tex:104, 352`). -/
theorem tendsto_phaseRatioSheet_comap_re_atBot {a : ℝ} (ha : a < 1) :
    Tendsto (phaseRatioSheet a)
      (comap Complex.re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ Real.pi / 2})
      (𝓝 (Complex.exp (Complex.I * ((Real.pi / 2 * (a + |a|) : ℝ) : ℂ)))) := by
  let F : Filter ℂ := comap Complex.re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ Real.pi / 2}
  have hshift_m : Tendsto (fun w : ℂ ↦ w - Real.pi / 2 * Complex.I) F
      (comap Complex.re atBot ⊓ 𝓟 {u : ℂ | |u.im| ≤ Real.pi}) := by
    simpa [sub_eq_add_neg, mul_comm, neg_mul] using (tendsto_shift_comap_re_atBot
      (c := -Real.pi / 2) (by rw [abs_div, abs_neg, abs_of_pos Real.pi_pos,
        abs_of_pos two_pos])).congr fun w ↦ by push_cast; ring
  have hshift_p : Tendsto (fun w : ℂ ↦ w + Real.pi / 2 * Complex.I) F
      (comap Complex.re atBot ⊓ 𝓟 {u : ℂ | |u.im| ≤ Real.pi}) := by
    simpa using tendsto_shift_comap_re_atBot (c := Real.pi / 2)
      (by rw [abs_of_pos (half_pos Real.pi_pos)])
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · have hne : -(1 / (a : ℂ)) ≠ 0 :=
      neg_ne_zero.mpr (one_div_ne_zero (ofReal_ne_zero.mpr ha_neg.ne))
    have hdiv := ((Complex.tendsto_exp_neg_mul_upperGammaSheet ha_neg Real.pi).comp hshift_m).div
      ((Complex.tendsto_exp_neg_mul_upperGammaSheet ha_neg Real.pi).comp hshift_p) hne
    have hexp1 : Complex.exp (Complex.I * ((Real.pi / 2 * (a + |a|) : ℝ) : ℂ)) = 1 := by
      simp [abs_of_neg ha_neg]
    rw [div_self hne] at hdiv; rw [hexp1]
    refine hdiv.congr fun w ↦ ?_
    dsimp [Function.comp_def]; rw [phaseRatioSheet_def, mul_div_mul_comm,
      show Complex.exp (-(a : ℂ) * (w - Real.pi / 2 * Complex.I)) / Complex.exp (-(a : ℂ) *
        (w + Real.pi / 2 * Complex.I)) = Complex.exp (Real.pi * Complex.I * (a : ℂ)) by
          rw [← Complex.exp_sub]; congr 1; ring, mul_div_assoc]
  · have hinv : Tendsto (fun w : ℂ ↦ (Real.pi * Complex.I) / (w + Real.pi / 2 * Complex.I))
        F (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [norm_div] using tendsto_const_nhds.div_atTop (tendsto_atTop_mono
        (fun w : ℂ ↦ (neg_le_abs w.re).trans (by
          simpa using Complex.abs_re_le_norm (w + Real.pi / 2 * Complex.I)))
        (tendsto_neg_atBot_atTop.comp (tendsto_comap.mono_left inf_le_left))))
    have h1sub : Tendsto (fun w : ℂ ↦ 1 - (Real.pi * Complex.I) /
        (w + Real.pi / 2 * Complex.I)) F (𝓝 1) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℂ))).sub hinv
    have hratio : Tendsto (fun w : ℂ ↦ -(w - Real.pi / 2 * Complex.I) /
        -(w + Real.pi / 2 * Complex.I)) F (𝓝 1) := h1sub.congr' (by
      filter_upwards [tendsto_comap.mono_left inf_le_left (eventually_le_atBot (-1))]
        with w (hw : w.re ≤ -1)
      have hne : w + Real.pi / 2 * Complex.I ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
      rw [one_sub_div hne, ← neg_div_neg_eq]; congr 1; ring)
    have hprod := (((Complex.tendsto_upperGammaSheet_zero_left_div_neg Real.pi).comp hshift_m).div
      ((Complex.tendsto_upperGammaSheet_zero_left_div_neg Real.pi).comp hshift_p) one_ne_zero).mul
      hratio
    simp only [div_one, one_mul, abs_zero, add_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero] at hprod ⊢
    refine hprod.congr' ?_
    filter_upwards [tendsto_comap.mono_left inf_le_left (eventually_le_atBot (-1))]
      with w (hw : w.re ≤ -1)
    dsimp [Function.comp_def]; rw [phaseRatioSheet_def, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, one_mul]
    set u₁ := w - Real.pi / 2 * Complex.I; set u₂ := w + Real.pi / 2 * Complex.I
    have hne : ∀ z : ℂ, z.re ≤ -1 → z ≠ 0 := fun z hz h0 ↦ by simp [h0] at hz; linarith
    have hu₁ : u₁ ≠ 0 := hne _ (by simpa [u₁] using hw)
    have hu₂ : u₂ ≠ 0 := hne _ (by simpa [u₂] using hw)
    change (Complex.upperGammaSheet 0 u₁ / -u₁) / (Complex.upperGammaSheet 0 u₂ / -u₂) *
      (-u₁ / -u₂) = _; field_simp [hu₁, hu₂]
  · have hG0 : Complex.Gamma (a : ℂ) ≠ 0 := Complex.Gamma_ofReal (a : ℝ) ▸
      Complex.ofReal_ne_zero.mpr (Real.Gamma_pos_of_pos ha_pos).ne'
    have hdiv := ((tendsto_const_nhds (x := Complex.exp (Real.pi * Complex.I * (a : ℂ)))).mul
      ((Complex.tendsto_upperGammaSheet_comap_re_atBot ha_pos).comp
        (hshift_m.mono_right inf_le_left))).div ((Complex.tendsto_upperGammaSheet_comap_re_atBot
        ha_pos).comp (hshift_p.mono_right inf_le_left)) hG0
    rw [mul_div_assoc, div_self hG0, mul_one] at hdiv
    rw [show Complex.exp (Complex.I * ((Real.pi / 2 * (a + |a|) : ℝ) : ℂ)) =
        Complex.exp (Real.pi * Complex.I * (a : ℂ)) by
      rw [abs_of_pos ha_pos]; congr 1; push_cast; ring]
    exact hdiv.congr fun w ↦ by simp [phaseRatioSheet_def]

private lemma phaseRatioSheet_limit_mem_slitPlane {a : ℝ} (ha : a < 1) :
    Complex.exp (Complex.I * ((Real.pi / 2 * (a + |a|) : ℝ) : ℂ)) ∈ Complex.slitPlane := by
  rcases le_or_gt a 0 with ha0 | ha0
  · rw [abs_of_nonpos ha0, add_neg_cancel, mul_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero]; exact Complex.one_mem_slitPlane
  · rw [Complex.mem_slitPlane_iff, mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
    exact Or.inr (Real.sin_pos_of_pos_of_lt_pi (by rw [abs_of_pos ha0]; positivity)
      (by rw [abs_of_pos ha0]; nlinarith [Real.pi_pos])).ne'

/-- Existence of an asymptotic anchor `R₀ ≤ 0` with `phaseRatioSheet a u ∈ slitPlane` for
`u.re ≤ R₀ ∧ |u.im| ≤ π / 2`. -/
theorem exists_phaseAnchor {a : ℝ} (ha : a < 1) :
    ∃ R₀ : ℝ, R₀ ≤ 0 ∧
      ∀ u : ℂ, u.re ≤ R₀ → |u.im| ≤ Real.pi / 2 → phaseRatioSheet a u ∈ Complex.slitPlane := by
  have hmem := (tendsto_phaseRatioSheet_comap_re_atBot ha).eventually
    (Complex.isOpen_slitPlane.mem_nhds (phaseRatioSheet_limit_mem_slitPlane ha))
  rw [eventually_inf_principal, eventually_comap] at hmem
  rcases eventually_atBot.mp hmem with ⟨R, hR⟩
  exact ⟨min R 0, min_le_right R 0, fun u hre him ↦
    hR u.re (hre.trans (min_le_left R 0)) u rfl him⟩

/-- Canonical asymptotic anchor `R₀ ≤ 0` for `phaseSheet a`. -/
noncomputable def phaseAnchor (a : ℝ) : ℝ :=
  if ha : a < 1 then (exists_phaseAnchor ha).choose else 0

/-- `phaseAnchor a ≤ 0` for every `a : ℝ`. -/
theorem phaseAnchor_nonpos (a : ℝ) : phaseAnchor a ≤ 0 := by
  rw [phaseAnchor]; split_ifs with ha
  · exact (exists_phaseAnchor ha).choose_spec.1
  · exact le_rfl

/-- For `a < 1`, `phaseRatioSheet a u ∈ Complex.slitPlane` when `u.re ≤ phaseAnchor a` and
`|u.im| ≤ π / 2`. -/
theorem phaseRatioSheet_mem_slitPlane_of_re_le_phaseAnchor {a : ℝ} (ha : a < 1) {u : ℂ}
    (hre : u.re ≤ phaseAnchor a) (him : |u.im| ≤ Real.pi / 2) :
    phaseRatioSheet a u ∈ Complex.slitPlane := by
  rw [phaseAnchor] at hre; split_ifs at hre; exact (exists_phaseAnchor ha).choose_spec.2 u hre him

/-- Phase function `φ(a, e^w)` on the logarithmic sheet (`paper.tex:100, 180, 339-344`). -/
noncomputable def phaseSheet (a : ℝ) (w : ℂ) : ℂ :=
  (1 / (2 * Complex.I)) * Complex.log (phaseRatioSheet a (phaseAnchor a : ℂ)) +
    ∫ t in (0 : ℝ)..1, (w - (phaseAnchor a : ℂ)) *
      phaseLogDeriv a ((1 - (t : ℂ)) * (phaseAnchor a : ℂ) + (t : ℂ) * w)

/-- Unfolding lemma for `phaseSheet`. -/
theorem phaseSheet_def (a : ℝ) (w : ℂ) : phaseSheet a w =
    (1 / (2 * Complex.I)) * Complex.log (phaseRatioSheet a (phaseAnchor a : ℂ)) +
      ∫ t in (0 : ℝ)..1, (w - (phaseAnchor a : ℂ)) *
        phaseLogDeriv a ((1 - (t : ℂ)) * (phaseAnchor a : ℂ) + (t : ℂ) * w) := by
  with_unfolding_all rfl

/-! ### 2. Calculus engine for `phaseSheet` -/

private lemma isOpen_modulusSqSheet_ne_zero (a : ℂ) : IsOpen {u : ℂ | modulusSqSheet a u ≠ 0} :=
  isOpen_ne.preimage (differentiable_modulusSqSheet_right a).continuous

private lemma differentiableOn_phaseLogDeriv (a : ℝ) :
    DifferentiableOn ℂ (phaseLogDeriv a) {u : ℂ | modulusSqSheet (a : ℂ) u ≠ 0} := fun _ hu ↦ by
  rw [show phaseLogDeriv a = fun z : ℂ ↦
      Complex.exp ((a : ℂ) * z) * Complex.genTrigAuxFSheet (a : ℂ) z / modulusSqSheet (a : ℂ) z
    from funext (phaseLogDeriv_def a)]
  exact ((((differentiableAt_id.const_mul (a : ℂ)).cexp.mul
    (Complex.differentiable_genTrigAuxFSheet_right (a : ℂ)).differentiableAt).div
    (differentiable_modulusSqSheet_right (a : ℂ)).differentiableAt hu)).differentiableWithinAt

private lemma hasDerivAt_segment_ofReal (u₀ u₁ : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) * u₀ + (s : ℂ) * u₁) (u₁ - u₀) t := by
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 - (s : ℂ)) * u₀) (-u₀) t := by
    simpa using ((hasDerivAt_id' t).ofReal_comp.const_sub (1 : ℂ)).mul_const u₀
  exact (h1.add (by simpa using (hasDerivAt_id' t).ofReal_comp.mul_const u₁)).congr_deriv
    (by ring)

private lemma hasDerivAt_integral_Icc {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 ℂ] {V : Set 𝕜}
    (hV : IsOpen V) {F F' : 𝕜 → ℝ → ℂ} (hF_cont : ∀ x ∈ V, ContinuousOn (F x) (Icc (0 : ℝ) 1))
    (hF'_cont : ContinuousOn (fun p : 𝕜 × ℝ ↦ F' p.1 p.2) (V ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ x ∈ V, ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt (fun y ↦ F y t) (F' x t) x)
    {x₀ : 𝕜} (hx₀ : x₀ ∈ V) :
    HasDerivAt (fun x ↦ ∫ t in (0 : ℝ)..1, F x t) (∫ t in (0 : ℝ)..1, F' x₀ t) x₀ := by
  obtain ⟨δ, hδ0, hδV⟩ := Metric.isOpen_iff.mp hV x₀ hx₀
  have hs_V : Metric.closedBall x₀ (δ / 2) ⊆ V :=
    (Metric.closedBall_subset_ball (half_lt_self hδ0)).trans hδV
  have hF'_s := hF'_cont.mono (Set.prod_mono hs_V Subset.rfl)
  obtain ⟨M, hM⟩ :=
    (isCompact_closedBall x₀ (δ / 2) |>.prod isCompact_Icc).bddAbove_image hF'_s.norm
  have hu : Ι (0 : ℝ) 1 ⊆ Icc 0 1 :=
    Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ Set.uIoc_subset_uIcc
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.closedBall_mem_nhds x₀ (half_pos hδ0))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ (half_pos hδ0)) fun x hx ↦
      ((hF_cont x (hs_V (Metric.ball_subset_closedBall hx))).mono hu).aestronglyMeasurable
        measurableSet_uIoc) ((hF_cont x₀ hx₀).intervalIntegrable_of_Icc zero_le_one)
    (((hF'_s.comp (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
      ⟨Metric.mem_closedBall_self (half_pos hδ0).le, ht⟩).mono hu).aestronglyMeasurable
      measurableSet_uIoc) (Eventually.of_forall fun t ht x hx ↦
      (hM ⟨(x, t), ⟨hx, hu ht⟩, rfl⟩).trans (le_max_left M 0)) intervalIntegrable_const
    (Eventually.of_forall fun t ht x hx ↦ hdiff x (hs_V hx) t (hu ht))).2

private lemma hasDerivAt_segment_integral {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {u₀ w₀ : ℂ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1, (1 - (t : ℂ)) * u₀ + (t : ℂ) * w₀ ∈ U) :
    ∃ r > 0, ∀ w ∈ Metric.ball w₀ r,
      (∀ t ∈ Icc (0 : ℝ) 1, (1 - (t : ℂ)) * u₀ + (t : ℂ) * w ∈ U) ∧ HasDerivAt
        (fun z : ℂ ↦ ∫ t in (0 : ℝ)..1, (z - u₀) * f ((1 - (t : ℂ)) * u₀ + (t : ℂ) * z))
        (f w) w := by
  let Φ : ℝ × ℂ → ℂ := fun p ↦ (1 - (p.1 : ℂ)) * u₀ + (p.1 : ℂ) * p.2
  obtain ⟨_, W, _, hW, hIV, hwW, hVW⟩ := generalized_tube_lemma isCompact_Icc isCompact_singleton
    (hU.preimage (by fun_prop : Continuous Φ)) (by rintro ⟨t, w⟩ ⟨ht, rfl⟩; exact hseg t ht)
  obtain ⟨r, hr0, hrW⟩ := Metric.isOpen_iff.mp hW w₀ (hwW (mem_singleton w₀))
  have hw_seg : ∀ w ∈ Metric.ball w₀ r, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - (t : ℂ)) * u₀ + (t : ℂ) * w ∈ U := fun w hw t ht ↦
    (hVW ⟨hIV ht, hrW hw⟩ : Φ (t, w) ∈ U)
  let F' : ℂ → ℝ → ℂ := fun z t ↦ f ((1 - (t : ℂ)) * u₀ + (t : ℂ) * z) +
    (z - u₀) * (t : ℂ) * deriv f ((1 - (t : ℂ)) * u₀ + (t : ℂ) * z)
  have harg_cont : Continuous (fun p : ℂ × ℝ ↦ (1 - (p.2 : ℂ)) * u₀ + (p.2 : ℂ) * p.1) := by
    fun_prop
  have h_in : ∀ p ∈ Metric.ball w₀ r ×ˢ Icc (0 : ℝ) 1,
      (1 - (p.2 : ℂ)) * u₀ + (p.2 : ℂ) * p.1 ∈ U := fun p hp ↦ hw_seg p.1 hp.1 p.2 hp.2
  have hF'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2) (Metric.ball w₀ r ×ˢ Icc (0 : ℝ) 1) :=
    (hf.continuousOn.comp harg_cont.continuousOn h_in).add (((continuous_fst.sub
      continuous_const).mul (Complex.continuous_ofReal.comp continuous_snd)).continuousOn.mul
      ((hf.deriv hU).continuousOn.comp harg_cont.continuousOn h_in))
  refine ⟨r, hr0, fun w hw ↦ ⟨hw_seg w hw, ?_⟩⟩
  have hderiv_int := hasDerivAt_integral_Icc (F := fun z t ↦
      (z - u₀) * f ((1 - (t : ℂ)) * u₀ + (t : ℂ) * z)) Metric.isOpen_ball
    (fun z hz ↦ continuousOn_const.mul (hf.continuousOn.comp (by fun_prop : Continuous fun t : ℝ ↦
      (1 - (t : ℂ)) * u₀ + (t : ℂ) * z).continuousOn fun t ht ↦ hw_seg z hz t ht)) hF'_cont
    (fun z hz t ht ↦ by
      have harg : HasDerivAt (fun y : ℂ ↦ (1 - (t : ℂ)) * u₀ + (t : ℂ) * y) (t : ℂ) z := by
        simpa using ((hasDerivAt_id z).const_mul (t : ℂ)).const_add ((1 - (t : ℂ)) * u₀)
      have hf' := (hf.differentiableAt (hU.mem_nhds (hw_seg z hz t ht))).hasDerivAt.comp z harg
      exact (((hasDerivAt_id' z).sub_const u₀).fun_mul hf').congr_deriv
        (by dsimp only [Function.comp_def, F']; ring)) hw
  have hftc : ∫ t in (0 : ℝ)..1, F' w t = f w := by
    have hder : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt
        (fun s : ℝ ↦ (s : ℂ) * f ((1 - (s : ℂ)) * u₀ + (s : ℂ) * w)) (F' w t) t := fun t ht ↦ by
      rw [Set.uIcc_of_le zero_le_one] at ht
      exact ((hasDerivAt_id' t).ofReal_comp.mul ((hf.differentiableAt (hU.mem_nhds
        (hw_seg w hw t ht))).hasDerivAt.scomp t (hasDerivAt_segment_ofReal u₀ w t))).congr_deriv
        (by dsimp only [Function.comp_def, F']; rw [smul_eq_mul]; push_cast; ring)
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((hF'_cont.comp
      (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
        ⟨hw, ht⟩).intervalIntegrable_of_Icc zero_le_one)
  rwa [hftc] at hderiv_int

private lemma segment_integral_triangle {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f U) {u₀ u₁ w : ℂ}
    (htri : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1,
      (1 - (t : ℂ)) * ((1 - (s : ℂ)) * u₀ + (s : ℂ) * u₁) + (t : ℂ) * w ∈ U) :
    (∫ t in (0 : ℝ)..1, (w - u₀) * f ((1 - (t : ℂ)) * u₀ + (t : ℂ) * w)) =
      (∫ t in (0 : ℝ)..1, (u₁ - u₀) * f ((1 - (t : ℂ)) * u₀ + (t : ℂ) * u₁)) +
        ∫ t in (0 : ℝ)..1, (w - u₁) * f ((1 - (t : ℂ)) * u₁ + (t : ℂ) * w) := by
  let γ : ℝ → ℂ := fun s ↦ (1 - (s : ℂ)) * u₀ + (s : ℂ) * u₁
  let Φ : ℝ × ℝ → ℂ := fun p ↦ (1 - (p.2 : ℂ)) * γ p.1 + (p.2 : ℂ) * w
  have hΦ_cont : Continuous Φ := by fun_prop
  obtain ⟨V, _, hV, _, hIV, hIW, hVW⟩ := generalized_tube_lemma isCompact_Icc isCompact_Icc
    (hU.preimage hΦ_cont) (by rintro ⟨s, t⟩ ⟨hs, ht⟩; exact htri s hs t ht)
  let F' : ℝ → ℝ → ℂ := fun s t ↦ -(u₁ - u₀) * f (Φ (s, t)) +
    (w - γ s) * ((1 - (t : ℂ)) * (u₁ - u₀)) * deriv f (Φ (s, t))
  have h_in : ∀ p ∈ V ×ˢ Icc (0 : ℝ) 1, Φ p ∈ U := fun p hp ↦ hVW ⟨hp.1, hIW hp.2⟩
  have hF'_cont : ContinuousOn (fun p : ℝ × ℝ ↦ F' p.1 p.2) (V ×ˢ Icc (0 : ℝ) 1) :=
    ((continuousOn_const.mul (hf.continuousOn.comp hΦ_cont.continuousOn h_in)).add
      (((continuousOn_const.sub (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ γ p.1) _)).mul
        ((continuousOn_const.sub (by fun_prop : ContinuousOn (fun p : ℝ × ℝ ↦ (p.2 : ℂ)) _)).mul
          continuousOn_const)).mul ((hf.deriv hU).continuousOn.comp hΦ_cont.continuousOn h_in)))
  let I : ℝ → ℂ := fun s ↦ ∫ t in (0 : ℝ)..1, (w - γ s) * f (Φ (s, t))
  have hI_deriv : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt I (-(u₁ - u₀) * f (γ s)) s := fun s hs ↦ by
    have hderiv_int := hasDerivAt_integral_Icc (F := fun s t ↦ (w - γ s) * f (Φ (s, t))) hV
      (fun x hx ↦ continuousOn_const.mul (hf.continuousOn.comp
        (hΦ_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
        fun t ht ↦ h_in (x, t) ⟨hx, ht⟩)) hF'_cont
      (fun x hx t ht ↦ by
        have hγ_der := hasDerivAt_segment_ofReal u₀ u₁ x
        have harg : HasDerivAt (fun y : ℝ ↦ Φ (y, t)) ((1 - (t : ℂ)) * (u₁ - u₀)) x :=
          (hγ_der.const_mul (1 - (t : ℂ))).add_const ((t : ℂ) * w)
        exact (((hasDerivAt_const x w).fun_sub hγ_der).fun_mul ((hf.differentiableAt
          (hU.mem_nhds (h_in (x, t) ⟨hx, ht⟩))).hasDerivAt.scomp x harg)).congr_deriv
          (by dsimp only [Function.comp_def, F', Φ]; rw [smul_eq_mul]; ring)) (hIV hs)
    have hftc : ∫ t in (0 : ℝ)..1, F' s t = -(u₁ - u₀) * f (γ s) := by
      have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun r : ℝ ↦ (1 - (r : ℂ)) * (u₁ - u₀) * f (Φ (s, r))) (F' s t) t := by
        intro t ht; rw [Set.uIcc_of_le zero_le_one] at ht
        have hpref : HasDerivAt (fun r : ℝ ↦ (1 - (r : ℂ)) * (u₁ - u₀)) (-(u₁ - u₀)) t :=
          (((hasDerivAt_id' t).ofReal_comp.const_sub (1 : ℂ)).mul_const (u₁ - u₀)).congr_deriv
            (by simp)
        refine (hpref.mul ((hf.differentiableAt (hU.mem_nhds (htri s hs t ht))).hasDerivAt.scomp t
          (hasDerivAt_segment_ofReal (γ s) w t))).congr_deriv ?_
        dsimp only [Function.comp_def, F', Φ, γ]; rw [smul_eq_mul]; ring
      have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hder ((hF'_cont.comp
        (continuous_const.prodMk continuous_id).continuousOn fun t ht ↦
          ⟨hIV hs, ht⟩).intervalIntegrable_of_Icc zero_le_one)
      have h1 : Φ (s, 1) = w := by simp [Φ]
      have h0 : Φ (s, 0) = γ s := by simp [Φ]
      rw [hint, h1, h0]; push_cast; ring
    rwa [hftc] at hderiv_int
  have hmain := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hI_deriv s (Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1) ▸ hs))
    ((continuousOn_const.mul (hf.continuousOn.comp (by fun_prop : Continuous γ).continuousOn
      fun s hs ↦ by simpa [γ] using htri s hs 0 ⟨le_rfl, zero_le_one⟩)).intervalIntegrable_of_Icc
      zero_le_one)
  have hI1 : I 1 = ∫ t in (0 : ℝ)..1, (w - u₁) * f ((1 - (t : ℂ)) * u₁ + (t : ℂ) * w) := by
    simp [I, Φ, γ]
  have hI0 : I 0 = ∫ t in (0 : ℝ)..1, (w - u₀) * f ((1 - (t : ℂ)) * u₀ + (t : ℂ) * w) := by
    simp [I, Φ, γ]
  rw [hI1, hI0, show (fun s : ℝ ↦ -(u₁ - u₀) * f (γ s)) = fun s ↦ -((u₁ - u₀) * f (γ s)) by
    ext s; ring, intervalIntegral.integral_neg] at hmain
  linear_combination hmain

private lemma segment_log_phaseRatioSheet {a : ℝ} {u₀ u₁ : ℂ}
    (hseg : ∀ t ∈ Icc (0 : ℝ) 1,
      phaseRatioSheet a ((1 - (t : ℂ)) * u₀ + (t : ℂ) * u₁) ∈ Complex.slitPlane) :
    ∫ t in (0 : ℝ)..1, (u₁ - u₀) * phaseLogDeriv a ((1 - (t : ℂ)) * u₀ + (t : ℂ) * u₁) =
      (1 / (2 * Complex.I)) *
        (Complex.log (phaseRatioSheet a u₁) - Complex.log (phaseRatioSheet a u₀)) := by
  let γ : ℝ → ℂ := fun t ↦ (1 - (t : ℂ)) * u₀ + (t : ℂ) * u₁
  have hmod_ne : ∀ t ∈ Icc (0 : ℝ) 1, modulusSqSheet (a : ℂ) (γ t) ≠ 0 := fun t ht h0 ↦ by
    have hsl := hseg t ht; have hprod := modulusSqSheet_eq_upperGammaSheet_mul (a : ℂ) (γ t)
    rw [h0] at hprod
    rcases mul_eq_zero.mp hprod.symm with h | h <;> [rw [phaseRatioSheet_def, h, mul_zero,
      zero_div] at hsl; rw [phaseRatioSheet_def, h, div_zero] at hsl] <;>
      exact Complex.zero_notMem_slitPlane hsl
  have hder : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ (1 / (2 * Complex.I)) * Complex.log (phaseRatioSheet a (γ s)))
        ((u₁ - u₀) * phaseLogDeriv a (γ t)) t := fun t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht
    set p := phaseRatioSheet a ((1 - (t : ℂ)) * u₀ + (t : ℂ) * u₁)
    have hpr_ne : p ≠ 0 := Complex.slitPlane_ne_zero (hseg t ht)
    refine ((((Complex.hasDerivAt_log (hseg t ht)).comp (γ t)
      (hasDerivAt_phaseRatioSheet_of_modulusSq_ne (hmod_ne t ht))).scomp t
      (hasDerivAt_segment_ofReal u₀ u₁ t)).const_mul (1 / (2 * Complex.I))).congr_deriv ?_
    dsimp only [γ]; rw [smul_eq_mul]
    change 1 / (2 * Complex.I) * ((u₁ - u₀) * (p⁻¹ * (2 * Complex.I * _ * p))) = _
    field_simp [Complex.I_ne_zero, hpr_ne]
  simpa [γ, mul_sub] using intervalIntegral.integral_eq_sub_of_hasDerivAt hder
    ((continuousOn_const.mul ((differentiableOn_phaseLogDeriv a).continuousOn.comp
      (by fun_prop : Continuous γ).continuousOn
      fun t ht ↦ hmod_ne t ht)).intervalIntegrable_of_Icc zero_le_one)

private lemma strip_subset_modulusSqSheet_ne_zero {a : ℝ} (ha : a < 1) :
    {u : ℂ | |u.im| ≤ Real.pi / 2} ⊆ {u : ℂ | modulusSqSheet (a : ℂ) u ≠ 0} :=
  fun _ hu ↦ modulusSqSheet_ne_zero_of_lt_one ha hu

private lemma zero_im_mem_strip (r : ℝ) : |(r : ℂ).im| ≤ Real.pi / 2 := by
  simpa using Real.pi_div_two_pos.le

private lemma mem_strip_segment {u₀ u₁ : ℂ} (h₀ : |u₀.im| ≤ Real.pi / 2)
    (h₁ : |u₁.im| ≤ Real.pi / 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |((1 - (t : ℂ)) * u₀ + (t : ℂ) * u₁).im| ≤ Real.pi / 2 := by
  rw [show ((1 - (t : ℂ)) * u₀ + (t : ℂ) * u₁).im = (1 - t) * u₀.im + t * u₁.im by simp]
  calc |(1 - t) * u₀.im + t * u₁.im| ≤ |(1 - t) * u₀.im| + |t * u₁.im| := abs_add_le _ _
    _ = (1 - t) * |u₀.im| + t * |u₁.im| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht.2), abs_of_nonneg ht.1]
    _ ≤ (1 - t) * (Real.pi / 2) + t * (Real.pi / 2) := by nlinarith [ht.1, ht.2]
    _ = Real.pi / 2 := by ring

/-- On `{w | w.re ≤ phaseAnchor a ∧ |w.im| ≤ π / 2}`, `phaseSheet a w` equals the principal
logarithm `(1 / (2i)) * Complex.log (phaseRatioSheet a w)`. -/
theorem phaseSheet_eq_log_of_re_le {a : ℝ} (ha : a < 1) {w : ℂ}
    (hre : w.re ≤ phaseAnchor a) (him : |w.im| ≤ Real.pi / 2) :
    phaseSheet a w = (1 / (2 * Complex.I)) * Complex.log (phaseRatioSheet a w) := by
  rw [phaseSheet_def, segment_log_phaseRatioSheet]
  · ring
  · refine fun t ht ↦ phaseRatioSheet_mem_slitPlane_of_re_le_phaseAnchor ha ?_
      (mem_strip_segment (zero_im_mem_strip _) him ht)
    simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
      Complex.ofReal_im, sub_zero, mul_zero]; nlinarith [ht.1, ht.2]

/-- Anchor independence: `phaseSheet a w` on `|w.im| ≤ π / 2` is unchanged if `phaseAnchor a` is
replaced by any valid anchor `R : ℝ` on `{u | u.re ≤ R ∧ |u.im| ≤ π / 2}`. -/
theorem phaseSheet_eq_of_valid_anchor {a R : ℝ} (ha : a < 1)
    (hR : ∀ u : ℂ, u.re ≤ R → |u.im| ≤ Real.pi / 2 → phaseRatioSheet a u ∈ Complex.slitPlane)
    {w : ℂ} (hw : |w.im| ≤ Real.pi / 2) :
    phaseSheet a w = (1 / (2 * Complex.I)) * Complex.log (phaseRatioSheet a (R : ℂ)) +
      ∫ t in (0 : ℝ)..1,
        (w - (R : ℂ)) * phaseLogDeriv a ((1 - (t : ℂ)) * (R : ℂ) + (t : ℂ) * w) := by
  have hseg_R : ∀ t ∈ Icc (0 : ℝ) 1, phaseRatioSheet a ((1 - (t : ℂ)) * (phaseAnchor a : ℂ) +
      (t : ℂ) * (R : ℂ)) ∈ Complex.slitPlane := fun t ht ↦ by
    have him := mem_strip_segment (zero_im_mem_strip (phaseAnchor a)) (zero_im_mem_strip R) ht
    have hre : ((1 - (t : ℂ)) * (phaseAnchor a : ℂ) + (t : ℂ) * (R : ℂ)).re =
        (1 - t) * phaseAnchor a + t * R := by simp
    rcases le_total (phaseAnchor a) R with _ | _
    · exact hR _ (by rw [hre]; nlinarith [ht.1, ht.2]) him
    · exact phaseRatioSheet_mem_slitPlane_of_re_le_phaseAnchor ha
        (by rw [hre]; nlinarith [ht.1, ht.2]) him
  rw [phaseSheet_def, segment_integral_triangle (isOpen_modulusSqSheet_ne_zero (a : ℂ))
    (differentiableOn_phaseLogDeriv a) (fun s hs t ht ↦ strip_subset_modulusSqSheet_ne_zero ha
      (mem_strip_segment (mem_strip_segment (zero_im_mem_strip _) (zero_im_mem_strip _) hs)
        hw ht)), segment_log_phaseRatioSheet hseg_R]; ring

/-- Small-argument limit of `phaseSheet a w` as `w.re → -∞` with `|w.im| ≤ π / 2`:
equals `π / 4 * (a + |a|)` (`paper.tex:104, 352`). -/
theorem tendsto_phaseSheet_comap_re_atBot {a : ℝ} (ha : a < 1) :
    Tendsto (phaseSheet a) (comap Complex.re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ Real.pi / 2})
      (𝓝 ((Real.pi / 4 * (a + |a|) : ℝ) : ℂ)) := by
  let θ : ℝ := Real.pi / 2 * (a + |a|)
  have hθ : -Real.pi < (Complex.I * (θ : ℂ)).im ∧ (Complex.I * (θ : ℂ)).im ≤ Real.pi := by
    rw [show (Complex.I * (θ : ℂ)).im = θ by simp]
    rcases le_or_gt a 0 with ha0 | ha0 <;>
      simp only [θ, abs_of_nonpos, abs_of_pos, ha0] <;> constructor <;> nlinarith [Real.pi_pos]
  have htend_log := (tendsto_const_nhds (x := 1 / (2 * Complex.I))).mul ((continuousAt_clog
    (phaseRatioSheet_limit_mem_slitPlane ha)).tendsto.comp (tendsto_phaseRatioSheet_comap_re_atBot
    ha))
  have hlim : (1 / (2 * Complex.I)) * Complex.log (Complex.exp (Complex.I * (θ : ℂ))) =
      ((Real.pi / 4 * (a + |a|) : ℝ) : ℂ) := by
    have hmul : (1 / (2 * Complex.I)) * (Complex.I * (θ : ℂ)) = ((θ / 2 : ℝ) : ℂ) := by
      push_cast; field_simp [Complex.I_ne_zero]
    rw [Complex.log_exp hθ.1 hθ.2, hmul]; congr 1; simp only [θ]; ring
  rw [hlim] at htend_log
  exact htend_log.congr' (by
    filter_upwards [tendsto_comap.mono_left inf_le_left (eventually_le_atBot (phaseAnchor a)),
      mem_inf_of_right (mem_principal_self _)] with w hre him
    exact (phaseSheet_eq_log_of_re_le ha hre him).symm)

private lemma hasDerivAt_phaseSheet_ball {a : ℝ} (ha : a < 1) {w₀ : ℂ}
    (hw₀ : |w₀.im| ≤ Real.pi / 2) :
    ∃ r > 0, ∀ w ∈ Metric.ball w₀ r, HasDerivAt (phaseSheet a) (phaseLogDeriv a w) w := by
  obtain ⟨r, hr0, hball⟩ := hasDerivAt_segment_integral (isOpen_modulusSqSheet_ne_zero (a : ℂ))
    (differentiableOn_phaseLogDeriv a) (fun t ht ↦ strip_subset_modulusSqSheet_ne_zero ha
      (mem_strip_segment (zero_im_mem_strip _) hw₀ ht))
  exact ⟨r, hr0, fun w hw ↦ by
    rw [show phaseSheet a = fun x : ℂ ↦ (1 / (2 * Complex.I)) * Complex.log (phaseRatioSheet a
      (phaseAnchor a : ℂ)) + ∫ t in (0 : ℝ)..1, (x - (phaseAnchor a : ℂ)) * phaseLogDeriv a
        ((1 - (t : ℂ)) * (phaseAnchor a : ℂ) + (t : ℂ) * x) from funext (phaseSheet_def a)]
    exact (hball w hw).2.const_add _⟩

/-- Holomorphic ball neighborhood around any `w₀` with `|w₀.im| ≤ π / 2`: `phaseSheet a`
is analytic on `Metric.ball w₀ r` with derivative `phaseLogDeriv a`. -/
theorem exists_holomorphic_extension_phaseSheet {a : ℝ} (ha : a < 1) {w₀ : ℂ}
    (hw₀ : |w₀.im| ≤ Real.pi / 2) :
    ∃ r > 0, ∃ ψ : ℂ → ℂ, AnalyticOnNhd ℂ ψ (Metric.ball w₀ r) ∧
      (∀ w ∈ Metric.ball w₀ r, HasDerivAt ψ (phaseLogDeriv a w) w) ∧
      ∀ w ∈ Metric.ball w₀ r, |w.im| ≤ Real.pi / 2 → ψ w = phaseSheet a w :=
  let ⟨r, hr0, hball⟩ := hasDerivAt_phaseSheet_ball ha hw₀
  ⟨r, hr0, phaseSheet a, DifferentiableOn.analyticOnNhd
    (fun w hw ↦ (hball w hw).differentiableAt.differentiableWithinAt) Metric.isOpen_ball,
    hball, fun _ _ _ ↦ rfl⟩

/-- `phaseSheet a` is complex-analytic at every point `w₀` with `|w₀.im| ≤ π / 2`. -/
theorem analyticAt_phaseSheet {a : ℝ} (ha : a < 1) {w₀ : ℂ} (hw₀ : |w₀.im| ≤ Real.pi / 2) :
    AnalyticAt ℂ (phaseSheet a) w₀ :=
  let ⟨_, hr0, hball⟩ := hasDerivAt_phaseSheet_ball ha hw₀
  DifferentiableOn.analyticAt (fun w hw ↦ (hball w hw).differentiableAt.differentiableWithinAt)
    (Metric.ball_mem_nhds w₀ hr0)

/-- Derivative of `phaseSheet a` at every `w` with `|w.im| ≤ π / 2`. -/
theorem hasDerivAt_phaseSheet {a : ℝ} (ha : a < 1) {w : ℂ} (hw : |w.im| ≤ Real.pi / 2) :
    HasDerivAt (phaseSheet a) (phaseLogDeriv a w) w :=
  let ⟨_, hr0, hball⟩ := hasDerivAt_phaseSheet_ball ha hw; hball w (Metric.mem_ball_self hr0)

/-- Exponential identity `exp (2i * phaseSheet a w) = phaseRatioSheet a w` for `|w.im| ≤ π / 2`
(`paper.tex:339`). -/
theorem exp_two_I_mul_phaseSheet {a : ℝ} (ha : a < 1) {w : ℂ} (hw : |w.im| ≤ Real.pi / 2) :
    Complex.exp (2 * Complex.I * phaseSheet a w) = phaseRatioSheet a w := by
  let γ : ℝ → ℂ := fun s ↦ (1 - (s : ℂ)) * (phaseAnchor a : ℂ) + (s : ℂ) * w
  let g : ℝ → ℂ := fun s ↦ Complex.exp (-2 * Complex.I * phaseSheet a (γ s)) *
    phaseRatioSheet a (γ s)
  have hγ_strip : ∀ s ∈ Icc (0 : ℝ) 1, |(γ s).im| ≤ Real.pi / 2 := fun s hs ↦
    mem_strip_segment (zero_im_mem_strip _) hw hs
  have hg_eq : g 1 - g 0 = 0 := (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs ↦ by
    rw [Set.uIcc_of_le zero_le_one] at hs
    have hγ := hasDerivAt_segment_ofReal (phaseAnchor a : ℂ) w s
    refine ((((hasDerivAt_phaseSheet ha (hγ_strip s hs)).scomp s hγ).const_mul
      (-2 * Complex.I)).cexp.mul ((hasDerivAt_phaseRatioSheet_of_modulusSq_ne
      (strip_subset_modulusSqSheet_ne_zero ha (hγ_strip s hs))).scomp s hγ)).congr_deriv ?_
    dsimp only [Function.comp_def]; rw [smul_eq_mul, smul_eq_mul]; ring)
    intervalIntegrable_const).symm.trans intervalIntegral.integral_zero
  have hg0 : g 0 = 1 := by
    have hpr_ne := phaseRatioSheet_ne_zero ha (zero_im_mem_strip (phaseAnchor a))
    dsimp only [g]
    rw [show γ 0 = (phaseAnchor a : ℂ) by simp [γ], phaseSheet_eq_log_of_re_le ha
      (w := (phaseAnchor a : ℂ)) (by simp) (zero_im_mem_strip _), show -2 * Complex.I *
      ((1 / (2 * Complex.I)) * Complex.log (phaseRatioSheet a (phaseAnchor a : ℂ))) =
      -Complex.log (phaseRatioSheet a (phaseAnchor a : ℂ)) by field_simp [Complex.I_ne_zero],
      Complex.exp_neg, Complex.exp_log hpr_ne, inv_mul_cancel₀ hpr_ne]
  rw [show g 1 = Complex.exp (-2 * Complex.I * phaseSheet a w) * phaseRatioSheet a w by
    simp [g, γ], hg0, sub_eq_zero] at hg_eq
  rw [show 2 * Complex.I * phaseSheet a w = -(-2 * Complex.I * phaseSheet a w) by ring,
    Complex.exp_neg]; exact (eq_inv_of_mul_eq_one_right hg_eq).symm

/-- Schwarz conjugation symmetry of `phaseSheet`. -/
theorem phaseSheet_conj {a : ℝ} (ha : a < 1) (w : ℂ) :
    phaseSheet a (starRingEnd ℂ w) = starRingEnd ℂ (phaseSheet a w) := by
  have hR_conj : starRingEnd ℂ (phaseRatioSheet a (phaseAnchor a : ℂ)) =
      (phaseRatioSheet a (phaseAnchor a : ℂ))⁻¹ := by
    rw [phaseRatioSheet_def, map_div₀, map_mul, ← Complex.exp_conj,
      ← Complex.upperGammaSheet_conj, ← Complex.upperGammaSheet_conj]
    simp only [map_sub, map_add, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal,
      Complex.conj_I, sub_neg_eq_add, mul_neg, inv_div]
    rw [show Complex.exp (-(Real.pi * Complex.I) * (a : ℂ)) =
        (Complex.exp (Real.pi * Complex.I * (a : ℂ)))⁻¹ by rw [← Complex.exp_neg]; congr 1; ring,
      inv_mul_eq_div, div_div, mul_comm (Complex.exp _), ← sub_eq_add_neg,
      mul_comm _ (Complex.exp _)]
  have hR_arg : (phaseRatioSheet a (phaseAnchor a : ℂ)).arg ≠ Real.pi :=
    (Complex.arg_lt_pi_iff.mpr ((Complex.mem_slitPlane_iff.mp
      (phaseRatioSheet_mem_slitPlane_of_re_le_phaseAnchor ha le_rfl
        (zero_im_mem_strip _))).imp le_of_lt id)).ne
  have hlog_real : starRingEnd ℂ ((1 / (2 * Complex.I)) * Complex.log (phaseRatioSheet a
      (phaseAnchor a : ℂ))) = (1 / (2 * Complex.I)) * Complex.log (phaseRatioSheet a
      (phaseAnchor a : ℂ)) := by
    rw [map_mul, ← Complex.log_conj _ hR_arg, hR_conj, Complex.log_inv _ hR_arg, map_div₀,
      map_one, map_mul, map_ofNat, Complex.conj_I]; ring
  have hld_conj : ∀ u : ℂ, phaseLogDeriv a (starRingEnd ℂ u) =
      starRingEnd ℂ (phaseLogDeriv a u) := fun u ↦ by
    rw [phaseLogDeriv_def, phaseLogDeriv_def, map_div₀, map_mul, ← Complex.exp_conj,
      show starRingEnd ℂ ((a : ℂ) * u) = (a : ℂ) * starRingEnd ℂ u by simp,
      ← Complex.genTrigAuxFSheet_conj, ← modulusSqSheet_conj]; simp
  rw [phaseSheet_def, phaseSheet_def, map_add, hlog_real,
    ← intervalIntegral.intervalIntegral_conj]
  congr 1; refine intervalIntegral.integral_congr fun t _ ↦ ?_
  rw [show (1 - (t : ℂ)) * (phaseAnchor a : ℂ) + (t : ℂ) * starRingEnd ℂ w =
      starRingEnd ℂ ((1 - (t : ℂ)) * (phaseAnchor a : ℂ) + (t : ℂ) * w) by simp, hld_conj]; simp

/-- `phaseSheet a` is real-valued on the real axis. -/
theorem phaseSheet_ofReal_im {a : ℝ} (ha : a < 1) (x : ℝ) : (phaseSheet a (x : ℂ)).im = 0 :=
  Complex.conj_eq_iff_im.mp (by simpa using (phaseSheet_conj ha (x : ℂ)).symm)

end PhaseSheetConstruction

/-! ### 3. Principal-branch phase `φ(a, z)` and shifted phase `Φ(a, z)` -/

section PrincipalBranchPhase

/-- Principal-branch phase function `φ(a, z)` (`paper.tex:100, 104, 339-344`). -/
noncomputable def phase (a : ℝ) (z : ℂ) : ℂ :=
  if z = 0 then ((Real.pi / 4 * (a + |a|) : ℝ) : ℂ) else phaseSheet a (Complex.log z)

/-- Unfolding lemma for `phase`. -/
theorem phase_def (a : ℝ) (z : ℂ) : phase a z =
    if z = 0 then ((Real.pi / 4 * (a + |a|) : ℝ) : ℂ) else phaseSheet a (Complex.log z) := by
  with_unfolding_all rfl

/-- Value of `phase a 0`. -/
@[simp] theorem phase_zero_right (a : ℝ) : phase a 0 = ((Real.pi / 4 * (a + |a|) : ℝ) : ℂ) := by
  simp [phase_def]

/-- Off `z = 0`, `phase a z = phaseSheet a (Complex.log z)`. -/
theorem phase_of_ne_zero (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    phase a z = phaseSheet a (Complex.log z) := by
  rw [phase_def, ite_eq_right_iff.mpr fun h ↦ absurd h hz]

/-- Shifted phase function `Φ(a, z) = φ(a, z) - π / 2` (`paper.tex:359`). -/
noncomputable def shiftedPhase (a : ℝ) (z : ℂ) : ℂ := phase a z - Real.pi / 2

/-- Unfolding lemma for `shiftedPhase`. -/
theorem shiftedPhase_def (a : ℝ) (z : ℂ) : shiftedPhase a z = phase a z - Real.pi / 2 := by
  with_unfolding_all rfl

/-- Value of `shiftedPhase a 0`. -/
@[simp] theorem shiftedPhase_zero_right (a : ℝ) :
    shiftedPhase a 0 = ((Real.pi / 4 * (a + |a|) : ℝ) : ℂ) - Real.pi / 2 := by
  simp [shiftedPhase_def]

/-- Off `z = 0`, `shiftedPhase a z = phaseSheet a (Complex.log z) - π / 2`. -/
theorem shiftedPhase_of_ne_zero (a : ℝ) {z : ℂ} (hz : z ≠ 0) :
    shiftedPhase a z = phaseSheet a (Complex.log z) - Real.pi / 2 := by
  rw [shiftedPhase_def, phase_of_ne_zero a hz]

private lemma mem_slitPlane_of_ne_zero_of_re_nonneg {z : ℂ} (hz0 : z ≠ 0) (hz : 0 ≤ z.re) :
    z ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  rcases hz.eq_or_lt with hre0 | hre_pos
  · exact Or.inr fun him0 ↦ hz0 (Complex.ext hre0.symm him0)
  · exact Or.inl hre_pos

private lemma abs_log_im_le_pi_div_two {z : ℂ} (hz : 0 ≤ z.re) :
    |(Complex.log z).im| ≤ Real.pi / 2 := by
  rw [Complex.log_im]; exact Complex.abs_arg_le_pi_div_two_iff.mpr hz

/-- Schwarz conjugation symmetry of `phase` off the branch cut `z.arg = π`. -/
theorem phase_conj {a : ℝ} (ha : a < 1) {z : ℂ} (hz : z.arg ≠ Real.pi) :
    phase a (starRingEnd ℂ z) = starRingEnd ℂ (phase a z) := by
  by_cases hz0 : z = 0
  · subst hz0; rw [map_zero, phase_zero_right, Complex.conj_ofReal]
  · rw [phase_of_ne_zero a ((map_ne_zero (starRingEnd ℂ)).mpr hz0), phase_of_ne_zero a hz0,
      Complex.log_conj z hz, phaseSheet_conj ha]

/-- Schwarz conjugation symmetry of `shiftedPhase` off the branch cut `z.arg = π`. -/
theorem shiftedPhase_conj {a : ℝ} (ha : a < 1) {z : ℂ} (hz : z.arg ≠ Real.pi) :
    shiftedPhase a (starRingEnd ℂ z) = starRingEnd ℂ (shiftedPhase a z) := by
  rw [shiftedPhase_def, shiftedPhase_def, phase_conj ha hz, map_sub, map_div₀, map_ofNat,
    Complex.conj_ofReal]

/-- For `a < 1` and `x ≥ 0`, `phase a (x : ℂ)` is real-valued. -/
theorem phase_im_eq_zero {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 ≤ x) :
    (phase a (x : ℂ)).im = 0 := by
  rcases hx.eq_or_lt with rfl | hx0
  · simp
  · rw [phase_of_ne_zero a (Complex.ofReal_ne_zero.mpr hx0.ne'), ← Complex.ofReal_log hx0.le]
    exact phaseSheet_ofReal_im ha (Real.log x)

/-- For `a < 1` and `x ≥ 0`, `shiftedPhase a (x : ℂ)` is real-valued. -/
theorem shiftedPhase_im_eq_zero {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 ≤ x) :
    (shiftedPhase a (x : ℂ)).im = 0 := by
  rw [shiftedPhase_def, Complex.sub_im, phase_im_eq_zero ha hx]; simp

/-- Exponential identity `exp (2i * phase a z) = phaseRatioSheet a (Complex.log z)` for `z ≠ 0`
and `0 ≤ z.re` (`paper.tex:339`). -/
theorem exp_two_I_mul_phase {a : ℝ} (ha : a < 1) {z : ℂ} (hz0 : z ≠ 0) (hz : 0 ≤ z.re) :
    Complex.exp (2 * Complex.I * phase a z) = phaseRatioSheet a (Complex.log z) := by
  rw [phase_of_ne_zero a hz0, exp_two_I_mul_phaseSheet ha (abs_log_im_le_pi_div_two hz)]

private lemma log_ofReal_mul_exp_I_mul {x c : ℝ} (hx : 0 < x) (hc1 : -Real.pi < c)
    (hc2 : c ≤ Real.pi) : Complex.log ((x : ℂ) * Complex.exp ((c : ℂ) * Complex.I)) =
      (Real.log x : ℂ) + (c : ℂ) * Complex.I := by
  rw [show (x : ℂ) * Complex.exp ((c : ℂ) * Complex.I) = Complex.exp ((Real.log x : ℂ) +
      (c : ℂ) * Complex.I) by rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hx],
    Complex.log_exp (by simpa using hc1) (by simpa using hc2)]

private lemma upperGamma_ofReal_mul_exp_I (a : ℂ) {x c : ℝ} (hx : 0 < x)
    (hc1 : -Real.pi < c) (hc2 : c ≤ Real.pi) :
    Complex.upperGamma a ((x : ℂ) * Complex.exp ((c : ℂ) * Complex.I)) =
      Complex.upperGammaSheet a ((Real.log x : ℂ) + (c : ℂ) * Complex.I) := by
  rw [Complex.upperGamma_of_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne')
    (Complex.exp_ne_zero _)), log_ofReal_mul_exp_I_mul hx hc1 hc2]

private lemma tendsto_phaseRatioExpr_nhdsGT_zero {a : ℝ} (ha : a < 1) :
    let R : ℝ → ℂ := fun x ↦ Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ)) *
      Complex.upperGammaSheet (a : ℂ) ((Real.log x : ℂ) - Real.pi / 2 * Complex.I)
    let L₀ : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 * (a + |a|) : ℝ) : ℂ))
    Tendsto (fun x : ℝ ↦ R x / (‖R x‖ : ℂ)) (𝓝[>] 0) (𝓝 L₀) := by
  intro R L₀
  have hL0_norm : ‖L₀‖ = 1 := by
    change ‖Complex.exp (Complex.I * ((Real.pi / 4 * (a + |a|) : ℝ) : ℂ))‖ = 1
    rw [mul_comm Complex.I]; exact Complex.norm_exp_ofReal_mul_I _
  have hlog_shift : Tendsto (fun x : ℝ ↦ (Real.log x : ℂ) - Real.pi / 2 * Complex.I) (𝓝[>] 0)
      (comap Complex.re atBot ⊓ 𝓟 {u : ℂ | |u.im| ≤ Real.pi}) :=
    tendsto_inf.mpr ⟨tendsto_comap_iff.mpr (Real.tendsto_log_nhdsGT_zero.congr fun _ ↦ by simp),
      tendsto_principal.mpr (Eventually.of_forall fun x ↦ by
        dsimp only [Set.mem_ofPred_eq]; rw [show ((Real.log x : ℂ) -
          Real.pi / 2 * Complex.I).im = -(Real.pi / 2) by simp, abs_neg,
          abs_of_pos (half_pos Real.pi_pos)]; linarith [Real.pi_pos])⟩
  have hwrap : ∀ (c : ℝ → ℝ) (C : ℝ), 0 < C → (∀ᶠ x in 𝓝[>] 0, 0 < c x) →
      Tendsto (fun x : ℝ ↦ R x / (c x : ℂ)) (𝓝[>] 0) (𝓝 ((C : ℂ) * L₀)) →
      Tendsto (fun x : ℝ ↦ R x / (‖R x‖ : ℂ)) (𝓝[>] 0) (𝓝 L₀) := fun c C hC hc_pos hlim ↦ by
    have hnorm : Tendsto (fun x : ℝ ↦ ‖R x‖ / c x) (𝓝[>] 0) (𝓝 C) := by
      have h0 := hlim.norm
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hC.le, hL0_norm, mul_one] at h0
      exact h0.congr' (hc_pos.mono fun x hx ↦ by
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hx.le])
    have hdiv := hlim.div (Complex.continuous_ofReal.continuousAt.tendsto.comp hnorm)
      (Complex.ofReal_ne_zero.mpr hC.ne')
    rw [mul_div_cancel_left₀ L₀ (Complex.ofReal_ne_zero.mpr hC.ne')] at hdiv
    refine hdiv.congr' ((hc_pos.and eventually_mem_nhdsWithin).mono fun x ⟨hx, _⟩ ↦ ?_)
    dsimp only [Pi.div_def, Function.comp_def]
    rw [Complex.ofReal_div, div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hx.ne')]
  rcases lt_trichotomy a 0 with ha_neg | rfl | ha_pos
  · refine hwrap (fun x ↦ x ^ a) (-(1 / a)) (neg_pos.mpr (div_neg_of_pos_of_neg one_pos ha_neg))
      (eventually_mem_nhdsWithin.mono fun x hx ↦ Real.rpow_pos_of_pos hx a) ?_
    rw [show L₀ = 1 by simp [L₀, abs_of_neg ha_neg], mul_one,
      show ((-(1 / a) : ℝ) : ℂ) = -(1 / (a : ℂ)) by push_cast; rfl]
    refine ((Complex.tendsto_exp_neg_mul_upperGammaSheet ha_neg Real.pi).comp
      hlog_shift).congr' (eventually_mem_nhdsWithin.mono fun x (hx : 0 < x) ↦ ?_)
    dsimp [Function.comp_def, R]; rw [Complex.ofReal_cpow hx.le, Complex.cpow_def_of_ne_zero
      (Complex.ofReal_ne_zero.mpr hx.ne'), ← Complex.ofReal_log hx.le,
      eq_div_iff (Complex.exp_ne_zero _), mul_right_comm, ← Complex.exp_add]; congr 2; ring
  · refine hwrap (fun x ↦ -Real.log x) 1 one_pos (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
      exact neg_pos.mpr (Real.log_neg hx.1 hx.2)) ?_
    rw [show L₀ = 1 by simp [L₀], Complex.ofReal_one, mul_one]
    have hinv : Tendsto (fun x : ℝ ↦ (Real.pi / 2 * Complex.I) / ((-Real.log x : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr (by
      simpa only [norm_div] using tendsto_const_nhds.div_atTop (tendsto_atTop_mono (fun x ↦ by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact le_abs_self _)
        (tendsto_neg_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)))
    have h1add : Tendsto (fun x : ℝ ↦ 1 + (Real.pi / 2 * Complex.I) / ((-Real.log x : ℝ) : ℂ))
        (𝓝[>] 0) (𝓝 1) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := (1 : ℂ))).add hinv
    have h2 : Tendsto (fun x : ℝ ↦ -((Real.log x : ℂ) - Real.pi / 2 * Complex.I) /
        ((-Real.log x : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := h1add.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x hx
      rw [one_add_div (Complex.ofReal_ne_zero.mpr (neg_pos.mpr (Real.log_neg hx.1 hx.2)).ne')]
      push_cast; ring)
    have h12 := ((Complex.tendsto_upperGammaSheet_zero_left_div_neg Real.pi).comp
      hlog_shift).mul h2
    rw [mul_one] at h12
    exact h12.congr' (by
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with x _
      have hu0 : -((Real.log x : ℂ) - Real.pi / 2 * Complex.I) ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.im h0; simp [Real.pi_ne_zero] at this
      dsimp [Function.comp_def, R]
      simp only [mul_zero, Complex.exp_zero, one_mul, div_mul_div_cancel₀ hu0])
  · refine hwrap (fun _ ↦ 1) (Real.Gamma a) (Real.Gamma_pos_of_pos ha_pos)
      (Eventually.of_forall fun _ ↦ one_pos) ?_
    rw [mul_comm (Real.Gamma a : ℂ) L₀, show L₀ = Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ))
      by simp only [L₀, abs_of_pos ha_pos]; congr 1; push_cast; ring, ← Complex.Gamma_ofReal]
    exact ((tendsto_const_nhds (x := Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ)))).mul
      ((Complex.tendsto_upperGammaSheet_comap_re_atBot ha_pos).comp
        (hlog_shift.mono_right inf_le_left))).congr fun x ↦ by simp [R]

/-- Fundamental modulus-phase identity `\eqref{Mphidef}` (`paper.tex:100`): for `a < 1` and
`x > 0`, `M(a, x) * exp (i * φ(a, x)) = exp (π * i * a / 2) * Γ(a, x * exp (-π * i / 2))`. -/
theorem exp_I_mul_phase_mul_modulus {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) :
    (modulus a x : ℂ) * Complex.exp (Complex.I * phase a (x : ℂ)) =
      Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ)) *
        Complex.upperGamma (a : ℂ) ((x : ℂ) * Complex.exp (-(Real.pi / 2 * Complex.I))) := by
  let R : ℝ → ℂ := fun t ↦ Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ)) *
    Complex.upperGammaSheet (a : ℂ) ((Real.log t : ℂ) - Real.pi / 2 * Complex.I)
  have hR_eq : ∀ {t : ℝ}, 0 < t → R t = Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ)) *
      Complex.upperGamma (a : ℂ) ((t : ℂ) * Complex.exp (-(Real.pi / 2 * Complex.I))) :=
    fun {t} ht ↦ by rw [show -(Real.pi / 2 * Complex.I) = (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I)
      by push_cast; ring, upperGamma_ofReal_mul_exp_I _ ht (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos]), show (Real.log t : ℂ) + (((-(Real.pi / 2) : ℝ) : ℂ) *
      Complex.I) = (Real.log t : ℂ) - Real.pi / 2 * Complex.I by push_cast; ring]
  rw [← hR_eq hx]
  let q : ℝ → ℂ := fun t ↦ (modulus a t : ℂ) * Complex.exp (Complex.I * phase a (t : ℂ)) / R t
  have hR_ne : ∀ {t : ℝ}, 0 < t → R t ≠ 0 := fun {t} ht h0 ↦
    (modulus_pos ha ht).ne' (by rw [modulus_eq_norm_upperGammaSheet a ht]; simp [R, h0])
  have hq_sq : ∀ t ∈ Ioi (0 : ℝ), q t ^ 2 = 1 := fun t (ht : 0 < t) ↦ by
    have hconj : starRingEnd ℂ (R t) = Complex.exp (-(Real.pi / 2 * Complex.I * (a : ℂ))) *
        Complex.upperGammaSheet (a : ℂ) ((Real.log t : ℂ) + Real.pi / 2 * Complex.I) := by
      dsimp only [R]; rw [map_mul, ← Complex.exp_conj, ← Complex.upperGammaSheet_conj]
      simp only [map_sub, map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
        sub_neg_eq_add, mul_neg, neg_mul]
    have hmul_conj : R t * starRingEnd ℂ (R t) = (modulus a t : ℂ) ^ 2 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, ← modulus_eq_norm_upperGammaSheet a ht,
        Complex.ofReal_pow]
    have hdiv_conj : R t / starRingEnd ℂ (R t) =
        Complex.exp (2 * Complex.I * phase a (t : ℂ)) := by
      rw [exp_two_I_mul_phase ha (Complex.ofReal_ne_zero.mpr ht.ne') (by simp [ht.le]),
        ← Complex.ofReal_log ht.le, phaseRatioSheet_def]
      dsimp only [R]; rw [hconj, ← div_mul_div_comm (Complex.exp _),
        show Complex.exp (Real.pi / 2 * Complex.I * (a : ℂ)) /
          Complex.exp (-(Real.pi / 2 * Complex.I * (a : ℂ))) = Complex.exp (Real.pi * Complex.I *
          (a : ℂ)) by rw [← Complex.exp_sub]; congr 1; ring, mul_div_assoc]
    have hRc : starRingEnd ℂ (R t) ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr (hR_ne ht)
    dsimp only [q]; rw [div_pow, mul_pow, ← Complex.exp_nat_mul, show ((2 : ℕ) : ℂ) *
      (Complex.I * phase a (t : ℂ)) = 2 * Complex.I * phase a (t : ℂ) by norm_num; ring,
      ← hmul_conj, ← hdiv_conj]; field_simp [hR_ne ht, hRc]
  have hq_cont : ContinuousOn q (Ioi 0) := by
    have hR_cont : ContinuousOn R (Ioi 0) := fun t (ht : 0 < t) ↦ (continuousAt_const.mul
      ((Complex.differentiable_upperGammaSheet_right _).continuous.continuousAt.comp
        ((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht.ne')).sub
          continuousAt_const))).continuousWithinAt
    have hM_cont : ContinuousOn (fun t : ℝ ↦ (modulus a t : ℂ)) (Ioi 0) :=
      (Complex.continuous_ofReal.comp continuous_norm).comp_continuousOn hR_cont |>.congr
        fun t (ht : 0 < t) ↦ by
          dsimp [Function.comp_def]; rw [modulus_eq_norm_upperGammaSheet a ht]
    have hp_cont : ContinuousOn (fun t : ℝ ↦ Complex.exp (Complex.I * phase a (t : ℂ))) (Ioi 0) :=
      ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ Complex.I) (Ioi 0)).mul
        fun t (ht : 0 < t) ↦ ((analyticAt_phaseSheet ha (zero_im_mem_strip
          (Real.log t))).continuousAt.comp (f := fun r : ℝ ↦ (Real.log r : ℂ))
          (Complex.continuous_ofReal.continuousAt.comp
            (Real.continuousAt_log ht.ne'))).continuousWithinAt).cexp.congr
        fun t (ht : 0 < t) ↦ by
          dsimp only [Pi.mul_apply, Function.comp_def]
          rw [phase_of_ne_zero a (Complex.ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_log ht.le]
    exact (hM_cont.mul hp_cont).div hR_cont fun t ht ↦ hR_ne ht
  have hq_lim : Tendsto q (𝓝[>] 0) (𝓝 1) := by
    let L₀ : ℂ := Complex.exp (Complex.I * ((Real.pi / 4 * (a + |a|) : ℝ) : ℂ))
    have hp_lim : Tendsto (fun t : ℝ ↦ Complex.exp (Complex.I * phase a (t : ℂ))) (𝓝[>] 0)
        (𝓝 L₀) := (((tendsto_phaseSheet_comap_re_atBot ha).comp (tendsto_inf.mpr
      ⟨tendsto_comap_iff.mpr (Real.tendsto_log_nhdsGT_zero.congr fun _ ↦ by simp),
        tendsto_principal.mpr (Eventually.of_forall fun t ↦
          zero_im_mem_strip (Real.log t))⟩)).const_mul Complex.I |>.cexp).congr'
      (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
        dsimp [Function.comp_def]
        rw [phase_of_ne_zero a (Complex.ofReal_ne_zero.mpr ht.ne'), ← Complex.ofReal_log ht.le])
    have hdiv := hp_lim.div (tendsto_phaseRatioExpr_nhdsGT_zero ha) (Complex.exp_ne_zero _)
    rw [div_self (Complex.exp_ne_zero _)] at hdiv
    exact hdiv.congr' (eventually_mem_nhdsWithin.mono fun t (ht : 0 < t) ↦ by
      dsimp only [Pi.div_def, q]; rw [modulus_eq_norm_upperGammaSheet a ht, div_div_eq_mul_div,
        mul_comm (‖R t‖ : ℂ), mul_div_assoc])
  rcases ((hq_lim.eventually (isOpen_lt continuous_const Complex.continuous_re |>.mem_nhds
    (by simp : (0 : ℝ) < (1 : ℂ).re))).and eventually_mem_nhdsWithin).exists with
    ⟨x₀, hx₀_re, hx₀_pos⟩
  have hsub : q '' Ioi 0 ⊆ {z : ℂ | 0 < z.re} := (isPreconnected_Ioi.image q
    hq_cont).subset_left_of_subset_union (isOpen_lt continuous_const Complex.continuous_re)
    (isOpen_lt Complex.continuous_re continuous_const) (Set.disjoint_left.mpr fun _ h1 h2 ↦
      lt_asymm h1 h2) (by rintro _ ⟨t, ht, rfl⟩; rcases sq_eq_one_iff.mp (hq_sq t ht) with h1 |
      h1 <;> [left; right] <;> simp [h1]) ⟨q x₀, ⟨x₀, hx₀_pos, rfl⟩, hx₀_re⟩
  have hqx_pos : 0 < (q x).re := hsub ⟨x, hx, rfl⟩
  have hqx_one : q x = 1 := (sq_eq_one_iff.mp (hq_sq x hx)).resolve_right fun h1 ↦ by
    rw [h1] at hqx_pos; norm_num at hqx_pos
  calc (modulus a x : ℂ) * Complex.exp (Complex.I * phase a (x : ℂ)) = q x * R x := by
        dsimp only [q]; rw [div_mul_cancel₀ _ (hR_ne hx)]
    _ = R x := by rw [hqx_one, one_mul]

private lemma exp_neg_I_mul_phase_mul_modulus {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) :
    (modulus a x : ℂ) * Complex.exp (-(Complex.I * phase a (x : ℂ))) =
      Complex.exp (-(Real.pi / 2 * Complex.I * (a : ℂ))) *
        Complex.upperGamma (a : ℂ) ((x : ℂ) * Complex.exp (Real.pi / 2 * Complex.I)) := by
  have h := congrArg (starRingEnd ℂ) (exp_I_mul_phase_mul_modulus ha hx)
  have hphase_conj : starRingEnd ℂ (phase a (x : ℂ)) = phase a (x : ℂ) :=
    Complex.conj_eq_iff_im.mpr (phase_im_eq_zero ha hx.le)
  rw [show -(Real.pi / 2 * Complex.I) = (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) by
      push_cast; ring, upperGamma_ofReal_mul_exp_I _ hx (by linarith [Real.pi_pos])
      (by linarith [Real.pi_pos])] at h
  rw [show Real.pi / 2 * Complex.I = (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by push_cast; rfl,
    upperGamma_ofReal_mul_exp_I _ hx (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]
  rw [map_mul, map_mul, Complex.conj_ofReal, ← Complex.exp_conj, ← Complex.exp_conj,
    ← Complex.upperGammaSheet_conj] at h
  simpa [map_add, map_sub, map_mul, map_neg, map_div₀, map_ofNat, Complex.conj_ofReal,
    Complex.conj_I, sub_neg_eq_add, hphase_conj] using h

private lemma complex_cos_eq_half_exp_add (z : ℂ) :
    Complex.cos z = (Complex.exp (Complex.I * z) + Complex.exp (-(Complex.I * z))) / 2 := by
  have h1 := Complex.exp_mul_I z; have h2 := Complex.exp_mul_I (-z)
  rw [mul_comm z Complex.I] at h1
  rw [Complex.cos_neg, Complex.sin_neg, mul_comm (-z) Complex.I, mul_neg] at h2; rw [h1, h2]; ring

private lemma complex_sin_eq_half_I_exp_sub (z : ℂ) : Complex.sin z =
    (Complex.exp (Complex.I * z) - Complex.exp (-(Complex.I * z))) / (2 * Complex.I) := by
  have h1 := Complex.exp_mul_I z; have h2 := Complex.exp_mul_I (-z)
  rw [mul_comm z Complex.I] at h1
  rw [Complex.cos_neg, Complex.sin_neg, mul_comm (-z) Complex.I, mul_neg] at h2
  rw [h1, h2]; field_simp [Complex.I_ne_zero]; ring

/-- Generalised sine integral representation `\si(a, x) = M(a, x) \sin(\varphi(a, x))`
(`paper.tex:112`). -/
theorem si_eq_modulus_mul_sin_phase {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) :
    Complex.genSinIntegral (a : ℂ) (x : ℂ) =
      (modulus a x : ℂ) * Complex.sin (phase a (x : ℂ)) := by
  rw [Complex.genSinIntegral_of_re_pos (a : ℂ) (by simpa using hx),
    ← exp_I_mul_phase_mul_modulus ha hx, ← exp_neg_I_mul_phase_mul_modulus ha hx,
    complex_sin_eq_half_I_exp_sub]; ring

/-- Generalised cosine integral representation `\ci(a, x) = M(a, x) \cos(\varphi(a, x))`
(`paper.tex:112`). -/
theorem ci_eq_modulus_mul_cos_phase {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) :
    Complex.genCosIntegral (a : ℂ) (x : ℂ) =
      (modulus a x : ℂ) * Complex.cos (phase a (x : ℂ)) := by
  rw [Complex.genCosIntegral_of_re_pos (a : ℂ) (by simpa using hx),
    ← exp_I_mul_phase_mul_modulus ha hx, ← exp_neg_I_mul_phase_mul_modulus ha hx,
    complex_cos_eq_half_exp_add]; ring

/-- Modulus-phase representation `\eqref{timodulusphase}` (`paper.tex:108`). -/
theorem ti_eq_modulus_mul_cos_phase {a : ℝ} (ha : a < 1) {x : ℝ} (hx : 0 < x) (α : ℝ) :
    ti (a : ℂ) (x : ℂ) α = (modulus a x : ℂ) * Complex.cos (phase a (x : ℂ) - Real.pi * α) := by
  rw [ti_def, ci_eq_modulus_mul_cos_phase ha hx, si_eq_modulus_mul_sin_phase ha hx,
    Complex.cos_sub]; ring

/-- Derivative `\eqref{phidiff}` (`paper.tex:180, 592-606`) at `z ≠ 0` with `0 ≤ z.re`. -/
theorem hasDerivAt_phase {a : ℝ} (ha : a < 1) {z : ℂ} (hz0 : z ≠ 0) (hz : 0 ≤ z.re) :
    HasDerivAt (phase a)
      (z ^ ((a : ℂ) - 1) * Complex.genTrigAuxF (a : ℂ) z / modulusSq (a : ℂ) z) z := by
  have hz_slit : z ∈ Complex.slitPlane := mem_slitPlane_of_ne_zero_of_re_nonneg hz0 hz
  have hcomp := (hasDerivAt_phaseSheet ha (abs_log_im_le_pi_div_two hz)).comp z
    (Complex.hasDerivAt_log hz_slit)
  have heq : phase a =ᶠ[𝓝 z] (phaseSheet a ∘ Complex.log) :=
    Filter.eventually_of_mem (Complex.isOpen_slitPlane.mem_nhds hz_slit) fun _ hu ↦
      phase_of_ne_zero a (Complex.slitPlane_ne_zero hu)
  refine (hcomp.congr_of_eventuallyEq heq).congr_deriv ?_
  rw [phaseLogDeriv_def, Complex.genTrigAuxF_of_ne_zero _ hz0, modulusSq_of_ne_zero _ hz0,
    Complex.cpow_def_of_ne_zero hz0, show ((a : ℂ) - 1) = (a : ℂ) + (-1 : ℂ) by ring, mul_add,
    Complex.exp_add, show Complex.log z * (-1 : ℂ) = -Complex.log z by ring, Complex.exp_neg,
    Complex.exp_log hz0, mul_comm (Complex.log z) (a : ℂ)]; ring

/-- Derivative of `shiftedPhase a` at every `z ≠ 0` with `0 ≤ z.re`. -/
theorem hasDerivAt_shiftedPhase {a : ℝ} (ha : a < 1) {z : ℂ} (hz0 : z ≠ 0) (hz : 0 ≤ z.re) :
    HasDerivAt (shiftedPhase a)
      (z ^ ((a : ℂ) - 1) * Complex.genTrigAuxF (a : ℂ) z / modulusSq (a : ℂ) z) z := by
  rw [show shiftedPhase a = fun u ↦ phase a u - Real.pi / 2 from funext (shiftedPhase_def a)]
  exact (hasDerivAt_phase ha hz0 hz).sub_const _

end PrincipalBranchPhase

/-! ### 4. Lemma 3.1: Analyticity on `Re(z) > 0` and continuity on `Re(z) ≥ 0` -/

section Lemma31

/-- Lemma 3.1 (`\label{lemma1}`, `paper.tex:334`): `phase a` is holomorphic on `Re(z) > 0`. -/
theorem differentiableOn_phase_re_pos {a : ℝ} (ha : a < 1) :
    DifferentiableOn ℂ (phase a) {z : ℂ | 0 < z.re} := fun _ hz ↦
  (hasDerivAt_phase ha (ne_of_apply_ne Complex.re (ne_of_gt hz))
    (le_of_lt hz)).differentiableAt.differentiableWithinAt

/-- Lemma 3.1 (`paper.tex:361`): `shiftedPhase a` is holomorphic on `Re(z) > 0`. -/
theorem differentiableOn_shiftedPhase_re_pos {a : ℝ} (ha : a < 1) :
    DifferentiableOn ℂ (shiftedPhase a) {z : ℂ | 0 < z.re} := fun _ hz ↦
  (hasDerivAt_shiftedPhase ha (ne_of_apply_ne Complex.re (ne_of_gt hz))
    (le_of_lt hz)).differentiableAt.differentiableWithinAt

/-- At every `z ≠ 0` with `0 ≤ z.re`, `phase a` is complex-analytic. -/
theorem analyticAt_phase_of_re_nonneg {a : ℝ} (ha : a < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : 0 ≤ z.re) : AnalyticAt ℂ (phase a) z := by
  have hz_slit : z ∈ Complex.slitPlane := mem_slitPlane_of_ne_zero_of_re_nonneg hz0 hz
  refine ((analyticAt_phaseSheet ha (abs_log_im_le_pi_div_two hz)).comp
    (analyticAt_clog hz_slit)).congr ?_
  filter_upwards [Complex.isOpen_slitPlane.mem_nhds hz_slit] with u hu
  exact (phase_of_ne_zero a (Complex.slitPlane_ne_zero hu)).symm

/-- At every `z ≠ 0` with `0 ≤ z.re`, `shiftedPhase a` is complex-analytic. -/
theorem analyticAt_shiftedPhase_of_re_nonneg {a : ℝ} (ha : a < 1) {z : ℂ} (hz0 : z ≠ 0)
    (hz : 0 ≤ z.re) : AnalyticAt ℂ (shiftedPhase a) z := by
  rw [show shiftedPhase a = fun u ↦ phase a u - Real.pi / 2 from funext (shiftedPhase_def a)]
  exact (analyticAt_phase_of_re_nonneg ha hz0 hz).sub analyticAt_const

/-- Lemma 3.1 / Section 4 analytic extension around every `z₀ ≠ 0` with `0 ≤ z₀.re`. -/
theorem exists_analyticAt_phase_extension {a : ℝ} (ha : a < 1) {z₀ : ℂ} (hz0 : z₀ ≠ 0)
    (hz : 0 ≤ z₀.re) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ z₀ ∧ ∀ᶠ z in 𝓝 z₀, 0 ≤ z.re → ψ z = phase a z :=
  ⟨phase a, analyticAt_phase_of_re_nonneg ha hz0 hz, Eventually.of_forall fun _ _ ↦ rfl⟩

/-- Analytic extension of `shiftedPhase a` around every `z₀ ≠ 0` with `0 ≤ z₀.re`. -/
theorem exists_analyticAt_shiftedPhase_extension {a : ℝ} (ha : a < 1) {z₀ : ℂ} (hz0 : z₀ ≠ 0)
    (hz : 0 ≤ z₀.re) :
    ∃ ψ : ℂ → ℂ, AnalyticAt ℂ ψ z₀ ∧ ∀ᶠ z in 𝓝 z₀, 0 ≤ z.re → ψ z = shiftedPhase a z :=
  ⟨shiftedPhase a, analyticAt_shiftedPhase_of_re_nonneg ha hz0 hz,
    Eventually.of_forall fun _ _ ↦ rfl⟩

/-- Lemma 3.1 (`\label{lemma1}`, `paper.tex:334`): `phase a` is continuous on `{z | 0 ≤ z.re}`. -/
theorem continuousOn_phase_re_nonneg {a : ℝ} (ha : a < 1) :
    ContinuousOn (phase a) {z : ℂ | 0 ≤ z.re} := by
  intro z hz; by_cases hz0 : z = 0
  · subst hz0; rw [ContinuousWithinAt, phase_zero_right]
    let S₁ : Set ℂ := {u : ℂ | 0 ≤ u.re} \ {0}
    rw [show {u : ℂ | 0 ≤ u.re} = S₁ ∪ {(0 : ℂ)} by ext u; simp [S₁], nhdsWithin_union,
      tendsto_sup]
    refine ⟨?_, by rw [nhdsWithin_singleton, tendsto_pure_left]; intro s hs; simpa using
      mem_of_mem_nhds hs⟩
    have hnorm0 : Tendsto (fun u : ℂ ↦ ‖u‖) (𝓝[S₁] 0) (𝓝 0) := by simpa using
      (continuous_norm.continuousAt (x := (0 : ℂ))).tendsto.mono_left (nhdsWithin_le_nhds)
    have hnorm : Tendsto (fun u : ℂ ↦ ‖u‖) (𝓝[S₁] 0) (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr
      ⟨hnorm0, eventually_mem_nhdsWithin.mono fun _ hu ↦ norm_pos_iff.mpr hu.2⟩
    have hlog_bot : Tendsto Complex.log (𝓝[S₁] 0)
        (comap Complex.re atBot ⊓ 𝓟 {w : ℂ | |w.im| ≤ Real.pi / 2}) := tendsto_inf.mpr
      ⟨tendsto_comap_iff.mpr ((Real.tendsto_log_nhdsGT_zero.comp hnorm).congr fun u ↦
        (Complex.log_re u).symm), tendsto_principal.mpr (eventually_mem_nhdsWithin.mono fun _ hu ↦
        abs_log_im_le_pi_div_two hu.1)⟩
    exact ((tendsto_phaseSheet_comap_re_atBot ha).comp hlog_bot).congr'
      (eventually_mem_nhdsWithin.mono fun _ hu ↦ (phase_of_ne_zero a hu.2).symm)
  · exact (analyticAt_phase_of_re_nonneg ha hz0 hz).continuousAt.continuousWithinAt

/-- Lemma 3.1 (`paper.tex:361`): `shiftedPhase a` is continuous on `{z : ℂ | 0 ≤ z.re}`. -/
theorem continuousOn_shiftedPhase_re_nonneg {a : ℝ} (ha : a < 1) :
    ContinuousOn (shiftedPhase a) {z : ℂ | 0 ≤ z.re} := by
  rw [show shiftedPhase a = fun z ↦ phase a z - Real.pi / 2 from funext (shiftedPhase_def a)]
  exact (continuousOn_phase_re_nonneg ha).sub continuousOn_const

/-- Positive real limit `\lim_{x \to 0^+} \varphi(a, x) = \frac{\pi}{4}(a + |a|)`
(`paper.tex:104`). -/
theorem tendsto_phase_nhdsGT_zero {a : ℝ} (ha : a < 1) :
    Tendsto (fun x : ℝ ↦ phase a (x : ℂ)) (𝓝[>] 0) (𝓝 ((Real.pi / 4 * (a + |a|) : ℝ) : ℂ)) := by
  have hc : ContinuousOn (fun x : ℝ ↦ phase a (x : ℂ)) (Ici 0) :=
    (continuousOn_phase_re_nonneg ha).comp Complex.continuous_ofReal.continuousOn
      fun x (hx : 0 ≤ x) ↦ by simpa using hx
  simpa [ContinuousWithinAt] using ((hc 0 (by simp)).mono Ioi_subset_Ici_self).tendsto

/-- For `a < 1`, `x ↦ (phase a x).re` is strictly increasing on `[0, ∞)` (`paper.tex:203`). -/
theorem strictMonoOn_phase_Ici {a : ℝ} (ha : a < 1) :
    StrictMonoOn (fun x : ℝ ↦ (phase a (x : ℂ)).re) (Ici 0) := by
  have hcont : ContinuousOn (fun x : ℝ ↦ (phase a (x : ℂ)).re) (Ici 0) :=
    Complex.continuous_re.comp_continuousOn ((continuousOn_phase_re_nonneg ha).comp
      Complex.continuous_ofReal.continuousOn fun x (hx : 0 ≤ x) ↦ by simpa using hx)
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) hcont ?_
  rw [interior_Ici]; intro x (hx : 0 < x)
  rw [((hasDerivAt_phase ha (Complex.ofReal_ne_zero.mpr hx.ne')
    (by simp [hx.le])).real_of_complex).deriv]
  obtain ⟨hF_re, hF_im⟩ := Complex.genTrigAuxF_pos ha hx
  rw [show (x : ℂ) ^ ((a : ℂ) - 1) = ((x ^ (a - 1) : ℝ) : ℂ) by
      rw [← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.ofReal_cpow hx.le],
    show Complex.genTrigAuxF (a : ℂ) (x : ℂ) =
      (((Complex.genTrigAuxF (a : ℂ) (x : ℂ)).re : ℝ) : ℂ) from Complex.ext rfl hF_im,
    show modulusSq (a : ℂ) (x : ℂ) = (((modulusSq (a : ℂ) (x : ℂ)).re : ℝ) : ℂ)
      from Complex.ext rfl (modulusSq_im_eq_zero a hx.le)]
  norm_cast; exact div_pos (mul_pos (Real.rpow_pos_of_pos hx (a - 1)) hF_re) (modulusSq_pos ha hx)

/-- For `a < 1`, `x ↦ (phase a x).re` is strictly increasing on `(0, ∞)` (`paper.tex:203`). -/
theorem strictMonoOn_phase_Ioi {a : ℝ} (ha : a < 1) :
    StrictMonoOn (fun x : ℝ ↦ (phase a (x : ℂ)).re) (Ioi 0) :=
  fun _ hx _ hy hxy ↦ strictMonoOn_phase_Ici ha hx.le hy.le hxy

/-- For `a < 1`, `x ↦ (shiftedPhase a x).re` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_shiftedPhase_Ioi {a : ℝ} (ha : a < 1) :
    StrictMonoOn (fun x : ℝ ↦ (shiftedPhase a (x : ℂ)).re) (Ioi 0) := fun _ hx _ hy hxy ↦ by
  simp only [shiftedPhase_def, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re]
  linarith [strictMonoOn_phase_Ioi ha hx hy hxy]

/-- For `a < 1`, `x ↦ (shiftedPhase a x).re` is strictly increasing on `[0, ∞)`. -/
theorem strictMonoOn_shiftedPhase_Ici {a : ℝ} (ha : a < 1) :
    StrictMonoOn (fun x : ℝ ↦ (shiftedPhase a (x : ℂ)).re) (Ici 0) := fun _ hx _ hy hxy ↦ by
  simp only [shiftedPhase_def, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re]
  linarith [strictMonoOn_phase_Ici ha hx hy hxy]

end Lemma31

/-! ### 5. Erratum #2: Refutation of global principal-logarithm `(3.2)` and `(3.6)` -/

section ErratumPhiExpr2

private lemma re_one_div_two_I_mul (z : ℂ) : ((1 / (2 * Complex.I)) * z).re = z.im / 2 := by
  rw [show (1 / (2 * Complex.I)) = -((1 / 2 : ℝ) : ℂ) * Complex.I by
    push_cast; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq]; ring]; simp; ring

/-- Real-part bound for any principal-logarithm phase candidate:
`Re ((1 / (2i)) * Complex.log w) ≤ π / 2` for every `w : ℂ`. -/
theorem re_one_div_two_I_mul_log_le_pi_div_two (w : ℂ) :
    ((1 / (2 * Complex.I)) * Complex.log w).re ≤ Real.pi / 2 := by
  rw [re_one_div_two_I_mul, Complex.log_im]
  exact div_le_div_of_nonneg_right (Complex.arg_le_pi w) zero_le_two

private lemma ne_one_div_two_I_mul_log_of_pi_div_two_lt {x : ℂ} (hx : Real.pi / 2 < x.re)
    (w : ℂ) : x ≠ (1 / (2 * Complex.I)) * Complex.log w := fun h ↦ by
  have hle := re_one_div_two_I_mul_log_le_pi_div_two w; rw [← h] at hle; linarith

/-- Exact phase values at the positive zeros of `Real.cosineIntegral` (`paper.tex:108, 343`):
for every `k : ℕ`, `phase 0 (Real.cosineIntegralZero k : ℂ) = k * π + π / 2`. -/
theorem phase_zero_cosineIntegralZero (k : ℕ) :
    phase 0 (Real.cosineIntegralZero k : ℂ) = (((k : ℝ) * Real.pi + Real.pi / 2 : ℝ) : ℂ) := by
  let φ : ℝ → ℝ := fun x ↦ (phase 0 (x : ℂ)).re
  let c : ℕ → ℝ := Real.cosineIntegralZero
  have hc_pos := Real.cosineIntegralZero_pos
  have hcos_iff : ∀ {x : ℝ}, 0 < x → (Real.cosineIntegral x = 0 ↔ Real.cos (φ x) = 0) :=
    fun {x} hx ↦ by
      have hti := ti_zero_left_zero hx
      rw [← Complex.ofReal_zero, ti_eq_modulus_mul_cos_phase zero_lt_one hx 0,
        show phase 0 (x : ℂ) = (φ x : ℂ) from Complex.ext rfl (phase_im_eq_zero zero_lt_one
          hx.le), Complex.ofReal_zero, mul_zero, sub_zero, ← Complex.ofReal_cos,
        ← Complex.ofReal_mul] at hti
      have hre := congrArg Complex.re hti; simp only [Complex.ofReal_re] at hre
      exact ⟨fun h ↦ (mul_eq_zero.mp (by rwa [h, neg_zero] at hre)).resolve_left
        (modulus_pos zero_lt_one hx).ne', fun h ↦ by rw [h, mul_zero] at hre; linarith⟩
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hmono : StrictMonoOn φ (Ici 0) := strictMonoOn_phase_Ici zero_lt_one
  have hex : ∀ j : ℕ, ∃ n : ℕ, φ (c j) = (n : ℝ) * Real.pi + Real.pi / 2 := fun j ↦ by
    obtain ⟨z, hz⟩ := Real.cos_eq_zero_iff.mp ((hcos_iff (hc_pos j)).mp
      (Real.cosineIntegral_cosineIntegralZero j))
    have hpos : 0 < φ (c j) := hφ0 ▸ hmono (by simp) (hc_pos j).le (hc_pos j)
    have hz0 : 0 ≤ z := Int.not_lt.mp fun hlt ↦ by
      have : (z : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
      nlinarith [Real.pi_pos]
    exact ⟨z.toNat, by rw [hz, show ((z.toNat : ℕ) : ℝ) = (z : ℝ) by
      exact_mod_cast Int.toNat_of_nonneg hz0]; ring⟩
  let idx : ℕ → ℕ := fun j ↦ (hex j).choose
  have hidx (j : ℕ) : φ (c j) = (idx j : ℝ) * Real.pi + Real.pi / 2 := (hex j).choose_spec
  have hidx_mono : StrictMono idx := fun i j hij ↦ by
    have hlt := hmono (hc_pos i).le (hc_pos j).le (Real.strictMono_cosineIntegralZero hij)
    rw [hidx i, hidx j] at hlt
    exact Nat.cast_lt.mp (lt_of_mul_lt_mul_right (by linarith) Real.pi_pos.le)
  have hk_ge : idx k ≤ k := by
    by_contra hgt; have hk_lt : k < idx k := Nat.lt_of_not_ge hgt
    have hcont : ContinuousOn φ (Icc 0 (c k)) := Complex.continuous_re.comp_continuousOn
      ((continuousOn_phase_re_nonneg zero_lt_one).comp Complex.continuous_ofReal.continuousOn
        fun _ h ↦ by simpa using h.1)
    have h_ivt : ∀ m ≤ k, ∃ j < k, φ (c j) = (m : ℝ) * Real.pi + Real.pi / 2 := fun m hm ↦ by
      have hy_hi : (m : ℝ) * Real.pi + Real.pi / 2 < φ (c k) := by
        rw [hidx k]; have : (m : ℝ) < (idx k : ℝ) := Nat.cast_lt.mpr (lt_of_le_of_lt hm hk_lt)
        nlinarith [Real.pi_pos]
      obtain ⟨t, ⟨ht0, htk⟩, hφt⟩ := intermediate_value_Icc (hc_pos k).le hcont
        ⟨by rw [hφ0]; positivity, hy_hi.le⟩
      have ht_pos : 0 < t := lt_of_le_of_ne ht0 fun h ↦ by
        rw [← h, hφ0] at hφt
        linarith [show (0 : ℝ) < (m : ℝ) * Real.pi + Real.pi / 2 by positivity]
      obtain ⟨j, rfl⟩ := (Real.cosineIntegral_eq_zero_iff_exists_cosineIntegralZero ht_pos).mp
        ((hcos_iff ht_pos).mpr (hφt ▸ Real.cos_eq_zero_iff.mpr ⟨(m : ℤ), by push_cast; ring⟩))
      exact ⟨j, Real.strictMono_cosineIntegralZero.lt_iff_lt.mp
        (lt_of_le_of_ne htk fun h ↦ by rw [h] at hφt; linarith), hφt⟩
    let g : Fin (k + 1) → Fin k := fun m ↦ ⟨(h_ivt m.1 (Nat.lt_succ_iff.mp m.2)).choose,
      (h_ivt m.1 (Nat.lt_succ_iff.mp m.2)).choose_spec.1⟩
    have hg_inj : Function.Injective g := fun m₁ m₂ heq ↦ by
      have h1 := (h_ivt m₁.1 (Nat.lt_succ_iff.mp m₁.2)).choose_spec.2
      have h2 := (h_ivt m₂.1 (Nat.lt_succ_iff.mp m₂.2)).choose_spec.2
      have hc : (g m₁).1 = (g m₂).1 := congrArg Fin.val heq; dsimp only [g] at hc; rw [hc] at h1
      exact Fin.ext (Nat.cast_injective (mul_right_cancel₀ Real.pi_ne_zero (by linarith)))
    have hcard := Fintype.card_le_of_injective g hg_inj
    simp only [Fintype.card_fin] at hcard; omega
  exact Complex.ext (by rw [show (phase 0 (c k : ℂ)).re = φ (c k) from rfl, hidx k,
    le_antisymm hk_ge (hidx_mono.id_le k), Complex.ofReal_re])
    (phase_im_eq_zero zero_lt_one (hc_pos k).le)

/-- Counterexample to the global principal-logarithm formulas `(3.2)` (`\label{phiexpr2}`,
`paper.tex:343`) and `(3.6)` (`\label{Phidef2}`, `paper.tex:363`): at `a = 0 < 1` and
`z = (2 * π : ℂ)`, both `(phase 0 z).re` and `(shiftedPhase 0 z).re` exceed `π / 2`. -/
theorem exists_counterexample_phiexpr2_log :
    ∃ a : ℝ, a < 1 ∧ ∃ z : ℂ, 0 < z.re ∧
      (3 * Real.pi / 2 < (phase a z).re) ∧ (Real.pi < (shiftedPhase a z).re) ∧
      (phase a z ≠ (1 / (2 * Complex.I)) * Complex.log
        (Complex.exp (Real.pi * Complex.I * (a : ℂ)) *
          Complex.upperGamma (a : ℂ) (z * Complex.exp (-(Real.pi / 2 * Complex.I))) /
          Complex.upperGamma (a : ℂ) (z * Complex.exp (Real.pi / 2 * Complex.I)))) ∧
      (shiftedPhase a z ≠ (1 / (2 * Complex.I)) * Complex.log
        (Complex.exp (Real.pi * Complex.I * ((a : ℂ) - 1)) *
          Complex.upperGamma (a : ℂ) (z * Complex.exp (-(Real.pi / 2 * Complex.I))) /
          Complex.upperGamma (a : ℂ) (z * Complex.exp (Real.pi / 2 * Complex.I)))) := by
  refine ⟨0, zero_lt_one, ((2 * Real.pi : ℝ) : ℂ), by simpa using Real.pi_pos, ?_⟩
  have hc1_lt : Real.cosineIntegralZero 1 < 2 * Real.pi := by
    have h := (Real.cosineIntegralZero_mem_Ioo 1).2; push_cast at h; linarith [Real.pi_pos]
  have hlt := strictMonoOn_phase_Ioi zero_lt_one (Real.cosineIntegralZero_pos 1)
    (mul_pos two_pos Real.pi_pos) hc1_lt
  have hre := congrArg Complex.re (phase_zero_cosineIntegralZero 1)
  simp only [Nat.cast_one, one_mul, Complex.ofReal_re] at hre
  have h32 : 3 * Real.pi / 2 < (phase 0 ((2 * Real.pi : ℝ) : ℂ)).re := by linarith
  have hsh : Real.pi < (shiftedPhase 0 ((2 * Real.pi : ℝ) : ℂ)).re := by
    rw [shiftedPhase_def, Complex.sub_re, Complex.div_ofNat_re, Complex.ofReal_re]; linarith
  exact ⟨h32, hsh, ne_one_div_two_I_mul_log_of_pi_div_two_lt (by linarith [Real.pi_pos]) _,
    ne_one_div_two_I_mul_log_of_pi_div_two_lt (by linarith [Real.pi_pos]) _⟩

end ErratumPhiExpr2

/-! ### 6. Lemma 3.2(iii) and imaginary-axis monotonicity -/

section ImaginaryAxisProperties

private noncomputable def imagRayNumer (a s : ℝ) : ℂ :=
  Complex.exp (-(Real.pi * Complex.I * ((a : ℂ) - 1))) *
    Complex.upperGammaSheet (a : ℂ) ((Real.log s : ℂ) + Real.pi * Complex.I)

private lemma imagRayNumer_im_pos {a s : ℝ} (ha : a < 1) (hs : 0 < s) :
    0 < (imagRayNumer a s).im := by
  rw [imagRayNumer, Complex.im_exp_neg_pi_I_mul_upperGammaSheet_add_pi_I a hs]
  exact div_pos Real.pi_pos (Real.Gamma_pos_of_pos (sub_pos.mpr ha))

private lemma arg_mem_Ioo_of_im_pos {z : ℂ} (hz : 0 < z.im) : 0 < z.arg ∧ z.arg < Real.pi := by
  refine ⟨lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hz.le) fun h0 ↦ ?_,
    Complex.arg_lt_pi_iff.mpr (Or.inr hz.ne')⟩
  have hsin := Complex.sin_arg z; rw [← h0, Real.sin_zero] at hsin
  exact (div_pos hz (norm_pos_iff.mpr fun h ↦ by simp [h] at hz)).ne' hsin.symm

/-- Exact formula `(3.7)` (`\label{Phiim}`, `paper.tex:386`) on the positive imaginary axis:
for `a < 1` and `s > 0`, `shiftedPhase a (i * s) = -(1 / (2i)) * log(W(a, s) / Γ(a, s))`. -/
theorem shiftedPhase_imaginary_axis_eq {a s : ℝ} (ha : a < 1) (hs : 0 < s) :
    shiftedPhase a (Complex.I * (s : ℂ)) = -(1 / (2 * Complex.I)) * Complex.log
      (Complex.exp (-(Real.pi * Complex.I * ((a : ℂ) - 1))) * Complex.upperGammaSheet (a : ℂ)
        ((Real.log s : ℂ) + Real.pi * Complex.I) / (Real.upperIncompleteGamma a s : ℂ)) := by
  let q : ℝ → ℂ := fun r ↦ imagRayNumer a r / (Real.upperIncompleteGamma a r : ℂ)
  let L : ℝ → ℂ := fun r ↦ -(1 / (2 * Complex.I)) * Complex.log (q r)
  have hq_im : ∀ {r : ℝ}, 0 < r → 0 < (q r).im := fun {r} hr ↦ by
    dsimp only [q]; rw [Complex.div_ofReal_im]
    exact div_pos (imagRayNumer_im_pos ha hr) (Real.upperIncompleteGamma_pos_of_pos_right hr)
  have hq_slit : ∀ {r : ℝ}, 0 < r → q r ∈ Complex.slitPlane := fun {r} hr ↦
    Complex.mem_slitPlane_iff.mpr (Or.inr (hq_im hr).ne')
  have hL_re : ∀ {r : ℝ}, 0 < r → -(Real.pi / 2) < (L r).re ∧ (L r).re < 0 := fun {r} hr ↦ by
    dsimp only [L]; rw [neg_mul, Complex.neg_re, re_one_div_two_I_mul, Complex.log_im]
    obtain ⟨h0, hpi⟩ := arg_mem_Ioo_of_im_pos (hq_im hr); constructor <;> linarith
  have hexp_eq : ∀ {r : ℝ}, 0 < r → Complex.exp (2 * Complex.I *
      shiftedPhase a (Complex.I * (r : ℂ))) = Complex.exp (2 * Complex.I * L r) := fun {r} hr ↦ by
    rw [shiftedPhase_def, mul_sub, show 2 * Complex.I * ((Real.pi : ℂ) / 2) = Real.pi * Complex.I
      by ring, Complex.exp_sub, exp_two_I_mul_phase ha (mul_ne_zero Complex.I_ne_zero
        (ofReal_ne_zero.mpr hr.ne')) (by simp), show Complex.I * (r : ℂ) = (r : ℂ) *
        Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by rw [Complex.ofReal_div,
        Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]; ring, log_ofReal_mul_exp_I_mul hr
      (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos]), Complex.exp_pi_mul_I, div_neg,
      div_one, phaseRatioSheet_def, Complex.ofReal_div, Complex.ofReal_ofNat,
      show ((Real.log r : ℂ) + Real.pi / 2 * Complex.I) - Real.pi / 2 * Complex.I =
        (Real.log r : ℂ) by ring, show ((Real.log r : ℂ) + Real.pi / 2 * Complex.I) +
        Real.pi / 2 * Complex.I = (Real.log r : ℂ) + Real.pi * Complex.I by ring,
      Complex.upperGammaSheet_ofReal_log _ hr, ← Complex.upperGamma_ofReal _ hr,
      ← Complex.ofReal_upperIncompleteGamma_eq_upperGamma a hr]
    have hinv : -Complex.exp (Real.pi * Complex.I * (a : ℂ)) =
        (Complex.exp (-(Real.pi * Complex.I * ((a : ℂ) - 1))))⁻¹ := by
      rw [← Complex.exp_neg, show -(-(Real.pi * Complex.I * ((a : ℂ) - 1))) =
        Real.pi * Complex.I * (a : ℂ) - Real.pi * Complex.I by ring, Complex.exp_sub,
        Complex.exp_pi_mul_I, div_neg, div_one]
    have hL_exp : Complex.exp (2 * Complex.I * L r) = (q r)⁻¹ := by
      dsimp only [L]; rw [show 2 * Complex.I * (-(1 / (2 * Complex.I)) * Complex.log (q r)) =
        -Complex.log (q r) by field_simp [Complex.I_ne_zero], Complex.exp_neg,
        Complex.exp_log (Complex.slitPlane_ne_zero (hq_slit hr))]
    rw [hL_exp, ← neg_div, ← neg_mul, hinv]; dsimp only [q, imagRayNumer]
    rw [inv_mul_eq_div, div_div, mul_comm, inv_div]
  let d : ℝ → ℝ := fun r ↦ ((shiftedPhase a (Complex.I * (r : ℂ)) - L r) / Real.pi).re
  have hd_int : ∀ {r : ℝ}, 0 < r → ∃ n : ℤ,
      shiftedPhase a (Complex.I * (r : ℂ)) - L r = (n : ℂ) * Real.pi ∧ d r = (n : ℝ) :=
    fun {r} hr ↦ by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (hexp_eq hr)
      have hdiff : shiftedPhase a (Complex.I * (r : ℂ)) - L r = (n : ℂ) * Real.pi :=
        mul_left_cancel₀ (by simp [Complex.I_ne_zero] : 2 * Complex.I ≠ 0)
          (by linear_combination hn)
      exact ⟨n, hdiff, by dsimp only [d]; rw [hdiff, mul_div_cancel_right₀ _
        (ofReal_ne_zero.mpr Real.pi_ne_zero)]; simp⟩
  have hsh_cont : ContinuousOn (fun r : ℝ ↦ shiftedPhase a (Complex.I * (r : ℂ))) (Ici 0) :=
    (continuousOn_shiftedPhase_re_nonneg ha).comp
      (continuous_const.mul Complex.continuous_ofReal).continuousOn fun _ _ ↦ by simp
  have hd_cont : ContinuousOn d (Ioi 0) := by
    have hq_cont : ContinuousOn q (Ioi 0) := fun r (hr : 0 < r) ↦
      (continuousAt_const.mul ((Complex.differentiable_upperGammaSheet_right _).continuous
        |>.continuousAt.comp ((Complex.continuous_ofReal.continuousAt.comp
          (Real.continuousAt_log hr.ne')).add continuousAt_const))).continuousWithinAt.div
        (Complex.continuous_ofReal.continuousAt.comp_continuousWithinAt
          (Real.continuousOn_upperIncompleteGamma_Ioi a r hr))
        (ofReal_ne_zero.mpr (Real.upperIncompleteGamma_pos_of_pos_right hr).ne')
    exact Complex.continuous_re.comp_continuousOn (((hsh_cont.mono Ioi_subset_Ici_self).sub
      (fun r (hr : 0 < r) ↦ continuousWithinAt_const.mul ((continuousAt_clog
        (hq_slit hr)).comp_continuousWithinAt (hq_cont r hr)))).div_const (Real.pi : ℂ))
  obtain ⟨s₀, hs₀_pos, hs₀_half⟩ : ∃ s₀ ∈ Ioi (0 : ℝ), |d s₀| < 1 / 2 := by
    have hc_lim : Tendsto (fun r : ℝ ↦ (shiftedPhase a (Complex.I * (r : ℂ))).re) (𝓝[>] 0)
        (𝓝 (Real.pi / 4 * (a + |a|) - Real.pi / 2)) := by
      simpa [Function.comp_def, ContinuousWithinAt, shiftedPhase_zero_right] using
        ((Complex.continuous_re.comp_continuousOn hsh_cont 0 (le_refl (0 : ℝ))).mono
          Ioi_subset_Ici_self).tendsto
    have hc_bd : -(3 * Real.pi / 4) < Real.pi / 4 * (a + |a|) - Real.pi / 2 ∧
        Real.pi / 4 * (a + |a|) - Real.pi / 2 < 0 := by
      have h0 : 0 ≤ a + |a| := neg_le_iff_add_nonneg'.mp (neg_le_abs a)
      have h2 : a + |a| < 2 := by
        rcases le_or_gt a 0 with ha0 | ha0
        · rw [abs_of_nonpos ha0, add_neg_cancel]; exact two_pos
        · rw [abs_of_pos ha0]; linarith
      constructor <;> nlinarith [Real.pi_pos]
    rcases ((hc_lim.eventually (isOpen_Ioo.mem_nhds hc_bd)).and
      eventually_mem_nhdsWithin).exists with ⟨s₀, ⟨_, _⟩, hs₀_pos⟩
    obtain ⟨n₀, hdiff₀, hn₀⟩ := hd_int hs₀_pos; obtain ⟨_, _⟩ := hL_re hs₀_pos
    have hre₀ : (shiftedPhase a (Complex.I * (s₀ : ℂ)) - L s₀).re = (n₀ : ℝ) * Real.pi := by
      simpa using congrArg Complex.re hdiff₀
    have hn_zero : n₀ = 0 := by
      have hsub_lo : -(3 * Real.pi / 4) < (n₀ : ℝ) * Real.pi := by
        rw [← hre₀, Complex.sub_re]; linarith
      have hsub_hi : (n₀ : ℝ) * Real.pi < Real.pi / 2 := by rw [← hre₀, Complex.sub_re]; linarith
      have h1 : (-1 : ℤ) < n₀ := by exact_mod_cast (by nlinarith [Real.pi_pos] : (-1 : ℝ) < n₀)
      have h2 : n₀ < (1 : ℤ) := by exact_mod_cast (by nlinarith [Real.pi_pos] : (n₀ : ℝ) < 1)
      omega
    exact ⟨s₀, hs₀_pos, by rw [hn₀, hn_zero, Int.cast_zero, abs_zero]; norm_num⟩
  have hone : ∀ {n : ℤ}, n ≠ 0 → (1 : ℝ) ≤ |(n : ℝ)| := fun {n} hn0 ↦ by
    simpa only [Int.cast_abs, Int.cast_one] using (Int.cast_le (R := ℝ).mpr (Int.one_le_abs hn0))
  have himg_sub : d '' Ioi 0 ⊆ {y : ℝ | |y| < 1 / 2} ∪ {y : ℝ | 1 / 2 < |y|} := by
    rintro _ ⟨r, hr, rfl⟩; obtain ⟨n, _, hn⟩ := hd_int hr; rw [hn]
    rcases eq_or_ne n 0 with rfl | hn0
    · left; simp
    · right; simpa only [Set.mem_ofPred_eq] using lt_of_lt_of_le (by norm_num) (hone hn0)
  have hds : |d s| < 1 / 2 := (isPreconnected_Ioi.image d hd_cont).subset_left_of_subset_union
    (isOpen_lt continuous_abs continuous_const) (isOpen_lt continuous_const continuous_abs)
    (Set.disjoint_left.mpr fun _ h1 h2 ↦ lt_asymm h1 h2)
    himg_sub ⟨d s₀, ⟨s₀, hs₀_pos, rfl⟩, hs₀_half⟩ ⟨s, hs, rfl⟩
  obtain ⟨n, hn_eq, hn_d⟩ := hd_int hs
  have hn_zero : n = 0 := by rw [hn_d] at hds; by_contra hn0; linarith [hone hn0]
  rw [hn_zero, Int.cast_zero, zero_mul, sub_eq_zero] at hn_eq; exact hn_eq

/-- Lemma 3.2(iii) (`paper.tex:372, 384-407`): `-π / 2 < Re Φ(a, i * s) < 0`, `a < 1, s > 0`. -/
theorem re_shiftedPhase_imaginary_axis_mem_Ioo {a s : ℝ} (ha : a < 1) (hs : 0 < s) :
    -(Real.pi / 2) < (shiftedPhase a (Complex.I * (s : ℂ))).re ∧
      (shiftedPhase a (Complex.I * (s : ℂ))).re < 0 := by
  rw [shiftedPhase_imaginary_axis_eq ha hs, neg_mul, Complex.neg_re, re_one_div_two_I_mul,
    Complex.log_im]
  have him : 0 < (imagRayNumer a s / (Real.upperIncompleteGamma a s : ℂ)).im := by
    rw [Complex.div_ofReal_im]
    exact div_pos (imagRayNumer_im_pos ha hs) (Real.upperIncompleteGamma_pos_of_pos_right hs)
  obtain ⟨h0, hpi⟩ := arg_mem_Ioo_of_im_pos him
  dsimp only [imagRayNumer] at h0 hpi; constructor <;> linarith

private lemma hasDerivAt_imagRayNumer {a s : ℝ} (hs : 0 < s) :
    HasDerivAt (imagRayNumer a) (((s ^ (a - 1) * Real.exp s : ℝ) : ℂ)) s := by
  have hG := (Complex.hasDerivAt_upperGammaSheet (a : ℂ) ((Real.log s : ℂ) +
    Real.pi * Complex.I)).scomp s ((Real.hasDerivAt_log hs.ne').ofReal_comp.add_const _)
  refine (hG.const_mul _).congr_deriv ?_; rw [smul_eq_mul]
  have hexp_s : Complex.exp ((Real.log s : ℂ) + Real.pi * Complex.I) = -(s : ℂ) := by
    rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hs, Complex.exp_pi_mul_I]; ring
  have hexp_a : -Complex.exp (-(Real.pi * Complex.I * ((a : ℂ) - 1))) =
      Complex.exp (-(Real.pi * Complex.I * (a : ℂ))) := by
    rw [show -(Real.pi * Complex.I * ((a : ℂ) - 1)) = -(Real.pi * Complex.I * (a : ℂ)) +
      Real.pi * Complex.I by ring, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  have hmul : Complex.exp (-(Real.pi * Complex.I * ((a : ℂ) - 1))) * (((s⁻¹ : ℝ) : ℂ) *
      -Complex.exp ((a : ℂ) * ((Real.log s : ℂ) + Real.pi * Complex.I) -
        Complex.exp ((Real.log s : ℂ) + Real.pi * Complex.I))) = ((s⁻¹ : ℝ) : ℂ) *
      (Complex.exp (-(Real.pi * Complex.I * (a : ℂ))) *
        Complex.exp ((a : ℂ) * ((Real.log s : ℂ) + Real.pi * Complex.I) - -(s : ℂ))) := by
    rw [← hexp_s, ← hexp_a]; ring
  rw [hmul, ← Complex.exp_add, show -(Real.pi * Complex.I * (a : ℂ)) + ((a : ℂ) *
      ((Real.log s : ℂ) + Real.pi * Complex.I) - -(s : ℂ)) = (a : ℂ) * (Real.log s : ℂ) +
      (s : ℂ) by ring, Complex.exp_add, ← Complex.ofReal_exp, Complex.ofReal_mul,
    Complex.ofReal_cpow hs.le, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hs.ne'),
    ← Complex.ofReal_log hs.le, show (Real.log s : ℂ) * ((a - 1 : ℝ) : ℂ) =
      (a : ℂ) * (Real.log s : ℂ) - (Real.log s : ℂ) by push_cast; ring, Complex.exp_sub,
    ← Complex.ofReal_exp, Real.exp_log hs, div_eq_mul_inv, ← Complex.ofReal_inv]; ring

/-- Imaginary-axis monotonicity for Lemma 3.3 (`paper.tex:487`): for `a < 1`,
`s ↦ Im Φ(a, i * s)` is strictly increasing on `[0, ∞)` (closing the negative-`A(s)` gap via
`Complex.strictMonoOn_norm_scaledUpperGammaSheet`). -/
theorem strictMonoOn_im_shiftedPhase_imaginary_axis {a : ℝ} (ha : a < 1) :
    StrictMonoOn (fun s : ℝ ↦ (shiftedPhase a (Complex.I * (s : ℂ))).im) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) (Complex.continuous_im.comp_continuousOn
    ((continuousOn_shiftedPhase_re_nonneg ha).comp (continuous_const.mul
      Complex.continuous_ofReal).continuousOn fun _ _ ↦ by simp)) ?_
  rw [interior_Ici]; intro s (hs : 0 < s)
  have him_eq : ∀ {r : ℝ}, 0 < r → (shiftedPhase a (Complex.I * (r : ℂ))).im =
      Real.log (‖imagRayNumer a r‖ ^ 2) / 4 - Real.log (Real.upperIncompleteGamma a r) / 2 :=
    fun {r} hr ↦ by
      rw [shiftedPhase_imaginary_axis_eq ha hr]
      change (-(1 / (2 * Complex.I)) *
          Complex.log (imagRayNumer a r / (Real.upperIncompleteGamma a r : ℂ))).im = _
      rw [show -(1 / (2 * Complex.I)) = ((1 / 2 : ℝ) : ℂ) * Complex.I by
          push_cast; field_simp [Complex.I_ne_zero]; rw [Complex.I_sq],
        show ((1 / 2 : ℝ) : ℂ) * Complex.I * Complex.log _ =
          Complex.I * (((1 / 2 : ℝ) : ℂ) * Complex.log _) by ring,
        Complex.I_mul_im, Complex.re_ofReal_mul, Complex.log_re, norm_div, Complex.norm_real,
        Real.norm_of_nonneg (Real.upperIncompleteGamma_pos_of_pos_right hr).le,
        Real.log_div (norm_pos_iff.mpr fun h0 ↦ (imagRayNumer_im_pos ha hr).ne'
          (by rw [h0, Complex.zero_im])).ne' (Real.upperIncompleteGamma_pos_of_pos_right hr).ne',
        Real.log_pow]; ring
  have hW_pos : 0 < ‖imagRayNumer a s‖ := norm_pos_iff.mpr fun h0 ↦
    (imagRayNumer_im_pos ha hs).ne' (by rw [h0, Complex.zero_im])
  have hW_der : HasDerivAt (fun r : ℝ ↦ ‖imagRayNumer a r‖ ^ 2)
      (2 * (imagRayNumer a s).re * (s ^ (a - 1) * Real.exp s)) s := by
    have hre : HasDerivAt (fun r : ℝ ↦ (imagRayNumer a r).re) (s ^ (a - 1) * Real.exp s) s :=
      (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s (hasDerivAt_imagRayNumer hs)).congr_deriv
        (by rw [Complex.reCLM_apply, Complex.ofReal_re])
    exact (((hre.pow 2).add_const ((Real.pi / Real.Gamma (1 - a)) ^ 2)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hs) fun r hr ↦ by
        dsimp only [Pi.pow_apply]
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, ← sq, ← sq, imagRayNumer,
          Complex.im_exp_neg_pi_I_mul_upperGammaSheet_add_pi_I a hr])).congr_deriv (by ring)
  have hG_pos : 0 < Real.upperIncompleteGamma a s := Real.upperIncompleteGamma_pos_of_pos_right hs
  have htot : HasDerivAt (fun r : ℝ ↦ (shiftedPhase a (Complex.I * (r : ℂ))).im)
      ((2 * (imagRayNumer a s).re * (s ^ (a - 1) * Real.exp s)) / ‖imagRayNumer a s‖ ^ 2 / 4 -
        (-(s ^ (a - 1) * Real.exp (-s))) / Real.upperIncompleteGamma a s / 2) s :=
    (((hW_der.log (sq_pos_of_pos hW_pos).ne').div_const 4).sub
      (((Real.hasDerivAt_upperIncompleteGamma a hs).log
        hG_pos.ne').div_const 2)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (Ioi_mem_nhds hs) fun _ hr ↦ him_eq hr)
  rw [htot.deriv]
  have hkummer := Complex.strictMonoOn_norm_scaledUpperGammaSheet ha hs
    ⟨le_rfl, Real.pi_pos.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ Real.pi_pos; dsimp only at hkummer
  have hspow : Complex.exp ((1 - (a : ℂ)) * (Real.log s : ℂ)) = ((s ^ (1 - a) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow hs.le, Complex.cpow_def_of_ne_zero (ofReal_ne_zero.mpr hs.ne'),
      ← Complex.ofReal_log hs.le]; congr 1; push_cast; ring
  have hθ0 : ‖Complex.exp ((1 - (a : ℂ)) * ((Real.log s : ℂ) + (0 : ℝ) * Complex.I) +
      (s : ℂ) * Complex.exp ((0 : ℝ) * Complex.I)) *
      Complex.upperGammaSheet (a : ℂ) ((Real.log s : ℂ) + (0 : ℝ) * Complex.I)‖ =
      s ^ (1 - a) * Real.exp s * Real.upperIncompleteGamma a s := by
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero, mul_one]
    rw [Complex.upperGammaSheet_ofReal_log _ hs, ← Complex.upperGamma_ofReal _ hs,
      ← Complex.ofReal_upperIncompleteGamma_eq_upperGamma a hs, Complex.exp_add, hspow,
      ← Complex.ofReal_exp, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hθpi : ‖Complex.exp ((1 - (a : ℂ)) * ((Real.log s : ℂ) + (Real.pi : ℂ) * Complex.I) +
      (s : ℂ) * Complex.exp ((Real.pi : ℂ) * Complex.I)) *
      Complex.upperGammaSheet (a : ℂ) ((Real.log s : ℂ) + (Real.pi : ℂ) * Complex.I)‖ =
      s ^ (1 - a) * Real.exp (-s) * ‖imagRayNumer a s‖ := by
    rw [Complex.exp_pi_mul_I, mul_neg_one, show (1 - (a : ℂ)) * ((Real.log s : ℂ) +
        (Real.pi : ℂ) * Complex.I) + -(s : ℂ) = ((1 - (a : ℂ)) * (Real.log s : ℂ) - (s : ℂ)) +
        -(Real.pi * Complex.I * ((a : ℂ) - 1)) by ring, Complex.exp_add, Complex.exp_sub, hspow,
      ← Complex.ofReal_exp, div_eq_mul_inv, ← Complex.ofReal_inv, ← Real.exp_neg,
      ← Complex.ofReal_mul, mul_assoc, Complex.norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]; rfl
  rw [hθ0, hθpi] at hkummer
  have hkummer' : Real.exp s * Real.upperIncompleteGamma a s < Real.exp (-s) *
      ‖imagRayNumer a s‖ := (mul_lt_mul_iff_right₀ (Real.rpow_pos_of_pos hs (1 - a))).mp
    (by simpa only [mul_assoc] using hkummer)
  have hnum_pos : 0 < (imagRayNumer a s).re * Real.exp s * Real.upperIncompleteGamma a s +
      Real.exp (-s) * ‖imagRayNumer a s‖ ^ 2 := by
    have h1 := mul_lt_mul_of_pos_left hkummer' hW_pos
    have h2 : -(‖imagRayNumer a s‖) * (Real.exp s * Real.upperIncompleteGamma a s) ≤
        (imagRayNumer a s).re * (Real.exp s * Real.upperIncompleteGamma a s) :=
      mul_le_mul_of_nonneg_right (neg_le_of_abs_le (Complex.abs_re_le_norm _)) (by positivity)
    linarith
  rw [show (2 * (imagRayNumer a s).re * (s ^ (a - 1) * Real.exp s)) / ‖imagRayNumer a s‖ ^ 2 / 4 -
        (-(s ^ (a - 1) * Real.exp (-s))) / Real.upperIncompleteGamma a s / 2 =
      (s ^ (a - 1) / (2 * ‖imagRayNumer a s‖ ^ 2 * Real.upperIncompleteGamma a s)) *
        ((imagRayNumer a s).re * Real.exp s * Real.upperIncompleteGamma a s +
          Real.exp (-s) * ‖imagRayNumer a s‖ ^ 2) by field_simp [hW_pos.ne', hG_pos.ne']; ring]
  exact mul_pos (div_pos (Real.rpow_pos_of_pos hs (a - 1)) (by positivity)) hnum_pos

/-- Positivity of `Im Φ(a, i * s)` for `a < 1` and `s > 0` (`paper.tex:487`). -/
theorem im_shiftedPhase_imaginary_axis_pos {a s : ℝ} (ha : a < 1) (hs : 0 < s) :
    0 < (shiftedPhase a (Complex.I * (s : ℂ))).im := by
  have h0 : (shiftedPhase a (Complex.I * ((0 : ℝ) : ℂ))).im = 0 := by simp
  rw [← h0]; exact strictMonoOn_im_shiftedPhase_imaginary_axis ha (by simp) hs.le hs

end ImaginaryAxisProperties

end Papers.arxiv_2412_19174
