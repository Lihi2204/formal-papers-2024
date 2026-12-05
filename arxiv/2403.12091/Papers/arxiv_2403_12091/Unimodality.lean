module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ken Yamamoto, Takashi Bando, Hirokazu
   Yanagawa, Yoshihiro Yamazaki, "Deformation of power law in the double Pareto distribution
   using uniformly distributed observation time", arXiv:2403.12091 (v1),
   https://arxiv.org/abs/2403.12091, DOI: https://doi.org/10.1088/1742-5468/ad3a5c. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_12091.Defs
public import PaperLib.Analysis.SpecialFunctions.ErfcAsymptotics

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Unimodality of Uniform-Time Geometric Brownian Motion (`arXiv:2403.12091` v1, Appendix A)

Formalization of Appendix A of Yamamoto, Bando, Yanagawa, and Yamazaki (`arXiv:2403.12091v1`),
proving strict convexity of $Q(w) = \ln(e^{w^2}\mathrm{erfc}(w))$, deriving the critical-point
equations for $f_{\mathrm{uni}}(x)$ away from $S_0$, and establishing that $f_{\mathrm{uni}}(x)$
is strictly unimodal on $(0, \infty)$ with a unique mode $x_{\mathrm{mode}} \in (0, S_0]$
located at $x_{\mathrm{mode}} = S_0$ if and only if $f_{\mathrm{uni}}'(S_0^-) \ge 0$.

## Main declarations

- `hasDerivAt_erfcExpSqLog`, `hasDerivAt_erfcExpSqLogDeriv`, `integral_Ioi_erfc`,
  `hasDerivAt_erfcExpSqAux`: derivatives of $Q(w) = \ln(e^{w^2}\mathrm{erfc}(w))$ and
  $q'(w) = -2e^{w^2}\mathrm{erfc}(w)\int_w^\infty \mathrm{erfc}(u)\,\mathrm{d}u$ (lines 594–612).
- `strictAnti_erfcExpSqAux`, `tendsto_erfcExpSqAux_atTop`, `erfcExpSqAux_pos`,
  `erfcExpSqLogSecondDeriv_pos`, `strictConvexOn_erfcExpSqLog`: strict positivity of $q(w)$
  and $Q''(w)$ and strict convexity of $Q(w)$ on $\mathbb{R}$ (lines 613–621).
- `strictMono_erfcExpSqLogDeriv`, `erfcExpSqLogDeriv_neg`, `tendsto_erfcExpSqLogDeriv_atBot`,
  `tendsto_erfcExpSqLogDeriv_atTop`: monotonicity, negativity, and limits of $Q'(w)$.
- `deriv_uniformTimeGBMPDF_mutildeStar_zero_eq_zero_iff`, `deriv_uniformTimeGBMPDF_eq_zero_iff`,
  `deriv_uniformTimeGBMPDF_eq_zero_iff_Q_eq`: derivatives away from $S_0$ and Eqs. (14)–(18).
- `existsUnique_mode_uniformTimeGBMPDF`: existence, uniqueness, location criterion
  ($x_{\mathrm{mode}} = S_0 \iff f_{\mathrm{uni}}'(S_0^-) \ge 0$), and strict monotone/antitone
  branches of the unique mode of $f_{\mathrm{uni}}$ on $(0, \infty)$.

## Source correspondence

`manuscript.tex` (`arXiv:2403.12091v1`, Appendix A, lines 588–719).

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_12091

/-! ### Derivatives and strict convexity of `Q(w) = log (exp (w^2) * erfc w)` -/

/-- First derivative $Q'(w) = -\frac{2e^{-w^2}}{\sqrt{\pi}\,\mathrm{erfc}(w)} + 2w$ of
$Q(w) = \ln(e^{w^2}\mathrm{erfc}(w))$ (`manuscript.tex`, Appendix A, line 655). -/
theorem hasDerivAt_erfcExpSqLog (w : ℝ) :
    HasDerivAt erfcExpSqLog (erfcExpSqLogDeriv w) w := by
  have heq : erfcExpSqLog = fun u : ℝ ↦ u ^ 2 + Real.log (TauCeti.Real.erfc u) :=
    funext erfcExpSqLog_eq_sq_add_log_erfc
  rw [heq]
  have hd := (hasDerivAt_pow 2 w).add (TauCeti.Real.hasDerivAt_log_erfc w)
  refine hd.congr_deriv ?_
  rw [erfcExpSqLogDeriv_def]
  simp only [Nat.cast_ofNat]
  ring

/-- Differentiability of `erfcExpSqLog` on `ℝ`. -/
theorem differentiable_erfcExpSqLog : Differentiable ℝ erfcExpSqLog :=
  fun w ↦ (hasDerivAt_erfcExpSqLog w).differentiableAt

/-- Continuity of `erfcExpSqLog` on `ℝ`. -/
theorem continuous_erfcExpSqLog : Continuous erfcExpSqLog := differentiable_erfcExpSqLog.continuous

/-- Pointwise `deriv` formula `deriv erfcExpSqLog w = erfcExpSqLogDeriv w`. -/
theorem deriv_erfcExpSqLog (w : ℝ) : deriv erfcExpSqLog w = erfcExpSqLogDeriv w :=
  (hasDerivAt_erfcExpSqLog w).deriv

/-- Second derivative $Q''(w) = \frac{2e^{-w^2}}{\mathrm{erfc}(w)^2} q(w)$ of
$Q(w) = \ln(e^{w^2}\mathrm{erfc}(w))$ (`manuscript.tex`, Appendix A, line 599). -/
theorem hasDerivAt_erfcExpSqLogDeriv (w : ℝ) :
    HasDerivAt erfcExpSqLogDeriv (erfcExpSqLogSecondDeriv w) w := by
  have heq : erfcExpSqLogDeriv =
      fun u : ℝ ↦ -(2 * Real.exp (-u ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc u)) + 2 * u :=
    funext erfcExpSqLogDeriv_def
  rw [heq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have herfc_ne : TauCeti.Real.erfc w ≠ 0 := (TauCeti.Real.erfc_pos w).ne'
  have hnum : HasDerivAt (fun u : ℝ ↦ 2 * Real.exp (-u ^ 2))
      (2 * (Real.exp (-w ^ 2) * -(2 * w ^ (2 - 1)))) w :=
    (((hasDerivAt_pow 2 w).neg).exp).const_mul 2
  have hden : HasDerivAt (fun u : ℝ ↦ Real.sqrt Real.pi * TauCeti.Real.erfc u)
      (Real.sqrt Real.pi * -(2 / Real.sqrt Real.pi * Real.exp (-w ^ 2))) w :=
    (TauCeti.Real.hasDerivAt_erfc w).const_mul (Real.sqrt Real.pi)
  have hd := ((hnum.div hden (mul_ne_zero hpi herfc_ne)).neg).add
    ((hasDerivAt_id w).const_mul 2)
  refine hd.congr_deriv ?_
  rw [erfcExpSqLogSecondDeriv_def, erfcExpSqAux_def]
  have hexp_mul : Real.exp (w ^ 2) * Real.exp (-w ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  field_simp [hpi, herfc_ne, Real.pi_pos.ne']
  linear_combination
    (-Real.exp (-w ^ 2) * TauCeti.Real.erfc w ^ 2 * Real.pi * Real.exp (w ^ 2) +
      Real.exp (-w ^ 2) ^ 2 * 2 + TauCeti.Real.erfc w ^ 2 * Real.pi) * hpi_sq -
    (Real.pi ^ 2 * TauCeti.Real.erfc w ^ 2) * hexp_mul

/-- Differentiability of `erfcExpSqLogDeriv` on `ℝ`. -/
theorem differentiable_erfcExpSqLogDeriv : Differentiable ℝ erfcExpSqLogDeriv :=
  fun w ↦ (hasDerivAt_erfcExpSqLogDeriv w).differentiableAt

/-- Continuity of `erfcExpSqLogDeriv` on `ℝ`. -/
theorem continuous_erfcExpSqLogDeriv : Continuous erfcExpSqLogDeriv :=
  differentiable_erfcExpSqLogDeriv.continuous

/-- Pointwise `deriv` formula `deriv erfcExpSqLogDeriv w = erfcExpSqLogSecondDeriv w`. -/
theorem deriv_erfcExpSqLogDeriv (w : ℝ) : deriv erfcExpSqLogDeriv w = erfcExpSqLogSecondDeriv w :=
  (hasDerivAt_erfcExpSqLogDeriv w).deriv

private lemma tendsto_mul_erfc_atTop :
    Tendsto (fun u : ℝ ↦ u * TauCeti.Real.erfc u) atTop (𝓝 0) := by
  have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2) / Real.sqrt Real.pi) atTop (𝓝 0) := by
    simpa using ((Real.tendsto_exp_atBot.comp
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (n := 2) (by norm_num)))).div_const
      (Real.sqrt Real.pi))
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
  have hlt := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hu
  simp only [mul_zero, zero_add, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_one, pow_zero,
    TauCeti.Real.erfcAsympCoeff_zero, div_one, mul_one] at hlt
  rw [Real.norm_of_nonneg (mul_nonneg hu.le (TauCeti.Real.erfc_pos u).le)]
  have hmul := mul_le_mul_of_nonneg_left hlt.le hu.le
  refine hmul.trans_eq ?_
  field_simp [hu.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']

/-- Integrability of `TauCeti.Real.erfc` on `(w, ∞)` for every `w : ℝ`. -/
theorem integrableOn_erfc_Ioi (w : ℝ) :
    IntegrableOn TauCeti.Real.erfc (Set.Ioi w) := by
  let b : ℝ := max w 1
  have h1 : IntegrableOn TauCeti.Real.erfc (Set.Ioc w b) :=
    TauCeti.Real.continuous_erfc.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have h2 : IntegrableOn TauCeti.Real.erfc (Set.Ioi b) := by
    refine (((integrable_exp_neg_mul_sq (b := 1) one_pos).div_const
      (Real.sqrt Real.pi)).integrableOn).mono'
      (TauCeti.Real.continuous_erfc.continuousOn.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : b < u)
    have hu1 : 1 < u := lt_of_le_of_lt (le_max_right w 1) hu
    have hu0 : 0 < u := zero_lt_one.trans hu1
    have hlt := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hu0
    simp only [mul_zero, zero_add, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_one, pow_zero,
      TauCeti.Real.erfcAsympCoeff_zero, div_one, mul_one] at hlt
    rw [Real.norm_of_nonneg (TauCeti.Real.erfc_pos u).le]
    refine hlt.le.trans ?_
    rw [div_le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) hu0)
      (Real.sqrt_pos.mpr Real.pi_pos)]
    have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hexp_pos : 0 < Real.exp (-u ^ 2) := Real.exp_pos _
    have hmul : Real.exp (-u ^ 2) * Real.sqrt Real.pi ≤
        Real.exp (-u ^ 2) * (Real.sqrt Real.pi * u) := by
      have : Real.sqrt Real.pi ≤ Real.sqrt Real.pi * u := by nlinarith
      exact mul_le_mul_of_nonneg_left this hexp_pos.le
    simpa [neg_one_mul] using hmul
  exact (h1.union h2).mono_set fun u (hu : w < u) ↦ by
    rcases le_or_gt u b with hub | hub
    · exact Or.inl ⟨hu, hub⟩
    · exact Or.inr hub

/-- Integration-by-parts formula $\int_w^\infty \mathrm{erfc}(u)\,\mathrm{d}u =
-w\,\mathrm{erfc}(w) + \frac{e^{-w^2}}{\sqrt{\pi}}$ (`manuscript.tex`, Appendix A, line 610). -/
theorem integral_Ioi_erfc (w : ℝ) :
    (∫ u in Set.Ioi w, TauCeti.Real.erfc u) =
      -w * TauCeti.Real.erfc w + Real.exp (-w ^ 2) / Real.sqrt Real.pi := by
  let F : ℝ → ℝ := fun u ↦ u * TauCeti.Real.erfc u - Real.exp (-u ^ 2) / Real.sqrt Real.pi
  have hderiv : ∀ u ∈ Set.Ici w, HasDerivAt F (TauCeti.Real.erfc u) u := by
    intro u _
    have hd := ((hasDerivAt_id u).mul (TauCeti.Real.hasDerivAt_erfc u)).sub
      ((((hasDerivAt_pow 2 u).neg).exp).div_const (Real.sqrt Real.pi))
    refine hd.congr_deriv ?_
    dsimp
    field_simp [(Real.sqrt_pos.mpr Real.pi_pos).ne']
    ring
  have htop : Tendsto F atTop (𝓝 0) := by
    have hexp : Tendsto (fun u : ℝ ↦ Real.exp (-u ^ 2) / Real.sqrt Real.pi) atTop (𝓝 0) := by
      simpa using ((Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (n := 2) (by norm_num)))).div_const
        (Real.sqrt Real.pi))
    simpa [F] using tendsto_mul_erfc_atTop.sub hexp
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_erfc_Ioi w) htop]
  dsimp [F]
  ring

/-- Strict positivity $\int_w^\infty \mathrm{erfc}(u)\,\mathrm{d}u > 0$ for all `w : ℝ`. -/
theorem integral_Ioi_erfc_pos (w : ℝ) :
    0 < ∫ u in Set.Ioi w, TauCeti.Real.erfc u := by
  let c : ℝ := TauCeti.Real.erfc (w + 1)
  have hc : 0 < c := TauCeti.Real.erfc_pos (w + 1)
  have h_ioc := MeasureTheory.setIntegral_ge_of_const_le_real (c := c) measurableSet_Ioc
    measure_Ioc_lt_top.ne
    (fun u hu ↦ TauCeti.Real.strictAnti_erfc.antitone hu.2)
    ((integrableOn_erfc_Ioi w).mono_set Set.Ioc_subset_Ioi_self)
  rw [Real.volume_real_Ioc_of_le (by linarith), show w + 1 - w = 1 by ring, mul_one] at h_ioc
  have h_le : (∫ u in Set.Ioc w (w + 1), TauCeti.Real.erfc u) ≤
      ∫ u in Set.Ioi w, TauCeti.Real.erfc u :=
    MeasureTheory.setIntegral_mono_set (integrableOn_erfc_Ioi w)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ (TauCeti.Real.erfc_pos u).le)
      Set.Ioc_subset_Ioi_self.eventuallySubset
  exact lt_of_lt_of_le (lt_of_lt_of_le hc h_ioc) h_le

/-- Derivative identity $q'(w) = -2e^{w^2}\mathrm{erfc}(w)\int_w^\infty \mathrm{erfc}(u)\,
\mathrm{d}u$ (`manuscript.tex`, Appendix A, line 606). -/
theorem hasDerivAt_erfcExpSqAux (w : ℝ) :
    HasDerivAt erfcExpSqAux
      (-2 * Real.exp (w ^ 2) * TauCeti.Real.erfc w * ∫ u in Set.Ioi w, TauCeti.Real.erfc u) w := by
  have heq : erfcExpSqAux = fun u : ℝ ↦
      Real.exp (u ^ 2) * TauCeti.Real.erfc u ^ 2 +
        (2 / Real.sqrt Real.pi) * u * TauCeti.Real.erfc u -
        (2 / Real.pi) * Real.exp (-u ^ 2) :=
    funext erfcExpSqAux_def
  rw [heq]
  have hd1 := ((hasDerivAt_pow 2 w).exp).mul ((TauCeti.Real.hasDerivAt_erfc w).pow 2)
  have hd2 := (((hasDerivAt_id w).const_mul (2 / Real.sqrt Real.pi)).mul
    (TauCeti.Real.hasDerivAt_erfc w))
  have hd3 := (((hasDerivAt_pow 2 w).neg).exp).const_mul (2 / Real.pi)
  refine ((hd1.add hd2).sub hd3).congr_deriv ?_
  rw [integral_Ioi_erfc w]
  dsimp only [Pi.pow_apply, id_eq]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hexp_mul : Real.exp (w ^ 2) * Real.exp (-w ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  field_simp [hpi, Real.pi_pos.ne']
  rw [hpi_sq]
  linear_combination (-2 * Real.pi * Real.sqrt Real.pi * TauCeti.Real.erfc w) * hexp_mul

/-- Strict antitonicity of `erfcExpSqAux` on `ℝ` (`manuscript.tex`, Appendix A, line 614). -/
theorem strictAnti_erfcExpSqAux : StrictAnti erfcExpSqAux := by
  refine strictAnti_of_deriv_neg fun w ↦ ?_
  rw [(hasDerivAt_erfcExpSqAux w).deriv]
  have h1 : 0 < Real.exp (w ^ 2) := Real.exp_pos _
  have h2 : 0 < TauCeti.Real.erfc w := TauCeti.Real.erfc_pos w
  have h3 : 0 < ∫ u in Set.Ioi w, TauCeti.Real.erfc u := integral_Ioi_erfc_pos w
  nlinarith [mul_pos (mul_pos h1 h2) h3]

/-- Asymptotic limit $\lim_{w \to \infty} q(w) = 0$ proved via the asymptotic expansion
`TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 1` (`manuscript.tex`, Appendix A, line 617). -/
theorem tendsto_erfcExpSqAux_atTop :
    Tendsto erfcExpSqAux atTop (𝓝 0) := by
  have hexp : Tendsto (fun w : ℝ ↦ 1 / w ^ 2 + 7 * Real.exp (-w ^ 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun w : ℝ ↦ 1 / w ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_pow_atTop (n := 2) (by norm_num))
    have h2 : Tendsto (fun w : ℝ ↦ 7 * Real.exp (-w ^ 2)) atTop (𝓝 0) := by
      simpa using (Real.tendsto_exp_atBot.comp
        (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (n := 2) (by norm_num)))).const_mul 7
    simpa using h1.add h2
  refine squeeze_zero_norm' ?_ hexp
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hpi_gt : 1 < Real.sqrt Real.pi := by
    rw [Real.lt_sqrt (by norm_num)]; linarith [Real.pi_gt_three]
  have hpi_pos : 0 < Real.sqrt Real.pi := zero_lt_one.trans hpi_gt
  have hpi_sq : Real.sqrt Real.pi ^ 2 = Real.pi := Real.sq_sqrt Real.pi_pos.le
  have hexp_mul : Real.exp (w ^ 2) * Real.exp (-w ^ 2) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  let a : ℝ := Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w)
  let r : ℝ := TauCeti.Real.erfc w - a
  have hrem_lt : |r| < Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) * (1 / (2 * w ^ 2)) := by
    have h1 := TauCeti.Real.abs_erfc_sub_erfcAsympSum_lt 1 hw0
    simp only [mul_one, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_one, pow_zero,
      TauCeti.Real.erfcAsympCoeff_zero, TauCeti.Real.erfcAsympCoeff_succ] at h1
    norm_num at h1
    convert h1 using 2; ring
  have hrem_le : |r| ≤ Real.exp (-w ^ 2) := by
    refine hrem_lt.le.trans ?_
    have h1 : 1 ≤ Real.sqrt Real.pi * w := by nlinarith
    have h2 : 1 ≤ 2 * w ^ 2 := by nlinarith [one_le_pow₀ (n := 2) hw]
    have hden : 1 ≤ Real.sqrt Real.pi * w * (2 * w ^ 2) := by nlinarith
    rw [show Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) * (1 / (2 * w ^ 2)) =
        Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w * (2 * w ^ 2)) by ring,
      div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-w ^ 2)]
  have hw_rem : |w * r| ≤ Real.exp (-w ^ 2) := by
    rw [abs_mul, abs_of_pos hw0]
    refine (mul_le_mul_of_nonneg_left hrem_lt.le hw0.le).trans ?_
    have hden : 1 ≤ Real.sqrt Real.pi * (2 * w ^ 2) := by
      have : 1 ≤ w ^ 2 := one_le_pow₀ (n := 2) hw
      nlinarith
    have hrew : w * (Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) * (1 / (2 * w ^ 2))) =
        Real.exp (-w ^ 2) / (Real.sqrt Real.pi * (2 * w ^ 2)) := by
      field_simp [hw0.ne', hpi_pos.ne']
    rw [hrew, div_le_iff₀ (by positivity)]
    nlinarith [Real.exp_pos (-w ^ 2)]
  have hexp_rem_sq : Real.exp (w ^ 2) * r ^ 2 ≤ Real.exp (-w ^ 2) := by
    have hr_sq : r ^ 2 ≤ Real.exp (-w ^ 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hrem_le 2
    calc
      Real.exp (w ^ 2) * r ^ 2 ≤ Real.exp (w ^ 2) * Real.exp (-w ^ 2) ^ 2 :=
        mul_le_mul_of_nonneg_left hr_sq (Real.exp_pos _).le
      _ = (Real.exp (w ^ 2) * Real.exp (-w ^ 2)) * Real.exp (-w ^ 2) := by ring
      _ = Real.exp (-w ^ 2) := by rw [hexp_mul, one_mul]
  have hmain : Real.exp (w ^ 2) * a ^ 2 + (2 / Real.sqrt Real.pi) * w * a -
      (2 / Real.pi) * Real.exp (-w ^ 2) = Real.exp (-w ^ 2) / (Real.pi * w ^ 2) := by
    dsimp [a]
    field_simp [hw0.ne', hpi_pos.ne', Real.pi_pos.ne']
    linear_combination (-2 * w ^ 2 - 1) * hpi_sq + Real.pi * hexp_mul
  have hsplit : erfcExpSqAux w =
      Real.exp (-w ^ 2) / (Real.pi * w ^ 2) + (2 / (Real.sqrt Real.pi * w)) * r +
        Real.exp (w ^ 2) * r ^ 2 + (2 / Real.sqrt Real.pi) * (w * r) := by
    have herfc : TauCeti.Real.erfc w = a + r := by dsimp [r]; ring
    rw [erfcExpSqAux_def, herfc, ← hmain]
    have ha_exp : Real.exp (w ^ 2) * a = 1 / (Real.sqrt Real.pi * w) := by
      dsimp [a]
      calc
        Real.exp (w ^ 2) * (Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w))
          = (Real.exp (w ^ 2) * Real.exp (-w ^ 2)) / (Real.sqrt Real.pi * w) := by ring
        _ = 1 / (Real.sqrt Real.pi * w) := by rw [hexp_mul]
    linear_combination (2 * r) * ha_exp
  rw [Real.norm_eq_abs, hsplit]
  have hb1 : |Real.exp (-w ^ 2) / (Real.pi * w ^ 2)| ≤ 1 / w ^ 2 := by
    rw [abs_of_pos (by positivity)]
    have hexp_le1 : Real.exp (-w ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg w])
    exact div_le_div₀ zero_le_one hexp_le1 (sq_pos_of_pos hw0)
      (by nlinarith [Real.pi_gt_three, sq_pos_of_pos hw0])
  have hb2 : |(2 / (Real.sqrt Real.pi * w)) * r| ≤ 2 * Real.exp (-w ^ 2) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hc : 2 / (Real.sqrt Real.pi * w) ≤ 2 := by rw [div_le_iff₀ (by positivity)]; nlinarith
    exact (mul_le_mul hc hrem_le (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hb3 : |Real.exp (w ^ 2) * r ^ 2| ≤ Real.exp (-w ^ 2) := by
    rw [abs_of_nonneg (by positivity)]; exact hexp_rem_sq
  have hb4 : |(2 / Real.sqrt Real.pi) * (w * r)| ≤ 2 * Real.exp (-w ^ 2) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    have hc : 2 / Real.sqrt Real.pi ≤ 2 := by rw [div_le_iff₀ hpi_pos]; linarith
    exact (mul_le_mul hc hw_rem (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have t1 := abs_add_le
    (Real.exp (-w ^ 2) / (Real.pi * w ^ 2) + (2 / (Real.sqrt Real.pi * w)) * r +
      Real.exp (w ^ 2) * r ^ 2)
    ((2 / Real.sqrt Real.pi) * (w * r))
  have t2 := abs_add_le
    (Real.exp (-w ^ 2) / (Real.pi * w ^ 2) + (2 / (Real.sqrt Real.pi * w)) * r)
    (Real.exp (w ^ 2) * r ^ 2)
  have t3 := abs_add_le (Real.exp (-w ^ 2) / (Real.pi * w ^ 2)) ((2 / (Real.sqrt Real.pi * w)) * r)
  have hexp_nonneg : 0 ≤ Real.exp (-w ^ 2) := (Real.exp_pos _).le
  linarith

/-- Strict positivity $q(w) > 0$ for all $w \in \mathbb{R}$ (`manuscript.tex`, Appendix A,
line 619). -/
theorem erfcExpSqAux_pos (w : ℝ) : 0 < erfcExpSqAux w := by
  by_contra hle
  push Not at hle
  let y : ℝ := max w 0 + 1
  have hwy : w < y := lt_of_le_of_lt (le_max_left w 0) (lt_add_one _)
  have hy_neg : erfcExpSqAux y < 0 := lt_of_lt_of_le (strictAnti_erfcExpSqAux hwy) hle
  have hge : 0 ≤ erfcExpSqAux y := by
    refine le_of_tendsto (b := erfcExpSqAux y) tendsto_erfcExpSqAux_atTop ?_
    filter_upwards [eventually_ge_atTop y] with z hz
    exact strictAnti_erfcExpSqAux.antitone hz
  linarith

/-- Strict positivity $Q''(w) > 0$ for all $w \in \mathbb{R}$ (`manuscript.tex`, Appendix A,
line 620). -/
theorem erfcExpSqLogSecondDeriv_pos (w : ℝ) : 0 < erfcExpSqLogSecondDeriv w := by
  rw [erfcExpSqLogSecondDeriv_def]
  have h1 : 0 < Real.exp (-w ^ 2) := Real.exp_pos _
  have h2 : 0 < TauCeti.Real.erfc w := TauCeti.Real.erfc_pos w
  have h3 : 0 < erfcExpSqAux w := erfcExpSqAux_pos w
  positivity

/-- Strict monotonicity of $Q'(w)$ on $\mathbb{R}$ (`manuscript.tex`, Appendix A, line 657). -/
theorem strictMono_erfcExpSqLogDeriv : StrictMono erfcExpSqLogDeriv :=
  strictMono_of_deriv_pos fun w ↦ by
    rw [deriv_erfcExpSqLogDeriv]
    exact erfcExpSqLogSecondDeriv_pos w

/-- Strict convexity of $Q(w) = \ln(e^{w^2}\mathrm{erfc}(w))$ on $\mathbb{R}$
(`manuscript.tex`, Appendix A, line 620). -/
theorem strictConvexOn_erfcExpSqLog : StrictConvexOn ℝ Set.univ erfcExpSqLog :=
  StrictMono.strictConvexOn_univ_of_deriv continuous_erfcExpSqLog fun a b hab ↦ by
    rw [deriv_erfcExpSqLog, deriv_erfcExpSqLog]
    exact strictMono_erfcExpSqLogDeriv hab

/-- Right asymptotic limit $\lim_{w \to \infty} Q'(w) = 0$ (`manuscript.tex`, Appendix A,
line 661). -/
theorem tendsto_erfcExpSqLogDeriv_atTop :
    Tendsto erfcExpSqLogDeriv atTop (𝓝 0) := by
  have hbound : Tendsto (fun w : ℝ ↦ 2 / w) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine squeeze_zero_norm' ?_ hbound
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with w hw
  have hw0 : 0 < w := zero_lt_one.trans_le hw
  have hpi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
  have herfc_pos : 0 < TauCeti.Real.erfc w := TauCeti.Real.erfc_pos w
  have hlow := TauCeti.Real.erfcAsympSum_even_lt_erfc 1 hw0
  simp only [mul_one, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_succ, Finset.range_zero,
    Finset.sum_empty, zero_add, pow_zero, TauCeti.Real.erfcAsympCoeff_zero, pow_one,
    TauCeti.Real.erfcAsympCoeff_succ] at hlow
  norm_num at hlow
  have hlow' : Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) * (1 - 1 / (2 * w ^ 2)) <
      TauCeti.Real.erfc w := by
    convert hlow using 2; ring
  have hhigh := TauCeti.Real.erfc_lt_erfcAsympSum_odd 0 hw0
  simp only [mul_zero, zero_add, TauCeti.Real.erfcAsympSum_def, Finset.sum_range_one, pow_zero,
    TauCeti.Real.erfcAsympCoeff_zero, div_one, mul_one] at hhigh
  have hprod_low : Real.exp (-w ^ 2) * (1 - 1 / (2 * w ^ 2)) <
      Real.sqrt Real.pi * w * TauCeti.Real.erfc w := by
    have := mul_lt_mul_of_pos_left hlow' (mul_pos hpi_pos hw0)
    refine this.trans_eq' ?_
    field_simp [hpi_pos.ne', hw0.ne']
  have hprod_high : Real.sqrt Real.pi * w * TauCeti.Real.erfc w < Real.exp (-w ^ 2) := by
    have := mul_lt_mul_of_pos_left hhigh (mul_pos hpi_pos hw0)
    refine this.trans_eq ?_
    field_simp [hpi_pos.ne', hw0.ne']
  have herfc_ge : Real.exp (-w ^ 2) / (2 * Real.sqrt Real.pi * w) ≤ TauCeti.Real.erfc w := by
    have hhalf : (1 / 2 : ℝ) ≤ 1 - 1 / (2 * w ^ 2) := by
      have : 1 / (2 * w ^ 2) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
      linarith
    calc
      Real.exp (-w ^ 2) / (2 * Real.sqrt Real.pi * w)
        = Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) * (1 / 2) := by ring
      _ ≤ Real.exp (-w ^ 2) / (Real.sqrt Real.pi * w) * (1 - 1 / (2 * w ^ 2)) :=
          mul_le_mul_of_nonneg_left hhalf (by positivity)
      _ ≤ TauCeti.Real.erfc w := hlow'.le
  have hrewrite : -(2 * Real.exp (-w ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc w)) + 2 * w =
      (2 * (Real.sqrt Real.pi * w * TauCeti.Real.erfc w - Real.exp (-w ^ 2))) /
        (Real.sqrt Real.pi * TauCeti.Real.erfc w) := by
    field_simp [hpi_pos.ne', herfc_pos.ne']
    ring
  rw [erfcExpSqLogDeriv_def, hrewrite, Real.norm_eq_abs, abs_le]
  constructor
  · have hnum : -(Real.exp (-w ^ 2) / w ^ 2) ≤
        2 * (Real.sqrt Real.pi * w * TauCeti.Real.erfc w - Real.exp (-w ^ 2)) := by
      have hsplit_exp : Real.exp (-w ^ 2) * (1 - 1 / (2 * w ^ 2)) =
          Real.exp (-w ^ 2) - Real.exp (-w ^ 2) / (2 * w ^ 2) := by ring
      rw [hsplit_exp] at hprod_low
      have h2half : 2 * (Real.exp (-w ^ 2) / (2 * w ^ 2)) = Real.exp (-w ^ 2) / w ^ 2 := by ring
      linarith
    have hdiv1 : -(2 / w) ≤
        -(Real.exp (-w ^ 2) / w ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc w) := by
      rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (mul_pos hpi_pos herfc_pos) hw0]
      have hmul := mul_le_mul_of_nonneg_left herfc_ge (mul_pos two_pos hpi_pos).le
      have heq : 2 * Real.sqrt Real.pi * (Real.exp (-w ^ 2) / (2 * Real.sqrt Real.pi * w)) =
          Real.exp (-w ^ 2) / w := by field_simp [hpi_pos.ne', hw0.ne']
      calc
        Real.exp (-w ^ 2) / w ^ 2 * w = Real.exp (-w ^ 2) / w := by field_simp [hw0.ne']
        _ = 2 * Real.sqrt Real.pi * (Real.exp (-w ^ 2) / (2 * Real.sqrt Real.pi * w)) := heq.symm
        _ ≤ 2 * Real.sqrt Real.pi * TauCeti.Real.erfc w := hmul
        _ = 2 * (Real.sqrt Real.pi * TauCeti.Real.erfc w) := by ring
    have hdiv2 : -(Real.exp (-w ^ 2) / w ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc w) ≤
        (2 * (Real.sqrt Real.pi * w * TauCeti.Real.erfc w - Real.exp (-w ^ 2))) /
          (Real.sqrt Real.pi * TauCeti.Real.erfc w) :=
      div_le_div_of_nonneg_right hnum (mul_pos hpi_pos herfc_pos).le
    linarith
  · have hneg : 2 * (Real.sqrt Real.pi * w * TauCeti.Real.erfc w - Real.exp (-w ^ 2)) ≤ 0 := by
      linarith
    exact (div_nonpos_of_nonpos_of_nonneg hneg (mul_pos hpi_pos herfc_pos).le).trans (by positivity)

/-- Strict negativity $Q'(w) < 0$ for all $w \in \mathbb{R}$ (`manuscript.tex`, Appendix A,
line 681). -/
theorem erfcExpSqLogDeriv_neg (w : ℝ) : erfcExpSqLogDeriv w < 0 := by
  by_contra hge
  push Not at hge
  have hpos : 0 < erfcExpSqLogDeriv (w + 1) :=
    lt_of_le_of_lt hge (strictMono_erfcExpSqLogDeriv (lt_add_one w))
  have hle : erfcExpSqLogDeriv (w + 1) ≤ 0 := by
    refine ge_of_tendsto tendsto_erfcExpSqLogDeriv_atTop ?_
    filter_upwards [eventually_ge_atTop (w + 1)] with z hz
    exact strictMono_erfcExpSqLogDeriv.monotone hz
  linarith

/-- Left asymptotic limit $\lim_{w \to -\infty} Q'(w) = -\infty$ (`manuscript.tex`, Appendix A,
line 660). -/
theorem tendsto_erfcExpSqLogDeriv_atBot :
    Tendsto erfcExpSqLogDeriv atBot atBot := by
  have h2 : Tendsto (fun w : ℝ ↦ 2 * w) atBot atBot :=
    tendsto_id.const_mul_atBot two_pos
  refine tendsto_atBot_mono (fun w ↦ ?_) h2
  rw [erfcExpSqLogDeriv_def]
  have : 0 < 2 * Real.exp (-w ^ 2) / (Real.sqrt Real.pi * TauCeti.Real.erfc w) := by
    have := TauCeti.Real.erfc_pos w
    positivity
  linarith

/-! ### Continuity, derivatives away from `S_0`, and critical-point equations -/

/-- Continuity of `uniformTimeGBMPDF` on `(0, ∞)` for `s0 > 0` and `sigmaStar > 0`
(`manuscript.tex`, Subsection 2.1, line 272). -/
theorem continuousOn_uniformTimeGBMPDF {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    ContinuousOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ioi 0) := by
  by_cases hm : mutildeStar = 0
  · subst hm
    have heq : Set.EqOn (uniformTimeGBMPDF s0 0 sigmaStar)
        (fun x : ℝ ↦
          (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * x)) *
              Real.exp (-((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2))) -
            (|Real.log (x / s0)| / (sigmaStar ^ 2 * x)) *
              TauCeti.Real.erfc (|Real.log (x / s0)| / (Real.sqrt 2 * sigmaStar))) (Set.Ioi 0) :=
      fun x hx ↦ uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar hx
    refine ContinuousOn.congr (fun x (hx : 0 < x) ↦ ?_) heq
    have hlog : ContinuousAt (fun t : ℝ ↦ Real.log (t / s0)) x :=
      (continuousAt_id.div_const s0).log (div_pos hx hs0).ne'
    have hden1 : ContinuousAt (fun t : ℝ ↦ Real.sqrt (2 * Real.pi) * sigmaStar * t) x :=
      continuousAt_const.mul continuousAt_id
    have hden2 : ContinuousAt (fun t : ℝ ↦ sigmaStar ^ 2 * t) x :=
      continuousAt_const.mul continuousAt_id
    have hterm1 : ContinuousAt (fun t : ℝ ↦
        (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * t)) *
          Real.exp (-((Real.log (t / s0)) ^ 2 / (2 * sigmaStar ^ 2)))) x :=
      ((continuousAt_const (y := (2 : ℝ))).div hden1 (by positivity)).mul
        (Real.continuous_exp.continuousAt.comp (((hlog.pow 2).div_const (2 * sigmaStar ^ 2)).neg))
    have hterm2 : ContinuousAt (fun t : ℝ ↦
        (|Real.log (t / s0)| / (sigmaStar ^ 2 * t)) *
          TauCeti.Real.erfc (|Real.log (t / s0)| / (Real.sqrt 2 * sigmaStar))) x :=
      (hlog.abs.div hden2 (by positivity)).mul
        (TauCeti.Real.continuous_erfc.continuousAt.comp
          (hlog.abs.div_const (Real.sqrt 2 * sigmaStar)))
    exact (hterm1.sub hterm2).continuousWithinAt
  · let p : ℝ := 2 * mutildeStar / sigmaStar ^ 2
    let g : ℝ → ℝ := fun x ↦
      (1 / (2 * mutildeStar * x)) *
        (TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          (x / s0) ^ p *
            TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) +
          (if s0 ≤ x then 0 else 2) * ((x / s0) ^ p - 1))
    have hg_eq : Set.EqOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) g (Set.Ioi 0) := by
      intro x (hx : 0 < x)
      dsimp [g, p]
      rcases lt_trichotomy x s0 with hlt | rfl | hgt
      · rw [uniformTimeGBMPDF_of_lt_s0 hs0 hm sigmaStar hx hlt, ite_eq_right (not_le.mpr hlt)]
        have h1 : (-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar) =
            -((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) := by ring
        have h2 : (-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar) =
            -((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) := by ring
        rw [h1, h2, TauCeti.Real.erfc_neg, TauCeti.Real.erfc_neg]; ring
      · rw [uniformTimeGBMPDF_at_s0 hs0 hm sigmaStar, ite_eq_left le_rfl,
          div_self hs0.ne', Real.log_one, Real.one_rpow, zero_sub, zero_add]
        have hneg : -mutildeStar / (Real.sqrt 2 * sigmaStar) =
            -(mutildeStar / (Real.sqrt 2 * sigmaStar)) := by ring
        rw [hneg, TauCeti.Real.erfc_neg]; field_simp [hm, hs0.ne']; ring
      · rw [uniformTimeGBMPDF_of_gt_s0 hs0 hm sigmaStar hgt, ite_eq_left hgt.le]; ring
    refine ContinuousOn.congr (fun x (hx : 0 < x) ↦ ?_) hg_eq
    have hlog : ContinuousAt (fun t : ℝ ↦ Real.log (t / s0)) x :=
      (continuousAt_id.div_const s0).log (div_pos hx hs0).ne'
    have hrpow : ContinuousAt (fun t : ℝ ↦ (t / s0) ^ p) x :=
      (Real.continuousAt_rpow_const (x / s0) p (Or.inl (div_pos hx hs0).ne')).comp
        (f := fun t : ℝ ↦ t / s0) (continuousAt_id.div_const s0)
    have hden : ContinuousAt (fun t : ℝ ↦ 2 * mutildeStar * t) x :=
      continuousAt_const.mul continuousAt_id
    have hpre : ContinuousAt (fun t : ℝ ↦ 1 / (2 * mutildeStar * t)) x :=
      continuousAt_const.div hden (mul_ne_zero (mul_ne_zero two_ne_zero hm) hx.ne')
    have hbase : ContinuousAt (fun t : ℝ ↦
        (1 / (2 * mutildeStar * t)) *
          (TauCeti.Real.erfc ((Real.log (t / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
            (t / s0) ^ p *
              TauCeti.Real.erfc
                ((Real.log (t / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)))) x :=
      hpre.mul
        ((TauCeti.Real.continuous_erfc.continuousAt.comp
            ((hlog.sub continuousAt_const).div_const _)).sub
          (hrpow.mul (TauCeti.Real.continuous_erfc.continuousAt.comp
            ((hlog.add continuousAt_const).div_const _))))
    have hjump : ContinuousAt (fun t : ℝ ↦
        (1 / (2 * mutildeStar * t)) *
          ((if s0 ≤ t then (0 : ℝ) else 2) * ((t / s0) ^ p - 1))) x := by
      have hsub_cont : ContinuousAt
          (fun t : ℝ ↦ (1 / (2 * mutildeStar * t)) * ((t / s0) ^ p - 1)) x :=
        hpre.mul (hrpow.sub continuousAt_const)
      rcases eq_or_ne x s0 with rfl | hne
      · rw [ContinuousAt, show (1 / (2 * mutildeStar * x)) *
            ((if x ≤ x then (0 : ℝ) else 2) * ((x / x) ^ p - 1)) = 0 by simp]
        have hlim0 : Tendsto
            (fun t : ℝ ↦ 2 * ‖(1 / (2 * mutildeStar * t)) * ((t / x) ^ p - 1)‖) (𝓝 x) (𝓝 0) := by
          have h := (hsub_cont.tendsto.norm).const_mul 2
          simpa [div_self hx.ne'] using h
        refine squeeze_zero_norm (fun t ↦ ?_) hlim0
        have hif : |(if x ≤ t then (0 : ℝ) else 2)| ≤ 2 := by split_ifs <;> norm_num
        rw [Real.norm_eq_abs, show (1 / (2 * mutildeStar * t)) *
            ((if x ≤ t then (0 : ℝ) else 2) * ((t / x) ^ p - 1)) =
            (if x ≤ t then (0 : ℝ) else 2) *
              ((1 / (2 * mutildeStar * t)) * ((t / x) ^ p - 1)) by ring, abs_mul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right hif (abs_nonneg _)
      · have hopen : ∀ᶠ t in 𝓝 x, (if s0 ≤ t then (0 : ℝ) else (2 : ℝ)) =
            (if s0 ≤ x then 0 else 2) := by
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · filter_upwards [eventually_lt_nhds hlt] with t ht; simp [not_le.mpr ht, not_le.mpr hlt]
          · filter_upwards [eventually_gt_nhds hgt] with t ht; simp [ht.le, hgt.le]
        have hcont0 : ContinuousAt (fun t : ℝ ↦ (1 / (2 * mutildeStar * t)) *
            ((if s0 ≤ x then (0 : ℝ) else 2) * ((t / s0) ^ p - 1))) x :=
          hpre.mul (continuousAt_const.mul (hrpow.sub continuousAt_const))
        exact hcont0.congr (hopen.mono fun t ht ↦ by dsimp only; rw [ht])
    have hg_sum : g = fun t : ℝ ↦
        (1 / (2 * mutildeStar * t)) *
          (TauCeti.Real.erfc ((Real.log (t / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
            (t / s0) ^ p *
              TauCeti.Real.erfc ((Real.log (t / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar))) +
        (1 / (2 * mutildeStar * t)) * ((if s0 ≤ t then (0 : ℝ) else 2) * ((t / s0) ^ p - 1)) := by
      ext t; dsimp [g]; ring
    rw [hg_sum]
    exact (hbase.add hjump).continuousWithinAt

private lemma hasDerivAt_log_div_s0 {s0 x : ℝ} (hs0 : 0 < s0) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ Real.log (t / s0)) x⁻¹ x := by
  have hd := ((hasDerivAt_id x).div_const s0).log (div_pos hx hs0).ne'
  refine hd.congr_deriv ?_
  dsimp; field_simp [hs0.ne', hx.ne']

private lemma hasDerivAt_div_s0_rpow {s0 x p : ℝ} (hs0 : 0 < s0) (hx : 0 < x) :
    HasDerivAt (fun t : ℝ ↦ (t / s0) ^ p) (p * (x / s0) ^ (p - 1) * s0⁻¹) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t / s0) s0⁻¹ x := by
    simpa using (hasDerivAt_id x).div_const s0
  exact (Real.hasDerivAt_rpow_const (p := p) (Or.inl (div_pos hx hs0).ne')).comp x h1

/-- Exact derivative of `uniformTimeGBMPDF` for $\tilde{\mu}_\ast = 0$ and `x > s0`. -/
theorem hasDerivAt_uniformTimeGBMPDF_mutildeStar_zero_of_gt_s0 {s0 sigmaStar x : ℝ}
    (hs0 : 0 < s0) (hσ : 0 < sigmaStar) (hx : s0 < x) :
    HasDerivAt (uniformTimeGBMPDF s0 0 sigmaStar)
      ((TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) /
          (Real.sqrt 2 * sigmaStar * x ^ 2)) *
        (erfcExpSqLogDeriv (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) -
          Real.sqrt 2 / sigmaStar)) x := by
  have hx0 : 0 < x := lt_trans hs0 hx
  let f : ℝ → ℝ := fun t ↦
    (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * t)) *
        Real.exp (-((Real.log (t / s0)) ^ 2 / (2 * sigmaStar ^ 2))) -
      (Real.log (t / s0) / (sigmaStar ^ 2 * t)) *
        TauCeti.Real.erfc (Real.log (t / s0) / (Real.sqrt 2 * sigmaStar))
  have hev : uniformTimeGBMPDF s0 0 sigmaStar =ᶠ[𝓝 x] f := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    have ht0 : 0 < t := lt_trans hs0 ht
    have htl : 0 ≤ Real.log (t / s0) := Real.log_nonneg ((one_le_div hs0).mpr ht.le)
    rw [uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar ht0, abs_of_nonneg htl]
  have hlog := hasDerivAt_log_div_s0 hs0 hx0
  have hden1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * Real.pi) * sigmaStar * t)
      (Real.sqrt (2 * Real.pi) * sigmaStar * 1) x :=
    (hasDerivAt_id x).const_mul _
  have hpre1 := ((hasDerivAt_const x (2 : ℝ)).div hden1
    (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hσ.ne') hx0.ne'))
  have hexp1 := ((((hlog.pow 2).div_const (2 * sigmaStar ^ 2)).neg).exp)
  have hden2 : HasDerivAt (fun t : ℝ ↦ sigmaStar ^ 2 * t) (sigmaStar ^ 2 * 1) x :=
    (hasDerivAt_id x).const_mul _
  have hpre2 := hlog.div hden2 (mul_ne_zero (pow_ne_zero 2 hσ.ne') hx0.ne')
  have herfc2 := (TauCeti.Real.hasDerivAt_erfc _).comp x (hlog.div_const (Real.sqrt 2 * sigmaStar))
  have hd : HasDerivAt f _ x := (hpre1.mul hexp1).sub (hpre2.mul herfc2)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [erfcExpSqLogDeriv_def]
  dsimp only [Pi.div_apply, Pi.pow_apply, Pi.neg_apply, Function.comp_apply]
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have hsq_eq : -((Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) ^ 2) =
      -((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2)) := by
    rw [div_pow, mul_pow, hsqrt2]
  rw [hsq_eq, hsqrt2pi]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have herfc_ne : TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) ≠ 0 :=
    (TauCeti.Real.erfc_pos _).ne'
  field_simp [h2, hpi, hσ.ne', hx0.ne', herfc_ne]
  linear_combination
    (Real.log (x / s0) * sigmaStar * Real.sqrt Real.pi *
      TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))) * hsqrt2

/-- Exact derivative of `uniformTimeGBMPDF` for $\tilde{\mu}_\ast = 0$ and `0 < x < s0`. -/
theorem hasDerivAt_uniformTimeGBMPDF_mutildeStar_zero_of_lt_s0 {s0 sigmaStar x : ℝ}
    (hs0 : 0 < s0) (hσ : 0 < sigmaStar) (hx0 : 0 < x) (hxs : x < s0) :
    HasDerivAt (uniformTimeGBMPDF s0 0 sigmaStar)
      ((TauCeti.Real.erfc (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) /
          (Real.sqrt 2 * sigmaStar * x ^ 2)) *
        (erfcExpSqLogDeriv (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) +
          Real.sqrt 2 / sigmaStar)) x := by
  let f : ℝ → ℝ := fun t ↦
    (2 / (Real.sqrt (2 * Real.pi) * sigmaStar * t)) *
        Real.exp (-((Real.log (t / s0)) ^ 2 / (2 * sigmaStar ^ 2))) -
      (-Real.log (t / s0) / (sigmaStar ^ 2 * t)) *
        TauCeti.Real.erfc (-Real.log (t / s0) / (Real.sqrt 2 * sigmaStar))
  have hev : uniformTimeGBMPDF s0 0 sigmaStar =ᶠ[𝓝 x] f := by
    filter_upwards [eventually_gt_nhds hx0, eventually_lt_nhds hxs] with t ht0 hts
    have htl : Real.log (t / s0) < 0 := Real.log_neg (div_pos ht0 hs0) ((div_lt_one hs0).mpr hts)
    rw [uniformTimeGBMPDF_mutildeStar_zero s0 sigmaStar ht0, abs_of_neg htl]
  have hlog := hasDerivAt_log_div_s0 hs0 hx0
  have hlog_neg : HasDerivAt (fun t : ℝ ↦ -Real.log (t / s0)) (-x⁻¹) x := hlog.neg
  have hden1 : HasDerivAt (fun t : ℝ ↦ Real.sqrt (2 * Real.pi) * sigmaStar * t)
      (Real.sqrt (2 * Real.pi) * sigmaStar * 1) x :=
    (hasDerivAt_id x).const_mul _
  have hpre1 := ((hasDerivAt_const x (2 : ℝ)).div hden1
    (mul_ne_zero (mul_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne' hσ.ne') hx0.ne'))
  have hexp1 := ((((hlog.pow 2).div_const (2 * sigmaStar ^ 2)).neg).exp)
  have hden2 : HasDerivAt (fun t : ℝ ↦ sigmaStar ^ 2 * t) (sigmaStar ^ 2 * 1) x :=
    (hasDerivAt_id x).const_mul _
  have hpre2 := hlog_neg.div hden2 (mul_ne_zero (pow_ne_zero 2 hσ.ne') hx0.ne')
  have herfc2 := (TauCeti.Real.hasDerivAt_erfc _).comp x
    (hlog_neg.div_const (Real.sqrt 2 * sigmaStar))
  have hd : HasDerivAt f _ x := (hpre1.mul hexp1).sub (hpre2.mul herfc2)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [erfcExpSqLogDeriv_def]
  simp only [Pi.div_apply, Pi.pow_apply, Pi.neg_apply]
  let w : ℝ := -Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)
  have hw_eq : -Real.log (x / s0) / (Real.sqrt 2 * sigmaStar) = w := rfl
  have hsqrt2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hsqrt2pi : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
    Real.sqrt_mul zero_le_two Real.pi
  have hsq_eq : -(w ^ 2) = -((Real.log (x / s0)) ^ 2 / (2 * sigmaStar ^ 2)) := by
    dsimp [w]; rw [div_pow, mul_pow, hsqrt2]; ring
  rw [hw_eq, hsq_eq, hsqrt2pi]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have herfc_ne : TauCeti.Real.erfc w ≠ 0 := (TauCeti.Real.erfc_pos w).ne'
  field_simp [h2, hpi, hσ.ne', hx0.ne', herfc_ne]
  dsimp [w]
  field_simp [h2, hpi, hσ.ne', hx0.ne']
  linear_combination
    (-Real.log (x / s0) * sigmaStar * Real.sqrt Real.pi *
      TauCeti.Real.erfc (-(Real.log (x / s0) / (sigmaStar * Real.sqrt 2)))) * hsqrt2

/-- Critical-point equivalence for $\tilde{\mu}_\ast = 0$ and `x ≠ s0`
(`manuscript.tex`, Appendix A, Eqs. (14)–(15)). -/
theorem deriv_uniformTimeGBMPDF_mutildeStar_zero_eq_zero_iff {s0 sigmaStar x : ℝ}
    (hs0 : 0 < s0) (hσ : 0 < sigmaStar) (hx0 : 0 < x) (hx_ne : x ≠ s0) :
    deriv (uniformTimeGBMPDF s0 0 sigmaStar) x = 0 ↔
      x < s0 ∧
        erfcExpSqLogDeriv (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) =
          -(Real.sqrt 2 / sigmaStar) := by
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · rw [(hasDerivAt_uniformTimeGBMPDF_mutildeStar_zero_of_lt_s0 hs0 hσ hx0 hlt).deriv,
      mul_eq_zero]
    have hpre : TauCeti.Real.erfc (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) /
        (Real.sqrt 2 * sigmaStar * x ^ 2) ≠ 0 := by
      have := TauCeti.Real.erfc_pos (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))
      positivity
    simp only [hpre, false_or, hlt, true_and, add_eq_zero_iff_eq_neg]
  · rw [(hasDerivAt_uniformTimeGBMPDF_mutildeStar_zero_of_gt_s0 hs0 hσ hgt).deriv,
      mul_eq_zero]
    have hpre : TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) /
        (Real.sqrt 2 * sigmaStar * x ^ 2) ≠ 0 := by
      have := TauCeti.Real.erfc_pos (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))
      positivity
    have hneg : erfcExpSqLogDeriv (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) -
        Real.sqrt 2 / sigmaStar ≠ 0 := by
      have h1 := erfcExpSqLogDeriv_neg (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))
      have h2 : 0 < Real.sqrt 2 / sigmaStar := by positivity
      linarith
    simp [hpre, hneg, not_lt.mpr hgt.le]

private lemma rpow_exp_shift_scaled {s0 x mutildeStar sigmaStar : ℝ}
    (hs0 : 0 < s0) (hx0 : 0 < x) (hσ : 0 < sigmaStar) :
    x * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2 - 1) *
        Real.exp (-((Real.log (x / s0) + mutildeStar) ^ 2 / (Real.sqrt 2 ^ 2 * sigmaStar ^ 2))) =
      s0 * Real.exp
        (-((Real.log (x / s0) - mutildeStar) ^ 2 / (Real.sqrt 2 ^ 2 * sigmaStar ^ 2))) := by
  let p : ℝ := 2 * mutildeStar / sigmaStar ^ 2
  have hpow : (x / s0) ^ p = (x / s0) * (x / s0) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (div_pos hx0 hs0), Real.rpow_one]
  have hbridge : (x / s0) ^ p *
      Real.exp (-((Real.log (x / s0) + mutildeStar) ^ 2 / (Real.sqrt 2 ^ 2 * sigmaStar ^ 2))) =
      Real.exp (-((Real.log (x / s0) - mutildeStar) ^ 2 / (Real.sqrt 2 ^ 2 * sigmaStar ^ 2))) := by
    dsimp [p]
    rw [Real.rpow_def_of_pos (div_pos hx0 hs0), ← Real.exp_add]
    congr 1; rw [Real.sq_sqrt zero_le_two]; field_simp [hσ.ne']; ring
  have hmul := congrArg (s0 * ·) hbridge
  rw [hpow] at hmul
  simpa only [← mul_assoc, mul_div_cancel₀ _ hs0.ne'] using hmul

/-- Exact derivative of `uniformTimeGBMPDF` for $\tilde{\mu}_\ast \ne 0$ and `x > s0`. -/
theorem hasDerivAt_uniformTimeGBMPDF_of_gt_s0 {s0 mutildeStar sigmaStar x : ℝ}
    (hs0 : 0 < s0) (hm : mutildeStar ≠ 0) (hσ : 0 < sigmaStar) (hx : s0 < x) :
    HasDerivAt (uniformTimeGBMPDF s0 mutildeStar sigmaStar)
      ((1 / (2 * mutildeStar * x ^ 2)) *
        ((1 - 2 * mutildeStar / sigmaStar ^ 2) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          TauCeti.Real.erfc
            ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)))) x := by
  have hx0 : 0 < x := lt_trans hs0 hx
  let p : ℝ := 2 * mutildeStar / sigmaStar ^ 2
  let f : ℝ → ℝ := fun t ↦
    (1 / (2 * mutildeStar * t)) *
      (TauCeti.Real.erfc ((Real.log (t / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
        (t / s0) ^ p *
          TauCeti.Real.erfc ((Real.log (t / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)))
  have hev : uniformTimeGBMPDF s0 mutildeStar sigmaStar =ᶠ[𝓝 x] f := by
    filter_upwards [eventually_gt_nhds hx] with t ht
    exact uniformTimeGBMPDF_of_gt_s0 hs0 hm sigmaStar ht
  have hlog := hasDerivAt_log_div_s0 hs0 hx0
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * mutildeStar * t) (2 * mutildeStar * 1) x :=
    (hasDerivAt_id x).const_mul _
  have hpre := (hasDerivAt_const x (1 : ℝ)).div hden
    (mul_ne_zero (mul_ne_zero two_ne_zero hm) hx0.ne')
  have herfc_m := (TauCeti.Real.hasDerivAt_erfc _).comp x
    ((hlog.sub_const mutildeStar).div_const (Real.sqrt 2 * sigmaStar))
  have herfc_p := (TauCeti.Real.hasDerivAt_erfc _).comp x
    ((hlog.add_const mutildeStar).div_const (Real.sqrt 2 * sigmaStar))
  have hd : HasDerivAt f _ x :=
    hpre.mul (herfc_m.sub ((hasDerivAt_div_s0_rpow hs0 hx0).mul herfc_p))
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  dsimp only [Pi.div_apply, Function.comp_apply]
  have hpow_rel : (x / s0) ^ p = (x / s0) * (x / s0) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (div_pos hx0 hs0), Real.rpow_one]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp_scaled := rpow_exp_shift_scaled (mutildeStar := mutildeStar) hs0 hx0 hσ
  rw [hpow_rel]
  field_simp [hm, hσ.ne', hx0.ne', hs0.ne', h2, hpi]
  have hss : sigmaStar ^ 2 * sigmaStar⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hσ.ne', one_pow]
  linear_combination (2 * sigmaStar) * hexp_scaled -
    (2 * x * Real.sqrt 2 * (x / s0) ^ (p - 1) *
      TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) *
      Real.sqrt Real.pi * mutildeStar) * hss

/-- Exact derivative of `uniformTimeGBMPDF` for $\tilde{\mu}_\ast \ne 0$ and `0 < x < s0`. -/
theorem hasDerivAt_uniformTimeGBMPDF_of_lt_s0 {s0 mutildeStar sigmaStar x : ℝ}
    (hs0 : 0 < s0) (hm : mutildeStar ≠ 0) (hσ : 0 < sigmaStar) (hx0 : 0 < x) (hxs : x < s0) :
    HasDerivAt (uniformTimeGBMPDF s0 mutildeStar sigmaStar)
      ((1 / (2 * mutildeStar * x ^ 2)) *
        (TauCeti.Real.erfc ((-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
          (1 - 2 * mutildeStar / sigmaStar ^ 2) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc
              ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)))) x := by
  let p : ℝ := 2 * mutildeStar / sigmaStar ^ 2
  let f : ℝ → ℝ := fun t ↦
    (1 / (2 * mutildeStar * t)) *
      ((t / s0) ^ p *
          TauCeti.Real.erfc ((-Real.log (t / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
        TauCeti.Real.erfc ((-Real.log (t / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)))
  have hev : uniformTimeGBMPDF s0 mutildeStar sigmaStar =ᶠ[𝓝 x] f := by
    filter_upwards [eventually_gt_nhds hx0, eventually_lt_nhds hxs] with t ht0 hts
    exact uniformTimeGBMPDF_of_lt_s0 hs0 hm sigmaStar ht0 hts
  have hlog := hasDerivAt_log_div_s0 hs0 hx0
  have hlog_neg : HasDerivAt (fun t : ℝ ↦ -Real.log (t / s0)) (-x⁻¹) x := hlog.neg
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * mutildeStar * t) (2 * mutildeStar * 1) x :=
    (hasDerivAt_id x).const_mul _
  have hpre := (hasDerivAt_const x (1 : ℝ)).div hden
    (mul_ne_zero (mul_ne_zero two_ne_zero hm) hx0.ne')
  have herfc_m := (TauCeti.Real.hasDerivAt_erfc _).comp x
    ((hlog_neg.sub_const mutildeStar).div_const (Real.sqrt 2 * sigmaStar))
  have herfc_p := (TauCeti.Real.hasDerivAt_erfc _).comp x
    ((hlog_neg.add_const mutildeStar).div_const (Real.sqrt 2 * sigmaStar))
  have hd : HasDerivAt f _ x :=
    hpre.mul (((hasDerivAt_div_s0_rpow hs0 hx0).mul herfc_m).sub herfc_p)
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.div_apply, Function.comp_apply]
  have hpow_rel : (x / s0) ^ p = (x / s0) * (x / s0) ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (div_pos hx0 hs0), Real.rpow_one]
  have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hexp_scaled : x * (x / s0) ^ (p - 1) *
      Real.exp (-((-Real.log (x / s0) - mutildeStar) ^ 2 / (Real.sqrt 2 ^ 2 * sigmaStar ^ 2))) =
      s0 * Real.exp
        (-((-Real.log (x / s0) + mutildeStar) ^ 2 / (Real.sqrt 2 ^ 2 * sigmaStar ^ 2))) := by
    rw [show (-Real.log (x / s0) - mutildeStar) ^ 2 = (Real.log (x / s0) + mutildeStar) ^ 2 by ring,
      show (-Real.log (x / s0) + mutildeStar) ^ 2 = (Real.log (x / s0) - mutildeStar) ^ 2 by ring]
    exact rpow_exp_shift_scaled (mutildeStar := mutildeStar) hs0 hx0 hσ
  rw [hpow_rel]
  field_simp [hm, hσ.ne', hx0.ne', hs0.ne', h2, hpi]
  have hss : sigmaStar ^ 2 * sigmaStar⁻¹ ^ 2 = 1 := by
    rw [← mul_pow, mul_inv_cancel₀ hσ.ne', one_pow]
  linear_combination (2 * sigmaStar) * hexp_scaled +
    (2 * x * Real.sqrt 2 * (x / s0) ^ (p - 1) *
      TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) *
      Real.sqrt Real.pi * mutildeStar) * hss

private lemma erfcExpSqLog_sub_symm (w a : ℝ) :
    erfcExpSqLog (w + a) - erfcExpSqLog (w - a) =
      4 * w * a + Real.log (TauCeti.Real.erfc (w + a) / TauCeti.Real.erfc (w - a)) := by
  rw [erfcExpSqLog_eq_sq_add_log_erfc, erfcExpSqLog_eq_sq_add_log_erfc,
    Real.log_div (TauCeti.Real.erfc_pos _).ne' (TauCeti.Real.erfc_pos _).ne']
  ring

private lemma erfcExpSqLog_sub_sign_of_ne_zero (w : ℝ) {a : ℝ} (ha : a ≠ 0) :
    (0 < a → erfcExpSqLog (w + a) - erfcExpSqLog (w - a) < 0) ∧
      (a < 0 → 0 < erfcExpSqLog (w + a) - erfcExpSqLog (w - a)) := by
  constructor
  · intro ha_pos
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope erfcExpSqLog erfcExpSqLogDeriv
      (by linarith : w - a < w + a) continuous_erfcExpSqLog.continuousOn
      (fun u _ ↦ hasDerivAt_erfcExpSqLog u)
    have hdiff : w + a - (w - a) = 2 * a := by ring
    rw [hdiff, eq_div_iff (mul_ne_zero two_ne_zero ha)] at hc
    have hneg := erfcExpSqLogDeriv_neg c
    nlinarith
  · intro ha_neg
    obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope erfcExpSqLog erfcExpSqLogDeriv
      (by linarith : w + a < w - a) continuous_erfcExpSqLog.continuousOn
      (fun u _ ↦ hasDerivAt_erfcExpSqLog u)
    have hdiff : w - a - (w + a) = -2 * a := by ring
    rw [hdiff, eq_div_iff (mul_ne_zero (by norm_num) ha)] at hc
    have hneg := erfcExpSqLogDeriv_neg c
    nlinarith

private lemma four_mul_w_mul_a_eq_log_rpow {s0 x mutildeStar sigmaStar : ℝ}
    (hs0 : 0 < s0) (hx0 : 0 < x) (hσ : 0 < sigmaStar) :
    4 * (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) *
        (mutildeStar / (Real.sqrt 2 * sigmaStar)) =
      Real.log ((x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2)) := by
  rw [Real.log_rpow (div_pos hx0 hs0)]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  field_simp [hσ.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
  rw [h2]
  ring

private lemma gt_s0_erfc_combo_sign {s0 mutildeStar sigmaStar x : ℝ}
    (hs0 : 0 < s0) (hm : mutildeStar ≠ 0) (hσ : 0 < sigmaStar) (hx0 : 0 < x) :
    (mutildeStar < 0 →
      0 < (1 - 2 * mutildeStar / sigmaStar ^ 2) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
        TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar))) ∧
    (0 < mutildeStar →
      (1 - 2 * mutildeStar / sigmaStar ^ 2) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
        TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) < 0) := by
  let w : ℝ := Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)
  let a : ℝ := mutildeStar / (Real.sqrt 2 * sigmaStar)
  have hwa_p : w + a = (Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar) := by
    dsimp [w, a]; ring
  have hwa_m : w - a = (Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar) := by
    dsimp [w, a]; ring
  have hratio : (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
      TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) /
      TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) =
      Real.exp (erfcExpSqLog (w + a) - erfcExpSqLog (w - a)) := by
    rw [erfcExpSqLog_sub_symm, four_mul_w_mul_a_eq_log_rpow hs0 hx0 hσ, hwa_p, hwa_m,
      Real.exp_add, Real.exp_log (Real.rpow_pos_of_pos (div_pos hx0 hs0) _),
      Real.exp_log (div_pos (TauCeti.Real.erfc_pos _) (TauCeti.Real.erfc_pos _))]
    ring
  have ha_ne : a ≠ 0 := div_ne_zero hm (mul_ne_zero (Real.sqrt_pos.mpr zero_lt_two).ne' hσ.ne')
  have herfc_m_pos : 0 < TauCeti.Real.erfc ((Real.log (x / s0) - mutildeStar) /
      (Real.sqrt 2 * sigmaStar)) := TauCeti.Real.erfc_pos _
  have hprod_pos : 0 < (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
      TauCeti.Real.erfc ((Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) :=
    mul_pos (Real.rpow_pos_of_pos (div_pos hx0 hs0) _) (TauCeti.Real.erfc_pos _)
  constructor
  · intro hm_neg
    have ha_neg : a < 0 := div_neg_of_neg_of_pos hm_neg (by positivity)
    have hexp_gt : 1 < Real.exp (erfcExpSqLog (w + a) - erfcExpSqLog (w - a)) :=
      Real.one_lt_exp_iff.mpr ((erfcExpSqLog_sub_sign_of_ne_zero w ha_ne).2 ha_neg)
    rw [← hratio, one_lt_div herfc_m_pos] at hexp_gt
    have hc_gt : 1 < 1 - 2 * mutildeStar / sigmaStar ^ 2 := by
      have : 2 * mutildeStar / sigmaStar ^ 2 < 0 :=
        div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hσ)
      linarith
    nlinarith
  · intro hm_pos
    have ha_pos : 0 < a := div_pos hm_pos (by positivity)
    have hexp_lt : Real.exp (erfcExpSqLog (w + a) - erfcExpSqLog (w - a)) < 1 :=
      Real.exp_lt_one_iff.mpr ((erfcExpSqLog_sub_sign_of_ne_zero w ha_ne).1 ha_pos)
    rw [← hratio, div_lt_one herfc_m_pos] at hexp_lt
    have hc_lt : 1 - 2 * mutildeStar / sigmaStar ^ 2 < 1 := by
      have : 0 < 2 * mutildeStar / sigmaStar ^ 2 := div_pos (by linarith) (sq_pos_of_pos hσ)
      linarith
    nlinarith

/-- Critical-point equation `f_uni'(x) = 0` for $\tilde{\mu}_\ast \ne 0$ and `x ≠ s0`
(`manuscript.tex`, Appendix A, Eq. (17)). -/
theorem deriv_uniformTimeGBMPDF_eq_zero_iff {s0 mutildeStar sigmaStar x : ℝ}
    (hs0 : 0 < s0) (hm : mutildeStar ≠ 0) (hσ : 0 < sigmaStar) (hx0 : 0 < x) (hx_ne : x ≠ s0) :
    deriv (uniformTimeGBMPDF s0 mutildeStar sigmaStar) x = 0 ↔
      x < s0 ∧
        TauCeti.Real.erfc ((-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) =
          (1 - 2 * mutildeStar / sigmaStar ^ 2) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
            TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) := by
  rcases lt_or_gt_of_ne hx_ne with hlt | hgt
  · rw [(hasDerivAt_uniformTimeGBMPDF_of_lt_s0 hs0 hm hσ hx0 hlt).deriv, mul_eq_zero]
    have hpre : 1 / (2 * mutildeStar * x ^ 2) ≠ 0 :=
      div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm) (pow_ne_zero 2 hx0.ne'))
    simp only [hpre, false_or, hlt, true_and, sub_eq_zero]
  · rw [(hasDerivAt_uniformTimeGBMPDF_of_gt_s0 hs0 hm hσ hgt).deriv, mul_eq_zero]
    have hpre : 1 / (2 * mutildeStar * x ^ 2) ≠ 0 :=
      div_ne_zero one_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero hm) (pow_ne_zero 2 hx0.ne'))
    simp only [hpre, false_or, not_lt.mpr hgt.le, false_and, iff_false]
    intro heq
    rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
    · have := (gt_s0_erfc_combo_sign hs0 hm hσ hx0).1 hm_neg; linarith
    · have := (gt_s0_erfc_combo_sign hs0 hm hσ hx0).2 hm_pos; linarith

/-- Logarithmic reformulation of the critical-point equation in terms of $Q(w + a) - Q(w - a) =
\ln(1 - 2\tilde{\mu}_\ast / \sigma_\ast^2)$ (`manuscript.tex`, Appendix A, Eq. (18)). -/
theorem deriv_uniformTimeGBMPDF_eq_zero_iff_Q_eq {s0 mutildeStar sigmaStar x : ℝ}
    (hs0 : 0 < s0) (hm : mutildeStar ≠ 0) (hσ : 0 < sigmaStar) (hx0 : 0 < x) (hx_ne : x ≠ s0) :
    deriv (uniformTimeGBMPDF s0 mutildeStar sigmaStar) x = 0 ↔
      x < s0 ∧ 0 < 1 - 2 * mutildeStar / sigmaStar ^ 2 ∧
        erfcExpSqLog (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar) +
            mutildeStar / (Real.sqrt 2 * sigmaStar)) -
          erfcExpSqLog (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar) -
            mutildeStar / (Real.sqrt 2 * sigmaStar)) =
          Real.log (1 - 2 * mutildeStar / sigmaStar ^ 2) := by
  rw [deriv_uniformTimeGBMPDF_eq_zero_iff hs0 hm hσ hx0 hx_ne]
  let w : ℝ := -Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)
  let a : ℝ := mutildeStar / (Real.sqrt 2 * sigmaStar)
  have hwa_p : w + a = (-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar) := by
    dsimp [w, a]; ring
  have hwa_m : w - a = (-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar) := by
    dsimp [w, a]; ring
  have h4wa : -(4 * w * a) = Real.log ((x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2)) := by
    have h0 := four_mul_w_mul_a_eq_log_rpow (mutildeStar := mutildeStar) hs0 hx0 hσ
    dsimp [w, a]; linarith [show -(4 * (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) *
      (mutildeStar / (Real.sqrt 2 * sigmaStar))) = 4 * (Real.log (x / s0) /
      (Real.sqrt 2 * sigmaStar)) * (mutildeStar / (Real.sqrt 2 * sigmaStar)) by ring]
  have herfc_p_pos := TauCeti.Real.erfc_pos
    ((-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar))
  have herfc_m_pos := TauCeti.Real.erfc_pos
    ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar))
  have hrpow_pos : 0 < (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) :=
    Real.rpow_pos_of_pos (div_pos hx0 hs0) _
  constructor
  · rintro ⟨hlt, heq⟩
    have hc_pos : 0 < 1 - 2 * mutildeStar / sigmaStar ^ 2 := by
      by_contra hc_le; push Not at hc_le
      have : (1 - 2 * mutildeStar / sigmaStar ^ 2) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg hc_le hrpow_pos.le)
          herfc_m_pos.le
      linarith
    refine ⟨hlt, hc_pos, ?_⟩
    have hlog := congrArg Real.log heq
    rw [Real.log_mul (mul_ne_zero hc_pos.ne' hrpow_pos.ne') herfc_m_pos.ne',
      Real.log_mul hc_pos.ne' hrpow_pos.ne', ← h4wa, ← hwa_p, ← hwa_m] at hlog
    rw [erfcExpSqLog_sub_symm, Real.log_div (TauCeti.Real.erfc_pos _).ne'
      (TauCeti.Real.erfc_pos _).ne']
    linarith
  · rintro ⟨hlt, hc_pos, hQ⟩
    refine ⟨hlt, ?_⟩
    rw [erfcExpSqLog_sub_symm, Real.log_div (TauCeti.Real.erfc_pos _).ne'
      (TauCeti.Real.erfc_pos _).ne', hwa_p, hwa_m] at hQ
    have hlog_eq : Real.log (TauCeti.Real.erfc ((-Real.log (x / s0) + mutildeStar) /
        (Real.sqrt 2 * sigmaStar))) = Real.log ((1 - 2 * mutildeStar / sigmaStar ^ 2) *
          (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar))) := by
      rw [Real.log_mul (mul_ne_zero hc_pos.ne' hrpow_pos.ne') herfc_m_pos.ne',
        Real.log_mul hc_pos.ne' hrpow_pos.ne', ← h4wa]
      linarith
    exact Real.log_injOn_pos herfc_p_pos (mul_pos (mul_pos hc_pos hrpow_pos) herfc_m_pos) hlog_eq

/-! ### Global unimodality and unique peak position theorem -/

private lemma deriv_uniformTimeGBMPDF_neg_of_gt_s0 {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar x : ℝ} (hσ : 0 < sigmaStar) (hx : s0 < x) :
    deriv (uniformTimeGBMPDF s0 mutildeStar sigmaStar) x < 0 := by
  have hx0 : 0 < x := lt_trans hs0 hx
  by_cases hm : mutildeStar = 0
  · subst hm
    rw [(hasDerivAt_uniformTimeGBMPDF_mutildeStar_zero_of_gt_s0 hs0 hσ hx).deriv]
    have hpre : 0 < TauCeti.Real.erfc (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) /
        (Real.sqrt 2 * sigmaStar * x ^ 2) := by
      have := TauCeti.Real.erfc_pos (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)); positivity
    have h1 := erfcExpSqLogDeriv_neg (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))
    have h2 : 0 < Real.sqrt 2 / sigmaStar := by positivity
    exact mul_neg_of_pos_of_neg hpre (by linarith)
  · rw [(hasDerivAt_uniformTimeGBMPDF_of_gt_s0 hs0 hm hσ hx).deriv]
    rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
    · have hpre_neg : 1 / (2 * mutildeStar * x ^ 2) < 0 :=
        div_neg_of_pos_of_neg one_pos (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hx0))
      exact mul_neg_of_neg_of_pos hpre_neg ((gt_s0_erfc_combo_sign hs0 hm hσ hx0).1 hm_neg)
    · have hpre_pos : 0 < 1 / (2 * mutildeStar * x ^ 2) := by positivity
      exact mul_neg_of_pos_of_neg hpre_pos ((gt_s0_erfc_combo_sign hs0 hm hσ hx0).2 hm_pos)

private lemma strictAntiOn_uniformTimeGBMPDF_Ici_s0 {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    StrictAntiOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ici s0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici s0)
    ((continuousOn_uniformTimeGBMPDF hs0 mutildeStar hσ).mono (Set.Ici_subset_Ioi.mpr hs0))
    fun x hx ↦ ?_
  rw [interior_Ici] at hx
  exact deriv_uniformTimeGBMPDF_neg_of_gt_s0 hs0 mutildeStar hσ hx

private lemma tendsto_erfcExpSqLog_shift_diff_atTop (a : ℝ) :
    Tendsto (fun w : ℝ ↦ erfcExpSqLog (w + a) - erfcExpSqLog (w - a)) atTop (𝓝 0) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · have hbound : Tendsto (fun w : ℝ ↦ |2 * a| * (-erfcExpSqLogDeriv (w - |a|))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun w : ℝ ↦ erfcExpSqLogDeriv (w - |a|)) atTop (𝓝 0) :=
        tendsto_erfcExpSqLogDeriv_atTop.comp (tendsto_id.atTop_add tendsto_const_nhds)
      simpa using (h1.neg.const_mul |2 * a|)
    have hmvt : ∀ u v : ℝ, u < v → ∃ c ∈ Set.Icc u v,
        erfcExpSqLog v - erfcExpSqLog u = erfcExpSqLogDeriv c * (v - u) := by
      intro u v huv
      obtain ⟨c, hc_mem, hc⟩ := exists_hasDerivAt_eq_slope erfcExpSqLog erfcExpSqLogDeriv
        huv continuous_erfcExpSqLog.continuousOn (fun z _ ↦ hasDerivAt_erfcExpSqLog z)
      rw [eq_div_iff (sub_ne_zero.mpr huv.ne')] at hc
      exact ⟨c, Set.Ioo_subset_Icc_self hc_mem, hc.symm⟩
    refine squeeze_zero_norm' ?_ hbound
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with w _
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · obtain ⟨c, hc_mem, hc⟩ := hmvt (w + a) (w - a) (by linarith)
      have hval : erfcExpSqLog (w + a) - erfcExpSqLog (w - a) = (2 * a) * erfcExpSqLogDeriv c := by
        linarith [show w - a - (w + a) = -(2 * a) by ring]
      have hderiv_neg := erfcExpSqLogDeriv_neg c
      have hmono := strictMono_erfcExpSqLogDeriv.monotone
        (show w - |a| ≤ c by rw [abs_of_neg ha_neg]; linarith [hc_mem.1])
      rw [Real.norm_eq_abs, hval, abs_mul, abs_of_neg hderiv_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
    · obtain ⟨c, hc_mem, hc⟩ := hmvt (w - a) (w + a) (by linarith)
      have hval : erfcExpSqLog (w + a) - erfcExpSqLog (w - a) = (2 * a) * erfcExpSqLogDeriv c := by
        linarith [show w + a - (w - a) = 2 * a by ring]
      have hderiv_neg := erfcExpSqLogDeriv_neg c
      have hmono := strictMono_erfcExpSqLogDeriv.monotone
        (show w - |a| ≤ c by rw [abs_of_pos ha_pos]; linarith [hc_mem.1])
      rw [Real.norm_eq_abs, hval, abs_mul, abs_of_neg hderiv_neg]
      exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

private def isUniqueModeProp (s0 mutildeStar sigmaStar x_mode : ℝ) : Prop :=
  x_mode ∈ Set.Ioi (0 : ℝ) ∧
    (∀ x ∈ Set.Ioi (0 : ℝ),
      uniformTimeGBMPDF s0 mutildeStar sigmaStar x ≤
        uniformTimeGBMPDF s0 mutildeStar sigmaStar x_mode) ∧
    x_mode ≤ s0 ∧
    (x_mode = s0 ↔ 0 ≤ uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar) ∧
    (x_mode < s0 ↔ uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar < 0) ∧
    StrictMonoOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ioc 0 x_mode) ∧
    StrictAntiOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ici x_mode)

private lemma existsUnique_mode_of_branches {s0 x_mode : ℝ} (mutildeStar sigmaStar : ℝ)
    (hx_pos : 0 < x_mode) (hx_le : x_mode ≤ s0)
    (h_left : x_mode = s0 ↔ 0 ≤ uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar)
    (h_strict_lt : x_mode < s0 ↔ uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar < 0)
    (h_mono : StrictMonoOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ioc 0 x_mode))
    (h_anti : StrictAntiOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ici x_mode)) :
    ∃! xm, isUniqueModeProp s0 mutildeStar sigmaStar xm := by
  have hmax : ∀ x ∈ Set.Ioi (0 : ℝ),
      uniformTimeGBMPDF s0 mutildeStar sigmaStar x ≤
        uniformTimeGBMPDF s0 mutildeStar sigmaStar x_mode := by
    intro x (hx : 0 < x)
    rcases le_or_gt x x_mode with hle | hgt
    · exact h_mono.monotoneOn ⟨hx, hle⟩ ⟨hx_pos, le_rfl⟩ hle
    · exact h_anti.antitoneOn le_rfl hgt.le hgt.le
  refine ⟨x_mode, ⟨hx_pos, hmax, hx_le, h_left, h_strict_lt, h_mono, h_anti⟩, ?_⟩
  rintro y ⟨hy_pos, hy_max, _, _, _, _, _⟩
  rcases lt_trichotomy y x_mode with hlt | rfl | hgt
  · have h1 := h_mono ⟨hy_pos, hlt.le⟩ ⟨hx_pos, le_rfl⟩ hlt
    have h2 := hy_max x_mode hx_pos; linarith
  · rfl
  · have h1 := h_anti le_rfl hgt.le hgt
    have h2 := hy_max x_mode hx_pos; linarith

private lemma existsUnique_mode_of_interior_w {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar w_mode : ℝ} (hσ : 0 < sigmaStar) (hw_pos : 0 < w_mode)
    (hcond : uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar < 0)
    (h_pos_deriv : ∀ x : ℝ, 0 < x →
      w_mode < -Real.log (x / s0) / (Real.sqrt 2 * sigmaStar) →
      0 < deriv (uniformTimeGBMPDF s0 mutildeStar sigmaStar) x)
    (h_neg_deriv : ∀ x : ℝ, 0 < x → x < s0 →
      -Real.log (x / s0) / (Real.sqrt 2 * sigmaStar) < w_mode →
      deriv (uniformTimeGBMPDF s0 mutildeStar sigmaStar) x < 0) :
    ∃! xm, isUniqueModeProp s0 mutildeStar sigmaStar xm := by
  let x_mode : ℝ := s0 * Real.exp (-Real.sqrt 2 * sigmaStar * w_mode)
  have hx_pos : 0 < x_mode := mul_pos hs0 (Real.exp_pos _)
  have hx_lt : x_mode < s0 := by
    have hneg_arg : -Real.sqrt 2 * sigmaStar * w_mode < 0 := by
      have : 0 < Real.sqrt 2 * sigmaStar * w_mode := by positivity
      linarith
    have := Real.exp_lt_one_iff.mpr hneg_arg
    nlinarith
  have hx_w : -Real.log (x_mode / s0) / (Real.sqrt 2 * sigmaStar) = w_mode := by
    dsimp [x_mode]
    rw [mul_div_cancel_left₀ _ hs0.ne', Real.log_exp]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', hσ.ne']
  have hmono : StrictMonoOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ioc 0 x_mode) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc 0 x_mode)
      ((continuousOn_uniformTimeGBMPDF hs0 mutildeStar hσ).mono Set.Ioc_subset_Ioi_self)
      fun x hx ↦ ?_
    rw [interior_Ioc] at hx
    have hw_gt : w_mode < -Real.log (x / s0) / (Real.sqrt 2 * sigmaStar) := by
      rw [← hx_w]
      exact div_lt_div_of_pos_right (neg_lt_neg
        (Real.log_lt_log (div_pos hx.1 hs0) (div_lt_div_of_pos_right hx.2 hs0))) (by positivity)
    exact h_pos_deriv x hx.1 hw_gt
  have hanti_mid :
      StrictAntiOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Icc x_mode s0) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x_mode s0)
      ((continuousOn_uniformTimeGBMPDF hs0 mutildeStar hσ).mono fun x hx ↦
        lt_of_lt_of_le hx_pos hx.1) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hw_lt : -Real.log (x / s0) / (Real.sqrt 2 * sigmaStar) < w_mode := by
      rw [← hx_w]
      exact div_lt_div_of_pos_right (neg_lt_neg
        (Real.log_lt_log (div_pos hx_pos hs0) (div_lt_div_of_pos_right hx.1 hs0))) (by positivity)
    exact h_neg_deriv x (lt_trans hx_pos hx.1) hx.2 hw_lt
  have hanti : StrictAntiOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ici x_mode) := by
    intro x hx y hy hxy
    rcases le_or_gt y s0 with hys | hys
    · exact hanti_mid ⟨hx, hxy.le.trans hys⟩ ⟨hy, hys⟩ hxy
    · rcases le_or_gt x s0 with hxs | hxs
      · rcases eq_or_lt_of_le hxs with rfl | hx_lt_s0
        · exact strictAntiOn_uniformTimeGBMPDF_Ici_s0 hs0 mutildeStar hσ le_rfl hys.le hys
        · exact lt_trans
            (strictAntiOn_uniformTimeGBMPDF_Ici_s0 hs0 mutildeStar hσ le_rfl hys.le hys)
            (hanti_mid ⟨hx, hx_lt_s0.le⟩ ⟨hx_lt.le, le_rfl⟩ hx_lt_s0)
      · exact strictAntiOn_uniformTimeGBMPDF_Ici_s0 hs0 mutildeStar hσ hxs.le hys.le hxy
  exact existsUnique_mode_of_branches mutildeStar sigmaStar hx_pos hx_lt.le
    (by simp [hx_lt.ne, not_le.mpr hcond]) (by simp [hx_lt, hcond]) hmono hanti

private lemma existsUnique_mode_of_strictMono_indicator {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar F_inf : ℝ} (hσ : 0 < sigmaStar) (hF_inf : 0 < F_inf)
    {F : ℝ → ℝ} (hF_cont : Continuous F) (hF_mono : StrictMono F)
    (hF_lim : Tendsto F atTop (𝓝 F_inf))
    (hF_left : 0 ≤ uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar ↔ 0 ≤ F 0)
    (hF_deriv : ∀ x : ℝ, 0 < x → x < s0 →
      (0 < deriv (uniformTimeGBMPDF s0 mutildeStar sigmaStar) x ↔
        0 < F (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))) ∧
      (deriv (uniformTimeGBMPDF s0 mutildeStar sigmaStar) x < 0 ↔
        F (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) < 0)) :
    ∃! x_mode, isUniqueModeProp s0 mutildeStar sigmaStar x_mode := by
  by_cases hcond : 0 ≤ uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar
  · have hF0 : 0 ≤ F 0 := hF_left.mp hcond
    have hmono : StrictMonoOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ioc 0 s0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 s0)
        ((continuousOn_uniformTimeGBMPDF hs0 mutildeStar hσ).mono Set.Ioc_subset_Ioi_self)
        fun x hx ↦ ?_
      rw [interior_Ioc] at hx
      have hw_pos : 0 < -Real.log (x / s0) / (Real.sqrt 2 * sigmaStar) :=
        div_pos (neg_pos.mpr (Real.log_neg (div_pos hx.1 hs0) ((div_lt_one hs0).mpr hx.2)))
          (by positivity)
      exact (hF_deriv x hx.1 hx.2).1.mpr (lt_of_le_of_lt hF0 (hF_mono hw_pos))
    exact existsUnique_mode_of_branches mutildeStar sigmaStar hs0 le_rfl
      (by simp [hcond]) (by simp [not_lt.mpr hcond])
      hmono (strictAntiOn_uniformTimeGBMPDF_Ici_s0 hs0 mutildeStar hσ)
  · push Not at hcond
    have hF0 : F 0 < 0 := lt_of_not_ge fun hge ↦ not_le.mpr hcond (hF_left.mpr hge)
    obtain ⟨B, hB⟩ := Eventually.exists_forall_of_atTop
      (Metric.tendsto_nhds.mp hF_lim (F_inf / 2) (half_pos hF_inf))
    let b : ℝ := max 1 B
    have hFb : 0 ≤ F b := by
      have h1 := hB b (le_max_right 1 B); rw [Real.dist_eq] at h1; linarith [(abs_lt.mp h1).1]
    obtain ⟨w_mode, hw_mem, hw_eq⟩ := intermediate_value_Icc (by positivity : (0 : ℝ) ≤ b)
      hF_cont.continuousOn ⟨hF0.le, hFb⟩
    have hw_pos : 0 < w_mode := by
      rcases eq_or_lt_of_le hw_mem.1 with rfl | hgt
      · linarith
      · exact hgt
    refine existsUnique_mode_of_interior_w hs0 mutildeStar hσ hw_pos hcond ?_ ?_
    · intro x hx0 hw_gt
      have hxs : x < s0 := by
        by_contra hge; push Not at hge
        have : -Real.log (x / s0) / (Real.sqrt 2 * sigmaStar) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (Real.log_nonneg ((one_le_div hs0).mpr hge))) (by positivity)
        linarith
      exact (hF_deriv x hx0 hxs).1.mpr (hw_eq ▸ hF_mono hw_gt)
    · intro x hx0 hxs hw_lt
      exact (hF_deriv x hx0 hxs).2.mpr (hw_eq ▸ hF_mono hw_lt)

private lemma existsUnique_mode_mutildeStar_zero {s0 sigmaStar : ℝ} (hs0 : 0 < s0)
    (hσ : 0 < sigmaStar) :
    ∃! x_mode, isUniqueModeProp s0 0 sigmaStar x_mode := by
  have hleft_eq : uniformTimeGBMLeftDerivAtS0 s0 0 sigmaStar =
      (1 / (Real.sqrt 2 * sigmaStar * s0 ^ 2)) *
        (erfcExpSqLogDeriv 0 + Real.sqrt 2 / sigmaStar) := by
    rw [uniformTimeGBMLeftDerivAtS0_def, erfcExpSqLogDeriv_def]
    simp only [↓reduceIte, TauCeti.Real.erfc_zero, mul_one, mul_zero, add_zero]
    have hsqrt : Real.sqrt (2 * Real.pi) = Real.sqrt 2 * Real.sqrt Real.pi :=
      Real.sqrt_mul zero_le_two Real.pi
    rw [hsqrt, zero_pow two_ne_zero, neg_zero, Real.exp_zero]
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne',
      hσ.ne', hs0.ne']
    ring
  have hpre0 : 0 < 1 / (Real.sqrt 2 * sigmaStar * s0 ^ 2) := by positivity
  refine existsUnique_mode_of_strictMono_indicator
    (F := fun w : ℝ ↦ erfcExpSqLogDeriv w + Real.sqrt 2 / sigmaStar)
    hs0 0 hσ (by positivity)
    (continuous_erfcExpSqLogDeriv.add continuous_const)
    (strictMono_erfcExpSqLogDeriv.add_const _)
    (tendsto_erfcExpSqLogDeriv_atTop.add_const (Real.sqrt 2 / sigmaStar))
    (by rw [hleft_eq]; exact mul_nonneg_iff_of_pos_left hpre0) ?_
  intro x hx0 hxs
  rw [(hasDerivAt_uniformTimeGBMPDF_mutildeStar_zero_of_lt_s0 hs0 hσ hx0 hxs).deriv]
  have herfc_pos : 0 < TauCeti.Real.erfc (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) /
      (Real.sqrt 2 * sigmaStar * x ^ 2) := by
    have := TauCeti.Real.erfc_pos (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))
    positivity
  exact ⟨mul_pos_iff_of_pos_left herfc_pos,
    ⟨fun h ↦ neg_of_mul_neg_right h herfc_pos.le, fun h ↦ mul_neg_of_pos_of_neg herfc_pos h⟩⟩

private lemma existsUnique_mode_mutildeStar_ne_zero {s0 mutildeStar sigmaStar : ℝ}
    (hs0 : 0 < s0) (hm : mutildeStar ≠ 0) (hσ : 0 < sigmaStar) :
    ∃! x_mode, isUniqueModeProp s0 mutildeStar sigmaStar x_mode := by
  let a : ℝ := mutildeStar / (Real.sqrt 2 * sigmaStar)
  have hleft_rewrite : uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar =
      (1 / (2 * mutildeStar * s0 ^ 2)) *
        (TauCeti.Real.erfc a - (1 - 2 * mutildeStar / sigmaStar ^ 2) * TauCeti.Real.erfc (-a)) := by
    rw [uniformTimeGBMLeftDerivAtS0_def, ite_eq_right hm, TauCeti.Real.erfc_neg]
    dsimp [a]; field_simp [hm, hs0.ne', hσ.ne']; ring
  by_cases hc_nonpos : 1 - 2 * mutildeStar / sigmaStar ^ 2 ≤ 0
  · have hm_pos : 0 < mutildeStar := by
      by_contra hm_le; push Not at hm_le
      have : 2 * mutildeStar / sigmaStar ^ 2 ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg sigmaStar)
      linarith
    have hleft_pos : 0 < uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar := by
      rw [hleft_rewrite]
      have h1 : 0 < 1 / (2 * mutildeStar * s0 ^ 2) := by positivity
      have h2 := TauCeti.Real.erfc_pos a
      have h3 := mul_nonpos_of_nonpos_of_nonneg hc_nonpos (TauCeti.Real.erfc_pos (-a)).le
      exact mul_pos h1 (by linarith)
    have hmono : StrictMonoOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ioc 0 s0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioc 0 s0)
        ((continuousOn_uniformTimeGBMPDF hs0 mutildeStar hσ).mono Set.Ioc_subset_Ioi_self)
        fun x hx ↦ ?_
      rw [interior_Ioc] at hx
      rw [(hasDerivAt_uniformTimeGBMPDF_of_lt_s0 hs0 hm hσ hx.1 hx.2).deriv]
      have hx0 : 0 < x := hx.1
      have h1 : 0 < 1 / (2 * mutildeStar * x ^ 2) := by positivity
      have h2 : 0 < TauCeti.Real.erfc ((-Real.log (x / s0) + mutildeStar) /
          (Real.sqrt 2 * sigmaStar)) := TauCeti.Real.erfc_pos _
      have h3 : (1 - 2 * mutildeStar / sigmaStar ^ 2) *
          (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) /
            (Real.sqrt 2 * sigmaStar)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg hc_nonpos
            (Real.rpow_pos_of_pos (div_pos hx.1 hs0) _).le)
          (TauCeti.Real.erfc_pos _).le
      exact mul_pos h1 (by linarith)
    exact existsUnique_mode_of_branches mutildeStar sigmaStar hs0 le_rfl
      (by simp [hleft_pos.le]) (by simp [not_lt.mpr hleft_pos.le])
      hmono (strictAntiOn_uniformTimeGBMPDF_Ici_s0 hs0 mutildeStar hσ)
  · push Not at hc_nonpos
    let c₀ : ℝ := Real.log (1 - 2 * mutildeStar / sigmaStar ^ 2)
    let D : ℝ → ℝ := fun w ↦ erfcExpSqLog (w + a) - erfcExpSqLog (w - a)
    have hD_cont : Continuous D :=
      (continuous_erfcExpSqLog.comp (continuous_id.add continuous_const)).sub
        (continuous_erfcExpSqLog.comp (continuous_id.sub continuous_const))
    have hD_deriv : ∀ w : ℝ,
        HasDerivAt D (erfcExpSqLogDeriv (w + a) - erfcExpSqLogDeriv (w - a)) w := fun w ↦
      (((hasDerivAt_erfcExpSqLog (w + a)).comp w ((hasDerivAt_id w).add_const a)).congr_deriv
        (mul_one _)).sub
        (((hasDerivAt_erfcExpSqLog (w - a)).comp w ((hasDerivAt_id w).sub_const a)).congr_deriv
          (mul_one _))
    have hD_lim : Tendsto D atTop (𝓝 0) := tendsto_erfcExpSqLog_shift_diff_atTop a
    have hD0_eq : D 0 = Real.log (TauCeti.Real.erfc a / TauCeti.Real.erfc (-a)) := by
      simp [D, erfcExpSqLog_sub_symm]
    have hlog_iff : ∀ u v : ℝ, 0 < u → 0 < v → (u ≤ v ↔ Real.log u ≤ Real.log v) :=
      fun _ _ hu hv ↦ (Real.log_le_log_iff hu hv).symm
    have hleft_iff : 0 ≤ uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar ↔
        (0 < mutildeStar → c₀ ≤ D 0) ∧ (mutildeStar < 0 → D 0 ≤ c₀) := by
      rw [hleft_rewrite, hD0_eq,
        Real.log_div (TauCeti.Real.erfc_pos a).ne' (TauCeti.Real.erfc_pos (-a)).ne']
      have hprod_pos := mul_pos hc_nonpos (TauCeti.Real.erfc_pos (-a))
      have hlog_prod : Real.log ((1 - 2 * mutildeStar / sigmaStar ^ 2) * TauCeti.Real.erfc (-a)) =
          c₀ + Real.log (TauCeti.Real.erfc (-a)) :=
        Real.log_mul hc_nonpos.ne' (TauCeti.Real.erfc_pos (-a)).ne'
      constructor
      · intro h
        refine ⟨fun hm_pos ↦ ?_, fun hm_neg ↦ ?_⟩
        · have hpre : 0 < 1 / (2 * mutildeStar * s0 ^ 2) := by positivity
          have := (hlog_iff _ _ hprod_pos (TauCeti.Real.erfc_pos a)).mp
            (by linarith [nonneg_of_mul_nonneg_right h hpre])
          linarith
        · have hpre : 1 / (2 * mutildeStar * s0 ^ 2) < 0 :=
            div_neg_of_pos_of_neg one_pos (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hs0))
          have hsub : TauCeti.Real.erfc a -
              (1 - 2 * mutildeStar / sigmaStar ^ 2) * TauCeti.Real.erfc (-a) ≤ 0 := by
            by_contra hgt; push Not at hgt; linarith [mul_neg_of_neg_of_pos hpre hgt]
          have := (hlog_iff _ _ (TauCeti.Real.erfc_pos a) hprod_pos).mp (by linarith)
          linarith
      · intro h
        rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
        · have := (hlog_iff _ _ (TauCeti.Real.erfc_pos a) hprod_pos).mpr
            (by linarith [h.2 hm_neg])
          have hpre : 1 / (2 * mutildeStar * s0 ^ 2) < 0 :=
            div_neg_of_pos_of_neg one_pos (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hs0))
          exact mul_nonneg_of_nonpos_of_nonpos hpre.le (by linarith)
        · have := (hlog_iff _ _ hprod_pos (TauCeti.Real.erfc_pos a)).mpr
            (by linarith [h.1 hm_pos])
          have hpre : 0 < 1 / (2 * mutildeStar * s0 ^ 2) := by positivity
          exact mul_nonneg hpre.le (by linarith)
    have hD_cmp : ∀ x : ℝ, 0 < x → x < s0 →
        (0 < TauCeti.Real.erfc ((-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
            (1 - 2 * mutildeStar / sigmaStar ^ 2) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
              TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar)) ↔
          c₀ < D (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar))) ∧
        (TauCeti.Real.erfc ((-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar)) -
            (1 - 2 * mutildeStar / sigmaStar ^ 2) * (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
              TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) /
                (Real.sqrt 2 * sigmaStar)) < 0 ↔
          D (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) < c₀) := by
      intro x hx0 _
      let w : ℝ := -Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)
      have hwa_p : w + a = (-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar) := by
        dsimp [w, a]; ring
      have hwa_m : w - a = (-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar) := by
        dsimp [w, a]; ring
      have h4wa : -(4 * w * a) = Real.log ((x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2)) := by
        have h0 := four_mul_w_mul_a_eq_log_rpow (mutildeStar := mutildeStar) hs0 hx0 hσ
        dsimp [w, a]
        linarith [show -(4 * (-Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) *
            (mutildeStar / (Real.sqrt 2 * sigmaStar))) =
          4 * (Real.log (x / s0) / (Real.sqrt 2 * sigmaStar)) *
            (mutildeStar / (Real.sqrt 2 * sigmaStar)) by ring]
      have herfc_p_pos := TauCeti.Real.erfc_pos
        ((-Real.log (x / s0) + mutildeStar) / (Real.sqrt 2 * sigmaStar))
      have herfc_m_pos := TauCeti.Real.erfc_pos
        ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar))
      have hrpow_pos : 0 < (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) :=
        Real.rpow_pos_of_pos (div_pos hx0 hs0) _
      have hlog_rel : Real.log ((1 - 2 * mutildeStar / sigmaStar ^ 2) *
          (x / s0) ^ (2 * mutildeStar / sigmaStar ^ 2) *
          TauCeti.Real.erfc ((-Real.log (x / s0) - mutildeStar) / (Real.sqrt 2 * sigmaStar))) -
          Real.log (TauCeti.Real.erfc ((-Real.log (x / s0) + mutildeStar) /
            (Real.sqrt 2 * sigmaStar))) = c₀ - D w := by
        rw [Real.log_mul (mul_ne_zero hc_nonpos.ne' hrpow_pos.ne') herfc_m_pos.ne',
          Real.log_mul hc_nonpos.ne' hrpow_pos.ne', ← h4wa]
        dsimp [D, c₀]
        rw [erfcExpSqLog_sub_symm, hwa_p, hwa_m, Real.log_div herfc_p_pos.ne' herfc_m_pos.ne']
        ring
      refine ⟨?_, ?_⟩
      · rw [sub_pos, ← Real.log_lt_log_iff
          (mul_pos (mul_pos hc_nonpos hrpow_pos) herfc_m_pos) herfc_p_pos]
        constructor <;> intro h <;> linarith
      · rw [sub_neg, ← Real.log_lt_log_iff herfc_p_pos
          (mul_pos (mul_pos hc_nonpos hrpow_pos) herfc_m_pos)]
        constructor <;> intro h <;> linarith
    rcases lt_or_gt_of_ne hm with hm_neg | hm_pos
    · have ha_neg : a < 0 := div_neg_of_neg_of_pos hm_neg (by positivity)
      have hc0_pos : 0 < c₀ := Real.log_pos (by
        have : 2 * mutildeStar / sigmaStar ^ 2 < 0 :=
          div_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hσ)
        linarith)
      have hanti : StrictAnti D := strictAnti_of_deriv_neg fun w ↦ by
        rw [(hD_deriv w).deriv]
        have := strictMono_erfcExpSqLogDeriv (by linarith : w + a < w - a); linarith
      refine existsUnique_mode_of_strictMono_indicator hs0 mutildeStar hσ hc0_pos
        (continuous_const.sub hD_cont) (fun _ _ hw ↦ sub_lt_sub_left (hanti hw) c₀)
        (by have := (tendsto_const_nhds (x := c₀)).sub hD_lim; rwa [sub_zero] at this)
        ⟨fun h ↦ sub_nonneg.mpr ((hleft_iff.mp h).2 hm_neg),
         fun h ↦ hleft_iff.mpr ⟨fun hp ↦ absurd hm_neg (not_lt.mpr hp.le),
           fun _ ↦ sub_nonneg.mp h⟩⟩ ?_
      intro x hx0 hxs
      rw [(hasDerivAt_uniformTimeGBMPDF_of_lt_s0 hs0 hm hσ hx0 hxs).deriv]
      have hpre_neg : 1 / (2 * mutildeStar * x ^ 2) < 0 :=
        div_neg_of_pos_of_neg one_pos (mul_neg_of_neg_of_pos (by linarith) (sq_pos_of_pos hx0))
      exact ⟨⟨fun hp ↦ sub_pos.mpr ((hD_cmp x hx0 hxs).2.mp (neg_of_mul_pos_right hp hpre_neg.le)),
          fun h ↦ mul_pos_of_neg_of_neg hpre_neg ((hD_cmp x hx0 hxs).2.mpr (sub_pos.mp h))⟩,
        ⟨fun hn ↦ sub_neg.mpr ((hD_cmp x hx0 hxs).1.mp (pos_of_mul_neg_right hn hpre_neg.le)),
          fun h ↦ mul_neg_of_neg_of_pos hpre_neg ((hD_cmp x hx0 hxs).1.mpr (sub_neg.mp h))⟩⟩
    · have ha_pos : 0 < a := div_pos hm_pos (by positivity)
      have hc0_neg : c₀ < 0 := Real.log_neg hc_nonpos (by
        have : 0 < 2 * mutildeStar / sigmaStar ^ 2 := div_pos (by linarith) (sq_pos_of_pos hσ)
        linarith)
      have hmono : StrictMono D := strictMono_of_deriv_pos fun w ↦ by
        rw [(hD_deriv w).deriv]
        have := strictMono_erfcExpSqLogDeriv (by linarith : w - a < w + a); linarith
      refine existsUnique_mode_of_strictMono_indicator hs0 mutildeStar hσ (neg_pos.mpr hc0_neg)
        (hD_cont.sub continuous_const) (fun _ _ hw ↦ sub_lt_sub_right (hmono hw) c₀)
        (by have := hD_lim.sub_const c₀; rwa [zero_sub] at this)
        ⟨fun h ↦ sub_nonneg.mpr ((hleft_iff.mp h).1 hm_pos),
         fun h ↦ hleft_iff.mpr ⟨fun _ ↦ sub_nonneg.mp h,
           fun hn ↦ absurd hm_pos (not_lt.mpr hn.le)⟩⟩ ?_
      intro x hx0 hxs
      rw [(hasDerivAt_uniformTimeGBMPDF_of_lt_s0 hs0 hm hσ hx0 hxs).deriv]
      have hpre_pos : 0 < 1 / (2 * mutildeStar * x ^ 2) := by positivity
      exact ⟨⟨fun hp ↦ sub_pos.mpr ((hD_cmp x hx0 hxs).1.mp (pos_of_mul_pos_right hp hpre_pos.le)),
          fun h ↦ mul_pos hpre_pos ((hD_cmp x hx0 hxs).1.mpr (sub_pos.mp h))⟩,
        ⟨fun hn ↦ sub_neg.mpr ((hD_cmp x hx0 hxs).2.mp (neg_of_mul_neg_right hn hpre_pos.le)),
          fun h ↦ mul_neg_of_pos_of_neg hpre_pos ((hD_cmp x hx0 hxs).2.mpr (sub_neg.mp h))⟩⟩

/-- Complete unimodality theorem for $f_{\mathrm{uni}}(x)$ on $(0, \infty)$
(`manuscript.tex`, Subsection 2.1 and Appendix A): for all $S_0 > 0$, $\tilde{\mu}_\ast \in
\mathbb{R}$, and $\sigma_\ast > 0$, there exists a unique mode $x_{\mathrm{mode}} \in (0, \infty)$
maximizing $f_{\mathrm{uni}}$ on $(0, \infty)$, satisfying $x_{\mathrm{mode}} \le S_0$,
$x_{\mathrm{mode}} = S_0 \iff f_{\mathrm{uni}}'(S_0^-) \ge 0$,
$x_{\mathrm{mode}} < S_0 \iff f_{\mathrm{uni}}'(S_0^-) < 0$, strict increase on
$(0, x_{\mathrm{mode}}]$, and strict decrease on $[x_{\mathrm{mode}}, \infty)$. -/
theorem existsUnique_mode_uniformTimeGBMPDF {s0 : ℝ} (hs0 : 0 < s0) (mutildeStar : ℝ)
    {sigmaStar : ℝ} (hσ : 0 < sigmaStar) :
    ∃! x_mode, x_mode ∈ Set.Ioi (0 : ℝ) ∧
      (∀ x ∈ Set.Ioi (0 : ℝ),
        uniformTimeGBMPDF s0 mutildeStar sigmaStar x ≤
          uniformTimeGBMPDF s0 mutildeStar sigmaStar x_mode) ∧
      x_mode ≤ s0 ∧
      (x_mode = s0 ↔ 0 ≤ uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar) ∧
      (x_mode < s0 ↔ uniformTimeGBMLeftDerivAtS0 s0 mutildeStar sigmaStar < 0) ∧
      StrictMonoOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ioc 0 x_mode) ∧
      StrictAntiOn (uniformTimeGBMPDF s0 mutildeStar sigmaStar) (Set.Ici x_mode) := by
  by_cases hm : mutildeStar = 0
  · subst hm
    exact existsUnique_mode_mutildeStar_zero hs0 hσ
  · exact existsUnique_mode_mutildeStar_ne_zero hs0 hm hσ

end Papers.arxiv_2403_12091
