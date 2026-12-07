/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Berg, "A complete Bernstein
   function related to the fractal dimension of Pascal's pyramid modulo a prime",
   arXiv:2402.08378v3, https://arxiv.org/abs/2402.08378v3. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_08378.LargeR
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Convolution
public import TauCeti.MeasureTheory.Measure.NNReal

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.CompletelyMonotone.Bernstein.OpenHalfLine

/-!
# The Laplace Convolution Equation (`§4`, `eq:Son1`, `eq:Lap1`, `eq:Lap2`)

Formalizes Section 4 of `berg133arxiv2.tex`: the rewritten functional equation `\label{eq:Son1}`,
the iterated Laplace representations `\label{eq:Lap1}` (via $g_r(s) = r + \mathcal{L}\sigma_r(s)$)
and `\label{eq:Lap2}` (via $h_r(s) = \mathcal{L}(\omega_{1/r}(r\,\cdot\,))(s)$), the equivalence
between `\label{eq:Son1}`, the measure convolution identity
$g_r \star (\delta_0 + h_r) = m$, and the Volterra integral equation
$g_r(x) + \int_0^x g_r(s) h_r(x - s)\, ds = 1$ for $x > 0$, as well as unconditional proofs of
both forms.

## Main declarations

* `Papers.arxiv_2402_08378.bergFnReal_div_mul_inv_self`: Equation `\label{eq:Son1}`.
* `Papers.arxiv_2402_08378.bergLaplaceG`, `Papers.arxiv_2402_08378.bergLaplaceGMeasure`:
  the continuous density $g_r(s) = r + \mathcal{L}\sigma_r(s)$ and its associated measure on
  $\mathbb{R}_{\ge 0}$.
* `Papers.arxiv_2402_08378.bergFnReal_div_eq_laplaceTransform`,
  `Papers.arxiv_2402_08378.representsLaplaceOnIoi_bergFnReal_div`: Equation `\label{eq:Lap1}`.
* `Papers.arxiv_2402_08378.bergLaplaceH`, `Papers.arxiv_2402_08378.bergLaplaceHMeasure`:
  the integrable density $h_r(s) = \int_1^\infty e^{-s t} \omega_{1/r}(r t)\, dt$ and its
  associated finite measure on $\mathbb{R}_{\ge 0}$.
* `Papers.arxiv_2402_08378.bergFnReal_inv_mul_eq_one_add_laplaceTransform`,
  `Papers.arxiv_2402_08378.representsLaplace_bergFnReal_inv_mul`: Equation `\label{eq:Lap2}`.
* `Papers.arxiv_2402_08378.bergConvolution_tfae`,
  `Papers.arxiv_2402_08378.bergLaplaceGMeasure_conv_eq_nnvolume`,
  `Papers.arxiv_2402_08378.bergLaplaceG_add_volterra_eq_one`: equivalence and unconditional
  proofs of the Section 4 measure convolution and Volterra integral equations.

## Source correspondence

Corresponds to `berg133arxiv2.tex` (`arXiv:2402.08378v3`):
* Section 4 (`\label{eq:Son}`, and the
  measure/Volterra convolution equation).

## Formalization Notes

None in Section 4.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2402_08378

/-! ### Rewritten functional identity (`eq:Son1`) and Laplace/Lebesgue helpers -/

/-- **Equation `\label{eq:Son1}`:** for $r > 0$ and $x > 0$,
$\frac{f_r(x)}{x} f_{1/r}(r x) = \frac{1}{x}$. -/
theorem bergFnReal_div_mul_inv_self {r x : ℝ} (hr0 : 0 < r) (hx : 0 < x) :
    (bergFnReal r x / x) * bergFnReal r⁻¹ (r * x) = 1 / x := by
  have hdom : max (-1) (-r⁻¹) < x :=
    lt_of_le_of_lt (max_le (by norm_num) (neg_nonpos.mpr (inv_pos.mpr hr0).le)) hx
  rw [div_mul_eq_mul_div, bergFnReal_mul_inv_self hr0 hdom, one_div]

private lemma map_real_toNNReal_volume_Ioi_eq_nnvolume :
    (volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal = TauCeti.nnvolume := by
  ext s hs
  rw [Measure.map_apply measurable_real_toNNReal hs,
    Measure.restrict_apply (hs.preimage measurable_real_toNNReal), TauCeti.nnvolume_apply]
  have hdiff : Real.toNNReal ⁻¹' s ∩ Ioi (0 : ℝ) = (((↑) : ℝ≥0 → ℝ) '' s) \ {0} := by
    ext t
    simp only [mem_inter_iff, mem_preimage, mem_Ioi, Set.mem_sdiff, mem_image, mem_singleton_iff]
    constructor
    · rintro ⟨ht, ht0⟩
      exact ⟨⟨t.toNNReal, ht, Real.coe_toNNReal t ht0.le⟩, ht0.ne'⟩
    · rintro ⟨⟨u, hu, rfl⟩, hu0⟩
      exact ⟨by simpa using hu, lt_of_le_of_ne u.coe_nonneg (Ne.symm hu0)⟩
  rw [hdiff, measure_sdiff_null Real.volume_singleton]

private lemma representsLaplaceOnIoi_nnvolume_one_div :
    TauCeti.RepresentsLaplaceOnIoi TauCeti.nnvolume (fun x : ℝ ↦ 1 / x) := by
  simpa [map_real_toNNReal_volume_Ioi_eq_nnvolume] using TauCeti.representsLaplaceOnIoi_one_div

private lemma representsLaplaceOnIoi_conv {μ ν : Measure ℝ≥0} {f g : ℝ → ℝ}
    (hμ : TauCeti.RepresentsLaplaceOnIoi μ f) (hν : TauCeti.RepresentsLaplaceOnIoi ν g) :
    TauCeti.RepresentsLaplaceOnIoi (μ ∗ ν) (f * g) := by
  have _ : SigmaFinite μ := hμ.sigmaFinite
  have _ : SigmaFinite ν := hν.sigmaFinite
  refine TauCeti.representsLaplaceOnIoi_iff.mpr ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · refine ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦
      (Real.exp_pos _).le)).mpr ?_⟩
    rw [Measure.lintegral_conv (by fun_prop)]
    have hmul : (∫⁻ p : ℝ≥0, ∫⁻ q : ℝ≥0,
          ENNReal.ofReal (Real.exp (-(x * ((p + q : ℝ≥0) : ℝ)))) ∂ν ∂μ) =
        (∫⁻ p : ℝ≥0, ENNReal.ofReal (Real.exp (-(x * (p : ℝ)))) ∂μ) *
          (∫⁻ q : ℝ≥0, ENNReal.ofReal (Real.exp (-(x * (q : ℝ)))) ∂ν) := by
      have hsub : ∀ p : ℝ≥0, (∫⁻ q : ℝ≥0,
            ENNReal.ofReal (Real.exp (-(x * ((p + q : ℝ≥0) : ℝ)))) ∂ν) =
          ENNReal.ofReal (Real.exp (-(x * (p : ℝ)))) *
            ∫⁻ q : ℝ≥0, ENNReal.ofReal (Real.exp (-(x * (q : ℝ)))) ∂ν := fun p ↦ by
        rw [← lintegral_const_mul _ (by fun_prop)]
        refine lintegral_congr fun q ↦ ?_
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; push_cast; ring
      simp_rw [hsub]
      exact lintegral_mul_const _ (by fun_prop)
    rw [hmul]
    exact ENNReal.mul_lt_top
      ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).mp
        (hμ.integrable hx).hasFiniteIntegral)
      ((hasFiniteIntegral_iff_ofReal (.of_forall fun _ ↦ (Real.exp_pos _).le)).mp
        (hν.integrable hx).hasFiniteIntegral)
  · rw [Pi.mul_apply, hμ.eq_laplaceTransform hx, hν.eq_laplaceTransform hx,
      TauCeti.laplaceTransform_conv]

private lemma integrable_exp_neg_mul_inv_add_Ioi (y t : ℝ) (hy : 0 < y) (ht : 0 ≤ t) :
    IntegrableOn (fun s : ℝ ↦ Real.exp (-(y * s)) * Real.exp (-(s * t))) (Ioi 0) := by
  have h_eq : (fun s : ℝ ↦ Real.exp (-(y * s)) * Real.exp (-(s * t))) =
      fun s ↦ Real.exp (-(y + t) * s) := by
    ext s; rw [← Real.exp_add]; congr 1; ring
  rw [h_eq]
  exact integrableOn_exp_mul_Ioi (by linarith : -(y + t) < 0) 0

private lemma integral_exp_neg_mul_inv_add_Ioi {y t : ℝ} (hy : 0 < y) (ht : 0 ≤ t) :
    ∫ s in Ioi (0 : ℝ), Real.exp (-(y * s)) * Real.exp (-(s * t)) = (y + t)⁻¹ := by
  have h_eq : (fun s : ℝ ↦ Real.exp (-(y * s)) * Real.exp (-(s * t))) =
      fun s ↦ Real.exp (-(y + t) * s) := by
    ext s; rw [← Real.exp_add]; congr 1; ring
  rw [h_eq, integral_exp_mul_Ioi (by linarith : -(y + t) < 0) 0]
  simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div]

private lemma laplaceTransform_nnvolume_withDensity {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ φ s) (x : ℝ) :
    TauCeti.laplaceTransform (TauCeti.nnvolume.withDensity (fun s : ℝ≥0 ↦ ENNReal.ofReal (φ s))) x =
      ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * φ s := by
  have hφ_m : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal (φ s)) :=
    (hφ_meas.comp NNReal.continuous_coe.measurable).ennreal_ofReal
  have hm_smul : Measurable (fun s : ℝ≥0 ↦
      (ENNReal.ofReal (φ s)).toReal • Real.exp (-(x * (s : ℝ)))) :=
    hφ_m.ennreal_toReal.smul ((measurable_const.mul NNReal.continuous_coe.measurable).neg.exp)
  rw [TauCeti.laplaceTransform_apply, integral_withDensity_eq_integral_toReal_smul
      hφ_m (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← map_real_toNNReal_volume_Ioi_eq_nnvolume,
    integral_map measurable_real_toNNReal.aemeasurable hm_smul.aestronglyMeasurable]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  simp only [smul_eq_mul, Real.coe_toNNReal s hs.le,
    ENNReal.toReal_ofReal (hφ_nn s hs), mul_comm]

private lemma integrable_nnvolume_withDensity_exp {φ : ℝ → ℝ} (hφ_meas : Measurable φ)
    (hφ_nn : ∀ s ∈ Ioi (0 : ℝ), 0 ≤ φ s) {x : ℝ}
    (hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-(x * s)) * φ s) (Ioi 0)) :
    Integrable (fun s : ℝ≥0 ↦ Real.exp (-(x * (s : ℝ))))
      (TauCeti.nnvolume.withDensity (fun s : ℝ≥0 ↦ ENNReal.ofReal (φ s))) := by
  have hφ_m : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal (φ s)) :=
    (hφ_meas.comp NNReal.continuous_coe.measurable).ennreal_ofReal
  have hm_smul : Measurable (fun s : ℝ≥0 ↦
      (ENNReal.ofReal (φ s)).toReal • Real.exp (-(x * (s : ℝ)))) :=
    hφ_m.ennreal_toReal.smul ((measurable_const.mul NNReal.continuous_coe.measurable).neg.exp)
  rw [integrable_withDensity_iff_integrable_smul₀' hφ_m.aemeasurable
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    ← map_real_toNNReal_volume_Ioi_eq_nnvolume,
    integrable_map_measure hm_smul.aestronglyMeasurable measurable_real_toNNReal.aemeasurable]
  refine hint.congr_fun (fun s (hs : 0 < s) ↦ ?_) measurableSet_Ioi
  simp only [Function.comp_apply, smul_eq_mul, Real.coe_toNNReal s hs.le,
    ENNReal.toReal_ofReal (hφ_nn s hs), mul_comm]

private lemma measurable_bergSigma' (r : ℝ) : Measurable (bergSigma r) := by
  rw [bergSigma_def]
  exact Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt measurable_id measurable_const)) ((Measurable.log (by fun_prop)).neg.div
    (by fun_prop)) (Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter
      (measurableSet_lt measurable_const measurable_id)) ((Measurable.log ((by fun_prop :
        Measurable fun t : ℝ ↦ t - 1).div (by fun_prop))).div (by fun_prop)) measurable_const)

private lemma measurable_bergOmega' (r : ℝ) : Measurable (bergOmega r) := by
  rw [bergOmega_def]
  exact Measurable.ite ((measurableSet_le measurable_const measurable_id).inter
      (measurableSet_lt measurable_id measurable_const))
    (Measurable.div measurable_const (Measurable.log (by fun_prop)))
    (Measurable.ite ((measurableSet_lt measurable_const measurable_id).inter (.const _))
      (Measurable.div (Measurable.log (Measurable.div (by fun_prop) (by fun_prop))) (by fun_prop))
      measurable_const)

/-! ### Function $g_r$, measure `bergLaplaceGMeasure`, and `\label{eq:Lap1}` -/

/-- The Laplace density $g_r(s) = r + \mathcal{L}\sigma_r(s) = r + \int_1^\infty e^{-s t}
\sigma_r(t)\, dt$ on $[0, \infty)$ appearing in Equation `\label{eq:Lap1}`. -/
def bergLaplaceG (r s : ℝ) : ℝ :=
  r + ∫ t in Ioi (1 : ℝ), Real.exp (-(s * t)) * bergSigma r t

/-- Definitional unfolding of `bergLaplaceG`. -/
theorem bergLaplaceG_def (r : ℝ) :
    bergLaplaceG r = fun s : ℝ ↦ r + ∫ t in Ioi (1 : ℝ), Real.exp (-(s * t)) * bergSigma r t := by
  rfl

/-- Pointwise evaluation of `bergLaplaceG`. -/
@[simp, grind =]
theorem bergLaplaceG_apply (r s : ℝ) :
    bergLaplaceG r s = r + ∫ t in Ioi (1 : ℝ), Real.exp (-(s * t)) * bergSigma r t := by rfl

private lemma integral_exp_mul_bergSigma_eq {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t in Ioi (1 : ℝ), Real.exp (-(s * t)) * bergSigma r t =
      ∫ t : ℝ≥0, Real.exp (-(s * (t : ℝ))) ∂(bergSigmaMeasure r) := by
  have hmeas : Measurable (fun t : ℝ≥0 ↦ Real.exp (-(s * (t : ℝ)))) := by fun_prop
  rw [bergSigmaMeasure_def, integral_map measurable_real_toNNReal.aemeasurable
      (by simpa [bergSigmaMeasure_def] using hmeas.aestronglyMeasurable),
    integral_withDensity_eq_integral_toReal_smul (measurable_bergSigma' r).ennreal_ofReal
      (.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  rw [ENNReal.toReal_ofReal (bergSigma_nonneg hr0 hr1), Real.coe_toNNReal t (by linarith),
    smul_eq_mul, mul_comm]

private lemma isFiniteMeasure_bergMu {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsFiniteMeasure (bergMu r) := by
  have _ := isFiniteMeasure_bergSigmaMeasure hr0 hr1
  have _ : IsFiniteMeasure (ENNReal.ofReal r • Measure.dirac (0 : ℝ≥0)) := ⟨by simp⟩
  rw [bergMu_def]
  infer_instance

/-- For $0 < r < 1$ and $s \ge 0$, `bergLaplaceG r s = TauCeti.laplaceTransform (bergMu r) s`. -/
theorem bergLaplaceG_eq_laplaceTransform {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs : 0 ≤ s) :
    bergLaplaceG r s = TauCeti.laplaceTransform (bergMu r) s := by
  have _ := isFiniteMeasure_bergSigmaMeasure hr0 hr1
  have hdirac_int : Integrable (fun t : ℝ≥0 ↦ Real.exp (-(s * (t : ℝ))))
      (ENNReal.ofReal r • Measure.dirac 0) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hsig_int : Integrable (fun t : ℝ≥0 ↦ Real.exp (-(s * (t : ℝ)))) (bergSigmaMeasure r) :=
    MeasureTheory.integrableOn_univ.mp (IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop) 1
      (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact neg_nonpos.mpr (mul_nonneg hs t.coe_nonneg)))
  rw [TauCeti.laplaceTransform_apply, bergMu_def, integral_add_measure hdirac_int hsig_int,
    integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hr0.le, NNReal.coe_zero,
    mul_zero, neg_zero, Real.exp_zero, smul_eq_mul, mul_one,
    ← integral_exp_mul_bergSigma_eq hr0 hr1, bergLaplaceG_apply]

/-- For $0 < r < 1$, `bergMu r` represents `bergLaplaceG r` as a Laplace transform on $[0, \infty)$:
$g_r = \mathcal{L}\mu_r$. -/
theorem representsLaplace_bergLaplaceG {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.RepresentsLaplace (bergMu r) (bergLaplaceG r) := by
  have _ := isFiniteMeasure_bergMu hr0 hr1
  exact TauCeti.representsLaplace_iff.mpr
    ⟨inferInstance, fun _ hs ↦ bergLaplaceG_eq_laplaceTransform hr0 hr1 hs⟩

/-- At $s = 0$, $g_r(0) = 1$ for $0 < r < 1$. -/
theorem bergLaplaceG_zero {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : bergLaplaceG r 0 = 1 := by
  simp [bergLaplaceG_apply, integral_bergSigma hr0 hr1]

/-- For $0 < r < 1$, `bergLaplaceG r` is continuous on $[0, \infty)$. -/
theorem continuousOn_bergLaplaceG {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (bergLaplaceG r) (Ici 0) := by
  have _ := isFiniteMeasure_bergMu hr0 hr1
  exact (TauCeti.continuousOn_Ici_laplaceTransform (bergMu r)).congr fun _ hs ↦
    bergLaplaceG_eq_laplaceTransform hr0 hr1 hs

/-- For $0 < r < 1$ and $s \ge 0$, $r \le g_r(s) \le 1$. -/
theorem bergLaplaceG_bounds {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hs : 0 ≤ s) :
    r ≤ bergLaplaceG r s ∧ bergLaplaceG r s ≤ 1 := by
  have hint_exp : IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * bergSigma r t) (Ioi 1) := by
    refine (integrableOn_bergSigma hr0 hr1).mono'
      (((measurable_const.mul measurable_id).neg.exp.mul
        (measurable_bergSigma' r)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hsig := bergSigma_nonneg hr0 hr1 (t := t)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hsig)]
    exact mul_le_of_le_one_left hsig (Real.exp_le_one_iff.mpr (neg_nonpos.mpr
      (mul_nonneg hs (by linarith))))
  have hlo : 0 ≤ ∫ t in Ioi (1 : ℝ), Real.exp (-(s * t)) * bergSigma r t :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (bergSigma_nonneg hr0 hr1)
  have hhi : ∫ t in Ioi (1 : ℝ), Real.exp (-(s * t)) * bergSigma r t ≤
      ∫ t in Ioi (1 : ℝ), bergSigma r t :=
    setIntegral_mono_on hint_exp (integrableOn_bergSigma hr0 hr1) measurableSet_Ioi
      fun t (ht : 1 < t) ↦ mul_le_of_le_one_left (bergSigma_nonneg hr0 hr1)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hs (by linarith))))
  rw [integral_bergSigma hr0 hr1] at hhi
  rw [bergLaplaceG_apply]
  exact ⟨by linarith, by linarith⟩

/-- The measure $g_r(s)\, ds$ on $\mathbb{R}_{\ge 0}$ appearing in Equation `\label{eq:Lap1}`. -/
def bergLaplaceGMeasure (r : ℝ) : Measure ℝ≥0 :=
  TauCeti.nnvolume.withDensity (fun s : ℝ≥0 ↦ ENNReal.ofReal (bergLaplaceG r s))

/-- Definitional unfolding of `bergLaplaceGMeasure`. -/
theorem bergLaplaceGMeasure_def (r : ℝ) :
    bergLaplaceGMeasure r =
      TauCeti.nnvolume.withDensity (fun s : ℝ≥0 ↦ ENNReal.ofReal (bergLaplaceG r s)) := by rfl

@[simp]
theorem bergLaplaceGMeasure_apply (r : ℝ) {E : Set ℝ≥0} (hE : MeasurableSet E) :
    bergLaplaceGMeasure r E = ∫⁻ s in E, ENNReal.ofReal (bergLaplaceG r s) ∂TauCeti.nnvolume := by
  rw [bergLaplaceGMeasure_def, withDensity_apply _ hE]

private lemma measurable_bergLaplaceG' (r : ℝ) : Measurable (bergLaplaceG r) := by
  rw [bergLaplaceG_def]
  exact measurable_const.add
    ((((measurable_fst.mul measurable_snd).neg.exp.mul
      ((measurable_bergSigma' r).comp
        measurable_snd)).stronglyMeasurable.integral_prod_right').measurable)

/-- **Equation `\label{eq:Lap1}` (integral form):** for $0 < r < 1$ and $x > 0$,
$\frac{f_r(x)}{x} = \mathcal{L}g_r(x) = \int_0^\infty e^{-x s} g_r(s)\, ds$. -/
theorem bergFnReal_div_eq_laplaceTransform {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : 0 < x) :
    bergFnReal r x / x = ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * bergLaplaceG r s := by
  have _ := isFiniteMeasure_bergMu hr0 hr1
  have hx_c : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  have hfr31 := bergFn_div_eq_fr31 hr0 hr1 (by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_mem_slitPlane.mpr (by linarith)) hx_c
  rw [bergFn_ofReal hr0 (lt_of_le_of_lt (max_le (by norm_num) (neg_nonpos.mpr
      (inv_pos.mpr hr0).le)) hx), ← Complex.ofReal_div] at hfr31
  have hwt : Integrable (fun t : ℝ≥0 ↦ (x + (t : ℝ))⁻¹) (bergMu r) :=
    MeasureTheory.integrableOn_univ.mp (IntegrableOn.of_bound (measure_lt_top _ _) (by fun_prop)
      x⁻¹ (.of_forall fun t ↦ by
        rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
        exact inv_anti₀ hx (by linarith [t.coe_nonneg])))
  have hcast : ∫ t : ℝ≥0, ((x : ℂ) + (t : ℂ))⁻¹ ∂(bergMu r) =
      ((∫ t : ℝ≥0, (x + (t : ℝ))⁻¹ ∂(bergMu r) : ℝ) : ℂ) := by
    simpa [Complex.ofRealCLM_apply] using Complex.ofRealCLM.integral_comp_comm hwt
  rw [hcast, Complex.ofReal_inj] at hfr31
  have hswap : ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * bergLaplaceG r s) =
      ENNReal.ofReal (∫ t : ℝ≥0, (x + (t : ℝ))⁻¹ ∂(bergMu r)) := by
    let K : ℝ → ℝ≥0 → ℝ≥0∞ := fun s t ↦
      ENNReal.ofReal (Real.exp (-(x * s)) * Real.exp (-(s * (t : ℝ))))
    have hK_m : Measurable (Function.uncurry K) :=
      (((measurable_const.mul measurable_fst).neg.exp.mul
        ((measurable_fst.mul (NNReal.continuous_coe.measurable.comp measurable_snd)).neg.exp
        )).ennreal_ofReal)
    have hexp_int : IntegrableOn (fun s : ℝ ↦ Real.exp (-x * s)) (Ioi 0) :=
      integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0
    have hint_g : IntegrableOn (fun s : ℝ ↦ Real.exp (-(x * s)) * bergLaplaceG r s) (Ioi 0) :=
      (hexp_int.mono'
        (((measurable_const.mul measurable_id).neg.exp.mul
          (measurable_bergLaplaceG' r)).aestronglyMeasurable) (by
            filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
            have hg := bergLaplaceG_bounds hr0 hr1 hs.le
            rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hr0.le.trans hg.1)),
              show Real.exp (-(x * s)) * bergLaplaceG r s =
                bergLaplaceG r s * Real.exp (-x * s) by ring]
            exact mul_le_of_le_one_left (Real.exp_pos _).le hg.2))
    have hlhs : ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * bergLaplaceG r s) =
        ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t : ℝ≥0, K s t ∂(bergMu r) := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_g
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦
          mul_nonneg (Real.exp_pos _).le (hr0.le.trans (bergLaplaceG_bounds hr0 hr1 hs.le).1))]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hint_exp : Integrable (fun t : ℝ≥0 ↦ Real.exp (-(s * (t : ℝ)))) (bergMu r) :=
        MeasureTheory.integrableOn_univ.mp (IntegrableOn.of_bound (measure_lt_top _ _)
          (by fun_prop) 1 (.of_forall fun t ↦ by
            rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
            exact neg_nonpos.mpr (mul_nonneg hs.le t.coe_nonneg)))
      rw [bergLaplaceG_eq_laplaceTransform hr0 hr1 hs.le, TauCeti.laplaceTransform_apply,
        ENNReal.ofReal_mul (Real.exp_pos _).le,
        ofReal_integral_eq_lintegral_ofReal hint_exp (.of_forall fun _ ↦ (Real.exp_pos _).le),
        ← lintegral_const_mul _ (by fun_prop)]
      exact lintegral_congr fun t ↦ (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
    have hrhs : ∫⁻ t : ℝ≥0, (∫⁻ s in Ioi (0 : ℝ), K s t) ∂(bergMu r) =
        ENNReal.ofReal (∫ t : ℝ≥0, (x + (t : ℝ))⁻¹ ∂(bergMu r)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hwt (.of_forall fun _ ↦ by positivity)]
      refine lintegral_congr fun t ↦ ?_
      rw [← integral_exp_neg_mul_inv_add_Ioi hx t.coe_nonneg,
        ofReal_integral_eq_lintegral_ofReal (integrable_exp_neg_mul_inv_add_Ioi x t hx t.coe_nonneg)
          (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)]
    rw [hlhs, lintegral_lintegral_swap hK_m.aemeasurable, hrhs]
  have h1 : 0 ≤ ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * bergLaplaceG r s :=
    setIntegral_nonneg measurableSet_Ioi fun s (hs : 0 < s) ↦
      mul_nonneg (Real.exp_pos _).le (hr0.le.trans (bergLaplaceG_bounds hr0 hr1 hs.le).1)
  have h2 : 0 ≤ ∫ t : ℝ≥0, (x + (t : ℝ))⁻¹ ∂(bergMu r) :=
    integral_nonneg fun _ ↦ by positivity
  rw [hfr31, ((ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hswap).symm]

/-- **Equation `\label{eq:Lap1}` (measure form):** for $0 < r < 1$ and $x > 0$,
`bergFnReal r x / x = TauCeti.laplaceTransform (bergLaplaceGMeasure r) x`. -/
theorem bergFnReal_div_eq_laplaceTransform_measure {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : 0 < x) :
    bergFnReal r x / x = TauCeti.laplaceTransform (bergLaplaceGMeasure r) x := by
  rw [bergFnReal_div_eq_laplaceTransform hr0 hr1 hx, bergLaplaceGMeasure_def,
    laplaceTransform_nnvolume_withDensity (measurable_bergLaplaceG' r)
      fun s (hs : 0 < s) ↦ hr0.le.trans (bergLaplaceG_bounds hr0 hr1 hs.le).1]

/-- For $0 < r < 1$, `bergLaplaceGMeasure r` represents `x ↦ bergFnReal r x / x` by its Laplace
transform on $(0, \infty)$ (`eq:Lap1`). -/
theorem representsLaplaceOnIoi_bergFnReal_div {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.RepresentsLaplaceOnIoi (bergLaplaceGMeasure r) (fun x ↦ bergFnReal r x / x) := by
  refine TauCeti.representsLaplaceOnIoi_iff.mpr ⟨fun x hx ↦ ?_, fun _ hx ↦
    bergFnReal_div_eq_laplaceTransform_measure hr0 hr1 hx⟩
  refine integrable_nnvolume_withDensity_exp (measurable_bergLaplaceG' r)
    (fun s (hs : 0 < s) ↦ hr0.le.trans (bergLaplaceG_bounds hr0 hr1 hs.le).1) ?_
  refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hx) 0).mono'
    (((measurable_const.mul measurable_id).neg.exp.mul
      (measurable_bergLaplaceG' r)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  have hg := bergLaplaceG_bounds hr0 hr1 hs.le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (hr0.le.trans hg.1)),
    show Real.exp (-(x * s)) * bergLaplaceG r s = bergLaplaceG r s * Real.exp (-x * s) by ring]
  exact mul_le_of_le_one_left (Real.exp_pos _).le hg.2

/-! ### Function $h_r$, finite measure `bergLaplaceHMeasure`, and `\label{eq:Lap2}` -/

/-- The Laplace density $h_r(s) = \mathcal{L}(\omega_{1/r}(r\,\cdot\,))(s) = \int_1^\infty e^{-s t}
\omega_{1/r}(r t)\, dt$ on $(0, \infty)$ appearing in Equation `\label{eq:Lap2}`. -/
def bergLaplaceH (r s : ℝ) : ℝ :=
  ∫ t in Ioi (1 : ℝ), Real.exp (-(s * t)) * bergOmega r⁻¹ (r * t)

/-- Definitional unfolding of `bergLaplaceH`. -/
theorem bergLaplaceH_def (r : ℝ) :
    bergLaplaceH r = fun s : ℝ ↦
      ∫ t in Ioi (1 : ℝ), Real.exp (-(s * t)) * bergOmega r⁻¹ (r * t) := by rfl

/-- Pointwise evaluation of `bergLaplaceH`. -/
@[simp, grind =]
theorem bergLaplaceH_apply (r s : ℝ) :
    bergLaplaceH r s = ∫ t in Ioi (1 : ℝ), Real.exp (-(s * t)) * bergOmega r⁻¹ (r * t) := by rfl

theorem bergLaplaceH_nonneg {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 ≤ bergLaplaceH r s := by
  rw [bergLaplaceH_apply]
  exact setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
    mul_nonneg (Real.exp_pos _).le (bergOmega_nonneg ((one_lt_inv₀ hr0).mpr hr1))

/-- Integrability of $t \mapsto \omega_{1/r}(r t) / t$ on $(1, \infty)$ for $0 < r < 1$. -/
private lemma integrableOn_bergOmega_inv_mul_div {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun t : ℝ ↦ bergOmega r⁻¹ (r * t) / t) (Ioi 1) := by
  have h0 := integrableOn_bergOmega_div_Ioi ((one_lt_inv₀ hr0).mpr hr1)
  rw [inv_inv] at h0
  have hint : IntegrableOn (fun t : ℝ ↦ bergOmega r⁻¹ (r * t) / (r * t)) (Ioi 1) :=
    (MeasureTheory.integrableOn_Ioi_comp_mul_left_iff
      (fun u : ℝ ↦ bergOmega r⁻¹ u / u) 1 hr0).mpr (by simpa [mul_one] using h0)
  exact IntegrableOn.congr_fun (hint.const_mul r) (fun t (ht : 1 < t) ↦ by
    field_simp [hr0.ne']) measurableSet_Ioi

/-- Exact $L^1$ moment identity $\int_1^\infty \frac{\omega_{1/r}(r t)}{t}\, dt = r^{-1} - 1$
for $0 < r < 1$ (from `\label{eq:42}` under $u = r t$). -/
theorem integral_bergOmega_inv_mul_div {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ t in Ioi (1 : ℝ), bergOmega r⁻¹ (r * t) / t = r⁻¹ - 1 := by
  have h42 := integral_bergOmega_div ((one_lt_inv₀ hr0).mpr hr1)
  rw [inv_inv] at h42
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ bergOmega r⁻¹ u / u) 1 hr0
  rw [mul_one, h42, smul_eq_mul, ← integral_const_mul] at hchg
  refine (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_).trans hchg
  field_simp [hr0.ne']

private lemma integrableOn_exp_mul_bergOmega_inv {r s : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hs : 0 < s) :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-(s * t)) * bergOmega r⁻¹ (r * t)) (Ioi 1) := by
  have hinv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  refine ((integrableOn_bergOmega_inv_mul_div hr0 hr1).const_mul s⁻¹).mono'
    (((measurable_const.mul measurable_id).neg.exp.mul
      ((measurable_bergOmega' r⁻¹).comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
  have hom := bergOmega_nonneg hinv (t := r * t)
  have ht0 : 0 < t := by linarith
  have hst : Real.exp (-(s * t)) * t ≤ s⁻¹ := by
    rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _), ← mul_le_mul_iff_right₀ hs,
      show s * (s⁻¹ * Real.exp (s * t)) = Real.exp (s * t) by
        rw [← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul]]
    linarith [Real.add_one_le_exp (s * t)]
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hom)]
  calc Real.exp (-(s * t)) * bergOmega r⁻¹ (r * t)
      = (Real.exp (-(s * t)) * t) * (bergOmega r⁻¹ (r * t) / t) := by
          field_simp [ht0.ne']
    _ ≤ s⁻¹ * (bergOmega r⁻¹ (r * t) / t) :=
          mul_le_mul_of_nonneg_right hst (div_nonneg hom ht0.le)

/-- For $0 < r < 1$, `bergLaplaceH r` is continuous on $(0, \infty)$. -/
theorem continuousOn_bergLaplaceH {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (bergLaplaceH r) (Ioi 0) := by
  intro s₀ hs₀
  have hs₀_pos : 0 < s₀ := mem_Ioi.mp hs₀
  let δ : ℝ := s₀ / 2
  have hδ : 0 < δ := half_pos hs₀_pos
  have hint := MeasureTheory.continuousOn_of_dominated
    (F := fun s t ↦ Real.exp (-(s * t)) * bergOmega r⁻¹ (r * t))
    (bound := fun t ↦ δ⁻¹ * (bergOmega r⁻¹ (r * t) / t))
    (μ := volume.restrict (Ioi (1 : ℝ))) (s := Ioi δ)
    (fun s _ ↦ ((measurable_const.mul measurable_id).neg.exp.mul
      ((measurable_bergOmega' r⁻¹).comp (measurable_const.mul measurable_id))).aestronglyMeasurable)
    (fun s hs ↦ ?_) ((integrableOn_bergOmega_inv_mul_div hr0 hr1).const_mul δ⁻¹) ?_
  · exact ((hint.continuousWithinAt (mem_Ioi.mpr (by dsimp [δ]; linarith))).continuousAt
      (isOpen_Ioi.mem_nhds (mem_Ioi.mpr (by dsimp [δ]; linarith)))).continuousWithinAt.congr
      (fun s _ ↦ (bergLaplaceH_apply r s).symm) (bergLaplaceH_apply r s₀).symm
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hom := bergOmega_nonneg ((one_lt_inv₀ hr0).mpr hr1) (t := r * t)
    have ht0 : 0 < t := by linarith
    have hs_pos : δ < s := mem_Ioi.mp hs
    have hdt : Real.exp (-(s * t)) * t ≤ δ⁻¹ := by
      have h1 : Real.exp (-(s * t)) * t ≤ Real.exp (-(δ * t)) * t :=
        mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) ht0.le
      have h2 : Real.exp (-(δ * t)) * t ≤ δ⁻¹ := by
        rw [Real.exp_neg, inv_mul_eq_div, div_le_iff₀ (Real.exp_pos _),
          ← mul_le_mul_iff_right₀ hδ, show δ * (δ⁻¹ * Real.exp (δ * t)) = Real.exp (δ * t) by
            rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]]
        linarith [Real.add_one_le_exp (δ * t)]
      exact h1.trans h2
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le hom)]
    calc Real.exp (-(s * t)) * bergOmega r⁻¹ (r * t)
        = (Real.exp (-(s * t)) * t) * (bergOmega r⁻¹ (r * t) / t) := by field_simp [ht0.ne']
      _ ≤ δ⁻¹ * (bergOmega r⁻¹ (r * t) / t) :=
          mul_le_mul_of_nonneg_right hdt (div_nonneg hom ht0.le)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
    exact (by fun_prop : Continuous fun s : ℝ ↦ Real.exp (-(s * t)) * bergOmega r⁻¹ (r * t))
      |>.continuousOn

private lemma measurable_bergLaplaceH (r : ℝ) : Measurable (bergLaplaceH r) := by
  rw [bergLaplaceH_def]
  exact (((measurable_fst.mul measurable_snd).neg.exp.mul
    ((measurable_bergOmega' r⁻¹).comp
      (measurable_const.mul measurable_snd))).stronglyMeasurable.integral_prod_right').measurable

private lemma lintegral_bergLaplaceH_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (bergLaplaceH r s) = ENNReal.ofReal (r⁻¹ - 1) := by
  have hinv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  let K : ℝ → ℝ → ℝ≥0∞ := fun s t ↦
    ENNReal.ofReal (Real.exp (-(s * t)) * bergOmega r⁻¹ (r * t))
  have hK_m : Measurable (Function.uncurry K) :=
    (((measurable_fst.mul measurable_snd).neg.exp.mul
      ((measurable_bergOmega' r⁻¹).comp (measurable_const.mul measurable_snd))).ennreal_ofReal)
  have hlhs : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (bergLaplaceH r s) =
      ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (1 : ℝ), K s t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    rw [bergLaplaceH_apply, ofReal_integral_eq_lintegral_ofReal
      (integrableOn_exp_mul_bergOmega_inv hr0 hr1 hs)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
        mul_nonneg (Real.exp_pos _).le (bergOmega_nonneg hinv))]
  have hrhs : ∫⁻ t in Ioi (1 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K s t = ENNReal.ofReal (r⁻¹ - 1) := by
    have hinner : ∀ t ∈ Ioi (1 : ℝ),
        ∫⁻ s in Ioi (0 : ℝ), K s t = ENNReal.ofReal (bergOmega r⁻¹ (r * t) / t) := by
      intro t (ht : 1 < t)
      have ht0 : 0 < t := by linarith
      have hom := bergOmega_nonneg hinv (t := r * t)
      have hK_eq : ∀ s : ℝ, K s t =
          ENNReal.ofReal (bergOmega r⁻¹ (r * t)) * ENNReal.ofReal (Real.exp (-t * s)) := by
        intro s
        rw [← ENNReal.ofReal_mul hom]; dsimp only [K]; congr 1; ring
      simp_rw [hK_eq]
      rw [lintegral_const_mul _ (by fun_prop),
        ← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ht0) 0)
          (.of_forall fun _ ↦ (Real.exp_pos _).le),
        integral_exp_mul_Ioi (neg_lt_zero.mpr ht0) 0,
        show -Real.exp (-t * 0) / -t = t⁻¹ by
          simp only [mul_zero, Real.exp_zero, neg_div_neg_eq, one_div],
        ← ENNReal.ofReal_mul hom, div_eq_mul_inv]
    rw [setLIntegral_congr_fun measurableSet_Ioi hinner,
      ← ofReal_integral_eq_lintegral_ofReal (integrableOn_bergOmega_inv_mul_div hr0 hr1)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 1 < t) ↦
          div_nonneg (bergOmega_nonneg hinv) (by linarith)),
      integral_bergOmega_inv_mul_div hr0 hr1]
  rw [hlhs, lintegral_lintegral_swap hK_m.aemeasurable, hrhs]

/-- For $0 < r < 1$, `bergLaplaceH r` is Lebesgue integrable on $(0, \infty)$ with total integral
$r^{-1} - 1$. -/
theorem integrableOn_bergLaplaceH {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (bergLaplaceH r) (Ioi 0) :=
  ⟨(measurable_bergLaplaceH r).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal
      (.of_forall fun _ ↦ bergLaplaceH_nonneg hr0 hr1)).mpr
      ((lintegral_bergLaplaceH_eq hr0 hr1).symm ▸ ENNReal.ofReal_lt_top)⟩

/-- For $0 < r < 1$, $\int_0^\infty h_r(s)\, ds = r^{-1} - 1$. -/
theorem integral_bergLaplaceH {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ∫ s in Ioi (0 : ℝ), bergLaplaceH r s = r⁻¹ - 1 := by
  have h1 : 0 ≤ ∫ s in Ioi (0 : ℝ), bergLaplaceH r s :=
    setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ bergLaplaceH_nonneg hr0 hr1
  have h2 : 0 ≤ r⁻¹ - 1 := sub_nonneg.mpr ((one_lt_inv₀ hr0).mpr hr1).le
  have hof : ENNReal.ofReal (∫ s in Ioi (0 : ℝ), bergLaplaceH r s) = ENNReal.ofReal (r⁻¹ - 1) := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrableOn_bergLaplaceH hr0 hr1)
      (.of_forall fun _ ↦ bergLaplaceH_nonneg hr0 hr1), lintegral_bergLaplaceH_eq hr0 hr1]
  exact (ENNReal.ofReal_eq_ofReal_iff h1 h2).mp hof

/-- The finite measure $h_r(s)\, ds$ on $\mathbb{R}_{\ge 0}$ appearing in Equation
`\label{eq:Lap2}`. -/
def bergLaplaceHMeasure (r : ℝ) : Measure ℝ≥0 :=
  TauCeti.nnvolume.withDensity (fun s : ℝ≥0 ↦ ENNReal.ofReal (bergLaplaceH r s))

/-- Definitional unfolding of `bergLaplaceHMeasure`. -/
theorem bergLaplaceHMeasure_def (r : ℝ) :
    bergLaplaceHMeasure r =
      TauCeti.nnvolume.withDensity (fun s : ℝ≥0 ↦ ENNReal.ofReal (bergLaplaceH r s)) := by rfl

@[simp]
theorem bergLaplaceHMeasure_apply (r : ℝ) {E : Set ℝ≥0} (hE : MeasurableSet E) :
    bergLaplaceHMeasure r E = ∫⁻ s in E, ENNReal.ofReal (bergLaplaceH r s) ∂TauCeti.nnvolume := by
  rw [bergLaplaceHMeasure_def, withDensity_apply _ hE]

theorem isFiniteMeasure_bergLaplaceHMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IsFiniteMeasure (bergLaplaceHMeasure r) := ⟨by
  have hh_m : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal (bergLaplaceH r s)) :=
    ((measurable_bergLaplaceH r).comp NNReal.continuous_coe.measurable).ennreal_ofReal
  rw [bergLaplaceHMeasure_apply r MeasurableSet.univ, setLIntegral_univ,
    ← map_real_toNNReal_volume_Ioi_eq_nnvolume,
    lintegral_map hh_m measurable_real_toNNReal]
  have hcongr : ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (bergLaplaceH r (Real.toNNReal s : ℝ)) =
      ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (bergLaplaceH r s) :=
    setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ by
      rw [Real.coe_toNNReal s hs.le]
  rw [hcongr, lintegral_bergLaplaceH_eq hr0 hr1]
  exact ENNReal.ofReal_lt_top⟩

/-- **Equation `\label{eq:Lap2}` (Stieltjes integral form):** for $0 < r < 1$ and $x > -1$,
$f_{1/r}(r x) = 1 + \int_1^\infty \frac{\omega_{1/r}(r t)}{x + t}\, dt$. -/
theorem bergFnReal_inv_mul_eq_integral_bergOmega {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : -1 < x) :
    bergFnReal r⁻¹ (r * x) = 1 + ∫ t in Ioi (1 : ℝ), bergOmega r⁻¹ (r * t) / (x + t) := by
  have hinv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  have hdom : -(r⁻¹)⁻¹ < r * x := by
    rw [inv_inv]
    simpa [mul_neg] using mul_lt_mul_of_pos_left hx hr0
  rw [bergFnReal_eq_41 hinv hdom, inv_inv]
  congr 1
  have hchg := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u : ℝ ↦ bergOmega r⁻¹ u / (r * x + u)) 1 hr0
  rw [mul_one, smul_eq_mul, ← integral_const_mul] at hchg
  refine hchg.symm.trans (setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_)
  have hxt : x + t ≠ 0 := by linarith
  have hrxt : r * x + r * t ≠ 0 := by
    rw [← mul_add]; exact mul_ne_zero hr0.ne' hxt
  field_simp [hxt, hrxt]

/-- **Equation `\label{eq:Lap2}` (Laplace transform form):** for $0 < r < 1$ and $x > 0$,
$f_{1/r}(r x) = 1 + \mathcal{L}h_r(x) = 1 + \int_0^\infty e^{-x s} h_r(s)\, ds$. -/
theorem bergFnReal_inv_mul_eq_one_add_laplaceTransform {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hx : 0 < x) :
    bergFnReal r⁻¹ (r * x) = 1 + ∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * bergLaplaceH r s := by
  have hinv : 1 < r⁻¹ := (one_lt_inv₀ hr0).mpr hr1
  rw [bergFnReal_inv_mul_eq_integral_bergOmega hr0 hr1 (by linarith)]
  congr 1
  have hint_t : IntegrableOn (fun t : ℝ ↦ bergOmega r⁻¹ (r * t) / (x + t)) (Ioi 1) := by
    refine (integrableOn_bergOmega_inv_mul_div hr0 hr1).mono'
      (((measurable_bergOmega' r⁻¹).comp (measurable_const.mul measurable_id)).div
        (measurable_const.add measurable_id)).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 1 < t)
    have hom := bergOmega_nonneg hinv (t := r * t)
    rw [Real.norm_of_nonneg (div_nonneg hom (by linarith))]
    exact div_le_div_of_nonneg_left hom (by linarith) (by linarith)
  have hint_s : IntegrableOn (fun s : ℝ ↦ Real.exp (-(x * s)) * bergLaplaceH r s) (Ioi 0) := by
    refine (integrableOn_bergLaplaceH hr0 hr1).mono'
      (((measurable_const.mul measurable_id).neg.exp.mul
        (measurable_bergLaplaceH r)).aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (bergLaplaceH_nonneg hr0 hr1))]
    exact mul_le_of_le_one_left (bergLaplaceH_nonneg hr0 hr1)
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx.le hs.le)))
  let K : ℝ → ℝ → ℝ≥0∞ := fun s t ↦
    ENNReal.ofReal (Real.exp (-(x * s)) * (Real.exp (-(s * t)) * bergOmega r⁻¹ (r * t)))
  have hK_m : Measurable (Function.uncurry K) :=
    ((measurable_const.mul measurable_fst).neg.exp.mul
      ((measurable_fst.mul measurable_snd).neg.exp.mul
        ((measurable_bergOmega' r⁻¹).comp
          (measurable_const.mul measurable_snd)))).ennreal_ofReal
  have hlhs : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (bergOmega r⁻¹ (r * t) / (x + t)) =
      ∫⁻ t in Ioi (1 : ℝ), ∫⁻ s in Ioi (0 : ℝ), K s t := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
    have hom := bergOmega_nonneg hinv (t := r * t)
    have hK_eq : ∀ s : ℝ, K s t =
        ENNReal.ofReal (bergOmega r⁻¹ (r * t)) *
          ENNReal.ofReal (Real.exp (-(x * s)) * Real.exp (-(s * t))) := by
      intro s; rw [← ENNReal.ofReal_mul hom]; dsimp only [K]; congr 1; ring
    simp_rw [hK_eq]
    rw [lintegral_const_mul _ (by fun_prop),
      ← ofReal_integral_eq_lintegral_ofReal
        (integrable_exp_neg_mul_inv_add_Ioi x t hx (by linarith))
        (.of_forall fun _ ↦ mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le),
      integral_exp_neg_mul_inv_add_Ioi hx (by linarith), ← ENNReal.ofReal_mul hom, div_eq_mul_inv]
  have hrhs : ∫⁻ s in Ioi (0 : ℝ), ∫⁻ t in Ioi (1 : ℝ), K s t =
      ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * bergLaplaceH r s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_s (.of_forall fun _ ↦
      mul_nonneg (Real.exp_pos _).le (bergLaplaceH_nonneg hr0 hr1))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
    have hm_t : Measurable (fun t : ℝ ↦
        ENNReal.ofReal (Real.exp (-(s * t)) * bergOmega r⁻¹ (r * t))) :=
      ((measurable_const.mul measurable_id).neg.exp.mul
        ((measurable_bergOmega' r⁻¹).comp (measurable_const.mul measurable_id))).ennreal_ofReal
    rw [bergLaplaceH_apply, ENNReal.ofReal_mul (Real.exp_pos _).le,
      ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_mul_bergOmega_inv hr0 hr1 hs)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ _ ↦
          mul_nonneg (Real.exp_pos _).le (bergOmega_nonneg hinv)),
      ← lintegral_const_mul _ hm_t]
    refine setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    dsimp only [K]
    exact ENNReal.ofReal_mul (Real.exp_pos _).le
  have hof : ENNReal.ofReal (∫ t in Ioi (1 : ℝ), bergOmega r⁻¹ (r * t) / (x + t)) =
      ENNReal.ofReal (∫ s in Ioi (0 : ℝ), Real.exp (-(x * s)) * bergLaplaceH r s) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_t (ae_restrict_of_forall_mem measurableSet_Ioi
      fun t (ht : 1 < t) ↦ div_nonneg (bergOmega_nonneg hinv) (by linarith)), hlhs,
      lintegral_lintegral_swap (f := fun t s ↦ K s t) (hK_m.comp measurable_swap).aemeasurable,
      hrhs]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (setIntegral_nonneg measurableSet_Ioi fun t (ht : 1 < t) ↦
      div_nonneg (bergOmega_nonneg hinv) (by linarith))
    (setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      mul_nonneg (Real.exp_pos _).le (bergLaplaceH_nonneg hr0 hr1))).mp hof

/-- For $0 < r < 1$, the finite measure $\delta_0 + h_r(s)\, ds$ represents $x \mapsto
f_{1/r}(r x)$ by its Laplace transform on $[0, \infty)$ (`eq:Lap2`). -/
theorem representsLaplace_bergFnReal_inv_mul {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.RepresentsLaplace (Measure.dirac 0 + bergLaplaceHMeasure r)
      (fun x ↦ bergFnReal r⁻¹ (r * x)) := by
  have _ := isFiniteMeasure_bergLaplaceHMeasure hr0 hr1
  refine TauCeti.representsLaplace_iff.mpr ⟨inferInstance, fun x hx ↦ ?_⟩
  have hdirac_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(x * (s : ℝ)))) (Measure.dirac 0) :=
    integrable_dirac (by simp)
  have hh_int : Integrable (fun s : ℝ≥0 ↦ Real.exp (-(x * (s : ℝ)))) (bergLaplaceHMeasure r) :=
    integrable_nnvolume_withDensity_exp (measurable_bergLaplaceH r)
      (fun _ _ ↦ bergLaplaceH_nonneg hr0 hr1)
      ((integrableOn_bergLaplaceH hr0 hr1).mono'
        (((measurable_const.mul measurable_id).neg.exp.mul
          (measurable_bergLaplaceH r)).aestronglyMeasurable)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun s (hs : 0 < s) ↦ by
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (bergLaplaceH_nonneg hr0 hr1))]
          exact mul_le_of_le_one_left (bergLaplaceH_nonneg hr0 hr1)
            (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hx hs.le)))))
  rw [TauCeti.laplaceTransform_apply, integral_add_measure hdirac_int hh_int, integral_dirac,
    NNReal.coe_zero, mul_zero, neg_zero, Real.exp_zero, ← TauCeti.laplaceTransform_apply,
    bergLaplaceHMeasure_def, laplaceTransform_nnvolume_withDensity (measurable_bergLaplaceH r)
      (fun _ _ ↦ bergLaplaceH_nonneg hr0 hr1)]
  rcases hx.eq_or_lt with rfl | hxpos
  · simp only [mul_zero, zero_mul, neg_zero, Real.exp_zero, one_mul,
      bergFnReal_zero, integral_bergLaplaceH hr0 hr1]
    ring
  · exact bergFnReal_inv_mul_eq_one_add_laplaceTransform hr0 hr1 hxpos

/-- Open-half-line Laplace representation version of `eq:Lap2`. -/
theorem representsLaplaceOnIoi_bergFnReal_inv_mul {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    TauCeti.RepresentsLaplaceOnIoi (Measure.dirac 0 + bergLaplaceHMeasure r)
      (fun x ↦ bergFnReal r⁻¹ (r * x)) :=
  (representsLaplace_bergFnReal_inv_mul hr0 hr1).representsLaplaceOnIoi

/-! ### Measure convolution and Volterra integral equations (`§4`) -/

private lemma sFinite_bergLaplaceGMeasure {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    SFinite (bergLaplaceGMeasure r) :=
  have _ := (representsLaplaceOnIoi_bergFnReal_div hr0 hr1).sigmaFinite
  inferInstance

private lemma integrableOn_bergLaplaceG_mul_bergLaplaceH {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    IntegrableOn (fun s : ℝ ↦ bergLaplaceG r s * bergLaplaceH r (x - s)) (Ioo 0 x) := by
  have hsub : IntegrableOn (fun s : ℝ ↦ bergLaplaceH r (x - s)) (Ioo 0 x) := by
    rcases le_or_gt x 0 with hx0 | hx0
    · simp [Ioo_eq_empty_of_le hx0]
    · have hchg : IntegrableOn (bergLaplaceH r) (Ioo 0 x) :=
        (integrableOn_bergLaplaceH hr0 hr1).mono_set Ioo_subset_Ioi_self
      have hcomp := ((intervalIntegrable_iff_integrableOn_Ioo_of_le hx0.le).mpr
        hchg).comp_sub_left x
      have hcomp2 : IntervalIntegrable (fun s : ℝ ↦ bergLaplaceH r (x - s)) volume 0 x := by
        simpa only [sub_self, sub_zero] using hcomp.symm
      exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hx0.le).mp hcomp2
  refine hsub.mono'
    (((measurable_bergLaplaceG' r).mul
      ((measurable_bergLaplaceH r).comp (measurable_const.sub measurable_id))).aestronglyMeasurable)
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s (hs : s ∈ Ioo 0 x)
  have hg := bergLaplaceG_bounds hr0 hr1 hs.1.le
  have hh := bergLaplaceH_nonneg hr0 hr1 (s := x - s)
  rw [Real.norm_of_nonneg (mul_nonneg (hr0.le.trans hg.1) hh)]
  exact mul_le_of_le_one_left hh hg.2

private lemma continuousOn_volterraConv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (fun x : ℝ ↦
      ∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s)) (Ioi 0) := by
  have heq : ∀ x : ℝ, 0 < x →
      (∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s)) =
        ∫ u in Ioi (0 : ℝ), (if u < x then bergLaplaceG r (x - u) else 0) * bergLaplaceH r u := by
    intro x hx
    have h_int_u : IntegrableOn (fun u : ℝ ↦ bergLaplaceG r (x - u) * bergLaplaceH r u)
        (Ioo 0 x) := by
      refine ((integrableOn_bergLaplaceH hr0 hr1).mono_set Ioo_subset_Ioi_self).mono'
        ((((measurable_bergLaplaceG' r).comp (measurable_const.sub measurable_id)).mul
          (measurable_bergLaplaceH r)).aestronglyMeasurable) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with u (hu : u ∈ Ioo 0 x)
      have hg := bergLaplaceG_bounds hr0 hr1 (sub_nonneg.mpr hu.2.le)
      have hh := bergLaplaceH_nonneg hr0 hr1 (s := u)
      rw [Real.norm_of_nonneg (mul_nonneg (hr0.le.trans hg.1) hh)]
      exact mul_le_of_le_one_left hh hg.2
    have h1 := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ bergLaplaceG r s * bergLaplaceH r (x - s)) x (a := 0) (b := x)
    simp only [sub_self, sub_zero, sub_sub_cancel] at h1
    have h2 : (∫ u in (0 : ℝ)..x, bergLaplaceG r (x - u) * bergLaplaceH r u) =
        ∫ u in Ioo (0 : ℝ) x, bergLaplaceG r (x - u) * bergLaplaceH r u := by
      rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
    have h3 : (∫ s in (0 : ℝ)..x, bergLaplaceG r s * bergLaplaceH r (x - s)) =
        ∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s) := by
      rw [intervalIntegral.integral_of_le hx.le, integral_Ioc_eq_integral_Ioo]
    have h4 : ∫ u in Ioi (0 : ℝ), (if u < x then bergLaplaceG r (x - u) else 0) *
          bergLaplaceH r u =
        ∫ u in Ioo (0 : ℝ) x, bergLaplaceG r (x - u) * bergLaplaceH r u := by
      rw [← integral_indicator measurableSet_Ioo, ← integral_indicator measurableSet_Ioi]
      congr 1; ext u; by_cases h0 : 0 < u <;> by_cases hx' : u < x <;> simp [h0, hx']
    rw [h4, ← h2, h1, h3]
  refine ContinuousOn.congr ?_ (fun x hx ↦ heq x (mem_Ioi.mp hx))
  intro x hx
  have hx0 : 0 < x := mem_Ioi.mp hx
  rw [continuousWithinAt_iff_continuousAt (isOpen_Ioi.mem_nhds hx0)]
  refine tendsto_integral_filter_of_dominated_convergence (bergLaplaceH r)
    (.of_forall fun y ↦ ((Measurable.ite (measurableSet_lt measurable_id measurable_const)
      ((measurable_bergLaplaceG' r).comp (measurable_const.sub measurable_id))
      measurable_const).mul (measurable_bergLaplaceH r)).aestronglyMeasurable)
    ?_ (integrableOn_bergLaplaceH hr0 hr1) ?_
  · filter_upwards with y
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hh := bergLaplaceH_nonneg hr0 hr1 (s := u)
    by_cases huy : u < y
    · have hg := bergLaplaceG_bounds hr0 hr1 (sub_nonneg.mpr huy.le)
      simp only [huy, ↓reduceIte]
      rw [Real.norm_of_nonneg (mul_nonneg (hr0.le.trans hg.1) hh)]
      exact mul_le_of_le_one_left hh hg.2
    · simp only [huy, ↓reduceIte, zero_mul, norm_zero]; exact hh
  · have hne : ∀ᵐ u ∂(volume.restrict (Ioi (0 : ℝ))), u ≠ x :=
      ae_restrict_of_ae (ae_iff.mpr (by simp))
    filter_upwards [hne, ae_restrict_mem measurableSet_Ioi] with u hux (hu : 0 < u)
    rcases lt_or_gt_of_ne hux with hlt | hgt
    · have hcont_g : ContinuousAt (fun y : ℝ ↦ bergLaplaceG r (y - u)) x :=
        (((continuousOn_bergLaplaceG hr0 hr1).mono Ioi_subset_Ici_self).continuousAt
          (isOpen_Ioi.mem_nhds (sub_pos.mpr hlt))).comp_of_eq (by fun_prop) rfl
      have hev :
          (fun y : ℝ ↦ (if u < y then bergLaplaceG r (y - u) else 0) * bergLaplaceH r u) =ᶠ[𝓝 x]
            fun y ↦ bergLaplaceG r (y - u) * bergLaplaceH r u := by
        filter_upwards [eventually_gt_nhds hlt] with y hy; simp only [hy, ↓reduceIte]
      simp only [hlt, ↓reduceIte]
      exact (hcont_g.mul continuousAt_const).tendsto.congr' hev.symm
    · have hev :
          (fun y : ℝ ↦ (if u < y then bergLaplaceG r (y - u) else 0) * bergLaplaceH r u) =ᶠ[𝓝 x]
            fun _ ↦ 0 := by
        filter_upwards [eventually_lt_nhds hgt] with y hy
        simp only [not_lt.mpr hy.le, ↓reduceIte, zero_mul]
      simp only [not_lt.mpr hgt.le, ↓reduceIte, zero_mul]
      exact tendsto_const_nhds.congr' hev.symm

private lemma measurable_volterraConv {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Measurable (fun x : ℝ ↦ ∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s)) := by
  have hind : (fun x : ℝ ↦ ∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s)) =
      (Ioi (0 : ℝ)).piecewise (fun x : ℝ ↦
        ∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s)) (fun _ ↦ 0) := by
    ext x
    by_cases hx : 0 < x
    · simp [Set.piecewise, hx]
    · simp [Set.piecewise, hx]
  rw [hind]
  exact (continuousOn_volterraConv hr0 hr1).measurable_piecewise continuousOn_const
    measurableSet_Ioi

private lemma continuousOn_volterraRHS {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ContinuousOn (fun x : ℝ ↦ bergLaplaceG r x +
      ∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s)) (Ioi 0) :=
  ((continuousOn_bergLaplaceG hr0 hr1).mono Ioi_subset_Ici_self).add
    (continuousOn_volterraConv hr0 hr1)

/-- Exact density representation of $g_r \star (\delta_0 + h_r)$ with respect to half-line
Lebesgue measure `TauCeti.nnvolume`:
$(g_r \star (\delta_0 + h_r))(dx) = \left(g_r(x) + \int_0^x g_r(s) h_r(x - s)\, ds\right) dx$. -/
theorem bergLaplaceGMeasure_conv_eq_withDensity {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    bergLaplaceGMeasure r ∗ (Measure.dirac 0 + bergLaplaceHMeasure r) =
      TauCeti.nnvolume.withDensity (fun x : ℝ≥0 ↦ ENNReal.ofReal (bergLaplaceG r x +
        ∫ s in Ioo (0 : ℝ) (x : ℝ), bergLaplaceG r s * bergLaplaceH r ((x : ℝ) - s))) := by
  have _ := sFinite_bergLaplaceGMeasure hr0 hr1
  have _ := isFiniteMeasure_bergLaplaceHMeasure hr0 hr1
  have hconv_add : bergLaplaceGMeasure r ∗ (Measure.dirac 0 + bergLaplaceHMeasure r) =
      bergLaplaceGMeasure r + bergLaplaceGMeasure r ∗ bergLaplaceHMeasure r := by
    rw [Measure.conv_add, Measure.conv_dirac_zero]
  ext S hS
  rw [hconv_add, add_apply, bergLaplaceGMeasure_apply r hS]
  have hconv_S : (bergLaplaceGMeasure r ∗ bergLaplaceHMeasure r) S =
      ∫⁻ x in S, ENNReal.ofReal
        (∫ s in Ioo (0 : ℝ) (x : ℝ), bergLaplaceG r s * bergLaplaceH r ((x : ℝ) - s))
        ∂TauCeti.nnvolume := by
    have hind_m : Measurable (S.indicator (1 : ℝ≥0 → ℝ≥0∞)) :=
      measurable_const.indicator hS
    rw [← lintegral_indicator_one hS, Measure.lintegral_conv hind_m]
    have hh_m : Measurable (fun u : ℝ≥0 ↦ ENNReal.ofReal (bergLaplaceH r u)) :=
      ((measurable_bergLaplaceH r).comp NNReal.continuous_coe.measurable).ennreal_ofReal
    have hg_m : Measurable (fun s : ℝ≥0 ↦ ENNReal.ofReal (bergLaplaceG r s)) :=
      ((measurable_bergLaplaceG' r).comp NNReal.continuous_coe.measurable).ennreal_ofReal
    have hinner : ∀ s : ℝ≥0, (∫⁻ u : ℝ≥0, S.indicator 1 (s + u) ∂(bergLaplaceHMeasure r)) =
        ∫⁻ u : ℝ≥0, ENNReal.ofReal (bergLaplaceH r u) * S.indicator 1 (s + u)
          ∂TauCeti.nnvolume := fun s ↦ by
      have hind_add : Measurable (fun u : ℝ≥0 ↦ S.indicator (1 : ℝ≥0 → ℝ≥0∞) (s + u)) :=
        hind_m.comp (measurable_const.add measurable_id)
      rw [bergLaplaceHMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
        hh_m.aemeasurable hind_add.aemeasurable]
      simp only [Pi.mul_apply]
    simp_rw [hinner]
    have hind_prod : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦
        S.indicator (1 : ℝ≥0 → ℝ≥0∞) (p.1 + p.2)) :=
      hind_m.comp (measurable_fst.add measurable_snd)
    have hh_snd : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦ ENNReal.ofReal (bergLaplaceH r p.2)) :=
      ((measurable_bergLaplaceH r).comp
        (NNReal.continuous_coe.measurable.comp measurable_snd)).ennreal_ofReal
    have hprod_m : Measurable (fun p : ℝ≥0 × ℝ≥0 ↦
        ENNReal.ofReal (bergLaplaceH r p.2) * S.indicator (1 : ℝ≥0 → ℝ≥0∞) (p.1 + p.2)) :=
      hh_snd.mul hind_prod
    rw [bergLaplaceGMeasure_def, lintegral_withDensity_eq_lintegral_mul₀
      hg_m.aemeasurable ?_]
    · simp only [Pi.mul_apply]
      conv_lhs => rw [← map_real_toNNReal_volume_Ioi_eq_nnvolume]
      have houter_m : Measurable (fun a : ℝ≥0 ↦ ENNReal.ofReal (bergLaplaceG r a) *
          ∫⁻ u : ℝ≥0, ENNReal.ofReal (bergLaplaceH r u) * S.indicator 1 (a + u)
            ∂((volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal)) :=
        hg_m.mul (Measurable.lintegral_prod_right' hprod_m)
      rw [lintegral_map houter_m measurable_real_toNNReal]
      have hsub_u : ∀ s : ℝ, 0 < s →
          (∫⁻ u : ℝ≥0, ENNReal.ofReal (bergLaplaceH r u) * S.indicator 1 (s.toNNReal + u)
            ∂((volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal)) =
          ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (bergLaplaceH r u) *
            S.indicator 1 (Real.toNNReal (s + u)) := fun s hs ↦ by
        have hsub_m : Measurable (fun u : ℝ≥0 ↦
            ENNReal.ofReal (bergLaplaceH r u) * S.indicator 1 (s.toNNReal + u)) :=
          hh_m.mul (hind_m.comp (measurable_const.add measurable_id))
        rw [lintegral_map hsub_m measurable_real_toNNReal]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        rw [Real.coe_toNNReal u hu.le, Real.toNNReal_add hs.le hu.le]
      have hreal1 : (∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (bergLaplaceG r (s.toNNReal : ℝ)) *
            ∫⁻ u : ℝ≥0, ENNReal.ofReal (bergLaplaceH r u) * S.indicator 1 (s.toNNReal + u)
              ∂((volume.restrict (Ioi (0 : ℝ))).map Real.toNNReal)) =
          ∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (bergLaplaceG r s * bergLaplaceH r u) *
              S.indicator 1 (Real.toNNReal (s + u)) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
        have hm_u : Measurable (fun u : ℝ ↦
            ENNReal.ofReal (bergLaplaceH r u) * S.indicator 1 (Real.toNNReal (s + u))) :=
          ((measurable_bergLaplaceH r).ennreal_ofReal).mul
            (hind_m.comp (measurable_real_toNNReal.comp (measurable_const.add measurable_id)))
        rw [Real.coe_toNNReal s hs.le, hsub_u s hs, ← lintegral_const_mul _ hm_u]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
        rw [← mul_assoc, ← ENNReal.ofReal_mul (hr0.le.trans (bergLaplaceG_bounds hr0 hr1 hs.le).1)]
      have hshift : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ u in Ioi (0 : ℝ),
            ENNReal.ofReal (bergLaplaceG r s * bergLaplaceH r u) *
              S.indicator 1 (Real.toNNReal (s + u))) =
          ∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in Ioi s,
            ENNReal.ofReal (bergLaplaceG r s * bergLaplaceH r (x - s)) *
              S.indicator 1 (Real.toNNReal x) := by
        refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
        rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioi]
        conv_rhs => rw [← lintegral_add_left_eq_self _ s]
        refine lintegral_congr fun u ↦ ?_
        by_cases hu : 0 < u
        · have hsu : s < s + u := by linarith
          rw [indicator_of_mem (mem_Ioi.mpr hu), indicator_of_mem (mem_Ioi.mpr hsu),
            add_sub_cancel_left]
        · have hsu : ¬ (s < s + u) := by linarith
          rw [indicator_of_notMem (by simpa using hu), indicator_of_notMem (by simpa using hsu)]
      let K : ℝ → ℝ → ℝ≥0∞ := fun s x ↦
        Set.indicator {p : ℝ × ℝ | 0 < p.1 ∧ p.1 < p.2} (fun p ↦
          ENNReal.ofReal (bergLaplaceG r p.1 * bergLaplaceH r (p.2 - p.1)) *
            S.indicator 1 (Real.toNNReal p.2)) (s, x)
      have hK_m : Measurable (Function.uncurry K) := Measurable.indicator
        (((measurable_bergLaplaceG' r).comp measurable_fst |>.mul
          ((measurable_bergLaplaceH r).comp (measurable_snd.sub measurable_fst))).ennreal_ofReal.mul
          (hind_m.comp (measurable_real_toNNReal.comp measurable_snd)))
        ((measurableSet_lt measurable_const measurable_fst).inter
          (measurableSet_lt measurable_fst measurable_snd))
      have hL1 : (∫⁻ s in Ioi (0 : ℝ), ∫⁻ x in Ioi s,
            ENNReal.ofReal (bergLaplaceG r s * bergLaplaceH r (x - s)) *
              S.indicator 1 (Real.toNNReal x)) = ∫⁻ s : ℝ, ∫⁻ x : ℝ, K s x := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun s ↦ ?_
        by_cases hs : 0 < s
        · rw [indicator_of_mem hs, ← lintegral_indicator measurableSet_Ioi]
          refine lintegral_congr fun x ↦ ?_
          by_cases hx : s < x <;> simp [K, hs, hx]
        · rw [indicator_of_notMem hs]; symm
          have hzero : ∀ x : ℝ, K s x = 0 := fun x ↦ by simp [K, hs]
          simp [hzero]
      have hL2 : (∫⁻ x : ℝ, ∫⁻ s : ℝ, K s x) =
          ∫⁻ x in Ioi (0 : ℝ), S.indicator 1 (Real.toNNReal x) *
            ENNReal.ofReal (∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s)) := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun x ↦ ?_
        by_cases hx : 0 < x
        · rw [indicator_of_mem hx]
          have hslice : (fun s : ℝ ↦ K s x) = Set.indicator (Ioo (0 : ℝ) x)
              (fun s ↦ ENNReal.ofReal (bergLaplaceG r s * bergLaplaceH r (x - s)) *
                S.indicator 1 (Real.toNNReal x)) := by
            ext s; by_cases hs : 0 < s ∧ s < x <;> simp [K, hs]
          have hm_sl : Measurable (fun s : ℝ ↦
              ENNReal.ofReal (bergLaplaceG r s * bergLaplaceH r (x - s))) :=
            ((measurable_bergLaplaceG' r).mul ((measurable_bergLaplaceH r).comp
              (measurable_const.sub measurable_id))).ennreal_ofReal
          rw [hslice, lintegral_indicator measurableSet_Ioo, lintegral_mul_const _ hm_sl,
            ← ofReal_integral_eq_lintegral_ofReal
              (integrableOn_bergLaplaceG_mul_bergLaplaceH hr0 hr1)
              (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs ↦ mul_nonneg
                (hr0.le.trans (bergLaplaceG_bounds hr0 hr1 hs.1.le).1)
                (bergLaplaceH_nonneg hr0 hr1)),
            mul_comm]
        · rw [indicator_of_notMem hx]
          have h0 : ∀ s : ℝ, K s x = 0 := fun s ↦ by
            simp only [K, Set.indicator_apply, Set.mem_ofPred_eq]
            split_ifs with h
            · exfalso; linarith
            · rfl
          simp [h0]
      have hm_volt : Measurable (fun y : ℝ≥0 ↦ S.indicator 1 y *
          ENNReal.ofReal (∫ s in Ioo (0 : ℝ) (y : ℝ),
            bergLaplaceG r s * bergLaplaceH r ((y : ℝ) - s))) :=
        hind_m.mul
          (((measurable_volterraConv hr0 hr1).comp NNReal.continuous_coe.measurable).ennreal_ofReal)
      have h_nn : (∫⁻ y : ℝ≥0, S.indicator 1 y *
            ENNReal.ofReal (∫ s in Ioo (0 : ℝ) (y : ℝ),
              bergLaplaceG r s * bergLaplaceH r ((y : ℝ) - s)) ∂TauCeti.nnvolume) =
          ∫⁻ x in Ioi (0 : ℝ), S.indicator 1 (Real.toNNReal x) *
            ENNReal.ofReal (∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s)) := by
        rw [← map_real_toNNReal_volume_Ioi_eq_nnvolume,
          lintegral_map hm_volt measurable_real_toNNReal]
        refine setLIntegral_congr_fun measurableSet_Ioi fun x (hx : 0 < x) ↦ ?_
        rw [Real.coe_toNNReal x hx.le]
      rw [hreal1, hshift, hL1, lintegral_lintegral_swap hK_m.aemeasurable, hL2, ← h_nn,
        ← lintegral_indicator hS]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ S <;> simp [hx]
    · exact (Measurable.lintegral_prod_right' hprod_m).aemeasurable
  let fG : ℝ≥0 → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (bergLaplaceG r x)
  have hfG : Measurable fG :=
    ((measurable_bergLaplaceG' r).comp NNReal.continuous_coe.measurable).ennreal_ofReal
  rw [hconv_S, ← lintegral_add_left hfG, withDensity_apply _ hS]
  refine setLIntegral_congr_fun hS fun x _ ↦ ?_
  have hg0 : 0 ≤ bergLaplaceG r x := hr0.le.trans (bergLaplaceG_bounds hr0 hr1 x.coe_nonneg).1
  have hv0 : 0 ≤ ∫ s in Ioo (0 : ℝ) (x : ℝ), bergLaplaceG r s * bergLaplaceH r ((x : ℝ) - s) :=
    setIntegral_nonneg measurableSet_Ioo fun s hs ↦ mul_nonneg
      (hr0.le.trans (bergLaplaceG_bounds hr0 hr1 hs.1.le).1) (bergLaplaceH_nonneg hr0 hr1)
  exact (ENNReal.ofReal_add hg0 hv0).symm

/-- **Section 4 equivalence (`TFAE`):** for $0 < r < 1$, the following three statements are
equivalent:
1. Equation `\label{eq:Son1}`: $\frac{f_r(x)}{x} f_{1/r}(r x) = \frac{1}{x}$ for all $x > 0$;
2. Measure convolution equation: $g_r \star (\delta_0 + h_r) = m$ (`TauCeti.nnvolume`);
3. Pointwise Volterra integral equation:
   $g_r(x) + \int_0^x g_r(s) h_r(x - s)\, ds = 1$ for all $x > 0$. -/
theorem bergConvolution_tfae {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    List.TFAE [
      (∀ x : ℝ, 0 < x → (bergFnReal r x / x) * bergFnReal r⁻¹ (r * x) = 1 / x),
      bergLaplaceGMeasure r ∗ (Measure.dirac 0 + bergLaplaceHMeasure r) = TauCeti.nnvolume,
      (∀ x : ℝ, 0 < x → bergLaplaceG r x +
        ∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s) = 1)
    ] := by
  tfae_have 1 → 2 := fun hson ↦ by
    have hconv := (representsLaplaceOnIoi_conv (representsLaplaceOnIoi_bergFnReal_div hr0 hr1)
      (representsLaplaceOnIoi_bergFnReal_inv_mul hr0 hr1)).congr fun x hx ↦
        (hson x (mem_Ioi.mp hx)).symm
    exact hconv.unique representsLaplaceOnIoi_nnvolume_one_div
  tfae_have 2 → 3 := fun hmeas x₀ hx₀ ↦ by
    let V : ℝ → ℝ := fun x ↦
      bergLaplaceG r x + ∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s)
    rw [bergLaplaceGMeasure_conv_eq_withDensity hr0 hr1] at hmeas
    by_contra hne
    have hV_cont : ContinuousAt V x₀ :=
      (continuousOn_volterraRHS hr0 hr1).continuousAt (isOpen_Ioi.mem_nhds hx₀)
    have h_ab : ∀ (a b : ℝ), 0 < a → a < b →
        ∫ x in Ioc a b, V x = b - a := fun a b ha hab ↦ by
      let a' : ℝ≥0 := ⟨a, ha.le⟩
      let b' : ℝ≥0 := ⟨b, (ha.trans hab).le⟩
      have hev_meas :
          (TauCeti.nnvolume.withDensity (fun x : ℝ≥0 ↦ ENNReal.ofReal (V x))) (Ioc a' b') =
            TauCeti.nnvolume (Ioc a' b') := congrArg (fun μ ↦ μ (Ioc a' b')) hmeas
      rw [withDensity_apply _ measurableSet_Ioc, TauCeti.nnvolume_Ioc,
        ← ENNReal.ofReal_coe_nnreal, NNReal.coe_sub (show a' ≤ b' from hab.le)] at hev_meas
      have hint_V : IntegrableOn V (Ioc a b) := by
        refine (continuousOn_volterraRHS hr0 hr1 |>.mono fun t (ht : t ∈ Icc a b) ↦
          ha.trans_le ht.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
      have hmap : ∫⁻ x : ℝ≥0 in Ioc a' b', ENNReal.ofReal (V (x : ℝ)) ∂TauCeti.nnvolume =
          ENNReal.ofReal (∫ x in Ioc a b, V x) := by
        have hV_m : Measurable (fun t : ℝ≥0 ↦ ENNReal.ofReal (V t)) :=
          (((measurable_bergLaplaceG' r).add
            (measurable_volterraConv hr0 hr1)).comp NNReal.continuous_coe.measurable).ennreal_ofReal
        rw [← lintegral_indicator measurableSet_Ioc,
          ← map_real_toNNReal_volume_Ioi_eq_nnvolume,
          lintegral_map (hV_m.indicator measurableSet_Ioc) measurable_real_toNNReal]
        · have hsub : (∫⁻ x in Ioi (0 : ℝ), (Ioc a' b').indicator
              (fun t : ℝ≥0 ↦ ENNReal.ofReal (V t)) x.toNNReal) =
              ∫⁻ x in Ioc a b, ENNReal.ofReal (V x) := by
            rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioc]
            refine lintegral_congr fun t ↦ ?_
            by_cases ht0 : 0 < t
            · have hmem : t.toNNReal ∈ Ioc a' b' ↔ t ∈ Ioc a b := by
                rw [mem_Ioc, mem_Ioc, ← NNReal.coe_lt_coe, ← NNReal.coe_le_coe,
                  Real.coe_toNNReal t ht0.le]
                rfl
              by_cases ht : t ∈ Ioc a b
              · simp [ht, ht0, hmem.mpr ht, Real.coe_toNNReal t ht0.le]
              · simp [ht, hmem.not.mpr ht]
            · have hnot : ¬ (t ∈ Ioc a b) := fun h ↦ ht0 (ha.trans h.1)
              simp [ht0, hnot]
          rw [hsub, ← ofReal_integral_eq_lintegral_ofReal hint_V
            (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht ↦ by
              exact add_nonneg (hr0.le.trans (bergLaplaceG_bounds hr0 hr1 (ha.trans ht.1).le).1)
                (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ mul_nonneg
                  (hr0.le.trans (bergLaplaceG_bounds hr0 hr1 hs.1.le).1)
                  (bergLaplaceH_nonneg hr0 hr1)))]
      have hV_nn : 0 ≤ ∫ x in Ioc a b, V x :=
        setIntegral_nonneg measurableSet_Ioc fun t ht ↦
          add_nonneg (hr0.le.trans (bergLaplaceG_bounds hr0 hr1 (ha.trans ht.1).le).1)
            (setIntegral_nonneg measurableSet_Ioo fun s hs ↦ mul_nonneg
              (hr0.le.trans (bergLaplaceG_bounds hr0 hr1 hs.1.le).1)
              (bergLaplaceH_nonneg hr0 hr1))
      rw [hmap] at hev_meas
      exact (ENNReal.ofReal_eq_ofReal_iff hV_nn (sub_nonneg.mpr hab.le)).mp hev_meas
    obtain ⟨δ, hδ, hδ_lt⟩ := Metric.continuousAt_iff.mp hV_cont (|V x₀ - 1| / 2)
      (half_pos (abs_sub_pos.mpr hne))
    let a : ℝ := max (x₀ / 2) (x₀ - δ / 2)
    let b : ℝ := x₀ + δ / 2
    have ha : 0 < a := lt_max_of_lt_left (half_pos hx₀)
    have hab : a < b := by
      dsimp only [a, b]
      exact max_lt (by linarith) (by linarith)
    have hnear : ∀ t ∈ Ioc a b, |V t - V x₀| < |V x₀ - 1| / 2 := fun t ht ↦ by
      have hlt : dist t x₀ < δ := by
        dsimp only [a, b] at ht
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [le_max_right (x₀ / 2) (x₀ - δ / 2), ht.1, ht.2]
      simpa [Real.dist_eq] using hδ_lt hlt
    have hint_V : IntegrableOn V (Ioc a b) :=
      (continuousOn_volterraRHS hr0 hr1 |>.mono fun t (ht : t ∈ Icc a b) ↦
        ha.trans_le ht.1).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    have hV_eq := h_ab a b ha hab
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : ∀ t ∈ Ioc a b, V t ≤ (1 + V x₀) / 2 := fun t ht ↦ by
        have := (abs_lt.mp (hnear t ht)).2
        rw [abs_of_neg (sub_neg.mpr hlt)] at this
        linarith
      have hint_bnd : ∫ t in Ioc a b, V t ≤ ∫ _ in Ioc a b, ((1 + V x₀) / 2 : ℝ) :=
        setIntegral_mono_on hint_V (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          measurableSet_Ioc hle
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le, hV_eq] at hint_bnd
      nlinarith
    · have hge : ∀ t ∈ Ioc a b, (1 + V x₀) / 2 ≤ V t := fun t ht ↦ by
        have := (abs_lt.mp (hnear t ht)).1
        rw [abs_of_pos (sub_pos.mpr hgt)] at this
        linarith
      have hint_bnd : ∫ _ in Ioc a b, ((1 + V x₀) / 2 : ℝ) ≤ ∫ t in Ioc a b, V t :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hint_V
          measurableSet_Ioc hge
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le hab.le, hV_eq] at hint_bnd
      nlinarith
  tfae_have 3 → 1 := fun hvolt ↦ by
    let V : ℝ → ℝ := fun x ↦
      bergLaplaceG r x + ∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s)
    have hwith : bergLaplaceGMeasure r ∗ (Measure.dirac 0 + bergLaplaceHMeasure r) =
        TauCeti.nnvolume := by
      rw [bergLaplaceGMeasure_conv_eq_withDensity hr0 hr1]
      have hzero : TauCeti.nnvolume ({0} : Set ℝ≥0) = 0 := by
        rw [← Set.Icc_self, TauCeti.nnvolume_Icc]; simp
      have hae : (fun x : ℝ≥0 ↦ ENNReal.ofReal (V x)) =ᵐ[TauCeti.nnvolume] 1 := by
        have hpos : ∀ᵐ x : ℝ≥0 ∂TauCeti.nnvolume, 0 < (x : ℝ) := by
          rw [ae_iff]
          refine measure_mono_null (fun x (hx : ¬ 0 < (x : ℝ)) ↦ ?_) hzero
          rw [mem_singleton_iff, ← NNReal.coe_eq_zero]
          exact le_antisymm (not_lt.mp hx) x.coe_nonneg
        filter_upwards [hpos] with x hx
        dsimp only [V]
        rw [hvolt (x : ℝ) hx, ENNReal.ofReal_one, Pi.one_apply]
      rw [withDensity_congr_ae hae, withDensity_one]
    intro x hx
    have hL := congrArg (fun μ ↦ TauCeti.laplaceTransform μ x) hwith
    have _ := sFinite_bergLaplaceGMeasure hr0 hr1
    have _ := isFiniteMeasure_bergLaplaceHMeasure hr0 hr1
    rw [TauCeti.laplaceTransform_conv,
      ← (representsLaplaceOnIoi_bergFnReal_div hr0 hr1).eq_laplaceTransform hx,
      ← (representsLaplaceOnIoi_bergFnReal_inv_mul hr0 hr1).eq_laplaceTransform hx,
      ← representsLaplaceOnIoi_nnvolume_one_div.eq_laplaceTransform hx] at hL
    exact hL
  tfae_finish

/-- **Measure convolution theorem (`§4`):** for $0 < r < 1$,
$g_r \star (\delta_0 + h_r) = m$ (`TauCeti.nnvolume`). -/
theorem bergLaplaceGMeasure_conv_eq_nnvolume {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    bergLaplaceGMeasure r ∗ (Measure.dirac 0 + bergLaplaceHMeasure r) = TauCeti.nnvolume := by
  have hiff := (bergConvolution_tfae hr0 hr1).out 1 2
  exact hiff.mp fun _ hx ↦ bergFnReal_div_mul_inv_self hr0 hx

/-- **Volterra integral equation (`§4`):** for $0 < r < 1$ and $x > 0$,
$g_r(x) + \int_0^x g_r(s) h_r(x - s)\, ds = 1$. -/
theorem bergLaplaceG_add_volterra_eq_one {r x : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hx : 0 < x) :
    bergLaplaceG r x +
      ∫ s in Ioo (0 : ℝ) x, bergLaplaceG r s * bergLaplaceH r (x - s) = 1 := by
  have hiff := (bergConvolution_tfae hr0 hr1).out 1 3
  exact hiff.mp (fun _ hy ↦ bergFnReal_div_mul_inv_self hr0 hy) x hx

end Papers.arxiv_2402_08378

end

end

