module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Daunas, Iñaki Esnaola, Samir M.
   Perlaza, H. Vincent Poor, "Asymmetry of the Relative Entropy in the Regularization of
   Empirical Risk Minimization", arXiv:2410.02833, https://arxiv.org/abs/2410.02833. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Distributions.Uniform.Basic

/-!
# Appendix A Differentiation Under the Integral Sign (`Erratum 8`)

This module formalizes the counterexamples and sharp repaired Leibniz differentiation theorems
for Appendix A (`\label{lemm_ERM_fDR_DiffZero}`, lines 1543–1659) of Daunas, Esnaola, Perlaza,
and Poor (2024), *On the Asymmetry of Relative Entropy Regularization in Empirical Risk
Minimization* (`arXiv:2410.02833v3`).

In Appendix A, `\label{lemm_ERM_fDR_DiffZero}` claims that for any nonnegative `Q`-integrable
measurable functions `g, h : M → ℝ`, the integral
`rHat α := ∫ θ, -Real.log (g θ + α * h θ) ∂Q` is differentiable at `0`, using the false
intermediate assertion (`\label{EqfisLipschitz}`) that `x ↦ -Real.log x` is globally Lipschitz
on `(0, ∞)`.

## Main declarations

* `Papers.arxiv_2410_02833.erratum8_negLog_not_lipschitzOnWith_Ioi`: disproves the intermediate step
  that `fun x : ℝ ↦ -Real.log x` is Lipschitz on `Set.Ioi 0`.
* `Papers.arxiv_2410_02833.erratum8_diffZero_boundary_zero_fails`: boundary counterexample
  (`g = 0, h = 1` on `Measure.dirac ()`) where `rHat 0 = 0` by totalization while `rHat α → +∞`
  as `α → 0⁺`.
* `Papers.arxiv_2410_02833.erratum8_diffZero_fails_on_uniform`: strictly positive, `log`-integrable
  counterexample on `TauCeti.Probability.uniformMeasure 0 1` (`g θ = if θ ≤ 0 then 1 else θ`,
  `h = 1`) where `g, h`, and `-Real.log ∘ g` are all `Q`-integrable yet `rHat` has slope
  tending to `-∞` as `α → 0⁺`, failing both `DifferentiableWithinAt ℝ rHat (Set.Ici 0) 0`
  and `DifferentiableAt ℝ rHat 0`.
* `Papers.arxiv_2410_02833.hasDerivAt_integral_negLog_add_mul`: sharp two-sided Leibniz theorem
  assuming `0 <ᵐ[Q] g`, `Integrable (fun θ ↦ -Real.log (g θ)) Q`, and
  `∃ C ≥ 0, ∀ᵐ θ ∂Q, |h θ| ≤ C * g θ`.
* `Papers.arxiv_2410_02833.hasDerivWithinAt_integral_negLog_add_mul_Ici`: sharp right-hand Leibniz
  theorem on `Set.Ici 0` assuming `∃ c > 0, ∀ᵐ θ ∂Q, c ≤ g θ`,
  `Integrable (fun θ ↦ -Real.log (g θ)) Q`, `0 ≤ᵐ[Q] h`, and `Integrable h Q`.

## Source correspondence

* Appendix A (Lemma 9.1, `\label{lemm_ERM_fDR_DiffZero}`, Eq. `\label{EqHatR_lemmAppx}`,
  Eq. `\label{EqfisLipschitz}`): `Papers.arxiv_2410_02833.erratum8_negLog_not_lipschitzOnWith_Ioi`,
  `Papers.arxiv_2410_02833.erratum8_diffZero_boundary_zero_fails`,
  `Papers.arxiv_2410_02833.erratum8_diffZero_fails_on_uniform`,
  `Papers.arxiv_2410_02833.hasDerivAt_integral_negLog_add_mul`,
  `Papers.arxiv_2410_02833.hasDerivWithinAt_integral_negLog_add_mul_Ici`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped NNReal Topology

namespace Papers.arxiv_2410_02833

/-- **Erratum 8 (Lipschitz claim in Appendix A `\label{EqfisLipschitz}`)**: the function
`x ↦ -Real.log x` is strictly convex and differentiable on `Set.Ioi 0`, yet it is not
Lipschitz continuous on `Set.Ioi 0` with any finite constant `C : ℝ≥0`. -/
theorem erratum8_negLog_not_lipschitzOnWith_Ioi :
    ¬ ∃ C : ℝ≥0, LipschitzOnWith C (fun x : ℝ ↦ -Real.log x) (Set.Ioi 0) := by
  rintro ⟨C, hC⟩
  let x : ℝ := ((C : ℝ) + 2)⁻¹
  let y : ℝ := x * Real.exp (-1)
  have hx0 : 0 < x := by dsimp [x]; positivity
  have hx : x ∈ Set.Ioi 0 := hx0
  have hy : y ∈ Set.Ioi 0 := by change 0 < y; dsimp [y]; positivity
  have hlip := hC.dist_le_mul y hy x hx
  have hdist_f : dist (-Real.log y) (-Real.log x) = 1 := by
    rw [Real.dist_eq, show y = x * Real.exp (-1) from rfl,
      Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
    norm_num
  have hexp_lt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdist_xy : dist y x < x := by
    rw [Real.dist_eq, show y = x * Real.exp (-1) from rfl,
      abs_of_neg (by nlinarith [hx0]), neg_sub]
    nlinarith [Real.exp_pos (-1)]
  have hCx : (C : ℝ) * x < 1 := by
    dsimp [x]
    rw [← div_eq_mul_inv, div_lt_one (by positivity)]
    linarith
  nlinarith [NNReal.coe_nonneg C]

/-- **Erratum 8 (Boundary singularity `g = 0, h = 1`)**: taking `g = 0` and `h = 1` against the
Dirac probability measure `Measure.dirac ()` gives nonnegative integrable functions for which
totalized `-Real.log (g () + 0 * h ()) = 0` while `rHat α = -Real.log α → +∞` as `α → 0⁺`,
destroying continuity and differentiability at `0`. -/
theorem erratum8_diffZero_boundary_zero_fails :
    ∃ (Q : Measure Unit) (_ : IsProbabilityMeasure Q) (g h : Unit → ℝ),
      Measurable g ∧ (∀ θ, 0 ≤ g θ) ∧ Integrable g Q ∧
        Measurable h ∧ (∀ θ, 0 ≤ h θ) ∧ Integrable h Q ∧
        (∫ θ, -Real.log (g θ + 0 * h θ) ∂Q) = 0 ∧
        Tendsto (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q) (𝓝[>] 0) atTop ∧
        ¬ ContinuousWithinAt (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q)
          (Set.Ici 0) 0 ∧
        ¬ DifferentiableAt ℝ (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q) 0 := by
  let Q : Measure Unit := Measure.dirac ()
  let g : Unit → ℝ := fun _ ↦ 0
  let h : Unit → ℝ := fun _ ↦ 1
  have hr_eq : ∀ α : ℝ, ∫ θ, -Real.log (g θ + α * h θ) ∂Q = -Real.log α := fun α ↦ by
    simp [Q, g, h]
  have htend : Tendsto (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q) (𝓝[>] 0) atTop := by
    simp_rw [hr_eq]
    exact tendsto_neg_atTop_iff.mpr Real.tendsto_log_nhdsGT_zero
  have hnc : ¬ ContinuousWithinAt (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q)
      (Set.Ici 0) 0 := by
    intro hc
    have hlim : Tendsto (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q) (𝓝[>] 0) (𝓝 0) := by
      have hsub : Tendsto (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q)
          (𝓝[Set.Ici 0] 0) (𝓝 (∫ θ, -Real.log (g θ + 0 * h θ) ∂Q)) := hc.tendsto
      rw [hr_eq 0, Real.log_zero, neg_zero] at hsub
      exact hsub.mono_left (nhdsWithin_mono 0 Set.Ioi_subset_Ici_self)
    obtain ⟨α, h1, h2⟩ := ((hlim.eventually (Iio_mem_nhds one_pos)).and
      (htend.eventually (eventually_ge_atTop 1))).exists
    linarith
  refine ⟨Q, inferInstance, g, h, measurable_const, fun _ ↦ le_rfl, integrable_dirac (by simp),
    measurable_const, fun _ ↦ zero_le_one, integrable_dirac (by simp), by simpa using hr_eq 0,
    htend, hnc, ?_⟩
  intro hd
  exact hnc hd.continuousAt.continuousWithinAt

private noncomputable def unifPosG (θ : ℝ) : ℝ := if θ ≤ 0 then 1 else θ

private lemma measurable_unifPosG : Measurable unifPosG :=
  Measurable.ite measurableSet_Iic measurable_const measurable_id

private lemma unifPosG_pos (θ : ℝ) : 0 < unifPosG θ := by
  by_cases hθ : θ ≤ 0
  · simp [unifPosG, hθ]
  · simp [unifPosG, hθ]
    linarith

private lemma integrable_unifPosG :
    Integrable unifPosG (TauCeti.Probability.uniformMeasure 0 1) := by
  refine TauCeti.Probability.integrable_uniformMeasure ?_
  refine (continuousOn_id.integrableOn_Icc.mono_set Ioc_subset_Icc_self).congr_fun
    (fun θ hθ ↦ ?_) measurableSet_Ioc
  simp [unifPosG, not_le.mpr hθ.1]

private lemma integrable_negLog_unifPosG :
    Integrable (fun θ ↦ -Real.log (unifPosG θ)) (TauCeti.Probability.uniformMeasure 0 1) := by
  refine TauCeti.Probability.integrable_uniformMeasure ?_
  have hlog_on : IntegrableOn Real.log (Set.Ioc 0 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp
      intervalIntegral.intervalIntegrable_log'
  refine hlog_on.neg.congr_fun (fun θ hθ ↦ ?_) measurableSet_Ioc
  simp [unifPosG, not_le.mpr hθ.1]

private lemma integrable_negLog_unifPosG_add {α : ℝ} (hα : 0 < α) :
    Integrable (fun θ ↦ -Real.log (unifPosG θ + α * 1))
      (TauCeti.Probability.uniformMeasure 0 1) := by
  refine Integrable.of_mem_Icc (-|Real.log α| - |Real.log (1 + α)|)
    (|Real.log α| + |Real.log (1 + α)|)
    (Real.measurable_log.comp
      (measurable_unifPosG.add (measurable_const.mul measurable_const))).neg.aemeasurable ?_
  filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with θ hθ
  have hg : unifPosG θ = θ := by simp [unifPosG, not_le.mpr hθ.1]
  have hlo : Real.log α ≤ Real.log (unifPosG θ + α * 1) := by
    rw [hg, mul_one]
    exact Real.log_le_log hα (by linarith [hθ.1])
  have hhi : Real.log (unifPosG θ + α * 1) ≤ Real.log (1 + α) := by
    rw [hg, mul_one]
    exact Real.log_le_log (by linarith [hθ.1]) (by linarith [hθ.2])
  have habs1 : |Real.log (unifPosG θ + α * 1)| ≤ |Real.log α| + |Real.log (1 + α)| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [neg_abs_le (Real.log α), abs_nonneg (Real.log (1 + α))]
    · linarith [le_abs_self (Real.log (1 + α)), abs_nonneg (Real.log α)]
  have habs2 := abs_le.mp habs1
  exact ⟨by linarith, by linarith⟩

private lemma unifPosG_slope_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    slope (fun t : ℝ ↦
      ∫ θ, -Real.log (unifPosG θ + t * 1) ∂TauCeti.Probability.uniformMeasure 0 1) 0 α ≤
      (2 : ℝ)⁻¹ * Real.log α := by
  let Q := TauCeti.Probability.uniformMeasure 0 1
  let d : ℝ → ℝ := fun θ ↦ α⁻¹ * (-Real.log (unifPosG θ + α * 1) - (-Real.log (unifPosG θ)))
  let ind : ℝ → ℝ := Set.indicator (Set.Ioc α 1) (fun θ ↦ -(2 * θ)⁻¹)
  have hslope_eq : slope (fun t : ℝ ↦ ∫ θ, -Real.log (unifPosG θ + t * 1) ∂Q) 0 α =
      ∫ θ, d θ ∂Q := by
    rw [slope_def_field, sub_zero,
      show ∫ θ, -Real.log (unifPosG θ + 0 * 1) ∂Q = ∫ θ, -Real.log (unifPosG θ) ∂Q by
        simp only [zero_mul, add_zero],
      ← integral_sub (integrable_negLog_unifPosG_add hα0) integrable_negLog_unifPosG,
      div_eq_inv_mul, ← integral_const_mul]
  have hind_int : Integrable ind Q := by
    refine Integrable.of_mem_Icc (-(2 * α)⁻¹) 0 ?_ ?_
    · exact ((measurable_const.mul measurable_id).inv.neg.indicator
        measurableSet_Ioc).aemeasurable
    · refine ae_of_all _ fun θ ↦ ?_
      dsimp only [ind]
      by_cases hθ : θ ∈ Set.Ioc α 1
      · rw [Set.indicator_of_mem hθ]
        have hpos : 0 < 2 * α := by positivity
        have hle : 2 * α ≤ 2 * θ := by linarith [hθ.1]
        have hinv : (2 * θ)⁻¹ ≤ (2 * α)⁻¹ := inv_anti₀ hpos hle
        exact ⟨by linarith, neg_nonpos.mpr (inv_nonneg.mpr (by linarith))⟩
      · rw [Set.indicator_of_notMem hθ]
        exact ⟨neg_nonpos.mpr (by positivity), le_rfl⟩
  have hd_int : Integrable d Q :=
    ((integrable_negLog_unifPosG_add hα0).sub integrable_negLog_unifPosG).const_mul α⁻¹
  have hle_ae : d ≤ᵐ[Q] ind := by
    filter_upwards [TauCeti.Probability.ae_mem_Ioc_uniformMeasure] with θ hθ
    have hg : unifPosG θ = θ := by simp [unifPosG, not_le.mpr hθ.1]
    have hθ_pos : 0 < θ := hθ.1
    dsimp only [ind]
    by_cases hmem : θ ∈ Set.Ioc α 1
    · rw [Set.indicator_of_mem hmem]
      have hratio : 0 < (θ + α) / θ := by positivity
      have hlog_lb : α / (2 * θ) ≤ Real.log ((θ + α) / θ) := by
        have h1 := Real.one_sub_inv_le_log_of_pos hratio
        rw [inv_div] at h1
        have hsub : 1 - θ / (θ + α) = α / (θ + α) := by field_simp; ring
        have hle2 : α / (2 * θ) ≤ α / (θ + α) :=
          div_le_div_of_nonneg_left hα0.le (by positivity) (by linarith [hmem.1])
        linarith
      have hd_eq : d θ = -(α⁻¹ * Real.log ((θ + α) / θ)) := by
        dsimp [d]
        rw [hg, mul_one, Real.log_div (by positivity) hθ_pos.ne']
        ring
      have hmul : (2 * θ)⁻¹ ≤ α⁻¹ * Real.log ((θ + α) / θ) := by
        calc
          (2 * θ)⁻¹ = α⁻¹ * (α / (2 * θ)) := by field_simp
          _ ≤ α⁻¹ * Real.log ((θ + α) / θ) := mul_le_mul_of_nonneg_left hlog_lb (by positivity)
      linarith
    · rw [Set.indicator_of_notMem hmem]
      dsimp [d]
      rw [hg, mul_one]
      have hle_log : Real.log θ ≤ Real.log (θ + α) :=
        Real.log_le_log hθ_pos (by linarith)
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hα0.le) (by linarith)
  have hind_eq : ∫ θ, ind θ ∂Q = (2 : ℝ)⁻¹ * Real.log α := by
    rw [show Q = TauCeti.Probability.uniformMeasure 0 1 from rfl,
      TauCeti.Probability.integral_uniformMeasure zero_le_one]
    simp only [sub_zero, inv_one, one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one]
    have hrestrict : (∫ θ in Set.Ioc 0 1, ind θ) = ∫ θ in Set.Ioc α 1, -(2 * θ)⁻¹ := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        Set.inter_eq_left.mpr (Set.Ioc_subset_Ioc_left hα0.le)]
    rw [hrestrict, ← intervalIntegral.integral_of_le hα1.le]
    have hfn : (fun θ : ℝ ↦ -(2 * θ)⁻¹) = fun θ : ℝ ↦ -(2 : ℝ)⁻¹ * θ⁻¹ := by
      ext θ; rw [mul_inv]; ring
    rw [hfn, intervalIntegral.integral_const_mul, integral_inv_of_pos hα0 zero_lt_one,
      one_div, Real.log_inv]
    ring
  calc
    slope (fun t : ℝ ↦ ∫ θ, -Real.log (unifPosG θ + t * 1) ∂Q) 0 α = ∫ θ, d θ ∂Q := hslope_eq
    _ ≤ ∫ θ, ind θ ∂Q := integral_mono_ae hd_int hind_int hle_ae
    _ = (2 : ℝ)⁻¹ * Real.log α := hind_eq

/-- **Erratum 8 (Appendix A counterexample `\label{lemm_ERM_fDR_DiffZero}`)**: even on the standard
uniform probability measure `Q = uniformMeasure 0 1` with `g θ = if θ ≤ 0 then 1 else θ` (strictly
positive everywhere, bounded, `Q`-integrable, and even `-Real.log ∘ g` is `Q`-integrable!) and
`h θ = 1`, the integral `α ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q` has right-hand difference
quotients diverging to `-∞` as `α → 0⁺`, so it is neither right-differentiable on `Set.Ici 0`
nor differentiable at `0`. -/
theorem erratum8_diffZero_fails_on_uniform :
    ∃ (Q : Measure ℝ) (_ : IsProbabilityMeasure Q) (g h : ℝ → ℝ),
      Measurable g ∧ (∀ θ, 0 < g θ) ∧ Integrable g Q ∧
        Integrable (fun θ ↦ -Real.log (g θ)) Q ∧
        Measurable h ∧ (∀ θ, 0 ≤ h θ) ∧ Integrable h Q ∧
        ¬ DifferentiableWithinAt ℝ (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q)
          (Set.Ici 0) 0 ∧
        ¬ DifferentiableAt ℝ (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q) 0 := by
  let Q := TauCeti.Probability.uniformMeasure 0 1
  let rHat : ℝ → ℝ := fun α ↦ ∫ θ, -Real.log (unifPosG θ + α * 1) ∂Q
  have hbot : Tendsto (slope rHat 0) (𝓝[>] 0) atBot := by
    rw [tendsto_atBot]
    intro M
    have hlog_bot : Tendsto (fun α : ℝ ↦ (2 : ℝ)⁻¹ * Real.log α) (𝓝[>] 0) atBot :=
      (tendsto_const_mul_atBot_of_pos (by norm_num : (0 : ℝ) < 2⁻¹)).mpr
        Real.tendsto_log_nhdsGT_zero
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one, hlog_bot.eventually_le_atBot M] with α hα hM
    exact (unifPosG_slope_le hα.1 hα.2).trans hM
  have hndiff_ici : ¬ DifferentiableWithinAt ℝ rHat (Set.Ici 0) 0 := by
    intro hd
    have htend : Tendsto (slope rHat 0) (𝓝[>] 0) (𝓝 (derivWithin rHat (Set.Ici 0) 0)) := by
      have hioi : HasDerivWithinAt rHat (derivWithin rHat (Set.Ici 0) 0) (Set.Ioi 0) 0 :=
        hasDerivWithinAt_Ioi_iff_Ici.mpr hd.hasDerivWithinAt
      exact (hasDerivWithinAt_iff_tendsto_slope' (by simp)).mp hioi
    let c := derivWithin rHat (Set.Ici 0) 0
    obtain ⟨α, h1, h2⟩ := ((htend.eventually (lt_mem_nhds (by linarith : c - 1 < c))).and
      (hbot.eventually (eventually_le_atBot (c - 1)))).exists
    linarith
  refine ⟨Q, inferInstance, unifPosG, fun _ ↦ 1, measurable_unifPosG, unifPosG_pos,
    integrable_unifPosG, integrable_negLog_unifPosG, measurable_const, fun _ ↦ zero_le_one,
    integrable_const 1, hndiff_ici, fun hd ↦ hndiff_ici hd.differentiableWithinAt⟩

/-- **Sharp repaired Appendix A Leibniz theorem (two-sided)**: over any finite measure `Q`, if
`g, h : M → ℝ` are `Q`-a.e. strongly measurable with `∀ᵐ θ ∂Q, 0 < g θ`,
`Integrable (fun θ ↦ -Real.log (g θ)) Q`, and `∃ C ≥ 0, ∀ᵐ θ ∂Q, |h θ| ≤ C * g θ`, then
`h / g` is `Q`-integrable and `α ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q` is differentiable at `0`
with derivative `-(∫ θ, h θ / g θ ∂Q)`. -/
theorem hasDerivAt_integral_negLog_add_mul {M : Type*} [MeasurableSpace M]
    {Q : Measure M} [IsFiniteMeasure Q] {g h : M → ℝ}
    (hg_meas : AEStronglyMeasurable g Q) (hh_meas : AEStronglyMeasurable h Q)
    (hg_pos : ∀ᵐ θ ∂Q, 0 < g θ) (hlog_int : Integrable (fun θ ↦ -Real.log (g θ)) Q)
    (hdom : ∃ C : ℝ, 0 ≤ C ∧ ∀ᵐ θ ∂Q, |h θ| ≤ C * g θ) :
    Integrable (fun θ ↦ h θ / g θ) Q ∧
      HasDerivAt (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q)
        (-(∫ θ, h θ / g θ ∂Q)) 0 := by
  rcases hdom with ⟨C, -, hC⟩
  let C₀ : ℝ := max C 1
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let ε : ℝ := (2 * C₀)⁻¹
  have hε_pos : 0 < ε := by positivity
  let F : ℝ → M → ℝ := fun α θ ↦ -Real.log (g θ + α * h θ)
  let F' : ℝ → M → ℝ := fun α θ ↦ -(h θ / (g θ + α * h θ))
  have hF_meas : ∀ᶠ α in 𝓝 (0 : ℝ), AEStronglyMeasurable (F α) Q :=
    Filter.Eventually.of_forall fun α ↦ (Real.measurable_log.comp_aemeasurable
      (hg_meas.aemeasurable.add (hh_meas.aemeasurable.const_mul α))).neg.aestronglyMeasurable
  have hF_int : Integrable (F 0) Q := by simpa [F] using hlog_int
  have hF'_meas : AEStronglyMeasurable (F' 0) Q := by
    have h0 : F' 0 = fun θ ↦ -(h θ / g θ) := by ext θ; simp [F']
    rw [h0]
    exact (hh_meas.aemeasurable.div hg_meas.aemeasurable).neg.aestronglyMeasurable
  have hgood : ∀ᵐ θ ∂Q, ∀ α ∈ Metric.ball (0 : ℝ) ε,
      (1 / 2 : ℝ) * g θ ≤ g θ + α * h θ ∧ 0 < g θ + α * h θ := by
    filter_upwards [hg_pos, hC] with θ hθ_pos hθ_C α hα
    have hα_lt : |α| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using hα
    have hC₀_le : |h θ| ≤ C₀ * g θ :=
      hθ_C.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hθ_pos.le)
    have hmul : |α * h θ| ≤ (1 / 2 : ℝ) * g θ := by
      calc
        |α * h θ| = |α| * |h θ| := abs_mul α (h θ)
        _ ≤ ε * (C₀ * g θ) := mul_le_mul hα_lt.le hC₀_le (abs_nonneg _) hε_pos.le
        _ = (1 / 2 : ℝ) * g θ := by dsimp [ε]; field_simp
    have hlow : (1 / 2 : ℝ) * g θ ≤ g θ + α * h θ := by linarith [(abs_le.mp hmul).1]
    exact ⟨hlow, lt_of_lt_of_le (by positivity) hlow⟩
  have h_bound : ∀ᵐ θ ∂Q, ∀ α ∈ Metric.ball (0 : ℝ) ε, ‖F' α θ‖ ≤ 2 * C₀ := by
    filter_upwards [hg_pos, hC, hgood] with θ hθ_pos hθ_C hθ_good α hα
    obtain ⟨hlow, hpos⟩ := hθ_good α hα
    have hC₀_le : |h θ| ≤ C₀ * g θ :=
      hθ_C.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) hθ_pos.le)
    rw [Real.norm_eq_abs]
    dsimp [F']
    rw [abs_neg, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
    calc
      |h θ| ≤ C₀ * g θ := hC₀_le
      _ = (2 * C₀) * ((1 / 2 : ℝ) * g θ) := by ring
      _ ≤ (2 * C₀) * (g θ + α * h θ) := mul_le_mul_of_nonneg_left hlow (by positivity)
  have h_diff : ∀ᵐ θ ∂Q, ∀ α ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun x ↦ F x θ) (F' α θ) α := by
    filter_upwards [hgood] with θ hθ_good α hα
    have hpos := (hθ_good α hα).2
    have hlin : HasDerivAt (fun x : ℝ ↦ g θ + x * h θ) (h θ) α := by
      simpa using (hasDerivAt_id α |>.mul_const (h θ)).const_add (g θ)
    exact (hlin.log hpos.ne').neg
  obtain ⟨hF'0_int, hderiv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds 0 hε_pos) hF_meas hF_int hF'_meas h_bound (integrable_const _) h_diff
  have hint_div : Integrable (fun θ ↦ h θ / g θ) Q := by simpa [F'] using hF'0_int.neg
  have hderiv' : HasDerivAt (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q)
      (-(∫ θ, h θ / g θ ∂Q)) 0 := by
    have hF'eq : ∫ θ, F' 0 θ ∂Q = -(∫ θ, h θ / g θ ∂Q) := by simp [F', integral_neg]
    rwa [hF'eq] at hderiv
  exact ⟨hint_div, hderiv'⟩

/-- **Sharp repaired Appendix A Leibniz theorem (right-hand `Set.Ici 0`)**: if `g` is bounded
below `Q`-a.e. by `c > 0`, `Integrable (fun θ ↦ -Real.log (g θ)) Q`, `0 ≤ᵐ[Q] h`, and
`Integrable h Q`, then `h / g` is `Q`-integrable and `α ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q`
is right-differentiable at `0` on `Set.Ici 0` with right derivative `-(∫ θ, h θ / g θ ∂Q)`. -/
theorem hasDerivWithinAt_integral_negLog_add_mul_Ici {M : Type*} [MeasurableSpace M]
    {Q : Measure M} {g h : M → ℝ}
    (hg_meas : AEStronglyMeasurable g Q) (hh_meas : AEStronglyMeasurable h Q)
    (hc : ∃ c : ℝ, 0 < c ∧ ∀ᵐ θ ∂Q, c ≤ g θ)
    (hlog_int : Integrable (fun θ ↦ -Real.log (g θ)) Q)
    (hh_nonneg : 0 ≤ᵐ[Q] h) (hh_int : Integrable h Q) :
    Integrable (fun θ ↦ h θ / g θ) Q ∧
      HasDerivWithinAt (fun α : ℝ ↦ ∫ θ, -Real.log (g θ + α * h θ) ∂Q)
        (-(∫ θ, h θ / g θ ∂Q)) (Set.Ici 0) 0 := by
  rcases hc with ⟨c, hc_pos, hc_ae⟩
  let F : ℝ → M → ℝ := fun α θ ↦ -Real.log (g θ + α * h θ)
  let G : ℝ → M → ℝ := fun α θ ↦ α⁻¹ * (F α θ - F 0 θ)
  have hdiff_bound : ∀ {α : ℝ}, 0 ≤ α → ∀ᵐ θ ∂Q,
      0 ≤ Real.log (g θ + α * h θ) - Real.log (g θ) ∧
        Real.log (g θ + α * h θ) - Real.log (g θ) ≤ α * (c⁻¹ * h θ) := by
    intro α hα
    filter_upwards [hc_ae, hh_nonneg] with θ hθ_c hθ_nn
    have hθ_pos : 0 < g θ := lt_of_lt_of_le hc_pos hθ_c
    have hle : g θ ≤ g θ + α * h θ := le_add_of_nonneg_right (mul_nonneg hα hθ_nn)
    have hlog_nn : 0 ≤ Real.log (g θ + α * h θ) - Real.log (g θ) :=
      sub_nonneg.mpr (Real.log_le_log hθ_pos hle)
    have hdiv_pos : 0 < (g θ + α * h θ) / g θ := div_pos (lt_of_lt_of_le hθ_pos hle) hθ_pos
    have hsub_eq : Real.log (g θ + α * h θ) - Real.log (g θ) =
        Real.log ((g θ + α * h θ) / g θ) :=
      (Real.log_div (lt_of_lt_of_le hθ_pos hle).ne' hθ_pos.ne').symm
    have hlog_ub : Real.log ((g θ + α * h θ) / g θ) ≤ α * h θ / g θ := by
      have h1 := Real.log_le_sub_one_of_pos hdiv_pos
      have h2 : (g θ + α * h θ) / g θ - 1 = α * h θ / g θ := by field_simp; ring
      linarith
    have hdiv_le : α * h θ / g θ ≤ α * (c⁻¹ * h θ) := by
      rw [show α * (c⁻¹ * h θ) = α * h θ / c by rw [div_eq_inv_mul]; ring]
      exact div_le_div_of_nonneg_left (mul_nonneg hα hθ_nn) hc_pos hθ_c
    exact ⟨hlog_nn, by linarith⟩
  have hF_int : ∀ {α : ℝ}, 0 ≤ α → Integrable (F α) Q := fun {α} hα ↦ by
    have hsub_int : Integrable (fun θ ↦ Real.log (g θ + α * h θ) - Real.log (g θ)) Q := by
      refine (hh_int.const_mul c⁻¹ |>.const_mul α).mono' ?_ ?_
      · exact ((Real.measurable_log.comp_aemeasurable
          (hg_meas.aemeasurable.add (hh_meas.aemeasurable.const_mul α))).sub
          (Real.measurable_log.comp_aemeasurable hg_meas.aemeasurable)).aestronglyMeasurable
      · filter_upwards [hdiff_bound hα] with θ hθ
        rw [Real.norm_of_nonneg hθ.1]
        exact hθ.2
    have hF_eq : F α = fun θ ↦ F 0 θ - (Real.log (g θ + α * h θ) - Real.log (g θ)) := by
      ext θ; simp only [F, zero_mul, add_zero]; ring
    rw [hF_eq]
    have hF0 : Integrable (F 0) Q := by simpa [F] using hlog_int
    exact hF0.sub hsub_int
  have hint_div : Integrable (fun θ ↦ h θ / g θ) Q := by
    refine (hh_int.const_mul c⁻¹).mono'
      (hh_meas.aemeasurable.div hg_meas.aemeasurable).aestronglyMeasurable ?_
    filter_upwards [hc_ae, hh_nonneg] with θ hθ_c hθ_nn
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg hθ_nn, abs_of_pos (lt_of_lt_of_le hc_pos hθ_c),
      div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hc_pos hθ_c) hθ_nn
  have hG_meas : ∀ᶠ α in 𝓝[>] (0 : ℝ), AEStronglyMeasurable (G α) Q := by
    refine Filter.Eventually.of_forall fun α ↦ ?_
    have hF_meas : ∀ t : ℝ, AEStronglyMeasurable (F t) Q := fun t ↦
      (Real.measurable_log.comp_aemeasurable
        (hg_meas.aemeasurable.add (hh_meas.aemeasurable.const_mul t))).neg.aestronglyMeasurable
    change AEStronglyMeasurable (fun θ ↦ α⁻¹ * (F α θ - F 0 θ)) Q
    exact ((hF_meas α).sub (hF_meas 0)).const_mul α⁻¹
  have hG_bound : ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ᵐ θ ∂Q, ‖G α θ‖ ≤ c⁻¹ * h θ := by
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    filter_upwards [hdiff_bound hα.le] with θ hθ
    have hG_eq : G α θ = -(α⁻¹ * (Real.log (g θ + α * h θ) - Real.log (g θ))) := by
      simp only [G, F, zero_mul, add_zero]; ring
    rw [hG_eq, Real.norm_eq_abs, abs_neg,
      abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hα.le) hθ.1)]
    calc
      α⁻¹ * (Real.log (g θ + α * h θ) - Real.log (g θ)) ≤ α⁻¹ * (α * (c⁻¹ * h θ)) :=
        mul_le_mul_of_nonneg_left hθ.2 (inv_nonneg.mpr hα.le)
      _ = c⁻¹ * h θ := by field_simp
  have hG_lim : ∀ᵐ θ ∂Q, Tendsto (fun α ↦ G α θ) (𝓝[>] 0) (𝓝 (-(h θ / g θ))) := by
    filter_upwards [hc_ae] with θ hθ_c
    have hθ_pos : 0 < g θ := lt_of_lt_of_le hc_pos hθ_c
    have hlin : HasDerivAt (fun α : ℝ ↦ g θ + α * h θ) (h θ) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ) |>.mul_const (h θ)).const_add (g θ)
    have hderiv0 : HasDerivAt (fun α : ℝ ↦ F α θ) (-(h θ / g θ)) 0 := by
      have h1 := (hlin.log (by simpa using hθ_pos.ne')).neg
      rw [zero_mul, add_zero] at h1
      exact h1
    have hslope := hderiv0.tendsto_slope.mono_left (nhdsGT_le_nhdsNE 0)
    refine hslope.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [slope_def_field, sub_zero, div_eq_inv_mul]
  have htend_G := tendsto_integral_filter_of_dominated_convergence (fun θ ↦ c⁻¹ * h θ)
    hG_meas hG_bound (hh_int.const_mul c⁻¹) hG_lim
  have htend_slope : Tendsto (slope (fun α : ℝ ↦ ∫ θ, F α θ ∂Q) 0)
      (𝓝[>] 0) (𝓝 (-(∫ θ, h θ / g θ ∂Q))) := by
    have hneg_eq : ∫ θ, -(h θ / g θ) ∂Q = -(∫ θ, h θ / g θ ∂Q) := integral_neg _
    rw [hneg_eq] at htend_G
    refine htend_G.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with α (hα : 0 < α)
    rw [slope_def_field, sub_zero, div_eq_inv_mul,
      ← integral_sub (hF_int hα.le) (hF_int le_rfl), ← integral_const_mul]
  exact ⟨hint_div, hasDerivWithinAt_Ioi_iff_Ici.mp
    ((hasDerivWithinAt_iff_tendsto_slope' (by simp)).mpr htend_slope)⟩

end Papers.arxiv_2410_02833
