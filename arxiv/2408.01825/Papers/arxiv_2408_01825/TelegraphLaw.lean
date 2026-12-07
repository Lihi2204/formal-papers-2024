module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manfred Marvin Marchione, Enzo Orsingher,
   "On a planar random motion with asymptotically correlated components", arXiv:2408.01825,
   https://arxiv.org/abs/2408.01825. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.TelegraphKernel
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Papers.arxiv_2408_01825.InteriorCharFunc
public import Papers.arxiv_2408_01825.Process

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Independence.Basic

/-!
# One-Dimensional Telegraph Distribution and Poisson-Bernoulli Splitting

Exact probability measure `telegraphLaw` of Kac's one-dimensional telegraph process (combining
Dirac point masses `(1/2) e^{-μ t}` at `±v t` with the continuous light-cone density
`Real.telegraphKernel μ v t u` on `(-v t, v t)`), its characteristic function, direction-dependent
turn-coin transition probabilities, and the Poisson-Bernoulli
thinning theorem establishing independence and exact marginals of `U(t)` and `V(t)` under
`motionMeasure`.

## Main declarations

* `Papers.arxiv_2408_01825.telegraphLaw`, `Papers.arxiv_2408_01825.telegraphLaw_def`,
  `Papers.arxiv_2408_01825.isProbabilityMeasure_telegraphLaw`: exact 1D telegraph law.
* `Papers.arxiv_2408_01825.telegraphLaw_singleton_pos`,
  `Papers.arxiv_2408_01825.telegraphLaw_singleton_neg`,
  `Papers.arxiv_2408_01825.telegraphLaw_restrict_Ioo`: boundary point masses and interior
  Lebesgue density.
* `Papers.arxiv_2408_01825.charFun_telegraphLaw`: characteristic function of `telegraphLaw`.
* `Papers.arxiv_2408_01825.directionStep`,
  `Papers.arxiv_2408_01825.directionStep_coin_law`: exact transition probabilities of a single
  direction-dependent turn step.

## Source correspondence

* `MarchioneOrsingher_-_Arxiv.tex` (`arXiv:2408.01825`):
  - Section 1, p. 2 & Figure 1: `directionStep`, `directionStep_coin_law`.
  - Section 2, Theorems 2–3: `telegraphLaw`,
    `isProbabilityMeasure_telegraphLaw`, `charFun_telegraphLaw`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2408_01825

/-! ### 1. Exact 1D telegraph distribution `telegraphLaw` -/

/-- Exact probability distribution of Kac's one-dimensional telegraph process with switching
rate `mu`, speed `v`, and time `t`: point masses `(1 / 2) e^{-mu t}` at `±(v * t)` plus the
continuous light-cone density `Real.telegraphKernel mu v t u` on `(-v * t, v * t)`. -/
def telegraphLaw (mu v t : ℝ) : Measure ℝ :=
  ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(mu * t)))) • Measure.dirac (v * t) +
    ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(mu * t)))) • Measure.dirac (-(v * t)) +
    volume.withDensity (fun u ↦
      if |u| < v * t then ENNReal.ofReal (Real.telegraphKernel mu v t u) else 0)

/-- Definitional unfolding of `telegraphLaw`. -/
theorem telegraphLaw_def (mu v t : ℝ) :
    telegraphLaw mu v t =
      ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(mu * t)))) • Measure.dirac (v * t) +
        ((1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(mu * t)))) • Measure.dirac (-(v * t)) +
        volume.withDensity (fun u ↦
          if |u| < v * t then ENNReal.ofReal (Real.telegraphKernel mu v t u) else 0) := by rfl

private lemma measurable_telegraphDensityENNReal (mu v t : ℝ) :
    Measurable fun u : ℝ ↦
      if |u| < v * t then ENNReal.ofReal (Real.telegraphKernel mu v t u) else 0 := by
  have hmeas_set : MeasurableSet {u : ℝ | |u| < v * t} :=
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hb0 : Measurable (Real.besselI 0) := by
    simpa using (Real.continuous_besselI_natCast 0).measurable
  have hb1 : Measurable (Real.besselI 1) := by
    simpa using (Real.continuous_besselI_natCast 1).measurable
  have hrad : Measurable fun u : ℝ ↦ Real.sqrt ((v * t) ^ 2 - u ^ 2) :=
    (by fun_prop : Continuous fun u : ℝ ↦ Real.sqrt ((v * t) ^ 2 - u ^ 2)).measurable
  have harg : Measurable fun u : ℝ ↦ mu / v * Real.sqrt ((v * t) ^ 2 - u ^ 2) :=
    measurable_const.mul hrad
  have hk_meas : Measurable fun u : ℝ ↦ Real.telegraphKernel mu v t u := by
    simp_rw [Real.telegraphKernel_def]
    exact measurable_const.mul
      ((measurable_const.mul (hb0.comp harg)).add
        ((measurable_const.div hrad).mul (hb1.comp harg)))
  exact (ENNReal.measurable_ofReal.comp hk_meas).ite hmeas_set measurable_const

private lemma lintegral_telegraphDensityENNReal {mu v t : ℝ}
    (hmu : 0 ≤ mu) (hv : 0 < v) (ht : 0 < t) :
    (∫⁻ u : ℝ,
        if |u| < v * t then ENNReal.ofReal (Real.telegraphKernel mu v t u) else 0) =
      ENNReal.ofReal (1 - Real.exp (-(mu * t))) := by
  let a : ℝ := v * t
  have ha : 0 < a := mul_pos hv ht
  have hle : -a ≤ a := by linarith
  have hstep1 :
      (∫⁻ u : ℝ,
        if |u| < a then ENNReal.ofReal (Real.telegraphKernel mu v t u) else 0) =
      ∫⁻ u in Ioo (-a) a, ENNReal.ofReal (Real.telegraphKernel mu v t u) := by
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun u ↦ ?_
    by_cases hu : u ∈ Ioo (-a) a
    · have hu' : |u| < a := abs_lt.mpr hu
      simp [hu, hu']
    · have hu' : ¬(|u| < a) := fun h ↦ hu (abs_lt.mp h)
      simp [hu, hu']
  have hstep2 :
      (∫⁻ u in Ioo (-a) a, ENNReal.ofReal (Real.telegraphKernel mu v t u)) =
      ∫⁻ u in Ioc (-a) a, ENNReal.ofReal (Real.telegraphKernel mu v t u) :=
    setLIntegral_congr Ioo_ae_eq_Ioc
  have hint_on : IntegrableOn (Real.telegraphKernel mu v t) (Ioc (-a) a) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hle).mp
      (Real.intervalIntegrable_telegraphKernel mu v t)
  have hnonneg : ∀ᵐ u ∂volume.restrict (Ioc (-a) a), 0 ≤ Real.telegraphKernel mu v t u := by
    refine ae_restrict_of_ae_eq_of_ae_restrict (Ioo_ae_eq_Ioc (μ := volume) (a := -a) (b := a)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
    exact Real.telegraphKernel_nonneg hmu hv ht (abs_lt.mpr hu)
  rw [hstep1, hstep2, ← ofReal_integral_eq_lintegral_ofReal hint_on hnonneg,
    ← intervalIntegral.integral_of_le (by linarith : -(v * t) ≤ v * t),
    Real.integral_telegraphKernel mu hv ht]

/-- `telegraphLaw mu v t` is a probability measure whenever `0 ≤ mu`, `0 < v`, and `0 < t`. -/
theorem isProbabilityMeasure_telegraphLaw {mu v t : ℝ}
    (hmu : 0 ≤ mu) (hv : 0 < v) (ht : 0 < t) :
    IsProbabilityMeasure (telegraphLaw mu v t) := by
  refine ⟨?_⟩
  rw [telegraphLaw_def]
  simp only [add_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    mem_univ, indicator_of_mem, Pi.one_apply, smul_eq_mul, mul_one,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [lintegral_telegraphDensityENNReal hmu hv ht]
  have hexp_nonneg : 0 ≤ Real.exp (-(mu * t)) := (Real.exp_pos _).le
  have hexp_le : Real.exp (-(mu * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hhalf :
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(mu * t))) +
        (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(mu * t))) =
      ENNReal.ofReal (Real.exp (-(mu * t))) := by
    rw [← add_mul, ENNReal.add_halves, one_mul]
  rw [hhalf, ← ENNReal.ofReal_add hexp_nonneg (sub_nonneg.mpr hexp_le)]
  simp

/-- Point mass of `telegraphLaw mu v t` at the upper light-cone endpoint `v * t`
(`0 < v * t`). -/
theorem telegraphLaw_singleton_pos {mu v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    telegraphLaw mu v t {v * t} =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(mu * t))) := by
  have hvt : 0 < v * t := mul_pos hv ht
  have hne : (v * t : ℝ) ≠ -(v * t) := by linarith
  rw [telegraphLaw_def]
  simp [hne]

/-- Point mass of `telegraphLaw mu v t` at the lower light-cone endpoint `-(v * t)`
(`0 < v * t`). -/
theorem telegraphLaw_singleton_neg {mu v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    telegraphLaw mu v t {-(v * t)} =
      (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(mu * t))) := by
  have hvt : 0 < v * t := mul_pos hv ht
  have hne : (-(v * t) : ℝ) ≠ v * t := by linarith
  rw [telegraphLaw_def]
  simp [hne]

/-- Restriction of `telegraphLaw mu v t` to the open light cone `(-v * t, v * t)` equals
`volume.withDensity` with density `Real.telegraphKernel mu v t`. -/
theorem telegraphLaw_restrict_Ioo {mu v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    (telegraphLaw mu v t).restrict (Ioo (-(v * t)) (v * t)) =
      volume.withDensity (fun u ↦
        if |u| < v * t then ENNReal.ofReal (Real.telegraphKernel mu v t u) else 0) := by
  have hvt : 0 < v * t := mul_pos hv ht
  rw [telegraphLaw_def, Measure.restrict_add, Measure.restrict_add,
    Measure.restrict_smul, Measure.restrict_smul]
  have hp_zero : (Measure.dirac (v * t)).restrict (Ioo (-(v * t)) (v * t)) = 0 := by
    ext s hs
    have hnot : v * t ∉ s ∩ Ioo (-(v * t)) (v * t) := fun h ↦ lt_irrefl _ h.2.2
    simp [Measure.restrict_apply hs, hnot]
  have hn_zero : (Measure.dirac (-(v * t))).restrict (Ioo (-(v * t)) (v * t)) = 0 := by
    ext s hs
    have hnot : -(v * t) ∉ s ∩ Ioo (-(v * t)) (v * t) := fun h ↦ lt_irrefl _ h.2.1
    simp [Measure.restrict_apply hs, hnot]
  rw [hp_zero, hn_zero, smul_zero, zero_add, zero_add]
  ext s hs
  rw [Measure.restrict_apply hs, withDensity_apply _ (hs.inter measurableSet_Ioo),
    withDensity_apply _ hs, ← lintegral_indicator (hs.inter measurableSet_Ioo),
    ← lintegral_indicator hs]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ Ioo (-(v * t)) (v * t)
  · by_cases hus : u ∈ s <;> simp [hu, hus]
  · have hu' : ¬(|u| < v * t) := fun h ↦ hu (abs_lt.mp h)
    by_cases hus : u ∈ s <;> simp [hu, hu', hus]

/-! ### 2. Characteristic function of `telegraphLaw` -/

private lemma telegraphChfFactor_continuous_at_zero (mu : ℂ) (t : ℝ) :
    Tendsto (fun z : ℂ ↦ telegraphChfFactor mu z t) (𝓝 0) (𝓝 (telegraphChfFactor mu 0 t)) := by
  have hcosh : Tendsto (fun z : ℂ ↦ Complex.cosh (z * t)) (𝓝 0) (𝓝 1) := by
    have hcont : Continuous (fun z : ℂ ↦ Complex.cosh (z * t)) := by fun_prop
    simpa using hcont.tendsto 0
  have hderiv : HasDerivAt (fun z : ℂ ↦ Complex.sinh (z * t)) t 0 := by
    have hinner : HasDerivAt (fun z : ℂ ↦ z * (t : ℂ)) (t : ℂ) 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).mul_const (t : ℂ)
    simpa [Function.comp_def] using (Complex.hasDerivAt_sinh ((0 : ℂ) * t)).comp (0 : ℂ) hinner
  have hslope : Tendsto (fun z : ℂ ↦ if z = 0 then (t : ℂ) else Complex.sinh (z * t) / z)
      (𝓝 0) (𝓝 (t : ℂ)) := by
    have hlim_ne : Tendsto (fun z : ℂ ↦ Complex.sinh (z * t) / z) (𝓝[≠] 0) (𝓝 (t : ℂ)) := by
      simpa [div_eq_inv_mul] using hderiv.tendsto_slope_zero
    rw [Metric.tendsto_nhds] at hlim_ne ⊢
    intro ε hε
    filter_upwards [eventually_nhdsWithin_iff.mp (hlim_ne ε hε)] with z hz
    by_cases hz0 : z = 0
    · simp [hz0, hε]
    · simp [hz0, hz hz0]
  have hsum := hcosh.add (hslope.const_mul mu)
  have hfn : (fun z : ℂ ↦ telegraphChfFactor mu z t) = fun z : ℂ ↦
      Complex.cosh (z * t) + mu * (if z = 0 then (t : ℂ) else Complex.sinh (z * t) / z) :=
    funext fun z ↦ telegraphChfFactor_def mu z t
  rw [hfn, telegraphChfFactor_def]
  simpa [mul_ite] using hsum

private lemma charFun_telegraphLaw_eq_add_integral {mu v t : ℝ}
    (hmu : 0 ≤ mu) (hv : 0 < v) (ht : 0 < t) (θ : ℝ) :
    charFun (telegraphLaw mu v t) θ =
      Complex.exp (-(mu : ℂ) * t) * Complex.cos (θ * v * t) +
        ∫ u in (-(v * t))..(v * t),
          Complex.exp (θ * u * Complex.I) * (Real.telegraphKernel mu v t u : ℂ) := by
  let a : ℝ := v * t
  have ha : 0 < a := mul_pos hv ht
  let c : ℝ≥0∞ := (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-(mu * t)))
  let g : ℝ → ℂ := fun u ↦ Complex.exp (θ * u * Complex.I)
  let dens : ℝ → ℝ≥0∞ := fun u ↦
    if |u| < a then ENNReal.ofReal (Real.telegraphKernel mu v t u) else 0
  have hc_lt : c < ⊤ := by
    dsimp only [c]
    exact ENNReal.mul_lt_top (by norm_num) ENNReal.ofReal_lt_top
  have hm1 : IsFiniteMeasure (c • Measure.dirac a) := by
    refine ⟨?_⟩
    simp [hc_lt]
  have hm2 : IsFiniteMeasure (c • Measure.dirac (-a)) := by
    refine ⟨?_⟩
    simp [hc_lt]
  have hm3 : IsFiniteMeasure (volume.withDensity dens) := by
    refine ⟨?_⟩
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_telegraphDensityENNReal hmu hv ht]
    exact ENNReal.ofReal_lt_top
  have hg_bdd : ∀ u : ℝ, ‖g u‖ ≤ 1 := fun u ↦ by
    dsimp only [g]
    rw [show (θ : ℂ) * u * Complex.I = ((θ * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hg_cont : Continuous g := by dsimp only [g]; fun_prop
  have hint1 : Integrable g (c • Measure.dirac a) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bdd)
  have hint2 : Integrable g (c • Measure.dirac (-a)) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bdd)
  have hint3 : Integrable g (volume.withDensity dens) :=
    Integrable.of_bound hg_cont.aestronglyMeasurable 1 (Filter.Eventually.of_forall hg_bdd)
  rw [charFun_apply]
  have hinner_eq : (fun u : ℝ ↦ Complex.exp ((inner ℝ u θ : ℂ) * Complex.I)) = g := by
    ext u
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, g]
    push_cast
    ring
  rw [hinner_eq, telegraphLaw_def, integral_add_measure (hint1.add_measure hint2) hint3,
    integral_add_measure hint1 hint2]
  have hi1 : ∫ u, g u ∂(c • Measure.dirac a) =
      ((1 / 2 : ℂ) * Complex.exp (-(mu : ℂ) * t)) * Complex.exp (θ * a * Complex.I) := by
    rw [integral_smul_measure, integral_dirac]
    have hc_real : c.toReal = (1 / 2 : ℝ) * Real.exp (-(mu * t)) := by
      dsimp only [c]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      norm_num
    rw [Complex.real_smul, hc_real]
    dsimp only [g]
    push_cast
    rw [show -((mu : ℂ) * t) = -(mu : ℂ) * t by ring]
  have hi2 : ∫ u, g u ∂(c • Measure.dirac (-a)) =
      ((1 / 2 : ℂ) * Complex.exp (-(mu : ℂ) * t)) * Complex.exp (θ * (-a) * Complex.I) := by
    rw [integral_smul_measure, integral_dirac]
    have hc_real : c.toReal = (1 / 2 : ℝ) * Real.exp (-(mu * t)) := by
      dsimp only [c]
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
      norm_num
    rw [Complex.real_smul, hc_real]
    dsimp only [g]
    push_cast
    rw [show -((mu : ℂ) * t) = -(mu : ℂ) * t by ring]
  have hi12 : ∫ u, g u ∂(c • Measure.dirac a) + ∫ u, g u ∂(c • Measure.dirac (-a)) =
      Complex.exp (-(mu : ℂ) * t) * Complex.cos (θ * v * t) := by
    rw [hi1, hi2, Complex.cos]
    dsimp only [a]
    push_cast
    ring_nf
  have hdens_lt : ∀ u : ℝ, dens u < ⊤ := fun u ↦ by
    dsimp only [dens]
    split_ifs
    · exact ENNReal.ofReal_lt_top
    · simp
  have hi3 : ∫ u, g u ∂(volume.withDensity dens) =
      ∫ u in (-a)..a, Complex.exp (θ * u * Complex.I) * (Real.telegraphKernel mu v t u : ℂ) := by
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_telegraphDensityENNReal mu v t)
      (Filter.Eventually.of_forall hdens_lt),
      intervalIntegral.integral_of_le (by linarith : -(v * t) ≤ v * t),
      integral_Ioc_eq_integral_Ioo]
    have heq_fn : (fun u : ℝ ↦ (dens u).toReal • g u) =
        (Ioo (-a) a).indicator
          (fun u : ℝ ↦ Complex.exp (θ * u * Complex.I) * (Real.telegraphKernel mu v t u : ℂ)) := by
      ext u
      dsimp only [dens, g, indicator]
      by_cases hu : u ∈ Ioo (-a) a
      · have hu' : |u| < a := abs_lt.mpr hu
        have hnn : 0 ≤ Real.telegraphKernel mu v t u := Real.telegraphKernel_nonneg hmu hv ht hu'
        simp only [hu', ↓reduceIte, ENNReal.toReal_ofReal hnn, hu, Complex.real_smul]
        ring
      · have hu' : ¬(|u| < a) := fun h ↦ hu (abs_lt.mp h)
        simp [hu', hu]
    rw [heq_fn, integral_indicator measurableSet_Ioo]
  rw [hi12, hi3]

/-- **Characteristic function of Kac's 1D telegraph law**: for all
`0 ≤ mu`, `0 < v`, `0 < t`, and `θ : ℝ`,
`charFun (telegraphLaw mu v t) θ = exp(-mu t) * telegraphChfFactor mu (√(mu^2 - (θ v)^2)) t`. -/
theorem charFun_telegraphLaw {mu v t : ℝ} (hmu : 0 ≤ mu) (hv : 0 < v) (ht : 0 < t) (θ : ℝ) :
    charFun (telegraphLaw mu v t) θ =
      Complex.exp (-(mu : ℂ) * t) *
        telegraphChfFactor (mu : ℂ) (Complex.sqrt ((mu : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2)) t := by
  have _ : IsProbabilityMeasure (telegraphLaw mu v t) := isProbabilityMeasure_telegraphLaw hmu hv ht
  let R : ℝ → ℂ := fun ξ ↦ Complex.sqrt ((mu : ℂ) ^ 2 - ((ξ : ℂ) * v) ^ 2)
  have hformula_ne : ∀ ξ : ℝ, R ξ ≠ 0 →
      charFun (telegraphLaw mu v t) ξ =
        Complex.exp (-(mu : ℂ) * t) * telegraphChfFactor (mu : ℂ) (R ξ) t := by
    intro ξ hR0
    have hR_def : R ξ = Complex.sqrt ((mu : ℂ) ^ 2 - ((ξ : ℂ) * v) ^ 2) := rfl
    rw [charFun_telegraphLaw_eq_add_integral hmu hv ht ξ,
      Real.integral_cexp_mul_telegraphKernel mu hv ht ξ (Complex.sq_sqrt _) hR0,
      telegraphChfFactor_eq_div hR0 t]
    simp only [Complex.cosh, Complex.sinh]
    rw [← hR_def]
    field_simp [hR0]
    ring
  by_cases hR0 : R θ ≠ 0
  · exact hformula_ne θ hR0
  push Not at hR0
  let seq : ℕ → ℝ := fun n ↦ θ + ((n : ℝ) + 1)⁻¹
  have hseq_tendsto : Tendsto seq atTop (𝓝 θ) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    simpa [seq] using (tendsto_const_nhds (x := θ)).add h1
  have hR_zero_sq : (mu : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2 = 0 := by
    have hsq := Complex.sq_sqrt ((mu : ℂ) ^ 2 - ((θ : ℂ) * v) ^ 2)
    change R θ ^ 2 = _ at hsq
    rw [hR0, zero_pow (by norm_num)] at hsq
    exact hsq.symm
  have hev_ne : ∀ᶠ n in atTop, R (seq n) ≠ 0 := by
    filter_upwards [eventually_gt_atTop (Nat.ceil ((2 * |θ|)⁻¹) + 1)] with n hn
    intro hRn
    have hsq := Complex.sq_sqrt ((mu : ℂ) ^ 2 - ((seq n : ℂ) * v) ^ 2)
    change R (seq n) ^ 2 = _ at hsq
    rw [hRn, zero_pow (by norm_num)] at hsq
    have hvC : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hv.ne'
    have hdiff : ((seq n : ℂ) - (θ : ℂ)) * ((seq n : ℂ) + (θ : ℂ)) = 0 := by
      have hsub : ((seq n : ℂ) * v) ^ 2 - ((θ : ℂ) * v) ^ 2 = 0 := by
        linear_combination -hsq.symm + hR_zero_sq
      have hfac : ((seq n : ℂ) - (θ : ℂ)) * ((seq n : ℂ) + (θ : ℂ)) * (v : ℂ) ^ 2 = 0 := by
        linear_combination hsub
      exact (mul_eq_zero.mp hfac).resolve_right (pow_ne_zero 2 hvC)
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hsub_ne : (seq n : ℂ) - (θ : ℂ) ≠ 0 := by
      dsimp only [seq]
      push_cast
      rw [add_sub_cancel_left]
      exact inv_ne_zero (by exact_mod_cast hn_pos.ne')
    have hsum_zero : seq n + θ = 0 := by
      have hC := (mul_eq_zero.mp hdiff).resolve_left hsub_ne
      exact_mod_cast hC
    have hinv_eq : ((n : ℝ) + 1)⁻¹ = 2 * |θ| := by
      have h1 : ((n : ℝ) + 1)⁻¹ = -(2 * θ) := by dsimp only [seq] at hsum_zero; linarith
      have h2 : |((n : ℝ) + 1)⁻¹| = |-(2 * θ)| := congrArg abs h1
      rw [abs_of_pos (inv_pos.mpr hn_pos), abs_neg, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2
      exact h2
    by_cases hθ0 : θ = 0
    · subst hθ0; simp at hinv_eq; linarith
    · have h2θ_pos : 0 < 2 * |θ| := by positivity
      have hceil : (2 * |θ|)⁻¹ < (n : ℝ) := by
        have h1 : (Nat.ceil ((2 * |θ|)⁻¹) : ℝ) < (n : ℝ) := by
          exact_mod_cast (by omega : Nat.ceil ((2 * |θ|)⁻¹) < n)
        exact lt_of_le_of_lt (Nat.le_ceil _) h1
      have hlt : ((n : ℝ) + 1)⁻¹ < 2 * |θ| := by
        rw [inv_lt_comm₀ hn_pos h2θ_pos]; linarith
      linarith
  have hlim_lhs : Tendsto (fun n ↦ charFun (telegraphLaw mu v t) (seq n)) atTop
      (𝓝 (charFun (telegraphLaw mu v t) θ)) :=
    ((MeasureTheory.continuous_charFun (μ := telegraphLaw mu v t)).tendsto θ).comp hseq_tendsto
  have hR_tendsto : Tendsto (fun n ↦ R (seq n)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hw : Tendsto (fun n ↦ (mu : ℂ) ^ 2 - ((seq n : ℂ) * v) ^ 2) atTop (𝓝 0) := by
      rw [← hR_zero_sq]
      have hcont : Continuous (fun ξ : ℝ ↦ (mu : ℂ) ^ 2 - ((ξ : ℂ) * v) ^ 2) := by fun_prop
      exact (hcont.tendsto θ).comp hseq_tendsto
    have hnorm_w := continuous_norm.continuousAt.tendsto.comp hw
    rw [norm_zero] at hnorm_w
    have hsqrt_w := continuous_sqrt.continuousAt.tendsto.comp hnorm_w
    rw [Real.sqrt_zero] at hsqrt_w
    refine hsqrt_w.congr fun n ↦ ?_
    dsimp only [R, Function.comp_apply]
    refine (sq_eq_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp ?_
    rw [Real.sq_sqrt (norm_nonneg _), ← norm_pow, Complex.sq_sqrt]
  have hlim_rhs : Tendsto
      (fun n ↦ Complex.exp (-(mu : ℂ) * t) * telegraphChfFactor (mu : ℂ) (R (seq n)) t)
      atTop (𝓝 (Complex.exp (-(mu : ℂ) * t) * telegraphChfFactor (mu : ℂ) 0 t)) :=
    ((telegraphChfFactor_continuous_at_zero (mu : ℂ) t).comp hR_tendsto).const_mul _
  have heq_lim := tendsto_nhds_unique (hlim_lhs.congr' (hev_ne.mono fun n hn ↦ hformula_ne _ hn))
    hlim_rhs
  rw [heq_lim]
  change _ = Complex.exp (-(mu : ℂ) * t) * telegraphChfFactor (mu : ℂ) (R θ) t
  rw [hR0]

/-! ### 3. Single-jump turn-coin transition rule -/

/-- Single direction switch from `j ∈ Fin 4` governed by a turn coin `b : Bool`:
`b = true` flips the `-`-diagonal sign (counterclockwise from horizontal `d_0, d_2`; clockwise
from vertical `d_1, d_3`), while `b = false` flips the `+`-diagonal sign. -/
def directionStep (j : Fin 4) (b : Bool) : Fin 4 :=
  dirToSigns.symm (xor (dirToSigns j).1 (!b), xor (dirToSigns j).2 b)

/-- Definitional unfolding of `directionStep`. -/
theorem directionStep_def (j : Fin 4) (b : Bool) :
    directionStep j b =
      dirToSigns.symm (xor (dirToSigns j).1 (!b), xor (dirToSigns j).2 b) := by rfl

/-- Exact transition probabilities of `directionStep j` under `coinMeasure p` (`0 ≤ p ≤ 1`),
matching the direction-dependent turn rule in Section 1 and Figure 1:
from horizontal directions `d_0, d_2`, counterclockwise turns (`j + 1`) occur with probability `p`
and clockwise turns (`j - 1`) with probability `1 - p`; from vertical directions `d_1, d_3`,
counterclockwise turns (`j + 1`) occur with probability `1 - p` and clockwise turns (`j - 1`) with
probability `p`. -/
private lemma directionStep_0_true : directionStep 0 true = 1 := by simp [directionStep]
private lemma directionStep_0_false : directionStep 0 false = 3 := by simp [directionStep]
private lemma directionStep_1_true : directionStep 1 true = 0 := by simp [directionStep]
private lemma directionStep_1_false : directionStep 1 false = 2 := by simp [directionStep]
private lemma directionStep_2_true : directionStep 2 true = 3 := by simp [directionStep]
private lemma directionStep_2_false : directionStep 2 false = 1 := by simp [directionStep]
private lemma directionStep_3_true : directionStep 3 true = 2 := by simp [directionStep]
private lemma directionStep_3_false : directionStep 3 false = 0 := by simp [directionStep]

theorem directionStep_coin_law {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (j : Fin 4) :
    (coinMeasure p).map (directionStep j) =
      (if j = 0 ∨ j = 2 then ENNReal.ofReal p else ENNReal.ofReal (1 - p)) •
          Measure.dirac (j + 1) +
        (if j = 0 ∨ j = 2 then ENNReal.ofReal (1 - p) else ENNReal.ofReal p) •
          Measure.dirac (j - 1) := by
  have hp_mem : p ∈ unitInterval := mem_Icc.mpr ⟨hp0, hp1⟩
  have hp_clamp : min (max p 0) 1 = p := by rw [max_eq_left hp0, min_eq_left hp1]
  have hp_coe : (⟨min (max p 0) 1,
      ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩⟩ : unitInterval) =
      ⟨p, hp_mem⟩ := Subtype.ext hp_clamp
  refine Measure.ext_of_singleton fun k ↦ ?_
  have hmeas : Measurable (directionStep j) := Measurable.of_discrete
  rw [coinMeasure_def, hp_coe, bernoulliMeasure,
    Measure.map_apply hmeas (measurableSet_singleton k)]
  simp only [ENNReal.smul_def, add_apply, smul_apply, Measure.dirac_apply, smul_eq_mul,
    ENNReal.ofReal_eq_coe_nnreal hp0, ENNReal.ofReal_eq_coe_nnreal (sub_nonneg.mpr hp1)]
  fin_cases j <;> fin_cases k <;>
    simp [directionStep_0_true, directionStep_0_false, directionStep_1_true,
      directionStep_1_false, directionStep_2_true, directionStep_2_false,
      directionStep_3_true, directionStep_3_false, unitInterval.toNNReal, Fin.ext_iff] <;>
    rfl

end Papers.arxiv_2408_01825

end
