module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Abhishek, Thilo Strauss, Taufiquar
   Khan, "Simultaneous Estimation of Piecewise Constant Coefficients in Elliptic PDEs via
   Bayesian Level-Set Methods", arXiv:2404.11552 (v2), https://arxiv.org/abs/2404.11552.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.GibbsPosterior
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Mathlib.Probability.Kernel.CondDistrib
public import Papers.arxiv_2404_11552.EllipticForward
public import Papers.arxiv_2404_11552.LevelSetPrior
public import TauCeti.Analysis.Sobolev.LipschitzDomain.Examples.Disc

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import TauCeti.Analysis.Sobolev.LipschitzDomain.Ball.Graph
import TauCeti.Analysis.Sobolev.LipschitzDomain.SurfaceMeasure

/-!
# Infinite-Dimensional Bayes Theorem, Gaussian Level-Set Nullity, and Unit-Disc Domain

This module formalizes:
1. Theorem 1.1 (citing Dashti–Stuart 2017, Theorem 14): existence and
   Radon–Nikodym formula for the Bayesian conditional distribution $\mu^y$ on separable Banach
   spaces via `ProbabilityTheory.condDistrib` and `ProbabilityTheory.gibbsPosterior`.
2. Almost-sure zero Lebesgue measure of threshold level sets for non-degenerate Gaussian priors
   on $C(\overline{\Omega})$ (Section 4, citing Iglesias–Lu–Stuart 2016, Proposition 2.8).
3. Concrete intended-domain witnesses: a 2-electrode `ElectrodeDomain` on `TauCeti.unitDisc` and
   a spatially varying non-degenerate `IsGaussian` prior `affineFieldGaussianPrior` on
   $C(\overline{\Omega})$.

## Main declarations

* `Papers.«arxiv-2404.11552».jointBayesModel`: joint prior–likelihood measure $\nu$ with
  conditional density $\exp(-\Phi(v, y))$ relative to $\nu_0 = \mu_0 \times \mathbb{Q}_0$.
* `Papers.«arxiv-2404.11552».theorem_1_1_infinite_dim_bayes`: infinite-dimensional Bayes
  theorem on Standard Borel spaces, generalizing separable Banach spaces (Theorem 1.1).
* `Papers.«arxiv-2404.11552».ae_levelSetThresholdSet_null_of_isGaussian`: almost-sure zero
  Lebesgue measure of threshold level sets under non-degenerate Gaussian priors.
* `Papers.«arxiv-2404.11552».unitDiscElectrodeDomain`: two-electrode Lipschitz domain on
  `TauCeti.unitDisc`.
* `Papers.«arxiv-2404.11552».affineFieldGaussianPrior`: spatially varying non-degenerate
  Gaussian random field prior on $C(\overline{\Omega})$ with pointwise variance $\ge 1$.

## Source correspondence

* `interacttfssample.tex`:
  Theorem 1.1, Section 4 (citing Proposition 2.8 of Iglesias–Lu–Stuart 2016).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2404_11552

open Filter MeasureTheory ProbabilityTheory Set TauCeti TopologicalSpace
open scoped ENNReal NNReal Topology

noncomputable section

section InfiniteDimBayes

/-- Joint model measure $\nu(dv, dy) = \exp(-\Phi(v, y)) \, \nu_0(dv, dy)$ associated with
prior $\mu_0$, reference noise measure $\mathbb{Q}_0$, and log-likelihood potential $\Phi$. -/
def jointBayesModel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₀ : Measure X) (Q₀ : Measure Y) (Φ : X × Y → ℝ) : Measure (X × Y) :=
  (μ₀.prod Q₀).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-Φ p)))

/-- Unfolding equation for `jointBayesModel`. -/
theorem jointBayesModel_def {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₀ : Measure X) (Q₀ : Measure Y) (Φ : X × Y → ℝ) :
    jointBayesModel μ₀ Q₀ Φ =
      (μ₀.prod Q₀).withDensity (fun p ↦ ENNReal.ofReal (Real.exp (-Φ p))) := by
  rfl

/-- If the conditional likelihood $\exp(-\Phi(v, \cdot))$ normalizes to $1$ under $\mathbb{Q}_0$
for $\mu_0$-almost every $v$, then `jointBayesModel μ₀ Q₀ Φ` is a probability measure. -/
theorem isProbabilityMeasure_jointBayesModel {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (μ₀ : Measure X) (Q₀ : Measure Y) [IsProbabilityMeasure μ₀] [SFinite Q₀]
    {Φ : X × Y → ℝ} (hΦ : AEMeasurable Φ (μ₀.prod Q₀))
    (hnorm : ∀ᵐ v ∂μ₀, ∫⁻ y, ENNReal.ofReal (Real.exp (-Φ (v, y))) ∂Q₀ = 1) :
    IsProbabilityMeasure (jointBayesModel μ₀ Q₀ Φ) := by
  let Φ' := hΦ.mk Φ
  have hΦ'_meas : Measurable Φ' := hΦ.measurable_mk
  have hΦ_ae : Φ =ᵐ[μ₀.prod Q₀] Φ' := hΦ.ae_eq_mk
  have h_ae_v : ∀ᵐ v ∂μ₀, ∀ᵐ y ∂Q₀, Φ (v, y) = Φ' (v, y) := Measure.ae_ae_of_ae_prod hΦ_ae
  refine ⟨?_⟩
  rw [jointBayesModel_def, withDensity_congr_ae (hΦ_ae.mono fun p hp ↦ by rw [hp]),
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hmeas : Measurable (fun p : X × Y ↦ ENNReal.ofReal (Real.exp (-Φ' p))) := by fun_prop
  rw [lintegral_prod _ hmeas.aemeasurable]
  have hae : (fun v ↦ ∫⁻ y, ENNReal.ofReal (Real.exp (-Φ' (v, y))) ∂Q₀) =ᵐ[μ₀] fun _ ↦ 1 := by
    filter_upwards [hnorm, h_ae_v] with v hv hvy
    rw [← hv]
    exact lintegral_congr_ae (hvy.mono fun y hy ↦ by dsimp only; rw [hy])
  rw [lintegral_congr_ae hae, lintegral_one, measure_univ]

private theorem infinite_dim_bayes_of_measurable {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    (μ₀ : Measure X) (Q₀ : Measure Y) [IsProbabilityMeasure μ₀] [SFinite Q₀]
    {Φ : X × Y → ℝ} (hΦ : Measurable Φ)
    (hnorm : ∀ᵐ v ∂μ₀, ∫⁻ y, ENNReal.ofReal (Real.exp (-Φ (v, y))) ∂Q₀ = 1) :
    let ν := jointBayesModel μ₀ Q₀ Φ
    have : IsProbabilityMeasure ν :=
      isProbabilityMeasure_jointBayesModel μ₀ Q₀ hΦ.aemeasurable hnorm
    (condDistrib Prod.fst Prod.snd ν =ᵐ[Q₀]
      fun y ↦ gibbsPosterior μ₀ (fun v ↦ Φ (v, y))) ∧
    (∀ᵐ y ∂Q₀, Integrable (fun v ↦ Real.exp (-Φ (v, y))) μ₀ ∧
      0 < gibbsPartition μ₀ (fun v ↦ Φ (v, y)) ∧
      gibbsPosterior μ₀ (fun v ↦ Φ (v, y)) ≪ μ₀ ∧
      (gibbsPosterior μ₀ (fun v ↦ Φ (v, y))).rnDeriv μ₀ =ᵐ[μ₀]
        fun v ↦ ENNReal.ofReal
          ((gibbsPartition μ₀ (fun v' ↦ Φ (v', y)))⁻¹ * Real.exp (-Φ (v, y)))) := by
  intro ν
  have : IsProbabilityMeasure ν :=
    isProbabilityMeasure_jointBayesModel μ₀ Q₀ hΦ.aemeasurable hnorm
  let w : X × Y → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (Real.exp (-Φ p))
  have hw_meas : Measurable w := by fun_prop
  have hw_symm : ∫⁻ y, (∫⁻ v, w (v, y) ∂μ₀) ∂Q₀ = 1 := by
    rw [← lintegral_prod_symm _ hw_meas.aemeasurable, ← setLIntegral_univ,
      ← withDensity_apply _ MeasurableSet.univ, ← jointBayesModel_def]
    exact measure_univ
  have hZ_lt_top : ∀ᵐ y ∂Q₀, ∫⁻ v, w (v, y) ∂μ₀ < ∞ :=
    ae_lt_top (hw_meas.lintegral_prod_left') (ne_of_eq_of_ne hw_symm ENNReal.one_ne_top)
  have h_int : ∀ᵐ y ∂Q₀, Integrable (fun v ↦ Real.exp (-Φ (v, y))) μ₀ := by
    filter_upwards [hZ_lt_top] with y hy
    refine ⟨(hΦ.comp (measurable_id.prodMk measurable_const)).neg.exp.aestronglyMeasurable, ?_⟩
    simpa [HasFiniteIntegral, w, Real.eNorm_of_nonneg (Real.exp_nonneg _)] using hy
  have h_pos : ∀ᵐ y ∂Q₀, 0 < gibbsPartition μ₀ (fun v ↦ Φ (v, y)) := by
    filter_upwards [h_int] with y hy
    exact gibbsPartition_pos hy
  let κ : Y → Measure X := fun y ↦ gibbsPosterior μ₀ (fun v ↦ Φ (v, y))
  have hν_snd : ν.map Prod.snd = Q₀.withDensity (fun y ↦ ∫⁻ v, w (v, y) ∂μ₀) := by
    refine Measure.ext fun B hB ↦ ?_
    rw [Measure.map_apply measurable_snd hB]
    dsimp only [ν]
    rw [jointBayesModel_def,
      withDensity_apply _ (measurable_snd hB), ← lintegral_indicator (measurable_snd hB),
      lintegral_prod_symm _ (hw_meas.indicator (measurable_snd hB)).aemeasurable,
      withDensity_apply _ hB, ← lintegral_indicator hB]
    refine lintegral_congr fun y ↦ ?_
    by_cases hy : y ∈ B
    · rw [Set.indicator_of_mem hy]
      exact lintegral_congr fun v ↦ Set.indicator_of_mem (show (v, y) ∈ Prod.snd ⁻¹' B from hy) _
    · rw [Set.indicator_of_notMem hy]
      have hzero : (fun v : X ↦ (Prod.snd ⁻¹' B).indicator w (v, y)) = fun _ ↦ 0 := by
        ext v
        exact Set.indicator_of_notMem (show (v, y) ∉ Prod.snd ⁻¹' B from hy) w
      rw [hzero, lintegral_zero]
  have hQ₀_ac : Q₀ ≪ ν.map Prod.snd := by
    rw [hν_snd]
    refine Measure.AbsolutelyContinuous.mk fun B hB hnull ↦ ?_
    rw [withDensity_apply _ hB, setLIntegral_eq_zero_iff hB (hw_meas.lintegral_prod_left')] at hnull
    have hpos_all : ∀ y, 0 < ∫⁻ v, w (v, y) ∂μ₀ := fun y ↦ by
      have hm : Measurable (fun v ↦ w (v, y)) := by fun_prop
      have hnz : ¬ (fun v ↦ w (v, y)) =ᵐ[μ₀] 0 := by
        intro heq
        have ⟨v₀, hv₀⟩ := Filter.Eventually.exists heq
        have hposv : 0 < w (v₀, y) := ENNReal.ofReal_pos.mpr (Real.exp_pos _)
        exact hposv.ne' hv₀
      exact pos_iff_ne_zero.mpr ((lintegral_eq_zero_iff hm).not.mpr hnz)
    by_contra hQ0_nz
    have : NeZero (Q₀.restrict B) := ⟨fun h0 ↦ hQ0_nz (by simp [← Measure.restrict_apply_univ, h0])⟩
    have hres : ∀ᵐ y ∂(Q₀.restrict B), ∫⁻ v, w (v, y) ∂μ₀ = 0 :=
      (ae_restrict_mem hB).mp (ae_restrict_of_ae hnull)
    obtain ⟨y, hy0⟩ := hres.exists
    exact (hpos_all y).ne' hy0
  have hκ_meas : ∀ s, MeasurableSet s → Measurable fun y ↦ κ y s := fun s hs ↦ by
    have hZ_meas : Measurable (fun y ↦ gibbsPartition μ₀ (fun v ↦ Φ (v, y))) := by
      have h1 : Measurable (fun y ↦ (∫⁻ v, w (v, y) ∂μ₀).toReal) :=
        hw_meas.lintegral_prod_left'.ennreal_toReal
      have heqZ : (fun y ↦ gibbsPartition μ₀ (fun v ↦ Φ (v, y))) =
          fun y ↦ (∫⁻ v, w (v, y) ∂μ₀).toReal := by
        ext y
        rw [gibbsPartition_eq_integral]
        rcases eq_or_lt_of_le (le_top : (∫⁻ v, w (v, y) ∂μ₀) ≤ ∞) with htop | hfin
        · simp only [htop, ENNReal.toReal_top]
          have hni : ¬ Integrable (fun v ↦ Real.exp (-Φ (v, y))) μ₀ := by
            intro hint
            have hlt := hint.lintegral_lt_top
            have hle : (∫⁻ v, w (v, y) ∂μ₀) < ∞ := by
              simpa [HasFiniteIntegral, w, Real.eNorm_of_nonneg (Real.exp_nonneg _)] using hlt
            rw [htop] at hle
            exact lt_irrefl ∞ hle
          exact integral_undef hni
        · have hint : Integrable (fun v ↦ Real.exp (-Φ (v, y))) μ₀ :=
            ⟨(hΦ.comp (measurable_id.prodMk measurable_const)).neg.exp.aestronglyMeasurable,
              by simpa [HasFiniteIntegral, w, Real.eNorm_of_nonneg (Real.exp_nonneg _)] using hfin⟩
          rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
            hint.aestronglyMeasurable]
      rw [heqZ]
      exact h1
    have heq : (fun y ↦ κ y s) = fun y ↦
        ENNReal.ofReal (gibbsPartition μ₀ (fun v ↦ Φ (v, y)))⁻¹ * ∫⁻ v in s, w (v, y) ∂μ₀ := by
      ext y
      rw [show κ y s = gibbsPosterior μ₀ (fun v ↦ Φ (v, y)) s from rfl,
        gibbsPosterior_apply μ₀ _ hs, ← lintegral_const_mul _ (by fun_prop)]
      refine setLIntegral_congr_fun hs fun v _ ↦ ?_
      rw [gibbsDensity_apply]
      have hZ_nn : 0 ≤ gibbsPartition μ₀ (fun v' ↦ Φ (v', y)) := by
        rw [gibbsPartition_eq_integral]
        exact integral_nonneg fun _ ↦ Real.exp_nonneg _
      rw [ENNReal.ofReal_mul (inv_nonneg.mpr hZ_nn)]
    rw [heq]
    have h_ind_meas : Measurable (fun y ↦ ∫⁻ v in s, w (v, y) ∂μ₀) := by
      have hm : Measurable (fun y ↦ ∫⁻ v, (s ×ˢ univ).indicator w (v, y) ∂μ₀) :=
        (hw_meas.indicator (hs.prod MeasurableSet.univ)).lintegral_prod_left'
      have heq_ind : (fun y ↦ ∫⁻ v in s, w (v, y) ∂μ₀) =
          fun y ↦ ∫⁻ v, (s ×ˢ univ).indicator w (v, y) ∂μ₀ := by
        ext y
        rw [← lintegral_indicator hs]
        refine lintegral_congr fun v ↦ ?_
        by_cases hv : v ∈ s
        · rw [Set.indicator_of_mem hv, Set.indicator_of_mem (Set.mk_mem_prod hv (Set.mem_univ _))]
        · rw [Set.indicator_of_notMem hv,
            Set.indicator_of_notMem (show (v, y) ∉ s ×ˢ (univ : Set Y) from fun h ↦ hv h.1)]
      rw [heq_ind]
      exact hm
    exact (hZ_meas.inv.ennreal_ofReal).mul h_ind_meas
  let κKer : Kernel Y X := ⟨κ, Measure.measurable_measure.mpr hκ_meas⟩
  have hκ_fin : IsFiniteKernel κKer := ⟨1, ENNReal.one_lt_top, fun y ↦ by
    change gibbsPosterior μ₀ (fun v ↦ Φ (v, y)) univ ≤ 1
    by_cases hint : Integrable (fun v ↦ Real.exp (-Φ (v, y))) μ₀
    · have := isProbabilityMeasure_gibbsPosterior hint
      exact measure_univ.le
    · rw [gibbsPosterior_apply μ₀ _ MeasurableSet.univ, Measure.restrict_univ]
      have hZ0 : gibbsPartition μ₀ (fun v' ↦ Φ (v', y)) = 0 := by
        rw [gibbsPartition_eq_integral]
        exact integral_undef hint
      simp [gibbsDensity_apply, hZ0]⟩
  have h_comp : ν.map Prod.swap = (ν.map Prod.snd) ⊗ₘ κKer := by
    refine Measure.ext fun A hA ↦ ?_
    rw [Measure.map_apply measurable_swap hA, Measure.compProd_apply hA, hν_snd]
    dsimp only [ν]
    rw [jointBayesModel_def, withDensity_apply _ (measurable_swap hA),
      ← lintegral_indicator (measurable_swap hA),
      lintegral_prod_symm _ (hw_meas.indicator (measurable_swap hA)).aemeasurable]
    have hdens_meas : Measurable (fun y ↦ ∫⁻ v, w (v, y) ∂μ₀) := hw_meas.lintegral_prod_left'
    have hf_meas : Measurable (fun y ↦ κKer y (Prod.mk y ⁻¹' A)) :=
      Kernel.measurable_kernel_prodMk_left hA
    rw [lintegral_withDensity_eq_lintegral_mul _ hdens_meas hf_meas]
    refine lintegral_congr_ae ?_
    filter_upwards [h_int, h_pos, hZ_lt_top] with y hint hZ_pos hfin
    dsimp only [Pi.mul_apply]
    have hslice : MeasurableSet (Prod.mk y ⁻¹' A) :=
      hA.preimage (measurable_const.prodMk measurable_id)
    have h_ind : (∫⁻ v, (Prod.swap ⁻¹' A).indicator w (v, y) ∂μ₀) =
        ∫⁻ v in Prod.mk y ⁻¹' A, w (v, y) ∂μ₀ := by
      rw [← lintegral_indicator hslice]
      refine lintegral_congr fun v ↦ ?_
      by_cases hmem : (y, v) ∈ A <;> simp [hmem]
    have hZ_eq : (∫⁻ v, w (v, y) ∂μ₀) = ENNReal.ofReal (gibbsPartition μ₀ (fun v ↦ Φ (v, y))) := by
      rw [gibbsPartition_eq_integral, integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ Real.exp_nonneg _) hint.aestronglyMeasurable,
        ENNReal.ofReal_toReal hfin.ne]
    rw [h_ind, hZ_eq]
    change _ = ENNReal.ofReal (gibbsPartition μ₀ (fun v ↦ Φ (v, y))) *
      gibbsPosterior μ₀ (fun v ↦ Φ (v, y)) (Prod.mk y ⁻¹' A)
    rw [gibbsPosterior_apply μ₀ _ hslice, ← lintegral_const_mul _ (by fun_prop)]
    refine setLIntegral_congr_fun hslice fun v _ ↦ ?_
    rw [gibbsDensity_apply, ENNReal.ofReal_mul (inv_nonneg.mpr hZ_pos.le), ← mul_assoc,
      ← ENNReal.ofReal_mul hZ_pos.le, mul_inv_cancel₀ hZ_pos.ne', ENNReal.ofReal_one, one_mul]
  have hcond : condDistrib Prod.fst Prod.snd ν =ᵐ[ν.map Prod.snd] κKer :=
    condDistrib_ae_eq_of_measure_eq_compProd_of_measurable measurable_snd measurable_fst h_comp
  refine ⟨hQ₀_ac.ae_eq hcond, ?_⟩
  filter_upwards [h_int, h_pos] with y hint hZ_pos
  have h_ac : gibbsPosterior μ₀ (fun v ↦ Φ (v, y)) ≪ μ₀ := by
    rw [gibbsPosterior_def, weightedGibbsPosterior_def]
    exact withDensity_absolutelyContinuous _ _
  refine ⟨hint, hZ_pos, h_ac, ?_⟩
  have hφ_meas : Measurable (fun v ↦ Φ (v, y)) :=
    hΦ.comp (measurable_id.prodMk measurable_const)
  have hrn := Measure.rnDeriv_withDensity μ₀ (measurable_gibbsDensity μ₀ hφ_meas).ennreal_ofReal
  refine (hrn.mono fun v hv ↦ ?_)
  rw [gibbsPosterior_def, weightedGibbsPosterior_def]
  change (μ₀.withDensity fun θ ↦
    ENNReal.ofReal (weightedGibbsDensity μ₀ (fun _ ↦ 1) (fun v' ↦ Φ (v', y)) θ)).rnDeriv μ₀ v = _
  simp_rw [← gibbsDensity_def]
  rw [hv]
  dsimp only
  rw [gibbsDensity_apply]

/-- **Theorem 1.1 (Dashti–Stuart 2017, Theorem 14, generalized to Standard Borel spaces)**: for any
$\nu_0$-measurable potential $\Phi : X \times Y \to \mathbb{R}$ defining normalized conditional
likelihoods $\exp(-\Phi(v, \cdot))$, where $X$ is Standard Borel (in particular any separable
Banach space with its Borel $\sigma$-algebra) and $Y$ is a measurable space, the conditional
distribution $\mu^y$ of $v \mid y$ under $\nu = \exp(-\Phi)\,\nu_0$ agrees $\mathbb{Q}_0$-almost
surely with `gibbsPosterior μ₀ (fun v ↦ Φ (v, y))`, satisfies $\mu^y \ll \mu_0$, and has
Radon–Nikodym derivative $\frac{d\mu^y}{d\mu_0}(v) = \frac{1}{Z_y}\exp(-\Phi(v, y))$. -/
theorem theorem_1_1_infinite_dim_bayes {X Y : Type*} [MeasurableSpace X]
    [StandardBorelSpace X] [Nonempty X] [MeasurableSpace Y]
    (μ₀ : Measure X) (Q₀ : Measure Y) [IsProbabilityMeasure μ₀] [SFinite Q₀]
    {Φ : X × Y → ℝ} (hΦ : AEMeasurable Φ (μ₀.prod Q₀))
    (hnorm : ∀ᵐ v ∂μ₀, ∫⁻ y, ENNReal.ofReal (Real.exp (-Φ (v, y))) ∂Q₀ = 1) :
    let ν := jointBayesModel μ₀ Q₀ Φ
    have : IsProbabilityMeasure ν := isProbabilityMeasure_jointBayesModel μ₀ Q₀ hΦ hnorm
    (∀ᵐ y ∂Q₀, Integrable (fun v ↦ Real.exp (-Φ (v, y))) μ₀ ∧
      0 < gibbsPartition μ₀ (fun v ↦ Φ (v, y))) ∧
    (condDistrib Prod.fst Prod.snd ν =ᵐ[Q₀]
      fun y ↦ gibbsPosterior μ₀ (fun v ↦ Φ (v, y))) ∧
    (∀ᵐ y ∂Q₀,
      gibbsPosterior μ₀ (fun v ↦ Φ (v, y)) ≪ μ₀ ∧
      (gibbsPosterior μ₀ (fun v ↦ Φ (v, y))).rnDeriv μ₀ =ᵐ[μ₀]
        fun v ↦ ENNReal.ofReal
          ((gibbsPartition μ₀ (fun v' ↦ Φ (v', y)))⁻¹ * Real.exp (-Φ (v, y)))) := by
  let Φ' := hΦ.mk Φ
  have hΦ'_meas : Measurable Φ' := hΦ.measurable_mk
  have hΦ_ae : Φ =ᵐ[μ₀.prod Q₀] Φ' := hΦ.ae_eq_mk
  have h_ae_v : ∀ᵐ v ∂μ₀, ∀ᵐ y ∂Q₀, Φ (v, y) = Φ' (v, y) := Measure.ae_ae_of_ae_prod hΦ_ae
  have h_ae_y : ∀ᵐ y ∂Q₀, ∀ᵐ v ∂μ₀, Φ (v, y) = Φ' (v, y) := by
    have hswap : (fun q : Y × X ↦ Φ q.swap) =ᵐ[Q₀.prod μ₀] fun q : Y × X ↦ Φ' q.swap :=
      (Measure.measurePreserving_swap (μ := Q₀) (ν := μ₀)).quasiMeasurePreserving.ae hΦ_ae
    exact Measure.ae_ae_of_ae_prod hswap
  have hnorm' : ∀ᵐ v ∂μ₀, ∫⁻ y, ENNReal.ofReal (Real.exp (-Φ' (v, y))) ∂Q₀ = 1 := by
    filter_upwards [hnorm, h_ae_v] with v hv hvy
    rw [← hv]
    exact lintegral_congr_ae (hvy.mono fun y hy ↦ by dsimp only; rw [hy])
  have hν_eq : jointBayesModel μ₀ Q₀ Φ = jointBayesModel μ₀ Q₀ Φ' := by
    rw [jointBayesModel_def, jointBayesModel_def]
    exact withDensity_congr_ae (hΦ_ae.mono fun p hp ↦ by dsimp only; rw [hp])
  obtain ⟨hcond, h_all⟩ := infinite_dim_bayes_of_measurable μ₀ Q₀ hΦ'_meas hnorm'
  have h_post_eq : ∀ᵐ y ∂Q₀,
      gibbsPartition μ₀ (fun v ↦ Φ (v, y)) = gibbsPartition μ₀ (fun v ↦ Φ' (v, y)) ∧
      gibbsPosterior μ₀ (fun v ↦ Φ (v, y)) = gibbsPosterior μ₀ (fun v ↦ Φ' (v, y)) := by
    filter_upwards [h_ae_y] with y hy
    have hZ : gibbsPartition μ₀ (fun v ↦ Φ (v, y)) = gibbsPartition μ₀ (fun v ↦ Φ' (v, y)) := by
      rw [gibbsPartition_eq_integral, gibbsPartition_eq_integral]
      exact integral_congr_ae (hy.mono fun v hv ↦ by dsimp only; rw [hv])
    refine ⟨hZ, ?_⟩
    rw [gibbsPosterior_def, weightedGibbsPosterior_def, gibbsPosterior_def,
      weightedGibbsPosterior_def]
    refine withDensity_congr_ae (hy.mono fun v hv ↦ ?_)
    dsimp only
    rw [← gibbsDensity_def, ← gibbsDensity_def, gibbsDensity_apply, gibbsDensity_apply, hZ, hv]
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [h_all, h_ae_y, h_post_eq] with y ⟨hint', hpos', _, _⟩ hy ⟨hZ, _⟩
    refine ⟨hint'.congr (hy.mono fun v hv ↦ by dsimp only; rw [hv]), ?_⟩
    rwa [hZ]
  · have hcond_congr : ∀ {ν₁ ν₂ : Measure (X × Y)}
        (_ : IsProbabilityMeasure ν₁) (_ : IsProbabilityMeasure ν₂),
        ν₁ = ν₂ → condDistrib Prod.fst Prod.snd ν₁ = condDistrib Prod.fst Prod.snd ν₂ := by
      rintro ν₁ ν₂ _ _ rfl
      rfl
    have h1 : IsProbabilityMeasure (jointBayesModel μ₀ Q₀ Φ) :=
      isProbabilityMeasure_jointBayesModel μ₀ Q₀ hΦ hnorm
    have h2 : IsProbabilityMeasure (jointBayesModel μ₀ Q₀ Φ') :=
      isProbabilityMeasure_jointBayesModel μ₀ Q₀ hΦ'_meas.aemeasurable hnorm'
    rw [hcond_congr h1 h2 hν_eq]
    filter_upwards [hcond, h_post_eq] with y hy ⟨_, hpost⟩
    rw [hy, hpost]
  · filter_upwards [h_all, h_ae_y, h_post_eq] with y ⟨_, _, hac', hrn'⟩ hy ⟨hZ, hpost⟩
    rw [hpost]
    refine ⟨hac', ?_⟩
    filter_upwards [hrn', hy] with v hv1 hv2
    rw [hv1, hZ, hv2]

end InfiniteDimBayes

section GaussianLevelSetNull

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

private lemma measurableSet_continuousMap_eval_eq_thr {L : ℕ} (D : ElectrodeDomain E L)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (c : ℝ) :
    MeasurableSet
      {p : C(closure (D.omega : Set (Amb E)), ℝ) × Amb E |
        ∃ hx : p.2 ∈ (D.omega : Set (Amb E)), p.1 ⟨p.2, subset_closure hx⟩ = c} := by
  let K := closure (D.omega : Set (Amb E))
  have : CompactSpace K := isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  let S' : Set (C(K, ℝ) × K) := {q : C(K, ℝ) × K | q.1 q.2 = c}
  have hS'_closed : IsClosed S' :=
    isClosed_singleton.preimage (continuous_fst.eval continuous_snd)
  let φ : C(K, ℝ) × K → C(K, ℝ) × Amb E := Prod.map id Subtype.val
  have hφ : Topology.IsClosedEmbedding φ :=
    Topology.IsClosedEmbedding.id.prodMap isClosed_closure.isClosedEmbedding_subtypeVal
  have hS_closed : IsClosed (φ '' S') := hφ.isClosed_iff_image_isClosed.mp hS'_closed
  have heq :
      {p : C(K, ℝ) × Amb E |
        ∃ hx : p.2 ∈ (D.omega : Set (Amb E)), p.1 ⟨p.2, subset_closure hx⟩ = c} =
      (univ ×ˢ (D.omega : Set (Amb E))) ∩ (φ '' S') := by
    ext p
    simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, true_and, mem_image, Prod.exists,
      S', φ]
    constructor
    · rintro ⟨hx, hval⟩
      exact ⟨hx, p.1, ⟨p.2, subset_closure hx⟩, hval, rfl⟩
    · rintro ⟨hx, u, ⟨y, hy⟩, hval, hpeq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hpeq
      exact ⟨hx, hval⟩
  rw [heq]
  exact (MeasurableSet.univ.prod D.omega.isOpen.measurableSet).inter hS_closed.measurableSet

/-- **Iglesias–Lu–Stuart (2016), Proposition 2.8**: if $\mu$ is a Gaussian measure on
$C(\overline{\Omega})$ whose pointwise evaluation functionals have nonzero variance at
$\mathrm{vol}|_\Omega$-almost every $x \in \Omega$, then for any level-set specification
$(c_0, \dots, c_M)$, almost every draw $u \sim \mu$ has zero-Lebesgue-measure threshold level
sets $\{x \in \Omega : u(x) = c_j\}$ for all $j = 0, \dots, M$. -/
theorem ae_levelSetThresholdSet_null_of_isGaussian {L M : ℕ} (D : ElectrodeDomain E L)
    (S : LevelSetSpec M)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsGaussian μ]
    (hnondeg : ∀ᵐ x ∂volume.restrict (D.omega : Set (Amb E)),
      ∀ hx : x ∈ (D.omega : Set (Amb E)),
        have : CompactSpace (closure (D.omega : Set (Amb E))) :=
          isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
        Var[ContinuousMap.evalCLM ℝ (M := ℝ) (⟨x, subset_closure hx⟩ :
          closure (D.omega : Set (Amb E))); μ] ≠ 0) :
    ∀ᵐ u ∂μ, ∀ j : Fin (M + 1),
      (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S u j) = 0 := by
  have : CompactSpace (closure (D.omega : Set (Amb E))) :=
    isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  have : IsFiniteMeasure (volume.restrict (D.omega : Set (Amb E))) :=
    ⟨by simpa only [Measure.restrict_apply_univ] using D.isBounded.measure_lt_top⟩
  rw [ae_all_iff]
  intro j
  let A : Set (C(closure (D.omega : Set (Amb E)), ℝ) × Amb E) :=
    {p | ∃ hx : p.2 ∈ (D.omega : Set (Amb E)),
      p.1 ⟨p.2, subset_closure hx⟩ = S.thresholds j}
  have hA_meas : MeasurableSet A := measurableSet_continuousMap_eval_eq_thr D (S.thresholds j)
  have h_prod_null : (μ.prod (volume.restrict (D.omega : Set (Amb E)))) A = 0 := by
    rw [Measure.prod_apply_symm hA_meas]
    refine lintegral_eq_zero_iff (measurable_measure_prodMk_right hA_meas) |>.mpr ?_
    filter_upwards [ae_restrict_mem D.omega.isOpen.measurableSet, hnondeg] with x hxΩ hx_var
    let ev := ContinuousMap.evalCLM ℝ (M := ℝ)
      (⟨x, subset_closure hxΩ⟩ : closure (D.omega : Set (Amb E)))
    have hpre : (fun u ↦ (u, x)) ⁻¹' A = ev ⁻¹' {S.thresholds j} := by
      ext u
      simp only [mem_preimage, mem_ofPred_eq, mem_singleton_iff, A, ev,
        ContinuousMap.evalCLM_apply]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hxΩ, h⟩⟩
    rw [hpre, ← Measure.map_apply ev.continuous.measurable (measurableSet_singleton _),
      IsGaussian.map_eq_gaussianReal ev]
    have hvar_pos : 0 < Var[ev; μ] :=
      lt_of_le_of_ne (variance_nonneg ev μ) (Ne.symm (hx_var hxΩ))
    have hnn : Var[ev; μ].toNNReal ≠ 0 := by
      simp [Real.toNNReal_eq_zero, not_le.mpr hvar_pos]
    have := nullSingletonClass_gaussianReal (μ := μ[ev]) hnn
    exact measure_singleton (S.thresholds j)
  rw [Measure.prod_apply hA_meas] at h_prod_null
  have h_ae : ∀ᵐ u ∂μ, (volume.restrict (D.omega : Set (Amb E))) (Prod.mk u ⁻¹' A) = 0 :=
    (lintegral_eq_zero_iff (measurable_measure_prodMk_left hA_meas)).mp h_prod_null
  filter_upwards [h_ae] with u hu
  have h_eq : levelSetThresholdSet D S u j = Prod.mk u ⁻¹' A := by
    ext x
    simp [mem_levelSetThresholdSet_iff, A]
  rwa [h_eq]

/-- Two-parameter Gaussian prior corollary: under independent non-degenerate Gaussian priors
$\mu_1, \mu_2$, almost every pair $(u_1, u_2) \sim \mu_1 \times \mu_2$ has zero-Lebesgue-measure
threshold level sets for both components. -/
theorem ae_jointPrior_levelSetNull_of_isGaussian {L M₁ M₂ : ℕ} (D : ElectrodeDomain E L)
    (S₁ : LevelSetSpec M₁) (S₂ : LevelSetSpec M₂)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (μ₁ μ₂ : Measure (C(closure D.omega.carrier, ℝ)))
    [IsGaussian μ₁] [IsGaussian μ₂]
    (hnondeg₁ : ∀ᵐ x ∂volume.restrict (D.omega : Set (Amb E)),
      ∀ hx : x ∈ (D.omega : Set (Amb E)),
        have : CompactSpace (closure (D.omega : Set (Amb E))) :=
          isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
        Var[ContinuousMap.evalCLM ℝ (M := ℝ) (⟨x, subset_closure hx⟩ :
          closure (D.omega : Set (Amb E))); μ₁] ≠ 0)
    (hnondeg₂ : ∀ᵐ x ∂volume.restrict (D.omega : Set (Amb E)),
      ∀ hx : x ∈ (D.omega : Set (Amb E)),
        have : CompactSpace (closure (D.omega : Set (Amb E))) :=
          isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
        Var[ContinuousMap.evalCLM ℝ (M := ℝ) (⟨x, subset_closure hx⟩ :
          closure (D.omega : Set (Amb E))); μ₂] ≠ 0) :
    ∀ᵐ p ∂jointPrior μ₁ μ₂,
      (∀ j : Fin (M₁ + 1),
        (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S₁ p.1 j) = 0) ∧
      (∀ j : Fin (M₂ + 1),
        (volume.restrict (D.omega : Set (Amb E))) (levelSetThresholdSet D S₂ p.2 j) = 0) :=
  ae_jointPrior_levelSetNull D S₁ S₂ μ₁ μ₂
    (ae_levelSetThresholdSet_null_of_isGaussian D S₁ μ₁ hnondeg₁)
    (ae_levelSetThresholdSet_null_of_isGaussian D S₂ μ₂ hnondeg₂)

end GaussianLevelSetNull

section ConcreteDiscAndPrior

private def discChartRight : Amb ℝ ≃ᵃⁱ[ℝ] Amb ℝ :=
  (AffineIsometryEquiv.vaddConst ℝ (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))).symm.trans
    (LinearIsometryEquiv.neg ℝ).toAffineIsometryEquiv

private def discChartLeft : Amb ℝ ≃ᵃⁱ[ℝ] Amb ℝ :=
  (AffineIsometryEquiv.vaddConst ℝ (WithLp.toLp 2 ((-1 : ℝ), (0 : ℝ)))).symm

private lemma discChartRight_zero :
    discChartRight 0 = WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) := by
  apply WithLp.ofLp_injective
  ext <;> simp [discChartRight]

private lemma discChartLeft_zero :
    discChartLeft 0 = WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)) := by
  apply WithLp.ofLp_injective
  ext <;> simp [discChartLeft]

private lemma discChartRight_fst_gt_half {x : Amb ℝ}
    (hx : discChartRight x ∈ normalCylinder (1 / 2) (1 / 2)) :
    (1 / 2 : ℝ) < x.fst := by
  rw [mem_normalCylinder] at hx
  have hfst : (discChartRight x).fst = 1 - x.fst := by
    simp [discChartRight]
  linarith [hx.1, hx.2.1]

private lemma discChartLeft_fst_lt_neg_half {x : Amb ℝ}
    (hx : discChartLeft x ∈ normalCylinder (1 / 2) (1 / 2)) :
    x.fst < -(1 / 2 : ℝ) := by
  rw [mem_normalCylinder] at hx
  have hfst : (discChartLeft x).fst = x.fst + 1 := by
    simp [discChartLeft]
  linarith [hx.1, hx.2.1]

private lemma unitDisc_chart_spec (e : Amb ℝ ≃ᵃⁱ[ℝ] Amb ℝ)
    (he0 : e 0 = WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) :
    (unitDisc : Set (Amb ℝ)).IsLipschitzChartWith
      ((1 / 2 : ℝ) / √(1 ^ 2 - (1 / 2 : ℝ) ^ 2)).toNNReal e
      (ballGraph 1 (1 / 2) (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))) (1 / 2) (1 / 2) := by
  rw [Set.isLipschitzChartWith_iff]
  refine ⟨by norm_num, by norm_num, ?_, ?_, fun z hz ↦ ?_⟩
  · simp [ballGraph_def]
  · exact lipschitzWith_ballGraph (by norm_num) (by norm_num)
  · have hball := symm_mem_ball_iff_ballGraph_lt (e := e) (r := 1) (ρ := 1 / 2)
      (a := 1 / 2) (b := 1 / 2) zero_le_one
      (by simp [he0]; norm_num) (by simp [he0]) hz
    simpa [coe_unitDisc, he0] using hball

private lemma unitDisc_electrode_measure_bounds (e : Amb ℝ ≃ᵃⁱ[ℝ] Amb ℝ)
    (he0 : e 0 = WithLp.toLp 2 ((1 : ℝ), (0 : ℝ))) :
    let O := frontier (unitDisc : Set (Amb ℝ)) ∩ e ⁻¹' normalCylinder (1 / 2) (1 / 2)
    0 < (μHE[Module.finrank ℝ ℝ] : Measure (Amb ℝ)) O ∧
      (μHE[Module.finrank ℝ ℝ] : Measure (Amb ℝ)) O ≠ ∞ := by
  intro O
  have hchart := unitDisc_chart_spec e he0
  let φ := ballGraph 1 (1 / 2) (WithLp.toLp 2 ((1 : ℝ), (0 : ℝ)))
  have hpre_eq : normalGraphEmbedding φ ⁻¹' normalCylinder (1 / 2) (1 / 2) =
      Metric.ball (0 : ℝ) (1 / 2) := by
    ext y
    simp only [mem_preimage, mem_normalCylinder, normalGraphEmbedding_fst, normalGraphEmbedding_snd,
      Metric.mem_ball, dist_zero_right]
    constructor
    · intro h
      exact h.2.2
    · intro hy
      have hy_abs : |y| < 1 / 2 := by simpa [Real.norm_eq_abs] using hy
      have hmin : min |y - 0| (1 / 2) = |y| := by
        rw [sub_zero]
        exact min_eq_left hy_abs.le
      have hsq : |y| ^ 2 < 1 / 4 := by
        nlinarith [abs_nonneg y, hy_abs]
      have hsqrt_gt : 1 / 2 < √(1 ^ 2 - min |y - 0| (1 / 2) ^ 2) := by
        rw [hmin]
        have h1 : (1 / 2 : ℝ) ^ 2 < 1 ^ 2 - |y| ^ 2 := by linarith
        simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
          Real.sqrt_lt_sqrt (by positivity) h1
      have hsqrt_le : √(1 ^ 2 - min |y - 0| (1 / 2) ^ 2) ≤ 1 := by
        rw [hmin]
        have h1 : 1 ^ 2 - |y| ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg |y|]
        simpa using Real.sqrt_le_sqrt h1
      have hφ_def : φ y = 1 - √(1 ^ 2 - min |y - 0| (1 / 2) ^ 2) := by
        simp [φ, ballGraph_def, Real.norm_eq_abs]
      rw [hφ_def]
      exact ⟨by linarith, by linarith, hy⟩
  have hlo := hchart.volume_le_euclideanHausdorffMeasure_frontier_inter
  have hhi := hchart.euclideanHausdorffMeasure_frontier_inter_le
  rw [hpre_eq] at hlo hhi
  have hvol_pos : (0 : ℝ≥0∞) < volume (Metric.ball (0 : ℝ) (1 / 2)) :=
    Metric.measure_ball_pos volume 0 (by norm_num)
  have hvol_lt : volume (Metric.ball (0 : ℝ) (1 / 2)) < ∞ :=
    Metric.isBounded_ball.measure_lt_top
  refine ⟨lt_of_lt_of_le hvol_pos hlo, ?_⟩
  exact (lt_of_le_of_lt hhi (ENNReal.mul_lt_top ENNReal.coe_lt_top hvol_lt)).ne

/-- Concrete 2-electrode Lipschitz domain on `TauCeti.unitDisc` with two symmetric open
boundary electrodes centered around $(1, 0)$ and $(-1, 0)$. -/
def unitDiscElectrodeDomain : ElectrodeDomain ℝ 2 where
  omega := unitDisc
  lipschitzConst := 1
  isLipschitzDomainWith := isLipschitzDomainWith_unitDisc zero_lt_one
  isBounded := isBounded_unitDisc
  electrodes := ![
    frontier (unitDisc : Set (Amb ℝ)) ∩ discChartRight ⁻¹' normalCylinder (1 / 2) (1 / 2),
    frontier (unitDisc : Set (Amb ℝ)) ∩ discChartLeft ⁻¹' normalCylinder (1 / 2) (1 / 2)]
  measurableSet_electrodes l := by
    fin_cases l
    · exact measurableSet_frontier_inter_preimage_normalCylinder _ discChartRight _ _
    · exact measurableSet_frontier_inter_preimage_normalCylinder _ discChartLeft _ _
  electrodes_subset_frontier l := by
    fin_cases l <;> exact inter_subset_left
  pairwise_disjoint_electrodes i j hij := by
    dsimp only
    rw [Set.disjoint_left]
    intro x hxi hxj
    fin_cases i <;> fin_cases j
    · exact hij rfl
    · have h1 := discChartRight_fst_gt_half hxi.2
      have h2 := discChartLeft_fst_lt_neg_half hxj.2
      linarith
    · have h1 := discChartLeft_fst_lt_neg_half hxi.2
      have h2 := discChartRight_fst_gt_half hxj.2
      linarith
    · exact hij rfl
  surfaceMeasure_electrodes_pos l := by
    fin_cases l
    · exact (unitDisc_electrode_measure_bounds discChartRight discChartRight_zero).1
    · exact (unitDisc_electrode_measure_bounds discChartLeft discChartLeft_zero).1
  surfaceMeasure_electrodes_ne_top l := by
    fin_cases l
    · exact (unitDisc_electrode_measure_bounds discChartRight discChartRight_zero).2
    · exact (unitDisc_electrode_measure_bounds discChartLeft discChartLeft_zero).2

/-- The open spatial domain of `unitDiscElectrodeDomain` is `TauCeti.unitDisc`. -/
theorem unitDiscElectrodeDomain_omega : unitDiscElectrodeDomain.omega = unitDisc := by rfl

section AffineGaussianPrior

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [BorelSpace E]

/-- Continuous linear map sending $(a_0, a_1) \in \mathbb{R} \times \mathbb{R}$ to the affine
continuous field $x \mapsto a_0 + a_1 x_1$ on $\overline{\Omega}$. -/
def affineFieldCLM {L : ℕ} (D : ElectrodeDomain E L) :
    (ℝ × ℝ) →L[ℝ] C(closure (D.omega : Set (Amb E)), ℝ) :=
  have : CompactSpace (closure (D.omega : Set (Amb E))) :=
    isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  let x₁ : C(closure (D.omega : Set (Amb E)), ℝ) :=
    ⟨fun x ↦ x.1.fst, (WithLp.continuous_fst 2 ℝ E).comp continuous_subtype_val⟩
  { toFun := fun p ↦ p.1 • ContinuousMap.const _ 1 + p.2 • x₁
    map_add' := fun p q ↦ by
      ext x
      simp [add_smul]
      ring
    map_smul' := fun r p ↦ by
      ext x
      simp [smul_smul]
    cont := by
      have h1 : Continuous (fun p : ℝ × ℝ ↦ p.1 • ContinuousMap.const
          (closure (D.omega : Set (Amb E))) (1 : ℝ)) :=
        continuous_fst.smul continuous_const
      have h2 : Continuous (fun p : ℝ × ℝ ↦ p.2 • x₁) := continuous_snd.smul continuous_const
      exact h1.add h2 }

/-- Unfolding evaluation of `affineFieldCLM`. -/
@[simp]
theorem affineFieldCLM_apply {L : ℕ} (D : ElectrodeDomain E L) (p : ℝ × ℝ)
    (x : closure (D.omega : Set (Amb E))) :
    affineFieldCLM D p x = p.1 + p.2 * x.1.fst := by
  dsimp [affineFieldCLM]
  simp

/-- Non-degenerate Gaussian random field prior on $C(\overline{\Omega})$ given by the law of
$x \mapsto \xi_0 + \xi_1 x_1$ with independent $\xi_0, \xi_1 \sim \mathcal{N}(0, 1)$. -/
def affineFieldGaussianPrior {L : ℕ} (D : ElectrodeDomain E L)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))] :
    Measure (C(closure D.omega.carrier, ℝ)) :=
  ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (affineFieldCLM D)

/-- Unfolding equation for `affineFieldGaussianPrior`. -/
theorem affineFieldGaussianPrior_def {L : ℕ} (D : ElectrodeDomain E L)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))] :
    affineFieldGaussianPrior D =
      ((gaussianReal 0 1).prod (gaussianReal 0 1)).map (affineFieldCLM D) := by
  rfl

/-- `affineFieldGaussianPrior D` is a Gaussian probability measure on $C(\overline{\Omega})$. -/
instance instIsGaussianAffineFieldGaussianPrior {L : ℕ} (D : ElectrodeDomain E L)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))] :
    IsGaussian (affineFieldGaussianPrior D) := by
  rw [affineFieldGaussianPrior_def]
  exact isGaussian_map_of_measurable (L := affineFieldCLM D)
    (affineFieldCLM D).continuous.measurable

/-- Pointwise evaluation under `affineFieldGaussianPrior D` has variance $1 + x_1^2 \ne 0$. -/
theorem variance_evalCLM_affineFieldGaussianPrior_ne_zero {L : ℕ} (D : ElectrodeDomain E L)
    [MeasurableSpace (C(closure D.omega.carrier, ℝ))]
    [BorelSpace (C(closure D.omega.carrier, ℝ))]
    (x : closure (D.omega : Set (Amb E))) :
    have : CompactSpace (closure (D.omega : Set (Amb E))) :=
      isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
    Var[ContinuousMap.evalCLM ℝ (M := ℝ) x; affineFieldGaussianPrior D] ≠ 0 := by
  have : CompactSpace (closure (D.omega : Set (Amb E))) :=
    isCompact_iff_compactSpace.mp D.isBounded.isCompact_closure
  let ev := ContinuousMap.evalCLM ℝ (M := ℝ) x
  let π := (gaussianReal 0 1).prod (gaussianReal 0 1)
  have hcomp : (ev ∘ affineFieldCLM D) = fun p : ℝ × ℝ ↦ p.1 + p.2 * x.1.fst := by
    ext p
    simp [ev]
  have hmap : (affineFieldGaussianPrior D).map ev =
      π.map (fun p : ℝ × ℝ ↦ p.1 + p.2 * x.1.fst) := by
    rw [affineFieldGaussianPrior_def,
      Measure.map_map ev.continuous.measurable (affineFieldCLM D).continuous.measurable, hcomp]
  have hind : IndepFun (fun p : ℝ × ℝ ↦ p.1) (fun p : ℝ × ℝ ↦ p.2 * x.1.fst) π :=
    ProbabilityTheory.indepFun_prod measurable_id (measurable_id.mul_const x.1.fst)
  have h1 : HasLaw (fun p : ℝ × ℝ ↦ p.1) (gaussianReal 0 1) π :=
    ⟨measurable_fst.aemeasurable, by rw [Measure.map_fst_prod, measure_univ, one_smul]⟩
  have h2 : HasLaw (fun p : ℝ × ℝ ↦ p.2 * x.1.fst)
      (gaussianReal (x.1.fst * 0) (.mk (x.1.fst ^ 2) (sq_nonneg _) * 1)) π :=
    gaussianReal_mul_const
      ⟨measurable_snd.aemeasurable, by rw [Measure.map_snd_prod, measure_univ, one_smul]⟩ x.1.fst
  have hsum : π.map (fun p : ℝ × ℝ ↦ p.1 + p.2 * x.1.fst) =
      gaussianReal (0 + x.1.fst * 0) (1 + .mk (x.1.fst ^ 2) (sq_nonneg _) * 1) :=
    gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  have hev_law : (affineFieldGaussianPrior D).map ev =
      gaussianReal 0 (1 + .mk (x.1.fst ^ 2) (sq_nonneg _)) := by
    rw [hmap, hsum, mul_zero, add_zero, mul_one]
  have hvar_eq : Var[ev; affineFieldGaussianPrior D] =
      Var[id; (affineFieldGaussianPrior D).map ev] := by
    rw [variance_map aemeasurable_id ev.continuous.aemeasurable]
    rfl
  rw [hvar_eq, hev_law, variance_id_gaussianReal]
  have hpos : (0 : ℝ) < 1 + x.1.fst ^ 2 := by positivity
  exact hpos.ne'

end AffineGaussianPrior

end ConcreteDiscAndPrior

end

end Papers.arxiv_2404_11552

end
