module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sarah Boufelja Y., Anthony Quinn, Robert
   Shorten, "Randomized Transport Plans via Hierarchical Fully Probabilistic Design",
   arXiv:2408.02701 (v1), https://arxiv.org/abs/2408.02701. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Papers.arxiv_2408_02701.BaseFpdOt

import TauCeti.InformationTheory.KullbackLeibler.ChainRule
import TauCeti.InformationTheory.KullbackLeibler.Convex

/-!
# Hierarchical FPD-OT Primal Reduction, Adapted Hyperprior, and Weak Duality

Variational reduction of Hierarchical Fully Probabilistic Design for Optimal Transport
(`arXiv:2408.02701v1`) under standard Lean axioms: conditional chain-rule decomposition of
`hfpdPrimalObjective`, two-step information-processing reduction to `normalizedAdaptedHyperprior`
and `gibbsHyperprior`, strict-convexity primal uniqueness, and unconditional weak duality.

## Main declarations

* `Papers.arxiv_2408_02701.klDiv_withDensity_boltzmannWeight_add_ofReal_neg_log`: extended-
  potential Gibbs change-of-reference identity for `klDiv`.
* `Papers.arxiv_2408_02701.klDiv_hierarchicalModel_eq_klDiv`,
  `Papers.arxiv_2408_02701.hfpdPrimalObjective_eq_klDiv_add_lintegral`: hyperprior reduction and
  chain-rule decomposition of `hfpdPrimalObjective`.
* `Papers.arxiv_2408_02701.hfpdPrimalObjective_eq_klDiv_normalizedAdapted_add`,
  `Papers.arxiv_2408_02701.klDiv_hierarchicalModel_jointIdealModel_normalizedAdapted`,
  `Papers.arxiv_2408_02701.isLeast_hfpdPrimalObjective_univ`,
  `Papers.arxiv_2408_02701.eq_normalizedAdaptedHyperprior_of_hfpdPrimalObjective_le`: adapted
  hyperprior primal equivalence, literal factorized decomposition, and Step 1 attainment.
* `Papers.arxiv_2408_02701.hfpdPrimalObjective_add_potentials_eq_klDiv_gibbsHyperprior`,
  `Papers.arxiv_2408_02701.toReal_hfpdPrimalObjective_eq_repairedDualObjective_add`,
  `Papers.arxiv_2408_02701.repairedDualObjective_le_toReal_hfpdPrimalObjective`,
  `Papers.arxiv_2408_02701.paperDualObjective_le_toReal_hfpdPrimalObjective_add_one`,
  `Papers.arxiv_2408_02701.eq_of_isMinOn_hfpdPrimalObjective`: exact Gibbs Lagrangian identity,
  weak duality, and strict-convexity primal minimizer uniqueness.

## Source correspondence

Read against `main.tex` (`arXiv:2408.02701v1`):
* `\label{eq:primal}`, `\label{set:hierachical_model}` (lines 298–319):
  `hfpdPrimalObjective_eq_klDiv_add_lintegral`, `eq_of_isMinOn_hfpdPrimalObjective`.
* `\label{main_theorem}`,
  `\label{eq:Mtilde}` (lines 373–390, 423–428):
  `normalizedAdaptedHyperprior_eq_gibbsHyperprior_zero`,
  `hfpdPrimalObjective_eq_klDiv_normalizedAdapted_add`,
  `klDiv_hierarchicalModel_jointIdealModel_normalizedAdapted`,
  `isLeast_hfpdPrimalObjective_univ`,
  `eq_normalizedAdaptedHyperprior_of_hfpdPrimalObjective_le`.
* `\label{eq:hyperprior}`, `\label{eq:Mo}` (lines 391–395, 429–435):
  `isProbabilityMeasure_gibbsHyperprior`,
  `hfpdPrimalObjective_add_potentials_eq_klDiv_gibbsHyperprior`,
  `toReal_hfpdPrimalObjective_eq_repairedDualObjective_add`.
* `\label{eq:dual}`, `\label{normalization}` (lines 396–408):
  `repairedDualObjective_le_toReal_hfpdPrimalObjective`,
  `paperDualObjective_le_toReal_hfpdPrimalObjective_add_one`.

## Formalization Notes

* In `\label{eq:new_primal}`, and `\label{eq:Mo}`, the consistent
  hierarchical model induced by `S̃` is `hierarchicalModel S̃`, whereas
  `jointIdealModel (expectedPlan S̃) S̃` adds
  `∫⁻ π, klDiv (evalPlanKernel π) (expectedPlan S̃) ∂S`; both identities are proved here.
* In `\label{eq:dual}` and `\label{normalization}`, `paperNormalizer` carries an `exp(-1)` factor
  that shifts `paperDualObjective` by `+ 1` above `repairedDualObjective`; both are proved here.
-/

public section
noncomputable section

namespace Papers.arxiv_2408_02701

open MeasureTheory InformationTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

/-! ### Swap invariance and extended-potential Gibbs change of reference -/

section GeneralFoundations

private lemma klDiv_map_swap {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ ν : Measure (α × β)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map Prod.swap) (ν.map Prod.swap) = klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν measurable_swap) ?_
  have hswap : ∀ ρ : Measure (α × β), (ρ.map Prod.swap).map Prod.swap = ρ := fun ρ ↦ by
    rw [Measure.map_map measurable_swap measurable_swap]; simp
  simpa [hswap μ, hswap ν] using klDiv_map_le (μ.map Prod.swap) (ν.map Prod.swap) measurable_swap

/-- For any measurable extended-real energy `E` on a finite measure space, `boltzmannWeight ∘ E`
is integrable. -/
theorem integrable_boltzmannWeight_comp {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {E : α → ℝ≥0∞} (hE : Measurable E) :
    Integrable (fun x ↦ boltzmannWeight (E x)) ν :=
  (integrable_const (1 : ℝ)).mono' (measurable_boltzmannWeight.comp hE).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ by
      rw [Real.norm_of_nonneg (boltzmannWeight_nonneg _)]; exact boltzmannWeight_le_one _)

/-- On a probability space, the expectation of `boltzmannWeight ∘ E` is at most `1`. -/
theorem integral_boltzmannWeight_le_one {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {E : α → ℝ≥0∞} (hE : Measurable E) :
    ∫ x, boltzmannWeight (E x) ∂ν ≤ 1 :=
  (integral_mono_ae (integrable_boltzmannWeight_comp hE) (integrable_const 1)
    (Eventually.of_forall fun _ ↦ boltzmannWeight_le_one _)).trans_eq (by simp)

/-- Normalizing `boltzmannWeight (E x)` against a probability measure `ν` when its integral is
positive yields a probability measure. -/
theorem isProbabilityMeasure_withDensity_boltzmannWeight {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsProbabilityMeasure ν] {E : α → ℝ≥0∞} (hE : Measurable E)
    (hZ : 0 < ∫ x, boltzmannWeight (E x) ∂ν) :
    IsProbabilityMeasure
      (ν.withDensity fun x ↦
        ENNReal.ofReal ((∫ y, boltzmannWeight (E y) ∂ν)⁻¹ * boltzmannWeight (E x))) := by
  refine ⟨?_⟩
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal ((integrable_boltzmannWeight_comp hE).const_mul _)
      (Eventually.of_forall fun _ ↦ mul_nonneg (inv_nonneg.mpr hZ.le) (boltzmannWeight_nonneg _)),
    integral_const_mul, inv_mul_cancel₀ hZ.ne', ENNReal.ofReal_one]

/-- A Boltzmann partition integral is strictly positive if and only if `E` is not `ν`-almost
everywhere `∞`. -/
theorem pos_integral_boltzmannWeight_iff {α : Type*} [MeasurableSpace α]
    {ν : Measure α} [IsFiniteMeasure ν] {E : α → ℝ≥0∞} (hE : Measurable E) :
    0 < ∫ x, boltzmannWeight (E x) ∂ν ↔ ¬ (∀ᵐ x ∂ν, E x = ∞) := by
  refine ⟨fun hpos hae ↦ hpos.ne' (integral_eq_zero_of_ae <| hae.mono fun _ hx ↦ by simp [hx]),
    fun hnot ↦ lt_of_le_of_ne (integral_nonneg fun _ ↦ boltzmannWeight_nonneg _) fun h0 ↦ hnot ?_⟩
  filter_upwards [(integral_eq_zero_iff_of_nonneg (fun _ ↦ boltzmannWeight_nonneg _)
    (integrable_boltzmannWeight_comp hE)).mp h0.symm] with x hx
  by_contra hne
  exact (boltzmannWeight_pos_iff.mpr hne).ne' hx

/-- Extended-potential Gibbs change-of-reference identity for Kullback–Leibler divergence:
relative entropy against the normalized Boltzmann tilt plus `-Real.log Z` equals
`(∫⁻ x, E x ∂μ) + klDiv μ ν`. -/
theorem klDiv_withDensity_boltzmannWeight_add_ofReal_neg_log {α : Type*} [MeasurableSpace α]
    {μ ν : Measure α} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {E : α → ℝ≥0∞} (hE : Measurable E) (hZ : 0 < ∫ x, boltzmannWeight (E x) ∂ν) :
    klDiv μ (ν.withDensity fun x ↦
        ENNReal.ofReal ((∫ y, boltzmannWeight (E y) ∂ν)⁻¹ * boltzmannWeight (E x))) +
      ENNReal.ofReal (-Real.log (∫ y, boltzmannWeight (E y) ∂ν)) =
      (∫⁻ x, E x ∂μ) + klDiv μ ν := by
  set Z := ∫ y, boltzmannWeight (E y) ∂ν
  set w : α → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Z⁻¹ * boltzmannWeight (E x))
  set γ : Measure α := ν.withDensity w
  have hlog_nonneg : 0 ≤ -Real.log Z :=
    neg_nonneg.mpr (Real.log_nonpos hZ.le (integral_boltzmannWeight_le_one hE))
  have hγ_prob : IsProbabilityMeasure γ := isProbabilityMeasure_withDensity_boltzmannWeight hE hZ
  have hw_meas : Measurable w :=
    ((measurable_boltzmannWeight.comp hE).const_mul Z⁻¹).ennreal_ofReal
  by_cases hμν : μ ≪ ν
  swap
  · have hμγ : ¬ μ ≪ γ := fun h ↦ hμν (h.trans (withDensity_absolutelyContinuous ν w))
    simp [klDiv_of_not_ac hμγ, klDiv_of_not_ac hμν]
  by_cases hfin : ∀ᵐ x ∂μ, E x ≠ ∞
  swap
  · have htop_meas : μ {x | E x = ∞} ≠ 0 := by simpa [ae_iff, not_not] using hfin
    have hγ_zero : γ {x | E x = ∞} = 0 := by
      change γ (E ⁻¹' {∞}) = 0
      rw [show γ = ν.withDensity w from rfl, withDensity_apply _ (hE (measurableSet_singleton ∞)),
        lintegral_eq_zero_iff hw_meas]
      filter_upwards [ae_restrict_mem (hE (measurableSet_singleton ∞))] with x hx
      simp [w, show E x = ∞ from hx]
    have hμγ : ¬ μ ≪ γ := fun hac ↦ htop_meas (hac hγ_zero)
    simp [klDiv_of_not_ac hμγ, lintegral_eq_top_of_measure_eq_top_ne_zero hE.aemeasurable htop_meas]
  have hμγ : μ ≪ γ := Measure.AbsolutelyContinuous.mk fun A hAm hA0 ↦ by
    rw [show γ = ν.withDensity w from rfl, withDensity_apply _ hAm,
      lintegral_eq_zero_iff hw_meas] at hA0
    have h_aeA : ∀ᵐ x ∂ν, x ∈ A → w x = 0 := (ae_restrict_iff' hAm).mp hA0
    have hν_inter : ν (A ∩ {x | E x ≠ ∞}) = 0 := by
      have h_ae_imp : ∀ᵐ x ∂ν, x ∈ A → E x = ∞ := by
        filter_upwards [h_aeA] with x hx hxA
        by_contra hxE
        exact (ENNReal.ofReal_pos.mpr
          (mul_pos (inv_pos.mpr hZ) (boltzmannWeight_pos_iff.mpr hxE))).ne' (hx hxA)
      rw [show A ∩ {x | E x ≠ ∞} = {x | ¬ (x ∈ A → E x = ∞)} by ext; simp]
      exact ae_iff.mp h_ae_imp
    rw [← Set.inter_union_sdiff A {x | E x ≠ ∞}]
    exact measure_union_null (hμν hν_inter) (measure_mono_null (fun _ hx ↦ hx.2) (ae_iff.mp hfin))
  have hrn_ν : (fun x ↦ w x * μ.rnDeriv γ x) =ᵐ[ν] μ.rnDeriv ν := by
    have h_eq : ν.withDensity (w * μ.rnDeriv γ) = μ := by
      rw [withDensity_mul ν hw_meas (Measure.measurable_rnDeriv μ γ),
        Measure.withDensity_rnDeriv_eq μ γ hμγ]
    have h1 := Measure.rnDeriv_withDensity ν (hw_meas.mul (Measure.measurable_rnDeriv μ γ))
    rw [h_eq] at h1
    exact h1.symm
  have hllr : llr μ γ =ᵐ[μ] fun x ↦ ((E x).toReal + Real.log Z) + llr μ ν x := by
    filter_upwards [hfin, hμν.ae_le hrn_ν, Measure.rnDeriv_pos hμγ,
      hμγ.ae_le (Measure.rnDeriv_lt_top μ γ), Measure.rnDeriv_pos hμν,
      hμν.ae_le (Measure.rnDeriv_lt_top μ ν)] with x hxE hmul hγ_pos hγ_lt hν_pos hν_lt
    have hw_pos : 0 < Z⁻¹ * Real.exp (-(E x).toReal) :=
      mul_pos (inv_pos.mpr hZ) (Real.exp_pos _)
    have hmul_real :
        (Z⁻¹ * Real.exp (-(E x).toReal)) * (μ.rnDeriv γ x).toReal = (μ.rnDeriv ν x).toReal := by
      have := congrArg ENNReal.toReal hmul
      rwa [ENNReal.toReal_mul, show w x = ENNReal.ofReal (Z⁻¹ * Real.exp (-(E x).toReal)) from by
        simp [w, boltzmannWeight_of_ne_top hxE], ENNReal.toReal_ofReal hw_pos.le] at this
    have hsolve : (μ.rnDeriv γ x).toReal =
        (μ.rnDeriv ν x).toReal * (Z * Real.exp (E x).toReal) := by
      rw [← hmul_real]
      have hexp : Real.exp (-(E x).toReal) * Real.exp (E x).toReal = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      calc (μ.rnDeriv γ x).toReal
          = (Z * Z⁻¹) * (Real.exp (-(E x).toReal) * Real.exp (E x).toReal) *
              (μ.rnDeriv γ x).toReal := by
            rw [mul_inv_cancel₀ hZ.ne', hexp, one_mul, one_mul]
        _ = Z⁻¹ * Real.exp (-(E x).toReal) * (μ.rnDeriv γ x).toReal *
              (Z * Real.exp (E x).toReal) := by ring
    have hν_real_pos : 0 < (μ.rnDeriv ν x).toReal := ENNReal.toReal_pos hν_pos.ne' hν_lt.ne
    simp only [llr_def, hsolve]
    rw [Real.log_mul hν_real_pos.ne' (mul_pos hZ (Real.exp_pos _)).ne',
      Real.log_mul hZ.ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  set f : α → ℝ := fun x ↦ (E x).toReal
  have hf_nonneg : ∀ x, 0 ≤ f x := fun _ ↦ ENNReal.toReal_nonneg
  have hiff : Integrable (llr μ γ) μ ↔ Integrable f μ ∧ Integrable (llr μ ν) μ := by
    refine ⟨fun hintG ↦ ?_, fun ⟨hfi, hint⟩ ↦
      (integrable_congr hllr).mpr ((hfi.add (integrable_const _)).add hint)⟩
    have hint : Integrable (llr μ ν) μ := by
      refine TauCeti.integrable_llr_of_ae_le hμν (hintG.sub (integrable_const (Real.log Z))) ?_
      filter_upwards [hllr] with x hx
      simp only [Pi.sub_apply, hx]; linarith [hf_nonneg x]
    have hf_ae : f =ᵐ[μ] fun x ↦ (llr μ γ x - llr μ ν x) - Real.log Z := by
      filter_upwards [hllr] with x hx; simp only [f, hx]; ring
    exact ⟨(integrable_congr hf_ae).mpr ((hintG.sub hint).sub (integrable_const _)), hint⟩
  have hlint_eq : ∫⁻ x, E x ∂μ = ∫⁻ x, ENNReal.ofReal (f x) ∂μ :=
    lintegral_congr_ae (hfin.mono fun x hx ↦ (ENNReal.ofReal_toReal hx).symm)
  by_cases h : Integrable f μ ∧ Integrable (llr μ ν) μ
  swap
  · rw [klDiv_of_not_integrable (mt hiff.mp h), top_add, hlint_eq, eq_comm, ENNReal.add_eq_top]
    refine (not_and_or.mp h).imp (fun hfi ↦ ?_) klDiv_of_not_integrable
    by_contra hne
    exact hfi ((lintegral_ofReal_ne_top_iff_integrable hE.ennreal_toReal.aestronglyMeasurable
      (Eventually.of_forall hf_nonneg)).mp hne)
  obtain ⟨hfi, hint⟩ := h
  have hintG := hiff.mpr ⟨hfi, hint⟩
  have hP := integral_llr_add_sub_measure_univ_nonneg hμν hint
  have hG := integral_llr_add_sub_measure_univ_nonneg hμγ hintG
  rw [klDiv_of_ac_of_integrable hμγ hintG, klDiv_of_ac_of_integrable hμν hint, hlint_eq,
    ← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf_nonneg)]
  simp only [probReal_univ, add_sub_cancel_right] at hP hG ⊢
  have hint_sum : ∫ x, llr μ γ x ∂μ = ∫ x, f x ∂μ + Real.log Z + ∫ x, llr μ ν x ∂μ := by
    calc ∫ x, llr μ γ x ∂μ
        = ∫ x, ((f x + Real.log Z) + llr μ ν x) ∂μ := integral_congr_ae hllr
      _ = ∫ x, (f x + Real.log Z) ∂μ + ∫ x, llr μ ν x ∂μ :=
          integral_add (hfi.add (integrable_const _)) hint
      _ = ∫ x, f x ∂μ + Real.log Z + ∫ x, llr μ ν x ∂μ := by
          rw [integral_add hfi (integrable_const _), integral_const]
          simp [probReal_univ]
  rw [← ENNReal.ofReal_add hG hlog_nonneg, ← ENNReal.ofReal_add (integral_nonneg hf_nonneg) hP,
    hint_sum]
  congr 1; ring

end GeneralFoundations

/-! ### Chain-rule primal decomposition and Step 1 adapted hyperprior -/

section PrimalReduction

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]

/-- Relative entropy between two consistent hierarchical Bayesian models `hierarchicalModel S₁` and
`hierarchicalModel S₂` reduces to `klDiv S₁ S₂` between their hyperpriors. -/
theorem klDiv_hierarchicalModel_eq_klDiv
    (S₁ S₂ : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsFiniteMeasure S₁] [IsFiniteMeasure S₂] :
    klDiv (hierarchicalModel S₁) (hierarchicalModel S₂) = klDiv S₁ S₂ := by
  rw [hierarchicalModel_eq_map_swap, hierarchicalModel_eq_map_swap, klDiv_map_swap,
    klDiv_compProd_left]

private instance instIsFiniteMeasureAdaptedHyperpriorMeasure
    (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsFiniteMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) :
    IsFiniteMeasure (adaptedHyperpriorMeasure S_I π_I) := by
  refine ⟨?_⟩
  rw [adaptedHyperpriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hle : (∫⁻ π, ENNReal.ofReal (boltzmannWeight (klDiv (evalPlanKernel π) π_I)) ∂S_I) ≤
      S_I Set.univ :=
    (lintegral_mono (g := fun _ ↦ (1 : ℝ≥0∞)) fun _ ↦ by
      simpa using ENNReal.ofReal_le_ofReal (boltzmannWeight_le_one _)).trans_eq (by simp)
  exact lt_of_le_of_lt hle (measure_lt_top S_I Set.univ)

private instance instIsFiniteMeasureNormalizedAdaptedHyperprior
    (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsFiniteMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) :
    IsFiniteMeasure (normalizedAdaptedHyperprior S_I π_I) := by
  refine ⟨?_⟩
  rw [normalizedAdaptedHyperprior_def, smul_apply, smul_eq_mul]
  by_cases h0 : adaptedHyperpriorMeasure S_I π_I Set.univ = 0
  · simp [h0]
  · rw [ENNReal.inv_mul_cancel h0 (measure_ne_top _ _)]; exact ENNReal.one_lt_top

/-- Relative entropy of `hierarchicalModel S` against
`hierarchicalModel (normalizedAdaptedHyperprior S_I π_I)` equals
`klDiv S (normalizedAdaptedHyperprior S_I π_I)`. -/
theorem klDiv_hierarchicalModel_normalizedAdapted_eq
    (S S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsFiniteMeasure S] [IsFiniteMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) :
    klDiv (hierarchicalModel S) (hierarchicalModel (normalizedAdaptedHyperprior S_I π_I)) =
      klDiv S (normalizedAdaptedHyperprior S_I π_I) :=
  klDiv_hierarchicalModel_eq_klDiv S (normalizedAdaptedHyperprior S_I π_I)

/-- Conditional chain-rule decomposition of the hierarchical primal objective:
`hfpdPrimalObjective S π_I S_I = klDiv S S_I + ∫⁻ π, klDiv (evalPlanKernel π) π_I ∂S`. -/
theorem hfpdPrimalObjective_eq_klDiv_add_lintegral [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    (S : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsFiniteMeasure S]
    (π_I : Measure (ΩX × ΩY)) [IsProbabilityMeasure π_I]
    (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsFiniteMeasure S_I] :
    hfpdPrimalObjective S π_I S_I =
      klDiv S S_I + ∫⁻ π, klDiv (evalPlanKernel π) π_I ∂S := by
  rw [hfpdPrimalObjective_def, hierarchicalModel_eq_map_swap, jointIdealModel_eq_map_swap,
    klDiv_map_swap, TauCeti.klDiv_compProd_eq_add_lintegral]
  rfl

/-- Total mass of `adaptedHyperpriorMeasure S_I π_I` equals `ENNReal.ofReal` of the base-tilt
partition integral. -/
theorem adaptedHyperpriorMeasure_univ_eq_ofReal [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsFiniteMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) [IsFiniteMeasure π_I] :
    adaptedHyperpriorMeasure S_I π_I Set.univ =
      ENNReal.ofReal (∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I) := by
  rw [adaptedHyperpriorMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ofReal_integral_eq_lintegral_ofReal
      (integrable_boltzmannWeight_comp (measurable_klDiv_evalPlanKernel π_I))
      (Eventually.of_forall fun _ ↦ boltzmannWeight_nonneg _)]

/-- When `0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ 0`, `normalizedAdaptedHyperprior S_I π_I`
coincides with `gibbsHyperprior S_I π_I μ₀ ν₀ 0`. -/
theorem normalizedAdaptedHyperprior_eq_gibbsHyperprior_zero [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    (S_I : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsFiniteMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) [IsFiniteMeasure π_I] (μ₀ : Measure ΩX) (ν₀ : Measure ΩY)
    (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ 0) :
    normalizedAdaptedHyperprior S_I π_I = gibbsHyperprior S_I π_I μ₀ ν₀ 0 := by
  have hZ0 : gibbsPartitionIntegral S_I π_I μ₀ ν₀ 0 =
      ∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I := by
    simp [gibbsPartitionIntegral_def]
  have hZ' : 0 < ∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I := hZ0 ▸ hZ
  have hw : Measurable fun π ↦
      ENNReal.ofReal (boltzmannWeight (klDiv (evalPlanKernel π) π_I)) :=
    (measurable_boltzmannWeight.comp (measurable_klDiv_evalPlanKernel π_I)).ennreal_ofReal
  ext A hAm
  rw [normalizedAdaptedHyperprior_def, smul_apply, smul_eq_mul,
    adaptedHyperpriorMeasure_univ_eq_ofReal, adaptedHyperpriorMeasure_def, gibbsHyperprior_def,
    withDensity_apply _ hAm, withDensity_apply _ hAm, hZ0, ← ENNReal.ofReal_inv_of_pos hZ',
    ← lintegral_const_mul _ hw]
  exact lintegral_congr fun _ ↦ by
    rw [gibbsEnergyExtended_zero_potentials, ← ENNReal.ofReal_mul (inv_nonneg.mpr hZ'.le)]

/-- `normalizedAdaptedHyperprior S_I π_I` is a probability measure whenever `S_I` is a probability
measure and the base-tilt partition integral is positive. -/
theorem isProbabilityMeasure_normalizedAdaptedHyperprior_of_integral_pos
    [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsFiniteMeasure π_I]
    (hZ : 0 < ∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I) :
    IsProbabilityMeasure (normalizedAdaptedHyperprior S_I π_I) := by
  have hZ0 : 0 < gibbsPartitionIntegral S_I π_I (0 : Measure ΩX) (0 : Measure ΩY) 0 := by
    simpa [gibbsPartitionIntegral_def] using hZ
  rw [normalizedAdaptedHyperprior_eq_gibbsHyperprior_zero S_I π_I (0 : Measure ΩX)
    (0 : Measure ΩY) hZ0, gibbsHyperprior_def]
  simpa [gibbsPartitionIntegral_def] using
    isProbabilityMeasure_withDensity_boltzmannWeight (measurable_klDiv_evalPlanKernel π_I) hZ

/-- Repaired hyperprior-level primal equivalence: `hfpdPrimalObjective S π_I S_I` equals the
relative entropy of `hierarchicalModel S` against
`hierarchicalModel (normalizedAdaptedHyperprior S_I π_I)` plus `ENNReal.ofReal (-Real.log Z₀)`. -/
theorem hfpdPrimalObjective_eq_klDiv_normalizedAdapted_add [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    (S : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsProbabilityMeasure S]
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) [IsProbabilityMeasure π_I]
    (hZ : 0 < ∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I) :
    hfpdPrimalObjective S π_I S_I =
      klDiv (hierarchicalModel S) (hierarchicalModel (normalizedAdaptedHyperprior S_I π_I)) +
        ENNReal.ofReal (-Real.log (∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I)) := by
  have hZ0 : 0 < gibbsPartitionIntegral S_I π_I (0 : Measure ΩX) (0 : Measure ΩY) 0 := by
    simpa [gibbsPartitionIntegral_def] using hZ
  have h_id := klDiv_withDensity_boltzmannWeight_add_ofReal_neg_log (μ := S)
    (measurable_klDiv_evalPlanKernel π_I) hZ
  rw [klDiv_hierarchicalModel_normalizedAdapted_eq,
    normalizedAdaptedHyperprior_eq_gibbsHyperprior_zero S_I π_I (0 : Measure ΩX)
      (0 : Measure ΩY) hZ0, gibbsHyperprior_def]
  simp only [gibbsPartitionIntegral_def, gibbsEnergyExtended_zero_potentials]
  rw [h_id, hfpdPrimalObjective_eq_klDiv_add_lintegral, add_comm]

/-- Exact decomposition of the literal factorized target
`jointIdealModel (expectedPlan (normalizedAdaptedHyperprior S_I π_I)) ...`: relative to
`klDiv S (normalizedAdaptedHyperprior S_I π_I)`, it adds the expected divergence against
`expectedPlan (normalizedAdaptedHyperprior S_I π_I)`. -/
theorem klDiv_hierarchicalModel_jointIdealModel_normalizedAdapted
    [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]
    (S : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsProbabilityMeasure S]
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) [IsProbabilityMeasure π_I]
    (hZ : 0 < ∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I) :
    klDiv (hierarchicalModel S)
        (jointIdealModel (expectedPlan (normalizedAdaptedHyperprior S_I π_I))
          (normalizedAdaptedHyperprior S_I π_I)) =
      klDiv S (normalizedAdaptedHyperprior S_I π_I) +
        ∫⁻ π, klDiv (evalPlanKernel π) (expectedPlan (normalizedAdaptedHyperprior S_I π_I)) ∂S := by
  let _ := isProbabilityMeasure_normalizedAdaptedHyperprior_of_integral_pos hZ
  rw [← hfpdPrimalObjective_def, hfpdPrimalObjective_eq_klDiv_add_lintegral]

/-- Unconstrained Step 1 optimality: `normalizedAdaptedHyperprior S_I π_I` minimizes
`hfpdPrimalObjective · π_I S_I` over all probability hyperpriors `S`. -/
theorem isLeast_hfpdPrimalObjective_univ [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) [IsProbabilityMeasure π_I]
    (hZ : 0 < ∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I) :
    IsLeast
      ((fun S ↦ hfpdPrimalObjective S π_I S_I) '' {S | IsProbabilityMeasure S})
      (hfpdPrimalObjective (normalizedAdaptedHyperprior S_I π_I) π_I S_I) := by
  let _ := isProbabilityMeasure_normalizedAdaptedHyperprior_of_integral_pos hZ
  refine ⟨⟨normalizedAdaptedHyperprior S_I π_I, inferInstance, rfl⟩, ?_⟩
  rintro _ ⟨S, hS, rfl⟩; dsimp only
  let _ : IsProbabilityMeasure S := hS
  rw [hfpdPrimalObjective_eq_klDiv_normalizedAdapted_add S π_I hZ,
    hfpdPrimalObjective_eq_klDiv_normalizedAdapted_add (normalizedAdaptedHyperprior S_I π_I)
      π_I hZ, klDiv_hierarchicalModel_normalizedAdapted_eq,
    klDiv_hierarchicalModel_normalizedAdapted_eq, klDiv_self, zero_add]
  exact le_add_self

/-- Uniqueness of the unconstrained Step 1 minimizer: a probability hyperprior `S` attains
`hfpdPrimalObjective (normalizedAdaptedHyperprior S_I π_I) π_I S_I` only when
`S = normalizedAdaptedHyperprior S_I π_I`. -/
theorem eq_normalizedAdaptedHyperprior_of_hfpdPrimalObjective_le
    [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]
    {S S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S]
    [IsProbabilityMeasure S_I] (π_I : Measure (ΩX × ΩY)) [IsProbabilityMeasure π_I]
    (hZ : 0 < ∫ π, boltzmannWeight (klDiv (evalPlanKernel π) π_I) ∂S_I)
    (hle : hfpdPrimalObjective S π_I S_I ≤
      hfpdPrimalObjective (normalizedAdaptedHyperprior S_I π_I) π_I S_I) :
    S = normalizedAdaptedHyperprior S_I π_I := by
  let _ := isProbabilityMeasure_normalizedAdaptedHyperprior_of_integral_pos hZ
  have heq := le_antisymm hle ((isLeast_hfpdPrimalObjective_univ π_I hZ).2 ⟨S, inferInstance, rfl⟩)
  rw [hfpdPrimalObjective_eq_klDiv_normalizedAdapted_add S π_I hZ,
    hfpdPrimalObjective_eq_klDiv_normalizedAdapted_add (normalizedAdaptedHyperprior S_I π_I)
      π_I hZ, klDiv_hierarchicalModel_normalizedAdapted_eq,
    klDiv_hierarchicalModel_normalizedAdapted_eq, klDiv_self] at heq
  exact (klDiv_eq_zero_iff.mp ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp heq))

end PrimalReduction

/-! ### Gibbs hyperprior, exact Lagrangian identity, primal uniqueness, and weak duality -/

section GibbsAndWeakDuality

variable {ΩX ΩY : Type*} [MeasurableSpace ΩX] [MeasurableSpace ΩY]

/-- Linearity of the extended Lebesgue expectation of `gibbsEnergyExtended` across base relative
entropy and the two weighted marginal KL divergences. -/
theorem lintegral_gibbsEnergyExtended_eq [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    (S : Measure (ProbabilityMeasure (ΩX × ΩY))) (π_I : Measure (ΩX × ΩY)) [IsFiniteMeasure π_I]
    (μ₀ : Measure ΩX) [IsFiniteMeasure μ₀] (ν₀ : Measure ΩY) [IsFiniteMeasure ν₀]
    (lam : Fin 2 → ℝ≥0) :
    ∫⁻ π, gibbsEnergyExtended π_I μ₀ ν₀ lam π ∂S =
      (∫⁻ π, klDiv (evalPlanKernel π) π_I ∂S) +
        (lam 0 : ℝ≥0∞) * (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S) +
        (lam 1 : ℝ≥0∞) * (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S) := by
  have hm0 := (measurable_marginalKLRiskExtended μ₀ ν₀ 0).const_mul (lam 0 : ℝ≥0∞)
  calc ∫⁻ π, gibbsEnergyExtended π_I μ₀ ν₀ lam π ∂S
      = ∫⁻ π, ((klDiv (evalPlanKernel π) π_I + (lam 0 : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π 0) +
          (lam 1 : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π 1) ∂S :=
        lintegral_congr fun π ↦ gibbsEnergyExtended_def π_I μ₀ ν₀ lam π
    _ = (∫⁻ π, (klDiv (evalPlanKernel π) π_I +
          (lam 0 : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π 0) ∂S) +
          ∫⁻ π, (lam 1 : ℝ≥0∞) * marginalKLRiskExtended μ₀ ν₀ π 1 ∂S :=
        lintegral_add_left ((measurable_klDiv_evalPlanKernel π_I).add hm0) _
    _ = _ := by
        rw [lintegral_add_left (measurable_klDiv_evalPlanKernel π_I),
          lintegral_const_mul _ (measurable_marginalKLRiskExtended μ₀ ν₀ 0),
          lintegral_const_mul _ (measurable_marginalKLRiskExtended μ₀ ν₀ 1)]

/-- Whenever `0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam`, `gibbsHyperprior S_I π_I μ₀ ν₀ lam` is
a probability measure on `ProbabilityMeasure (ΩX × ΩY)`. -/
theorem isProbabilityMeasure_gibbsHyperprior [MeasurableSpace.CountablyGenerated ΩX]
    [MeasurableSpace.CountablyGenerated ΩY]
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsFiniteMeasure π_I]
    {μ₀ : Measure ΩX} [IsFiniteMeasure μ₀] {ν₀ : Measure ΩY} [IsFiniteMeasure ν₀]
    {lam : Fin 2 → ℝ≥0} (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) :
    IsProbabilityMeasure (gibbsHyperprior S_I π_I μ₀ ν₀ lam) := by
  rw [gibbsHyperprior_def]; rw [gibbsPartitionIntegral_def] at hZ ⊢
  exact isProbabilityMeasure_withDensity_boltzmannWeight
    (measurable_gibbsEnergyExtended π_I μ₀ ν₀ lam) hZ

/-- Exact `ℝ≥0∞` Gibbs Lagrangian identity: for every probability hyperprior `S` and potentials
`lam : Fin 2 → ℝ≥0` with positive partition integral, the primal objective plus weighted marginal
KL expectations equals `klDiv S (gibbsHyperprior ... lam)` plus `-Real.log Z₀(lam)`. -/
theorem hfpdPrimalObjective_add_potentials_eq_klDiv_gibbsHyperprior
    [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]
    (S : Measure (ProbabilityMeasure (ΩX × ΩY))) [IsProbabilityMeasure S]
    {S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    (π_I : Measure (ΩX × ΩY)) [IsProbabilityMeasure π_I]
    (μ₀ : Measure ΩX) [IsFiniteMeasure μ₀] (ν₀ : Measure ΩY) [IsFiniteMeasure ν₀]
    (lam : Fin 2 → ℝ≥0) (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) :
    hfpdPrimalObjective S π_I S_I +
        (lam 0 : ℝ≥0∞) * (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S) +
        (lam 1 : ℝ≥0∞) * (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S) =
      klDiv S (gibbsHyperprior S_I π_I μ₀ ν₀ lam) +
        ENNReal.ofReal (-Real.log (gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam)) := by
  have hZ' : 0 < ∫ π, boltzmannWeight (gibbsEnergyExtended π_I μ₀ ν₀ lam π) ∂S_I := by
    rwa [← gibbsPartitionIntegral_def]
  rw [gibbsHyperprior_def, gibbsPartitionIntegral_def,
    klDiv_withDensity_boltzmannWeight_add_ofReal_neg_log (μ := S)
      (measurable_gibbsEnergyExtended π_I μ₀ ν₀ lam) hZ',
    lintegral_gibbsEnergyExtended_eq, hfpdPrimalObjective_eq_klDiv_add_lintegral]
  ac_rfl

/-- Real-valued Lagrangian decomposition for any feasible hyperprior `S` with finite primal
objective into `repairedDualObjective`, `(klDiv S (gibbsHyperprior ... lam)).toReal`, and the two
non-negative slack products. -/
theorem toReal_hfpdPrimalObjective_eq_repairedDualObjective_add
    [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]
    {S S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsProbabilityMeasure π_I]
    {μ₀ : Measure ΩX} [IsFiniteMeasure μ₀] {ν₀ : Measure ΩY} [IsFiniteMeasure ν₀]
    {η ζ : ℝ} {lam : Fin 2 → ℝ≥0}
    (hS : IsFeasibleHyperprior S μ₀ ν₀ η ζ) (hfin : hfpdPrimalObjective S π_I S_I ≠ ∞)
    (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) :
    (hfpdPrimalObjective S π_I S_I).toReal =
      repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam +
        (klDiv S (gibbsHyperprior S_I π_I μ₀ ν₀ lam)).toReal +
        (lam 0 : ℝ) * (η - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S).toReal) +
        (lam 1 : ℝ) * (ζ - (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S).toReal) := by
  obtain ⟨hS_prob, _, _, hR0, hR1⟩ := isFeasibleHyperprior_iff S μ₀ ν₀ η ζ |>.mp hS
  let _ : IsProbabilityMeasure S := hS_prob
  have hm0 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := lam 0))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR0)
  have hm1 := ENNReal.mul_ne_top (ENNReal.coe_ne_top (r := lam 1))
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hR1)
  have h_eq := hfpdPrimalObjective_add_potentials_eq_klDiv_gibbsHyperprior S π_I μ₀ ν₀ lam hZ
  have hlhs_top := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨hfin, hm0⟩, hm1⟩
  have hkl_top : klDiv S (gibbsHyperprior S_I π_I μ₀ ν₀ lam) ≠ ∞ := fun htop ↦
    hlhs_top (by rw [htop, top_add] at h_eq; exact h_eq)
  have hZ1 : gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam ≤ 1 := by
    rw [gibbsPartitionIntegral_def]
    exact integral_boltzmannWeight_le_one (measurable_gibbsEnergyExtended π_I μ₀ ν₀ lam)
  have h_real := congrArg ENNReal.toReal h_eq
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨hfin, hm0⟩) hm1,
    ENNReal.toReal_add hfin hm0, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.coe_toReal, ENNReal.coe_toReal, ENNReal.toReal_add hkl_top ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (neg_nonneg.mpr (Real.log_nonpos hZ.le hZ1))] at h_real
  rw [repairedDualObjective_def]; linarith

/-- Unconditional weak duality for `repairedDualObjective`: for every feasible hyperprior `S` with
finite primal objective and every `lam : Fin 2 → ℝ≥0` with positive partition integral,
`repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam ≤ (hfpdPrimalObjective S π_I S_I).toReal`. -/
theorem repairedDualObjective_le_toReal_hfpdPrimalObjective
    [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]
    {S S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsProbabilityMeasure π_I]
    {μ₀ : Measure ΩX} [IsFiniteMeasure μ₀] {ν₀ : Measure ΩY} [IsFiniteMeasure ν₀]
    {η ζ : ℝ} {lam : Fin 2 → ℝ≥0}
    (hS : IsFeasibleHyperprior S μ₀ ν₀ η ζ) (hfin : hfpdPrimalObjective S π_I S_I ≠ ∞)
    (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) :
    repairedDualObjective S_I π_I μ₀ ν₀ η ζ lam ≤ (hfpdPrimalObjective S π_I S_I).toReal := by
  obtain ⟨_, hη, hζ, hR0, hR1⟩ := isFeasibleHyperprior_iff S μ₀ ν₀ η ζ |>.mp hS
  have h0 : (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S).toReal ≤ η := by
    simpa [ENNReal.toReal_ofReal hη] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hR0
  have h1 : (∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S).toReal ≤ ζ := by
    simpa [ENNReal.toReal_ofReal hζ] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hR1
  rw [toReal_hfpdPrimalObjective_eq_repairedDualObjective_add hS hfin hZ]
  linarith [ENNReal.toReal_nonneg (a := klDiv S (gibbsHyperprior S_I π_I μ₀ ν₀ lam)),
    mul_nonneg (NNReal.coe_nonneg (lam 0)) (sub_nonneg.mpr h0),
    mul_nonneg (NNReal.coe_nonneg (lam 1)) (sub_nonneg.mpr h1)]

/-- Unconditional weak duality for `paperDualObjective`, carrying the `+ 1` shift from the `- 1`
exponent in `paperNormalizer`. -/
theorem paperDualObjective_le_toReal_hfpdPrimalObjective_add_one
    [MeasurableSpace.CountablyGenerated ΩX] [MeasurableSpace.CountablyGenerated ΩY]
    {S S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsProbabilityMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsProbabilityMeasure π_I]
    {μ₀ : Measure ΩX} [IsFiniteMeasure μ₀] {ν₀ : Measure ΩY} [IsFiniteMeasure ν₀]
    {η ζ : ℝ} {lam : Fin 2 → ℝ≥0}
    (hS : IsFeasibleHyperprior S μ₀ ν₀ η ζ) (hfin : hfpdPrimalObjective S π_I S_I ≠ ∞)
    (hZ : 0 < gibbsPartitionIntegral S_I π_I μ₀ ν₀ lam) :
    paperDualObjective S_I π_I μ₀ ν₀ η ζ lam ≤ (hfpdPrimalObjective S π_I S_I).toReal + 1 := by
  rw [paperDualObjective_eq_repairedDualObjective_add_one hZ]
  linarith [repairedDualObjective_le_toReal_hfpdPrimalObjective hS hfin hZ]

private lemma isFeasibleHyperprior_smul_add_smul
    {S₁ S₂ : Measure (ProbabilityMeasure (ΩX × ΩY))}
    {μ₀ : Measure ΩX} {ν₀ : Measure ΩY} {η ζ : ℝ} {a b : ℝ≥0} (hab : a + b = 1)
    (h₁ : IsFeasibleHyperprior S₁ μ₀ ν₀ η ζ) (h₂ : IsFeasibleHyperprior S₂ μ₀ ν₀ η ζ) :
    IsFeasibleHyperprior (a • S₁ + b • S₂) μ₀ ν₀ η ζ := by
  obtain ⟨hp₁, hη, hζ, h₁0, h₁1⟩ := isFeasibleHyperprior_iff _ _ _ _ _ |>.mp h₁
  obtain ⟨hp₂, _, _, h₂0, h₂1⟩ := isFeasibleHyperprior_iff _ _ _ _ _ |>.mp h₂
  let _ := hp₁; let _ := hp₂
  rw [isFeasibleHyperprior_iff]
  have hab_enn : (a : ℝ≥0∞) + (b : ℝ≥0∞) = 1 := by exact_mod_cast hab
  refine ⟨⟨by simp [hab_enn]⟩, hη, hζ, ?_, ?_⟩
  · rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    simp only [ENNReal.smul_def, smul_eq_mul]
    calc (a : ℝ≥0∞) * ∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S₁ +
            (b : ℝ≥0∞) * ∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 0 ∂S₂
        ≤ (a : ℝ≥0∞) * ENNReal.ofReal η + (b : ℝ≥0∞) * ENNReal.ofReal η := by gcongr
      _ = ENNReal.ofReal η := by rw [← add_mul, hab_enn, one_mul]
  · rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
    simp only [ENNReal.smul_def, smul_eq_mul]
    calc (a : ℝ≥0∞) * ∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S₁ +
            (b : ℝ≥0∞) * ∫⁻ π, marginalKLRiskExtended μ₀ ν₀ π 1 ∂S₂
        ≤ (a : ℝ≥0∞) * ENNReal.ofReal ζ + (b : ℝ≥0∞) * ENNReal.ofReal ζ := by gcongr
      _ = ENNReal.ofReal ζ := by rw [← add_mul, hab_enn, one_mul]

private lemma hierarchicalModel_smul_add_smul
    (S₁ S₂ : Measure (ProbabilityMeasure (ΩX × ΩY))) [SFinite S₁] [SFinite S₂] (a b : ℝ≥0) :
    hierarchicalModel (a • S₁ + b • S₂) =
      a • hierarchicalModel S₁ + b • hierarchicalModel S₂ := by
  ext A hAm
  have ha : (a • S₁ : Measure _) = (a : ℝ≥0∞) • S₁ := rfl
  have hb : (b • S₂ : Measure _) = (b : ℝ≥0∞) • S₂ := rfl
  rw [hierarchicalModel_eq_map_swap, hierarchicalModel_eq_map_swap, hierarchicalModel_eq_map_swap,
    add_apply, smul_apply, smul_apply, Measure.map_apply measurable_swap hAm,
    Measure.map_apply measurable_swap hAm, Measure.map_apply measurable_swap hAm, ha, hb,
    Measure.compProd_add_left, Measure.compProd_smul_left, Measure.compProd_smul_left,
    add_apply, smul_apply, smul_apply]
  rfl

/-- Strict-convexity uniqueness of the primal HFPD-OT minimizer: if `S₁` and `S₂` both minimize
`hfpdPrimalObjective · π_I S_I` over `IsFeasibleHyperprior · μ₀ ν₀ η ζ` with finite optimal value,
then `S₁ = S₂` and `hierarchicalModel S₁ = hierarchicalModel S₂`. -/
theorem eq_of_isMinOn_hfpdPrimalObjective
    {S₁ S₂ S_I : Measure (ProbabilityMeasure (ΩX × ΩY))} [IsFiniteMeasure S_I]
    {π_I : Measure (ΩX × ΩY)} [IsFiniteMeasure π_I] {μ₀ : Measure ΩX} {ν₀ : Measure ΩY} {η ζ : ℝ}
    (hS₁ : IsFeasibleHyperprior S₁ μ₀ ν₀ η ζ) (hS₂ : IsFeasibleHyperprior S₂ μ₀ ν₀ η ζ)
    (hmin₁ : IsMinOn (fun S ↦ hfpdPrimalObjective S π_I S_I)
      {S | IsFeasibleHyperprior S μ₀ ν₀ η ζ} S₁)
    (hmin₂ : IsMinOn (fun S ↦ hfpdPrimalObjective S π_I S_I)
      {S | IsFeasibleHyperprior S μ₀ ν₀ η ζ} S₂)
    (hfin₁ : hfpdPrimalObjective S₁ π_I S_I ≠ ∞) :
    S₁ = S₂ ∧ hierarchicalModel S₁ = hierarchicalModel S₂ := by
  let _ := (isFeasibleHyperprior_iff _ _ _ _ _ |>.mp hS₁).1
  let _ := (isFeasibleHyperprior_iff _ _ _ _ _ |>.mp hS₂).1
  have hval_eq : hfpdPrimalObjective S₁ π_I S_I = hfpdPrimalObjective S₂ π_I S_I :=
    le_antisymm (hmin₁ hS₂) (hmin₂ hS₁)
  have hfin₂ : hfpdPrimalObjective S₂ π_I S_I ≠ ∞ := hval_eq ▸ hfin₁
  have hI_fin : IsFiniteMeasure (jointIdealModel π_I S_I) := by
    rw [jointIdealModel_def]; infer_instance
  have hS_eq : S₁ = S₂ := by
    by_contra hne
    have hM_ne : hierarchicalModel S₁ ≠ hierarchicalModel S₂ := fun hMeq ↦
      hne (by simpa using congrArg Measure.snd hMeq)
    have hpos : (0 : ℝ≥0) < (2⁻¹ : ℝ≥0) := by norm_num
    have hsum : (2⁻¹ : ℝ≥0) + (2⁻¹ : ℝ≥0) = 1 := by norm_num
    have hle_mid := hmin₁ (isFeasibleHyperprior_smul_add_smul hsum hS₁ hS₂)
    have hkl₁ : klDiv (hierarchicalModel S₁) (jointIdealModel π_I S_I) ≠ ∞ := by
      rwa [← hfpdPrimalObjective_def]
    have hkl₂ : klDiv (hierarchicalModel S₂) (jointIdealModel π_I S_I) ≠ ∞ := by
      rwa [← hfpdPrimalObjective_def]
    have hlt_mid : hfpdPrimalObjective ((2⁻¹ : ℝ≥0) • S₁ + (2⁻¹ : ℝ≥0) • S₂) π_I S_I <
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * hfpdPrimalObjective S₁ π_I S_I +
          ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * hfpdPrimalObjective S₂ π_I S_I := by
      rw [hfpdPrimalObjective_def, hfpdPrimalObjective_def, hfpdPrimalObjective_def,
        hierarchicalModel_smul_add_smul]
      exact TauCeti.klDiv_smul_add_smul_lt hpos hpos hsum hkl₁ hkl₂ hM_ne
    have hsum_val : ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * hfpdPrimalObjective S₁ π_I S_I +
        ((2⁻¹ : ℝ≥0) : ℝ≥0∞) * hfpdPrimalObjective S₂ π_I S_I =
        hfpdPrimalObjective S₁ π_I S_I := by
      rw [← hval_eq, ← add_mul, show ((2⁻¹ : ℝ≥0) : ℝ≥0∞) + ((2⁻¹ : ℝ≥0) : ℝ≥0∞) = 1 from by
        exact_mod_cast hsum, one_mul]
    exact (hle_mid.trans_lt (hlt_mid.trans_eq hsum_val)).false
  exact ⟨hS_eq, congrArg hierarchicalModel hS_eq⟩

end GibbsAndWeakDuality

end Papers.arxiv_2408_02701
