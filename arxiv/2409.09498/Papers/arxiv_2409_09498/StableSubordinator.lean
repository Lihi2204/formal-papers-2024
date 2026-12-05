module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamedou Ould-Haye, Anne Philippe,
   "Asymptotics for irregularly observed long memory processes", arXiv:2409.09498v1,
   https://arxiv.org/abs/2409.09498v1, DOI: https://doi.org/10.1016/j.spa.2025.104631. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.LevyProcess.Basic
public import PaperLib.Probability.LevyProcess.ParametricStable

import PaperLib.Probability.Moments.NegativeMoment
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Probability.Moments.LaplaceDeterminacy.Basic

/-!
# Unit-Laplace Alpha-Stable Subordinators and Normal Variance Mixtures

Formalization of the unit-Laplace continuous-time $\alpha$-stable subordinator ($0 < \alpha < 1$)
and its random variance $Z(\alpha, d)$ from Ould-Haye and Philippe (2025) (`arXiv:2409.09498`).

## Main declarations

- `Papers.«arxiv-2409.09498».IsUnitAlphaStableSubordinator`: interface for unit-Laplace
  $\alpha$-stable subordinators ($0 < \alpha < 1$) with `_def`/`_iff` lemmas and canonical PRM
  inhabitation `stableSubordinator`, `stableSubordinatorProb`.
- `Papers.«arxiv-2409.09498».IsUnitAlphaStableSubordinator.identDistrib_fin` and
  `integral_rpow_neg_one`: $\alpha$-self-similarity, finite-dimensional uniqueness, and the
  Shanbhag--Sreehari negative moment formula.
- `Papers.«arxiv-2409.09498».nvmNormConst`, `subordinatorDoubleIntegral`, `randomVarianceZ`,
  `nvmLimitLaw`: unit expectation $\mathbb{E}[Z(\alpha, d)] = 1$, distributional invariance across
  all unit-Laplace $\alpha$-stable subordinators, and the normal variance mixture characteristic
  function.

## Source correspondence

In `subsampling.tex`:
- `\label{inverse_levy}`: `IsUnitAlphaStableSubordinator.integral_rpow_neg_one`.
- `\label{zed}`, `\label{down1}`, `\label{value in d}`, and `\label{clt11}`: `nvmNormConst`,
  `subordinatorDoubleIntegral`, `randomVarianceZ`,
  `IsUnitAlphaStableSubordinator.integral_randomVarianceZ`, and `nvmLimitLaw`.

## Formalization notes

None in the declarations of this module (moment-bound and boundary-continuity extensions live in
`Papers.arxiv-2409.09498.RandomVarianceMoments`).
-/

@[expose] public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal ProbabilityTheory Real Topology

namespace Papers.arxiv_2409_09498

/-! ### Section 1: Unit-Laplace `α`-Stable Subordinators (`0 < α < 1`) -/

section StableSubordinatorInterface

/-- A real process `L : ℝ → Ω → ℝ` under `P` is a **unit-Laplace `α`-stable subordinator**
(`0 < α < 1`) if `L` is a càdlàg subordinator with `∫ ω, exp (-lam * L t ω) ∂P = exp (-t * lam ^ α)`
for all `t ≥ 0` and `lam ≥ 0`. -/
def IsUnitAlphaStableSubordinator {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L : ℝ → Ω → ℝ) (α : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧ IsSubordinator P L ∧
    ∀ t ≥ 0, ∀ lam ≥ 0, ∫ ω, Real.exp (-lam * L t ω) ∂P = Real.exp (-t * lam ^ α)

theorem isUnitAlphaStableSubordinator_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (L : ℝ → Ω → ℝ) (α : ℝ) :
    IsUnitAlphaStableSubordinator P L α ↔ 0 < α ∧ α < 1 ∧ IsSubordinator P L ∧
      ∀ t ≥ 0, ∀ lam ≥ 0, ∫ ω, Real.exp (-lam * L t ω) ∂P = Real.exp (-t * lam ^ α) := Iff.rfl

@[simp, grind =] theorem isUnitAlphaStableSubordinator_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {α : ℝ} :
    IsUnitAlphaStableSubordinator P L α ↔ 0 < α ∧ α < 1 ∧ IsSubordinator P L ∧
      ∀ t ≥ 0, ∀ lam ≥ 0, ∫ ω, Real.exp (-lam * L t ω) ∂P = Real.exp (-t * lam ^ α) := Iff.rfl

namespace IsUnitAlphaStableSubordinator
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {α : ℝ}
theorem alpha_pos (h : IsUnitAlphaStableSubordinator P L α) : 0 < α := h.1
theorem alpha_lt_one (h : IsUnitAlphaStableSubordinator P L α) : α < 1 := h.2.1
theorem isSubordinator (h : IsUnitAlphaStableSubordinator P L α) : IsSubordinator P L := h.2.2.1
theorem isLevyProcess (h : IsUnitAlphaStableSubordinator P L α) : IsLevyProcess P L :=
  h.isSubordinator.isLevyProcess
theorem isProbabilityMeasure (h : IsUnitAlphaStableSubordinator P L α) : IsProbabilityMeasure P :=
  h.isLevyProcess.isProbabilityMeasure
theorem monotoneOn (h : IsUnitAlphaStableSubordinator P L α) (ω : Ω) :
    MonotoneOn (L · ω) (Ici 0) := h.isSubordinator.monotoneOn ω
theorem nonneg (h : IsUnitAlphaStableSubordinator P L α) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ L t ω := h.isSubordinator.nonneg ω ht
theorem zero_apply (h : IsUnitAlphaStableSubordinator P L α) (ω : Ω) : L 0 ω = 0 :=
  h.isLevyProcess.zero_apply ω
theorem measurable_eval (h : IsUnitAlphaStableSubordinator P L α) {t : ℝ} (ht : 0 ≤ t) :
    Measurable (L t) := h.isLevyProcess.measurable_eval ht
theorem measurable_uncurry (h : IsUnitAlphaStableSubordinator P L α) :
    Measurable (fun p : Ω × ℝ ↦ L (max p.2 0) p.1) := h.isLevyProcess.measurable_uncurry
theorem laplace (h : IsUnitAlphaStableSubordinator P L α) {t lam : ℝ} (ht : 0 ≤ t)
    (hlam : 0 ≤ lam) : ∫ ω, Real.exp (-lam * L t ω) ∂P = Real.exp (-t * lam ^ α) :=
  h.2.2.2 t ht lam hlam
end IsUnitAlphaStableSubordinator

end StableSubordinatorInterface

section CanonicalStableSubordinator

private theorem ext_of_laplace_nonneg {μ ν : Measure ℝ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hμ : μ (Iio 0) = 0) (hν : ν (Iio 0) = 0)
    (h : ∀ lam : ℝ, 0 ≤ lam → ∫ x, Real.exp (-lam * x) ∂μ = ∫ x, Real.exp (-lam * x) ∂ν) :
    μ = ν := by
  have hμ_ae : ∀ᵐ x ∂μ, 0 ≤ x := ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_le.mp hx) hμ)
  have hν_ae : ∀ᵐ x ∂ν, 0 ≤ x := ae_iff.mpr (measure_mono_null (fun _ hx ↦ not_le.mp hx) hν)
  have hmap : μ.map Real.toNNReal = ν.map Real.toNNReal := by
    refine TauCeti.Measure.ext_of_forall_integral_exp_neg_mul_eq fun t ht ↦ ?_
    have hc : Continuous fun x : ℝ≥0 ↦ Real.exp (-t * (x : ℝ)) := by fun_prop
    rw [integral_map continuous_real_toNNReal.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_map continuous_real_toNNReal.measurable.aemeasurable hc.aestronglyMeasurable,
      integral_congr_ae (hμ_ae.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx])),
      integral_congr_ae (hν_ae.mono fun x hx ↦ congrArg Real.exp (by rw [Real.coe_toNNReal x hx]))]
    exact h t ht
  have hback (ρ : Measure ℝ) (hρ : ∀ᵐ x ∂ρ, 0 ≤ x) :
      (ρ.map Real.toNNReal).map ((↑) : ℝ≥0 → ℝ) = ρ := by
    rw [Measure.map_map NNReal.continuous_coe.measurable continuous_real_toNNReal.measurable,
      Measure.map_congr (hρ.mono fun x hx ↦ Real.coe_toNNReal x hx :
        (NNReal.toReal ∘ Real.toNNReal) =ᵐ[ρ] id), Measure.map_id]
  rw [← hback μ hμ_ae, hmap, hback ν hν_ae]

private theorem lintegral_Ioi_one_sub_exp_mul {g : ℝ → ℝ}
    (hg_meas : Measurable g) (hg_nn : ∀ x, 0 ≤ g x) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * x)) * g x) =
      ∫⁻ u in Ioo (0 : ℝ) lam, ∫⁻ x in Ioi (0 : ℝ),
        ENNReal.ofReal (x * g x * Real.exp (-u * x)) := by
  have hftc {x : ℝ} (hx : 0 < x) :
      ∫⁻ u in Ioo (0 : ℝ) lam, ENNReal.ofReal (x * Real.exp (-u * x)) =
        ENNReal.ofReal (1 - Real.exp (-lam * x)) := by
    have hderiv (u : ℝ) :
        HasDerivAt (fun v : ℝ ↦ -Real.exp (-v * x)) (x * Real.exp (-u * x)) u := by
      have h1 : HasDerivAt (fun v : ℝ ↦ -v * x) (-x) u := by
        simpa using ((hasDerivAt_id u).neg).mul_const x
      convert (h1.exp).neg using 1; ring
    have hint : ∫ u in (0 : ℝ)..lam, x * Real.exp (-u * x) = 1 - Real.exp (-lam * x) := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hderiv u)
        ((by fun_prop : Continuous fun u : ℝ ↦ x * Real.exp (-u * x)).intervalIntegrable _ _)]
      simp [sub_eq_add_neg, add_comm]
    rw [← hint, intervalIntegral.integral_of_le hlam, integral_Ioc_eq_integral_Ioo,
      ofReal_integral_eq_lintegral_ofReal ((by fun_prop : Continuous _).integrableOn_Ioc.mono_set
        Ioo_subset_Ioc_self) (ae_of_all _ fun _ ↦ mul_nonneg hx.le (Real.exp_nonneg _))]
  let F : ℝ → ℝ → ℝ≥0∞ := fun x u ↦ ENNReal.ofReal (x * g x * Real.exp (-u * x))
  have hpm : Measurable (uncurry F) := ENNReal.measurable_ofReal.comp
    ((measurable_fst.mul (hg_meas.comp measurable_fst)).mul
      (Real.continuous_exp.measurable.comp (measurable_snd.neg.mul measurable_fst)))
  change ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 - Real.exp (-lam * x)) * g x) =
      ∫⁻ u in Ioo (0 : ℝ) lam, ∫⁻ x in Ioi (0 : ℝ), F x u
  rw [← lintegral_lintegral_swap (μ := volume.restrict (Ioi (0 : ℝ)))
    (ν := volume.restrict (Ioo (0 : ℝ) lam)) hpm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
  simp_rw [show ∀ u, F x u = ENNReal.ofReal (g x) * ENNReal.ofReal (x * Real.exp (-u * x)) by
    intro u; dsimp only [F]; rw [← ENNReal.ofReal_mul (hg_nn x)]; congr 1; ring]
  rw [lintegral_const_mul _ (by fun_prop), hftc hx, ← ENNReal.ofReal_mul (hg_nn x), mul_comm]

/-- Unit-Laplace $\alpha$-stable Lévy measure with scale $\alpha / \Gamma(1 - \alpha)$ on
$(0, \infty)$. -/
def stableSubordinatorLevyMeasure (α : ℝ) : Measure ℝ :=
  alphaStableLevyMeasure α (α / Real.Gamma (1 - α))

theorem stableSubordinatorLevyMeasure_def (α : ℝ) :
    stableSubordinatorLevyMeasure α = alphaStableLevyMeasure α (α / Real.Gamma (1 - α)) := rfl

instance instSigmaFiniteStableSubordinatorLevyMeasure (α : ℝ) :
    SigmaFinite (stableSubordinatorLevyMeasure α) := by
  rw [stableSubordinatorLevyMeasure_def]; infer_instance

theorem isSubordinatorLevyMeasure_stableSubordinatorLevyMeasure {α : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) : IsSubordinatorLevyMeasure (stableSubordinatorLevyMeasure α) :=
  have hσ : 0 < α / Real.Gamma (1 - α) := div_pos hα0 (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))
  isSubordinatorLevyMeasure_iff_finiteVariation.mpr
    ⟨isSpectrallyPositiveLevyMeasure_alphaStableLevyMeasure hα0 (by linarith) hσ,
      isFiniteVariationLevyMeasure_alphaStableLevyMeasure_of_lt_one hα0 hα1 hσ⟩

/-- **Laplace exponent of `stableSubordinatorLevyMeasure α`**:
`∫ x in Ioi 0, (1 - exp (-lam * x)) d(stableSubordinatorLevyMeasure α) = lam ^ α`. -/
theorem integral_Ioi_one_sub_exp_stableSubordinatorLevyMeasure {α lam : ℝ} (hα0 : 0 < α)
    (hα1 : α < 1) (hlam : 0 ≤ lam) :
    ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) ∂stableSubordinatorLevyMeasure α =
      lam ^ α := by
  let σ : ℝ := α / Real.Gamma (1 - α)
  have hσ : 0 < σ := div_pos hα0 (Real.Gamma_pos_of_pos (sub_pos.mpr hα1))
  let g : ℝ → ℝ := alphaStableLevyDensity α σ
  have hg_meas : Measurable g := measurable_alphaStableLevyDensity α σ
  have hg_nn : ∀ x, 0 ≤ g x := alphaStableLevyDensity_nonneg α σ
  have hinner {u : ℝ} (hu : 0 < u) :
      ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x * g x * Real.exp (-u * x)) =
        ENNReal.ofReal (α * u ^ (α - 1)) := by
    have hform {x : ℝ} (hx : 0 < x) :
        x * g x * Real.exp (-u * x) = σ * (x ^ ((1 - α) - 1) * Real.exp (-(u * x))) := by
      rw [show g x = σ / x ^ (α + 1) from alphaStableLevyDensity_of_pos hα0 (by linarith) hσ hx,
        div_eq_mul_inv, ← Real.rpow_neg hx.le]
      calc x * (σ * x ^ (-(α + 1))) * Real.exp (-u * x)
        _ = σ * (x * x ^ (-(α + 1))) * Real.exp (-(u * x)) := by ring_nf
        _ = σ * (x ^ ((1 - α) - 1) * Real.exp (-(u * x))) := by
          rw [← Real.rpow_one_add' hx.le (by linarith), mul_assoc]; congr 3; ring
    have hint : IntegrableOn (fun x : ℝ ↦ σ * (x ^ ((1 - α) - 1) * Real.exp (-(u * x)))) (Ioi 0) :=
      ((integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 - α) - 1) (b := u)
        (by linarith) one_pos hu).congr_fun
        (fun x _ ↦ by rw [Real.rpow_one, neg_mul]) measurableSet_Ioi).const_mul σ
    have hval : ∫ x in Ioi (0 : ℝ), σ * (x ^ ((1 - α) - 1) * Real.exp (-(u * x))) =
        α * u ^ (α - 1) := by
      rw [integral_const_mul, Real.integral_rpow_mul_exp_neg_mul_Ioi (by linarith : 0 < 1 - α) hu,
        one_div, Real.inv_rpow hu.le, ← Real.rpow_neg hu.le, show -(1 - α) = α - 1 by ring]
      have hΓ : Real.Gamma (1 - α) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα1)).ne'
      dsimp only [σ]; field_simp [hΓ]
    rw [setLIntegral_congr_fun measurableSet_Ioi fun x hx ↦ congrArg ENNReal.ofReal (hform hx),
      ← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Ioi).mpr <|
        ae_of_all _ fun x hx ↦ mul_nonneg hσ.le
          (mul_nonneg (Real.rpow_nonneg hx.le _) (Real.exp_nonneg _))), hval]
  have houter : ∫⁻ u in Ioo (0 : ℝ) lam, ENNReal.ofReal (α * u ^ (α - 1)) =
      ENNReal.ofReal (lam ^ α) := by
    rcases eq_or_lt_of_le hlam with rfl | hlam_pos
    · simp [Real.zero_rpow hα0.ne']
    · have hint_eval : ∫ u in (0 : ℝ)..lam, α * u ^ (α - 1) = lam ^ α := by
        rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
          sub_add_cancel, Real.zero_rpow hα0.ne', sub_zero]; field_simp [hα0.ne']
      rw [← hint_eval, intervalIntegral.integral_of_le hlam, integral_Ioc_eq_integral_Ioo,
        ofReal_integral_eq_lintegral_ofReal
          ((intervalIntegrable_iff_integrableOn_Ioo_of_le hlam).mp
            ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul α))
          ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun u hu ↦
            mul_nonneg hα0.le (Real.rpow_nonneg hu.1.le _))]
  have hreal : ∫ x in Ioi (0 : ℝ), (1 - Real.exp (-lam * x)) * g x = lam ^ α := by
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] fun x : ℝ ↦ (1 - Real.exp (-lam * x)) * g x :=
      (ae_restrict_mem measurableSet_Ioi).mono fun x hx ↦
        mul_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [hx.le]))) (hg_nn x)
    rw [integral_eq_lintegral_of_nonneg_ae hnn (by fun_prop : Measurable _).aestronglyMeasurable,
      lintegral_Ioi_one_sub_exp_mul hg_meas hg_nn hlam,
      setLIntegral_congr_fun measurableSet_Ioo fun _ hu ↦ hinner hu.1, houter,
      ENNReal.toReal_ofReal (Real.rpow_nonneg hlam _)]
  rw [stableSubordinatorLevyMeasure_def, alphaStableLevyMeasure_def,
    restrict_withDensity measurableSet_Ioi,
    integral_withDensity_eq_integral_toReal_smul hg_meas.ennreal_ofReal
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hg_nn _), smul_eq_mul, mul_comm (g _)]; exact hreal

/-- Canonical Poisson-point-process probability space supporting `stableSubordinator α`. -/
def stableSubordinatorProb (α : ℝ) : Measure (Measure (ℝ × ℝ)) :=
  ((volume.restrict (Ioi (0 : ℝ))).prod (stableSubordinatorLevyMeasure α)).poissonLaw

theorem stableSubordinatorProb_def (α : ℝ) :
    stableSubordinatorProb α =
      ((volume.restrict (Ioi (0 : ℝ))).prod (stableSubordinatorLevyMeasure α)).poissonLaw := rfl

instance instIsProbabilityMeasureStableSubordinatorProb (α : ℝ) :
    IsProbabilityMeasure (stableSubordinatorProb α) := by
  rw [stableSubordinatorProb_def]; infer_instance

/-- Canonical unit-Laplace $\alpha$-stable subordinator constructed from `prmSubordinator`. -/
def stableSubordinator (α : ℝ) : ℝ → Measure (ℝ × ℝ) → ℝ :=
  prmSubordinator (stableSubordinatorLevyMeasure α)

theorem stableSubordinator_def (α : ℝ) :
    stableSubordinator α = prmSubordinator (stableSubordinatorLevyMeasure α) := rfl

theorem isUnitAlphaStableSubordinator_stableSubordinator {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    IsUnitAlphaStableSubordinator (stableSubordinatorProb α) (stableSubordinator α) α := by
  have hlaw := hasZeroDriftSubordinatorLaw_prmSubordinator
    (isSubordinatorLevyMeasure_stableSubordinatorLevyMeasure hα0 hα1)
  refine ⟨hα0, hα1, hlaw.1, fun t ht lam hlam ↦ ?_⟩
  rw [stableSubordinatorProb_def, stableSubordinator_def, hlaw.2.2 ht hlam,
    integral_Ioi_one_sub_exp_stableSubordinatorLevyMeasure hα0 hα1 hlam]

theorem measurable_stableSubordinator_uncurry (α : ℝ) :
    Measurable (fun p : Measure (ℝ × ℝ) × ℝ ↦ stableSubordinator α (max p.2 0) p.1) := by
  by_cases hα : 0 < α ∧ α < 1
  · exact (isUnitAlphaStableSubordinator_stableSubordinator hα.1 hα.2).measurable_uncurry
  · by_cases hQ : IsSubordinatorLevyMeasure (stableSubordinatorLevyMeasure α)
    · exact (isSubordinator_prmSubordinator hQ).isLevyProcess.measurable_uncurry
    · have hzero : (fun p : Measure (ℝ × ℝ) × ℝ ↦ stableSubordinator α (max p.2 0) p.1) =
          fun _ ↦ 0 := by
        ext ⟨ω, t⟩; rw [stableSubordinator_def, prmSubordinator_def]
        exact ite_eq_right fun h ↦ absurd h.1 hQ
      rw [hzero]; exact measurable_const

end CanonicalStableSubordinator

section StableSubordinatorProperties

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {α : ℝ}

namespace IsUnitAlphaStableSubordinator

theorem identDistrib_mul_one (h : IsUnitAlphaStableSubordinator P L α) {t : ℝ} (ht : 0 ≤ t) :
    IdentDistrib (L t) (fun ω ↦ t ^ (1 / α) * L 1 ω) P P := by
  have hP := h.isProbabilityMeasure; have hm1 := h.measurable_eval ht
  have hm2 : Measurable (fun ω ↦ t ^ (1 / α) * L 1 ω) := (h.measurable_eval zero_le_one).const_mul _
  refine ⟨hm1.aemeasurable, hm2.aemeasurable, ext_of_laplace_nonneg ?_ ?_ fun lam hlam ↦ ?_⟩
  · rw [Measure.map_apply hm1 measurableSet_Iio]
    exact measure_mono_null (fun ω hω ↦ False.elim (not_lt_of_ge (h.nonneg ω ht) hω)) measure_empty
  · rw [Measure.map_apply hm2 measurableSet_Iio]
    exact measure_mono_null (fun ω hω ↦ False.elim (not_lt_of_ge
      (mul_nonneg (Real.rpow_nonneg ht _) (h.nonneg ω zero_le_one)) hω)) measure_empty
  · rw [integral_map hm1.aemeasurable (by fun_prop), integral_map hm2.aemeasurable (by fun_prop),
      h.laplace ht hlam, show (fun x : Ω ↦ Real.exp (-lam * (t ^ (1 / α) * L 1 x))) =
        fun x ↦ Real.exp (-(lam * t ^ (1 / α)) * L 1 x) by ext ω; ring_nf,
      h.laplace zero_le_one (mul_nonneg hlam (Real.rpow_nonneg ht _)),
      Real.mul_rpow hlam (Real.rpow_nonneg ht _), ← Real.rpow_mul ht,
      one_div_mul_cancel h.alpha_pos.ne', Real.rpow_one]
    congr 1; ring

theorem identDistrib_sub_eq_rpow_mul (h : IsUnitAlphaStableSubordinator P L α) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) :
    IdentDistrib (fun ω ↦ L t ω - L s ω) (fun ω ↦ (t - s) ^ (1 / α) * L 1 ω) P P :=
  (h.isLevyProcess.identDistrib_sub hs hst).trans (h.identDistrib_mul_one (sub_nonneg.mpr hst))

theorem identDistrib_abs_sub_eq_rpow_mul (h : IsUnitAlphaStableSubordinator P L α) {s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IdentDistrib (fun ω ↦ |L t ω - L s ω|) (fun ω ↦ |t - s| ^ (1 / α) * L 1 ω) P P := by
  rcases le_total s t with hst | hts
  · simpa [abs_of_nonneg (sub_nonneg.mpr hst),
      fun ω ↦ abs_of_nonneg (sub_nonneg.mpr (h.monotoneOn ω hs ht hst))] using
      h.identDistrib_sub_eq_rpow_mul hs hst
  · rw [show (fun ω ↦ |L t ω - L s ω|) = fun ω ↦ L s ω - L t ω by
      ext ω; rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (h.monotoneOn ω ht hs hts))],
      abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact h.identDistrib_sub_eq_rpow_mul ht hts

theorem ae_pos (h : IsUnitAlphaStableSubordinator P L α) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ ω ∂P, 0 < L t ω := by
  have hP := h.isProbabilityMeasure; have hm := h.measurable_eval ht.le
  have hle (lam : ℝ) (hlam : 0 ≤ lam) : P.real {ω | L t ω = 0} ≤ Real.exp (-t * lam ^ α) := by
    have hcongr : ∫ ω in {ω | L t ω = 0}, Real.exp (-lam * L t ω) ∂P =
        ∫ _ in {ω | L t ω = 0}, (1 : ℝ) ∂P :=
      setIntegral_congr_fun (measurableSet_eq_fun hm measurable_const) fun ω (h0 : L t ω = 0) ↦ by
        simp [h0]
    rw [show P.real {ω | L t ω = 0} = ∫ ω in {ω | L t ω = 0}, Real.exp (-lam * L t ω) ∂P by
      rw [hcongr, setIntegral_const, smul_eq_mul, mul_one], ← h.laplace ht.le hlam]
    exact setIntegral_le_integral (Integrable.of_bound
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).measurable.comp
        hm).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam) (h.nonneg ω ht.le)))
      (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
  have hreal0 : P.real {ω | L t ω = 0} = 0 := le_antisymm (ge_of_tendsto
    (Real.tendsto_exp_atBot.comp (tendsto_const_nhds.neg_mul_atTop (neg_lt_zero.mpr ht)
      (tendsto_rpow_atTop h.alpha_pos))) (eventually_ge_atTop 0 |>.mono hle)) measureReal_nonneg
  have hnull : P {ω | L t ω = 0} = 0 := by
    by_contra hne
    exact (ENNReal.toReal_pos hne (measure_ne_top P _)).ne' (by simpa [Measure.real] using hreal0)
  exact ae_iff.mpr (measure_mono_null (fun ω hω ↦ le_antisymm (not_lt.mp hω) (h.nonneg ω ht.le))
    hnull)

theorem ae_pos_sub (h : IsUnitAlphaStableSubordinator P L α) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    ∀ᵐ ω ∂P, 0 < L t ω - L s ω :=
  (h.isLevyProcess.identDistrib_sub hs hst.le).symm.ae_snd measurableSet_Ioi
    (h.ae_pos (sub_pos.mpr hst))

theorem ae_ne_sub (h : IsUnitAlphaStableSubordinator P L α) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hne : s ≠ t) : ∀ᵐ ω ∂P, L s ω ≠ L t ω := by
  rcases hne.lt_or_gt with hlt | hgt
  · exact (h.ae_pos_sub hs hlt).mono fun ω hω heq ↦ by linarith
  · exact (h.ae_pos_sub ht hgt).mono fun ω hω heq ↦ by linarith

private theorem fin_sum_sub_telescope {N : ℕ} (a : Fin (N + 1) → ℝ) (k : Fin (N + 1)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < k.1), (a i.succ - a i.castSucc) =
      a k - a 0 := by
  suffices h : ∀ r (hr : r ≤ N),
      ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.1 < r), (a i.succ - a i.castSucc) =
        a ⟨r, Nat.lt_succ_of_le hr⟩ - a 0 from h k.1 (Nat.lt_succ_iff.mp k.2)
  intro r; induction r with
  | zero => intro _; simp
  | succ r ih =>
    intro hr
    rw [show Finset.univ.filter (fun i : Fin N ↦ i.1 < r + 1) =
        insert ⟨r, hr⟩ (Finset.univ.filter (fun i : Fin N ↦ i.1 < r)) by
      ext i; simp [le_iff_lt_or_eq, Fin.ext_iff, or_comm],
      Finset.sum_insert (by simp), ih (Nat.le_of_lt hr)]
    exact by change (a ⟨r + 1, _⟩ - a ⟨r, _⟩) + (a ⟨r, _⟩ - a 0) = _; ring

/-- Any two unit-Laplace `α`-stable subordinators have identical finite-dimensional
distributions along monotone time grids starting at `0`. -/
theorem identDistrib_fin {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {L' : ℝ → Ω' → ℝ} (h : IsUnitAlphaStableSubordinator P L α)
    (h' : IsUnitAlphaStableSubordinator P' L' α) {m : ℕ} (t : Fin (m + 1) → ℝ≥0)
    (ht : Monotone t) (ht0 : t 0 = 0) :
    IdentDistrib (fun ω (k : Fin (m + 1)) ↦ L (t k : ℝ) ω)
      (fun ω' (k : Fin (m + 1)) ↦ L' (t k : ℝ) ω') P P' := by
  have hP := h.isProbabilityMeasure; have hP' := h'.isProbabilityMeasure
  have hmargin (r : ℝ) (hr : 0 ≤ r) : P.map (L r) = P'.map (L' r) := by
    refine ext_of_laplace_nonneg ?_ ?_ fun lam hlam ↦ ?_
    · rw [Measure.map_apply (h.measurable_eval hr) measurableSet_Iio]
      exact measure_mono_null (fun ω hω ↦ False.elim (not_lt_of_ge (h.nonneg ω hr) hω))
        measure_empty
    · rw [Measure.map_apply (h'.measurable_eval hr) measurableSet_Iio]
      exact measure_mono_null (fun ω hω ↦ False.elim (not_lt_of_ge (h'.nonneg ω hr) hω))
        measure_empty
    · rw [integral_map (h.measurable_eval hr).aemeasurable (by fun_prop),
        integral_map (h'.measurable_eval hr).aemeasurable (by fun_prop),
        h.laplace hr hlam, h'.laplace hr hlam]
  let Δ (ω : Ω) (i : Fin m) : ℝ := L (t i.succ : ℝ) ω - L (t i.castSucc : ℝ) ω
  let Δ' (ω' : Ω') (i : Fin m) : ℝ := L' (t i.succ : ℝ) ω' - L' (t i.castSucc : ℝ) ω'
  have hlaw (i : Fin m) :
      HasLaw (fun ω ↦ Δ ω i) (P.map (L ((t i.succ : ℝ) - (t i.castSucc : ℝ)))) P :=
    have hid := h.isLevyProcess.identDistrib_sub (t i.castSucc).2
      (NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i)))
    ⟨hid.aemeasurable_fst, hid.map_eq⟩
  have hlaw' (i : Fin m) :
      HasLaw (fun ω' ↦ Δ' ω' i) (P.map (L ((t i.succ : ℝ) - (t i.castSucc : ℝ)))) P' := by
    have hle := NNReal.coe_le_coe.mpr (ht (Fin.castSucc_le_succ i))
    have hid := h'.isLevyProcess.identDistrib_sub (t i.castSucc).2 hle
    exact ⟨hid.aemeasurable_fst, hid.map_eq.trans (hmargin _ (sub_nonneg.mpr hle)).symm⟩
  let Φ (v : Fin m → ℝ) (k : Fin (m + 1)) : ℝ :=
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i.1 < k.1), v i
  have hΦm : Measurable Φ :=
    Measurable.of_eval fun _ ↦ Finset.measurable_sum _ fun _ _ ↦ measurable_pi_apply _
  have h1 : Φ ∘ Δ = fun ω k ↦ L (t k : ℝ) ω := by
    ext ω k; simp only [comp_apply, Φ, Δ]
    rw [fin_sum_sub_telescope (fun j ↦ L (t j : ℝ) ω) k, ht0, NNReal.coe_zero, h.zero_apply ω,
      sub_zero]
  have h2 : Φ ∘ Δ' = fun ω' k ↦ L' (t k : ℝ) ω' := by
    ext ω' k; simp only [comp_apply, Φ, Δ']
    rw [fin_sum_sub_telescope (fun j ↦ L' (t j : ℝ) ω') k, ht0, NNReal.coe_zero, h'.zero_apply ω',
      sub_zero]
  simpa only [h1, h2] using
    (((h.isLevyProcess.hasIndepIncrements m t ht).hasLaw_pi hlaw).identDistrib
      ((h'.isLevyProcess.hasIndepIncrements m t ht).hasLaw_pi hlaw')).comp hΦm

end IsUnitAlphaStableSubordinator

end StableSubordinatorProperties

/-! ### Section 2: Shanbhag--Sreehari Negative Moments and Unit-Square Kernel Integrals -/

section NegativeMomentsAndKernel

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {α : ℝ}

namespace IsUnitAlphaStableSubordinator

private lemma integrableOn_laplace_rpow_sub_one (h : IsUnitAlphaStableSubordinator P L α)
    {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun u : ℝ ↦ u ^ (a - 1) * ∫ ω, Real.exp (-u * L 1 ω) ∂P) (Ioi 0) volume :=
  (integrableOn_rpow_mul_exp_neg_rpow (by linarith : -1 < a - 1) h.alpha_pos).congr_fun
    (fun u (hu : 0 < u) ↦ by rw [h.laplace zero_le_one hu.le, neg_one_mul]) measurableSet_Ioi

theorem integrable_rpow_neg_one (h : IsUnitAlphaStableSubordinator P L α) {a : ℝ} (ha : 0 < a) :
    Integrable (fun ω ↦ (L 1 ω) ^ (-a)) P :=
  have := h.isProbabilityMeasure
  integrable_rpow_neg_of_integrableOn_laplace (h.measurable_eval zero_le_one).aemeasurable
    (h.ae_pos zero_lt_one) ha (h.integrableOn_laplace_rpow_sub_one ha)

/-- **Shanbhag--Sreehari negative-moment identity**: `∫ ω, (L 1 ω) ^ (-a) ∂P = Γ(a/α)/(α Γ(a))`. -/
theorem integral_rpow_neg_one (h : IsUnitAlphaStableSubordinator P L α) {a : ℝ} (ha : 0 < a) :
    ∫ ω, (L 1 ω) ^ (-a) ∂P = Real.Gamma (a / α) / (α * Real.Gamma a) := by
  have := h.isProbabilityMeasure
  rw [integral_rpow_neg_eq_inv_Gamma_mul_integral_laplace
    (h.measurable_eval zero_le_one).aemeasurable (h.ae_pos zero_lt_one) ha
    (h.integrableOn_laplace_rpow_sub_one ha),
    setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ by
      rw [h.laplace zero_le_one hu.le, neg_one_mul],
    integral_rpow_mul_exp_neg_rpow h.alpha_pos (by linarith : -1 < a - 1)]
  simp_rw [sub_add_cancel]; ring

private lemma identDistrib_abs_sub_rpow_neg (h : IsUnitAlphaStableSubordinator P L α) {s t a : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) :
    IdentDistrib (fun ω ↦ |L t ω - L s ω| ^ (-a))
      (fun ω ↦ |t - s| ^ (-a / α) * (L 1 ω) ^ (-a)) P P := by
  rw [show (fun ω ↦ |t - s| ^ (-a / α) * (L 1 ω) ^ (-a)) =
      fun ω ↦ (|t - s| ^ (1 / α) * L 1 ω) ^ (-a) by
    ext ω; rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg _) _) (h.nonneg ω zero_le_one),
      ← Real.rpow_mul (abs_nonneg _), show (1 / α) * (-a) = -a / α by ring]]
  exact (h.identDistrib_abs_sub_eq_rpow_mul hs ht).comp (measurable_id.pow_const (-a))

theorem integrable_abs_sub_rpow_neg (h : IsUnitAlphaStableSubordinator P L α) {s t a : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 < a) :
    Integrable (fun ω ↦ |L t ω - L s ω| ^ (-a)) P := by
  by_cases hst : s = t
  · subst hst; simp [Real.zero_rpow (by linarith : -a ≠ 0)]
  · exact (h.identDistrib_abs_sub_rpow_neg hs ht).symm.integrable_snd
      ((h.integrable_rpow_neg_one ha).const_mul _)

theorem integral_abs_sub_rpow_neg (h : IsUnitAlphaStableSubordinator P L α) {s t a : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (ha : 0 < a) :
    ∫ ω, |L t ω - L s ω| ^ (-a) ∂P =
      |t - s| ^ (-a / α) * (Real.Gamma (a / α) / (α * Real.Gamma a)) := by
  by_cases hst : s = t
  · subst hst
    rw [sub_self, abs_zero, Real.zero_rpow (div_ne_zero (by linarith) h.alpha_pos.ne'), zero_mul]
    simp [Real.zero_rpow (by linarith : -a ≠ 0)]
  · rw [(h.identDistrib_abs_sub_rpow_neg hs ht).integral_eq, integral_const_mul,
      h.integral_rpow_neg_one ha]

theorem integral_sub_rpow_neg (h : IsUnitAlphaStableSubordinator P L α) {s t a : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ha : 0 < a) :
    ∫ ω, (L t ω - L s ω) ^ (-a) ∂P =
      (t - s) ^ (-a / α) * (Real.Gamma (a / α) / (α * Real.Gamma a)) := by
  rw [show (fun ω ↦ (L t ω - L s ω) ^ (-a)) = fun ω ↦ |L t ω - L s ω| ^ (-a) by
      ext ω; rw [abs_of_nonneg (sub_nonneg.mpr (h.monotoneOn ω hs (hs.trans hst) hst))],
    h.integral_abs_sub_rpow_neg hs (hs.trans hst) ha, abs_of_nonneg (sub_nonneg.mpr hst)]

end IsUnitAlphaStableSubordinator

private lemma lintegral_Ioo_abs_sub_rpow_neg {β x : ℝ} (hβ : β < 1) (hx0 : 0 < x) (hx1 : x < 1) :
    ∫⁻ y in Ioo (0 : ℝ) 1, ENNReal.ofReal (|x - y| ^ (-β)) =
      ENNReal.ofReal ((x ^ (1 - β) + (1 - x) ^ (1 - β)) / (1 - β)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ
  have hintL : IntervalIntegrable (fun y : ℝ ↦ (x - y) ^ (-β)) volume 0 x := by
    simpa only [sub_self, sub_zero] using
      ((intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -β) :
        IntervalIntegrable (fun u : ℝ ↦ u ^ (-β)) volume 0 x).comp_sub_left x).symm
  have hintR : IntervalIntegrable (fun y : ℝ ↦ (y - x) ^ (-β)) volume x 1 := by
    simpa only [sub_self, zero_add, sub_add_cancel] using
      (intervalIntegral.intervalIntegrable_rpow' (by linarith : -1 < -β) :
        IntervalIntegrable (fun u : ℝ ↦ u ^ (-β)) volume 0 (1 - x)).comp_sub_right x
  have hL_eq : Set.EqOn (fun y : ℝ ↦ |x - y| ^ (-β)) (fun y : ℝ ↦ (x - y) ^ (-β)) (uIcc 0 x) :=
    fun y hy ↦ by
      rw [Set.uIcc_of_le hx0.le] at hy; dsimp only; rw [abs_of_nonneg (sub_nonneg.mpr hy.2)]
  have hR_eq : Set.EqOn (fun y : ℝ ↦ |x - y| ^ (-β)) (fun y : ℝ ↦ (y - x) ^ (-β)) (uIcc x 1) :=
    fun y hy ↦ by
      rw [Set.uIcc_of_le hx1.le] at hy; dsimp only
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hy.1)]
  have hL' := hintL.congr fun y hy ↦ (hL_eq (Set.uIoc_subset_uIcc hy)).symm
  have hR' := hintR.congr fun y hy ↦ (hR_eq (Set.uIoc_subset_uIcc hy)).symm
  have heval : ∫ y in (0 : ℝ)..1, |x - y| ^ (-β) = (x ^ (1 - β) + (1 - x) ^ (1 - β)) / (1 - β) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hL' hR',
      intervalIntegral.integral_congr hL_eq, intervalIntegral.integral_congr hR_eq,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (-β)) x,
      intervalIntegral.integral_comp_sub_right (fun u : ℝ ↦ u ^ (-β)) x,
      sub_self, sub_zero, integral_rpow (Or.inl (by linarith)),
      integral_rpow (Or.inl (by linarith)), show -β + 1 = 1 - β by ring,
      Real.zero_rpow h1β.ne', sub_zero]
    ring
  rw [← heval, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp (hL'.trans hR'))
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]

private lemma restrict_prod_eq_Icc {s : Set ℝ} (hs : s =ᵐ[volume] Icc (0 : ℝ) 1) :
    (volume.restrict (s ×ˢ s) : Measure (ℝ × ℝ)) =
      volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_congr_set hs,
    Measure.prod_restrict, ← Measure.volume_eq_prod]

theorem lintegral_prod_abs_sub_rpow_neg {β : ℝ} (hβ : β < 1) :
    ∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ENNReal.ofReal (|p.1 - p.2| ^ (-β)) =
      ENNReal.ofReal (2 / ((1 - β) * (2 - β))) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ; have h2β : 0 < 2 - β := by linarith
  have hm : Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (-β) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-β)
  rw [← restrict_prod_eq_Icc Ioo_ae_eq_Icc, Measure.volume_eq_prod, ← Measure.prod_restrict,
    lintegral_prod (fun p : ℝ × ℝ ↦ ENNReal.ofReal (|p.1 - p.2| ^ (-β)))
      (ENNReal.measurable_ofReal.comp hm).aemeasurable,
    setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ lintegral_Ioo_abs_sub_rpow_neg hβ hx.1 hx.2]
  have hint1 : IntervalIntegrable (fun x : ℝ ↦ x ^ (1 - β)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have hint2 : IntervalIntegrable (fun x : ℝ ↦ (1 - x) ^ (1 - β)) volume 0 1 := by
    simpa only [sub_zero, sub_self] using (hint1.comp_sub_left 1).symm
  have heval1 : ∫ x in (0 : ℝ)..1, x ^ (1 - β) = (2 - β)⁻¹ := by
    rw [integral_rpow (Or.inl (by linarith)), show (1 - β) + 1 = 2 - β by ring,
      Real.one_rpow, Real.zero_rpow h2β.ne', sub_zero, one_div]
  have heval : ∫ x in (0 : ℝ)..1, (x ^ (1 - β) + (1 - x) ^ (1 - β)) / (1 - β) =
      2 / ((1 - β) * (2 - β)) := by
    rw [intervalIntegral.integral_div, intervalIntegral.integral_add hint1 hint2,
      intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (1 - β)) 1, sub_self, sub_zero,
      heval1]
    field_simp [h1β.ne', h2β.ne']; ring
  rw [← heval, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp
        ((hint1.add hint2).div_const _))
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ fun x hx ↦ div_nonneg
        (add_nonneg (Real.rpow_nonneg hx.1.le _) (Real.rpow_nonneg (sub_nonneg.mpr hx.2.le) _))
        h1β.le)]

theorem integrableOn_prod_abs_sub_rpow_neg {β : ℝ} (hβ : β < 1) :
    IntegrableOn (fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (-β)) (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume := by
  have hm : Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (-β) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-β)
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  change ∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, ‖|p.1 - p.2| ^ (-β)‖ₑ < ∞
  simp_rw [Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)]
  rw [lintegral_prod_abs_sub_rpow_neg hβ]; exact ENNReal.ofReal_lt_top

/-- **Unit-square power-kernel integral**:
`∫ p in [0, 1]^2, |p.1 - p.2| ^ (-β) = 2 / ((1 - β) * (2 - β))`. -/
theorem integral_prod_abs_sub_rpow_neg {β : ℝ} (hβ : β < 1) :
    ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |p.1 - p.2| ^ (-β) = 2 / ((1 - β) * (2 - β)) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ; have h2β : 0 < 2 - β := by linarith
  have hm : Measurable fun p : ℝ × ℝ ↦ |p.1 - p.2| ^ (-β) :=
    (continuous_abs.comp (continuous_fst.sub continuous_snd)).measurable.pow_const (-β)
  rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hm.aestronglyMeasurable,
    lintegral_prod_abs_sub_rpow_neg hβ, ENNReal.toReal_ofReal (by positivity)]

theorem integral_prod_abs_sub_rpow_two_mul_sub_one {d : ℝ} (hd0 : 0 < d) (hd1 : d < 1 / 2) :
    ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |p.1 - p.2| ^ (2 * d - 1) = 1 / (d * (2 * d + 1)) := by
  have h := integral_prod_abs_sub_rpow_neg (β := 1 - 2 * d) (by linarith)
  rw [show -(1 - 2 * d) = 2 * d - 1 by ring,
    show (1 - (1 - 2 * d)) * (2 - (1 - 2 * d)) = 2 * (d * (2 * d + 1)) by ring] at h
  rw [h]; have h2d : 2 * d + 1 ≠ 0 := by linarith
  field_simp [hd0.ne', h2d]

theorem setLIntegral_Ioo_sub_le (f : ℝ → ℝ≥0∞) {u : ℝ} (hu : 0 ≤ u) :
    ∫⁻ x in Ioo u 1, f (x - u) ≤ ∫⁻ y in Ioo (0 : ℝ) 1, f y := by
  simp only [← lintegral_indicator measurableSet_Ioo]
  rw [← lintegral_add_right_eq_self (fun x ↦ (Ioo u 1).indicator (fun z ↦ f (z - u)) x) u]
  refine lintegral_mono fun y ↦ ?_
  by_cases hy : y + u ∈ Ioo u 1
  · have hy' : y ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hy.1], by linarith [hy.2]⟩
    simp [hy, hy']
  · simp [hy]

theorem setLIntegral_Ioo_rpow_neg {γ : ℝ} (hγ : γ < 1) :
    ∫⁻ x in Ioo (0 : ℝ) 1, ENNReal.ofReal (x ^ (-γ)) = ENNReal.ofReal (1 / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hint : IntervalIntegrable (fun x : ℝ ↦ x ^ (-γ)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by linarith)
  have heval : ∫ x in (0 : ℝ)..1, x ^ (-γ) = 1 / (1 - γ) := by
    rw [integral_rpow (Or.inl (by linarith)), show -γ + 1 = 1 - γ by ring,
      Real.one_rpow, Real.zero_rpow h1γ.ne', sub_zero, one_div]
  rw [← heval, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint)
      ((ae_restrict_iff' measurableSet_Ioo).mpr <|
        ae_of_all _ fun x hx ↦ Real.rpow_nonneg hx.1.le _)]

theorem setLIntegral_Ioo_rpow_half_sub_le {β y : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1)
    (hy0 : 0 < y) (hy1 : y < 1) :
    ∫⁻ x in Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((x + y / 2) ^ (-β) - (x + y) ^ (-β)) ≤ ENNReal.ofReal 1 := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ1
  have hnn : ∀ x ∈ Ioo (0 : ℝ) 1, 0 ≤ (x + y / 2) ^ (-β) - (x + y) ^ (-β) := fun x hx ↦
    sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (by linarith [hx.1]) (by linarith)
      (neg_nonpos.mpr hβ0.le))
  have hc1 : ContinuousOn (fun x : ℝ ↦ (x + y / 2) ^ (-β)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun x hx ↦
      Or.inl (by linarith [hx.1])
  have hc2 : ContinuousOn (fun x : ℝ ↦ (x + y) ^ (-β)) (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    exact ContinuousOn.rpow_const (continuousOn_id.add continuousOn_const) fun x hx ↦
      Or.inl (by linarith [hx.1])
  have hint : IntervalIntegrable (fun x : ℝ ↦ (x + y / 2) ^ (-β) - (x + y) ^ (-β)) volume 0 1 :=
    hc1.intervalIntegrable.sub hc2.intervalIntegrable
  have heval1 : ∫ x in (0 : ℝ)..1, (x + y / 2) ^ (-β) =
      ((1 + y / 2) ^ (1 - β) - (y / 2) ^ (1 - β)) / (1 - β) := by
    rw [intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (-β)) (y / 2), zero_add,
      integral_rpow (Or.inl (by linarith)), show -β + 1 = 1 - β by ring]
  have heval2 : ∫ x in (0 : ℝ)..1, (x + y) ^ (-β) =
      ((1 + y) ^ (1 - β) - y ^ (1 - β)) / (1 - β) := by
    rw [intervalIntegral.integral_comp_add_right (fun u : ℝ ↦ u ^ (-β)) y, zero_add,
      integral_rpow (Or.inl (by linarith)), show -β + 1 = 1 - β by ring]
  rw [← ofReal_integral_eq_lintegral_ofReal
      ((intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one).mp hint)
      ((ae_restrict_iff' measurableSet_Ioo).mpr <| ae_of_all _ hnn),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_sub hc1.intervalIntegrable hc2.intervalIntegrable, heval1, heval2]
  refine ENNReal.ofReal_le_ofReal ?_
  have htop_le : (1 + y / 2) ^ (1 - β) ≤ (1 + y) ^ (1 - β) :=
    Real.rpow_le_rpow (by linarith) (by linarith) h1β.le
  have hpow_half : (y / 2) ^ (1 - β) = y ^ (1 - β) * (2 : ℝ)⁻¹ ^ (1 - β) := by
    rw [div_eq_mul_inv, Real.mul_rpow hy0.le (by norm_num)]
  have hy_pow_le : y ^ (1 - β) ≤ 1 := Real.rpow_le_one hy0.le hy1.le h1β.le
  have htwo_le : 1 - (2 : ℝ)⁻¹ ^ (1 - β) ≤ 1 - β := by
    rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), Real.log_inv]
    have hexp := Real.add_one_le_exp (-(Real.log 2) * (1 - β))
    have hlog2 : Real.log 2 ≤ 1 := by
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith
  have htwo_nn : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ (1 - β) :=
    sub_nonneg.mpr (Real.rpow_le_one (by norm_num) (by norm_num) h1β.le)
  rw [div_sub_div_same, div_le_one h1β]
  calc ((1 + y / 2) ^ (1 - β) - (y / 2) ^ (1 - β)) - ((1 + y) ^ (1 - β) - y ^ (1 - β))
    _ ≤ y ^ (1 - β) - (y / 2) ^ (1 - β) := by linarith
    _ = y ^ (1 - β) * (1 - (2 : ℝ)⁻¹ ^ (1 - β)) := by rw [hpow_half]; ring
    _ ≤ 1 * (1 - (2 : ℝ)⁻¹ ^ (1 - β)) := mul_le_mul_of_nonneg_right hy_pow_le htwo_nn
    _ ≤ 1 - β := by linarith

/-- Open upper triangle `{(s, t) ∈ (0, 1)^2 | s < t}` of the unit square. -/
def upperTri : Set (ℝ × ℝ) := {p | 0 < p.1 ∧ p.1 < p.2 ∧ p.2 < 1}

theorem measurableSet_upperTri : MeasurableSet upperTri :=
  (measurableSet_lt measurable_const measurable_fst).inter
    ((measurableSet_lt measurable_fst measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_const))

private lemma volume_diag_real_zero : volume {p : ℝ × ℝ | p.1 = p.2} = 0 := by
  rw [Measure.volume_eq_prod,
    Measure.prod_apply (measurableSet_eq_fun measurable_fst measurable_snd)]
  have hsec (x : ℝ) : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 = p.2} = {x} := by ext y; simp [eq_comm]
  simp [hsec]

theorem setLIntegral_unitSquare_eq_two_mul_upperTri {F : ℝ × ℝ → ℝ≥0∞}
    (hFm : Measurable F) (hsym : ∀ p, F p.swap = F p) :
    ∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, F p = 2 * ∫⁻ p in upperTri, F p := by
  let S' : Set (ℝ × ℝ) := Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hS_eq : volume.restrict (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) = volume.restrict S' := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set Ioo_ae_eq_Icc]
  have hsub_null : volume (S' \ (upperTri ∪ Prod.swap ⁻¹' upperTri)) = 0 := by
    refine measure_mono_null (fun p hp ↦ ?_) volume_diag_real_zero
    rcases lt_trichotomy p.1 p.2 with hlt | heq | hgt
    · exact False.elim (hp.2 (Or.inl ⟨hp.1.1.1, hlt, hp.1.2.2⟩))
    · exact heq
    · exact False.elim (hp.2 (Or.inr ⟨hp.1.2.1, hgt, hp.1.1.2⟩))
  have hae : (upperTri ∪ Prod.swap ⁻¹' upperTri : Set (ℝ × ℝ)) =ᵐ[volume] S' := by
    have hsub : upperTri ∪ Prod.swap ⁻¹' upperTri ⊆ S' := by
      rintro p (hp | hp)
      · exact ⟨⟨hp.1, hp.2.1.trans hp.2.2⟩, ⟨hp.1.trans hp.2.1, hp.2.2⟩⟩
      · exact ⟨⟨hp.1.trans hp.2.1, hp.2.2⟩, ⟨hp.1, hp.2.1.trans hp.2.2⟩⟩
    exact ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hsub_null⟩
  have hdisj : Disjoint upperTri (Prod.swap ⁻¹' upperTri) :=
    Set.disjoint_left.mpr fun p hp1 hp2 ↦ lt_asymm hp1.2.1 hp2.2.1
  have hswap_int : ∫⁻ p in Prod.swap ⁻¹' upperTri, F p = ∫⁻ p in upperTri, F p := by
    have hm_sw : MeasurableSet (Prod.swap ⁻¹' upperTri) :=
      measurableSet_upperTri.preimage measurable_swap
    rw [← lintegral_indicator hm_sw, Measure.volume_eq_prod,
      ← (Measure.measurePreserving_swap (μ := volume) (ν := volume)).lintegral_comp
        (hFm.indicator hm_sw),
      ← Measure.volume_eq_prod, ← lintegral_indicator measurableSet_upperTri]
    refine lintegral_congr fun q ↦ ?_
    by_cases hq : q ∈ upperTri <;> simp [Set.indicator, hq, hsym q]
  rw [hS_eq, ← Measure.restrict_congr_set hae,
    lintegral_union (measurableSet_upperTri.preimage measurable_swap) hdisj, hswap_int, two_mul]

theorem setLIntegral_upperTri_sq {f : ℝ × ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ p in upperTri, f p) ^ 2 = ∫⁻ z in upperTri ×ˢ upperTri, f z.1 * f z.2 := by
  rw [sq, ← lintegral_prod_mul hf.aemeasurable hf.aemeasurable, Measure.prod_restrict,
    ← Measure.volume_eq_prod]

theorem lintegral_four_swap_ovl {Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ z, Φ z = ∫⁻ s1 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ s2 : ℝ, ∫⁻ t2 : ℝ, Φ ((s1, s2), (t1, t2)) := by
  have hm1 : Measurable fun p : ℝ × ℝ ↦ ∫⁻ q : ℝ × ℝ, Φ (p, q) := hΦ.lintegral_prod_right'
  have hinner (p : ℝ × ℝ) : (∫⁻ q : ℝ × ℝ, Φ (p, q)) =
      ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, Φ (p, (t1, t2)) := by
    have hmp : Measurable fun q : ℝ × ℝ ↦ Φ (p, q) := by fun_prop
    rw [Measure.volume_eq_prod, lintegral_prod _ hmp.aemeasurable]
  simp_rw [hinner] at hm1
  rw [Measure.volume_eq_prod, lintegral_prod Φ hΦ.aemeasurable]
  simp_rw [hinner]
  rw [Measure.volume_eq_prod, lintegral_prod _ hm1.aemeasurable]
  refine lintegral_congr fun s1 ↦ lintegral_lintegral_swap ?_
  have hm3 : Measurable fun q : (ℝ × ℝ) × ℝ ↦ Φ ((s1, q.1.1), (q.1.2, q.2)) := by fun_prop
  exact hm3.lintegral_prod_right'.aemeasurable

theorem lintegral_four_swap_nest {Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞} (hΦ : Measurable Φ) :
    ∫⁻ z, Φ z = ∫⁻ s1 : ℝ, ∫⁻ t1 : ℝ, ∫⁻ t2 : ℝ, ∫⁻ s2 : ℝ, Φ ((s1, s2), (t1, t2)) := by
  rw [lintegral_four_swap_ovl hΦ]
  refine lintegral_congr fun s1 ↦ lintegral_congr fun t1 ↦ lintegral_lintegral_swap ?_
  have hm : Measurable fun x : ℝ × ℝ ↦ Φ ((s1, x.1), (t1, x.2)) := by fun_prop
  exact hm.aemeasurable

theorem lintegral_ordered_four_le (K : ℝ → ℝ → ℝ → ℝ≥0∞)
    {F : ℝ → ℝ → ℝ → ℝ → ℝ≥0∞}
    (hF0 : ∀ x0 x1 x2 x3, ¬(0 < x0 ∧ x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ x3 < 1) → F x0 x1 x2 x3 = 0)
    (hFK : ∀ x0 x1 x2 x3, 0 < x0 ∧ x0 < x1 ∧ x1 < x2 ∧ x2 < x3 ∧ x3 < 1 →
      F x0 x1 x2 x3 ≤ K (x1 - x0) (x2 - x1) (x3 - x2)) :
    ∫⁻ x0 : ℝ, ∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, ∫⁻ x3 : ℝ, F x0 x1 x2 x3 ≤
      ∫⁻ d1 in Ioo (0 : ℝ) 1, ∫⁻ d2 in Ioo (0 : ℝ) 1, ∫⁻ d3 in Ioo (0 : ℝ) 1, K d1 d2 d3 := by
  have hx0 (x0 : ℝ) : (∫⁻ x1 : ℝ, ∫⁻ x2 : ℝ, ∫⁻ x3 : ℝ, F x0 x1 x2 x3) ≤
      (Ioo (0 : ℝ) 1).indicator
        (fun _ ↦ ∫⁻ d1 in Ioo (0 : ℝ) 1, ∫⁻ d2 in Ioo (0 : ℝ) 1,
          ∫⁻ d3 in Ioo (0 : ℝ) 1, K d1 d2 d3) x0 := by
    by_cases h0 : x0 ∈ Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem h0]
      have hx1 (x1 : ℝ) : (∫⁻ x2 : ℝ, ∫⁻ x3 : ℝ, F x0 x1 x2 x3) ≤
          (Ioo x0 1).indicator
            (fun x1 ↦ ∫⁻ d2 in Ioo (0 : ℝ) 1, ∫⁻ d3 in Ioo (0 : ℝ) 1, K (x1 - x0) d2 d3) x1 := by
        by_cases h1 : x1 ∈ Ioo x0 1
        · rw [Set.indicator_of_mem h1]
          have hx2 (x2 : ℝ) : (∫⁻ x3 : ℝ, F x0 x1 x2 x3) ≤
              (Ioo x1 1).indicator
                (fun x2 ↦ ∫⁻ d3 in Ioo (0 : ℝ) 1, K (x1 - x0) (x2 - x1) d3) x2 := by
            by_cases h2 : x2 ∈ Ioo x1 1
            · rw [Set.indicator_of_mem h2]
              have hx3 (x3 : ℝ) : F x0 x1 x2 x3 ≤
                  (Ioo x2 1).indicator (fun x3 ↦ K (x1 - x0) (x2 - x1) (x3 - x2)) x3 := by
                by_cases h3 : x3 ∈ Ioo x2 1
                · rw [Set.indicator_of_mem h3]
                  exact hFK x0 x1 x2 x3 ⟨h0.1, h1.1, h2.1, h3.1, h3.2⟩
                · rw [Set.indicator_of_notMem h3,
                    hF0 x0 x1 x2 x3 fun h ↦ h3 ⟨h.2.2.2.1, h.2.2.2.2⟩]
              exact (lintegral_mono hx3).trans (by
                rw [lintegral_indicator measurableSet_Ioo]
                exact setLIntegral_Ioo_sub_le (fun d3 ↦ K (x1 - x0) (x2 - x1) d3)
                  (h0.1.trans (h1.1.trans h2.1)).le)
            · rw [Set.indicator_of_notMem h2, lintegral_congr fun x3 ↦
                hF0 x0 x1 x2 x3 fun h ↦ h2 ⟨h.2.2.1, h.2.2.2.1.trans h.2.2.2.2⟩, lintegral_zero]
          exact (lintegral_mono hx2).trans (by
            rw [lintegral_indicator measurableSet_Ioo]
            exact setLIntegral_Ioo_sub_le
              (fun d2 ↦ ∫⁻ d3 in Ioo (0 : ℝ) 1, K (x1 - x0) d2 d3) (h0.1.trans h1.1).le)
        · rw [Set.indicator_of_notMem h1]
          have hz (x2 : ℝ) : (∫⁻ x3 : ℝ, F x0 x1 x2 x3) = 0 := by
            rw [lintegral_congr fun x3 ↦ hF0 x0 x1 x2 x3 fun h ↦
              h1 ⟨h.2.1, (h.2.2.1.trans h.2.2.2.1).trans h.2.2.2.2⟩, lintegral_zero]
          simp [hz]
      exact (lintegral_mono hx1).trans (by
        rw [lintegral_indicator measurableSet_Ioo]
        exact setLIntegral_Ioo_sub_le
          (fun d1 ↦ ∫⁻ d2 in Ioo (0 : ℝ) 1, ∫⁻ d3 in Ioo (0 : ℝ) 1, K d1 d2 d3) h0.1.le)
    · rw [Set.indicator_of_notMem h0]
      have hz (x1 : ℝ) : (∫⁻ x2 : ℝ, ∫⁻ x3 : ℝ, F x0 x1 x2 x3) = 0 := by
        have hz2 (x2 : ℝ) : (∫⁻ x3 : ℝ, F x0 x1 x2 x3) = 0 := by
          rw [lintegral_congr fun x3 ↦ hF0 x0 x1 x2 x3 fun h ↦
            h0 ⟨h.1, (h.2.1.trans (h.2.2.1.trans h.2.2.2.1)).trans h.2.2.2.2⟩, lintegral_zero]
        simp [hz2]
      simp [hz]
  refine (lintegral_mono hx0).trans_eq ?_
  rw [lintegral_indicator measurableSet_Ioo, setLIntegral_const, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_one, mul_one]

theorem volume_eq_coord_zero :
    volume ({z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 = z.2.1} ∪
      {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 = z.2.2}) = 0 := by
  have hm1 : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 = z.2.1} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have hm2 : MeasurableSet {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 = z.2.2} :=
    measurableSet_eq_fun (by fun_prop) (by fun_prop)
  have h1 : volume {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 = z.2.1} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hm1]
    have hsec (p : ℝ × ℝ) : Prod.mk p ⁻¹' {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.1 = z.2.1} =
        ({p.1} : Set ℝ) ×ˢ univ := by ext q; simp [eq_comm]
    simp [hsec, Measure.volume_eq_prod]
  have h2 : volume {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 = z.2.2} = 0 := by
    rw [Measure.volume_eq_prod, Measure.prod_apply hm2]
    have hsec (p : ℝ × ℝ) : Prod.mk p ⁻¹' {z : (ℝ × ℝ) × (ℝ × ℝ) | z.1.2 = z.2.2} =
        (univ : Set ℝ) ×ˢ ({p.2} : Set ℝ) := by ext q; simp [eq_comm]
    simp [hsec, Measure.volume_eq_prod]
  exact measure_union_null h1 h2

end NegativeMomentsAndKernel

/-! ### Section 3: Random Variance `Z(α, d)` and Normal Variance Mixture Limit Law -/

section RandomVarianceAndNVM

/-- Normalization constant `C_{α, r} = (α - r) * (2 * α - r) * Γ(r) / (2 * α * Γ(r / α))`. -/
def nvmNormConst (α r : ℝ) : ℝ :=
  (α - r) * (2 * α - r) * Real.Gamma r / (2 * α * Real.Gamma (r / α))

theorem nvmNormConst_def (α r : ℝ) :
    nvmNormConst α r = (α - r) * (2 * α - r) * Real.Gamma r / (2 * α * Real.Gamma (r / α)) := rfl

theorem nvmNormConst_pos {α r : ℝ} (hr : 0 < r) (hrα : r < α) : 0 < nvmNormConst α r :=
  have hα : 0 < α := hr.trans hrα
  div_pos (mul_pos (mul_pos (sub_pos.mpr hrα) (by linarith)) (Real.Gamma_pos_of_pos hr))
    (mul_pos (by positivity) (Real.Gamma_pos_of_pos (div_pos hr hα)))

theorem nvmNormConst_nonneg_of_lt {α d : ℝ} (hd1 : d < 1 / 2) (hα : 1 - 2 * d < α) :
    0 ≤ nvmNormConst α (1 - 2 * d) := (nvmNormConst_pos (by linarith) hα).le

theorem nvmNormConst_one_sub_two_mul_eq (α d : ℝ) :
    nvmNormConst α (1 - 2 * d) =
      (α + 2 * d - 1) * (2 * α + 2 * d - 1) * Real.Gamma (1 - 2 * d) /
        (2 * α * Real.Gamma ((1 - 2 * d) / α)) := by rw [nvmNormConst_def]; ring_nf

theorem IsUnitAlphaStableSubordinator.nvmNormConst_eq_div_integral
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {α d : ℝ}
    (h : IsUnitAlphaStableSubordinator P L α) (hd1 : d < 1 / 2) :
    nvmNormConst α (1 - 2 * d) =
      ((α + 2 * d - 1) * (2 * α + 2 * d - 1) / (2 * α ^ 2)) /
        ∫ ω, (L 1 ω) ^ (2 * d - 1) ∂P := by
  have hmom := h.integral_rpow_neg_one (a := 1 - 2 * d) (by linarith)
  rw [show -(1 - 2 * d) = 2 * d - 1 by ring] at hmom; rw [hmom, nvmNormConst_one_sub_two_mul_eq]
  have hΓ1 : Real.Gamma (1 - 2 * d) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓ2 : Real.Gamma ((1 - 2 * d) / α) ≠ 0 :=
    (Real.Gamma_pos_of_pos (div_pos (by linarith) h.alpha_pos)).ne'
  field_simp [h.alpha_pos.ne', hΓ1, hΓ2]

/-- Double-integral functional `∫_{[0,1]^2} |L x ω - L y ω| ^ (2 * d - 1) dx dy`. -/
def subordinatorDoubleIntegral {Ω : Type*} (L : ℝ → Ω → ℝ) (d : ℝ) (ω : Ω) : ℝ :=
  ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |L p.1 ω - L p.2 ω| ^ (2 * d - 1)

theorem subordinatorDoubleIntegral_def {Ω : Type*} (L : ℝ → Ω → ℝ) (d : ℝ) (ω : Ω) :
    subordinatorDoubleIntegral L d ω =
      ∫ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, |L p.1 ω - L p.2 ω| ^ (2 * d - 1) := rfl

theorem subordinatorDoubleIntegral_nonneg {Ω : Type*} (L : ℝ → Ω → ℝ) (d : ℝ) (ω : Ω) :
    0 ≤ subordinatorDoubleIntegral L d ω :=
  integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- Randomized variance functional `Z(α, d) = C_{α, 1-2d} ∫_{[0,1]^2} |L x - L y| ^ (2*d - 1)`. -/
def randomVarianceZ {Ω : Type*} (L : ℝ → Ω → ℝ) (α d : ℝ) (ω : Ω) : ℝ :=
  nvmNormConst α (1 - 2 * d) * subordinatorDoubleIntegral L d ω

theorem randomVarianceZ_def {Ω : Type*} (L : ℝ → Ω → ℝ) (α d : ℝ) (ω : Ω) :
    randomVarianceZ L α d ω = nvmNormConst α (1 - 2 * d) * subordinatorDoubleIntegral L d ω := rfl

theorem randomVarianceZ_nonneg {Ω : Type*} (L : ℝ → Ω → ℝ) {α d : ℝ} (hd1 : d < 1 / 2)
    (hrα : 1 - 2 * d < α) (ω : Ω) : 0 ≤ randomVarianceZ L α d ω :=
  mul_nonneg (nvmNormConst_nonneg_of_lt hd1 hrα) (subordinatorDoubleIntegral_nonneg L d ω)

/-- Canonical random variance $Z(\alpha, d)$ evaluated on the Poisson point process space. -/
def canonicalRandomVarianceZ (α d : ℝ) : Measure (ℝ × ℝ) → ℝ :=
  randomVarianceZ (stableSubordinator α) α d

theorem canonicalRandomVarianceZ_def (α d : ℝ) :
    canonicalRandomVarianceZ α d = randomVarianceZ (stableSubordinator α) α d := rfl

private lemma measurable_doubleIntegral_fun {Ω : Type*} [MeasurableSpace Ω]
    {L : ℝ → Ω → ℝ} (hm : Measurable fun p : Ω × ℝ ↦ L (max p.2 0) p.1)
    {φ : ℝ → ℝ} (hφ : Measurable φ) {S : Set (ℝ × ℝ)} (hS : volume S < ∞)
    {g₁ g₂ : ℝ → ℝ} (hg₁ : Measurable g₁) (hg₂ : Measurable g₂)
    (hg₁_nn : ∀ x, 0 ≤ g₁ x) (hg₂_nn : ∀ x, 0 ≤ g₂ x) :
    Measurable fun ω ↦ ∫ p in S, φ |L (g₁ p.1) ω - L (g₂ p.2) ω| := by
  have : IsFiniteMeasure (volume.restrict S) := ⟨by simpa using hS⟩
  have h1 : Measurable fun q : Ω × (ℝ × ℝ) ↦ L (g₁ q.2.1) q.1 := by
    rw [show (fun q : Ω × (ℝ × ℝ) ↦ L (g₁ q.2.1) q.1) =
        (fun p : Ω × ℝ ↦ L (max p.2 0) p.1) ∘ fun q ↦ (q.1, g₁ q.2.1) by
      ext q; simp [max_eq_left (hg₁_nn _)]]
    exact hm.comp (measurable_fst.prodMk (hg₁.comp (measurable_fst.comp measurable_snd)))
  have h2 : Measurable fun q : Ω × (ℝ × ℝ) ↦ L (g₂ q.2.2) q.1 := by
    rw [show (fun q : Ω × (ℝ × ℝ) ↦ L (g₂ q.2.2) q.1) =
        (fun p : Ω × ℝ ↦ L (max p.2 0) p.1) ∘ fun q ↦ (q.1, g₂ q.2.2) by
      ext q; simp [max_eq_left (hg₂_nn _)]]
    exact hm.comp (measurable_fst.prodMk (hg₂.comp (measurable_snd.comp measurable_snd)))
  have hF : Measurable fun q : Ω × (ℝ × ℝ) ↦ φ |L (g₁ q.2.1) q.1 - L (g₂ q.2.2) q.1| :=
    hφ.comp (continuous_abs.measurable.comp (h1.sub h2))
  exact hF.stronglyMeasurable.integral_prod_right.measurable

private lemma measurable_doubleIntegral_of_uncurry {Ω : Type*} [MeasurableSpace Ω]
    {L : ℝ → Ω → ℝ} (hm : Measurable fun p : Ω × ℝ ↦ L (max p.2 0) p.1) (d : ℝ) :
    Measurable (subordinatorDoubleIntegral L d) := by
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hS_fin : volume S < ∞ := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]; norm_num
  rw [show subordinatorDoubleIntegral L d =
      fun ω ↦ ∫ p in S, |L (max p.1 0) ω - L (max p.2 0) ω| ^ (2 * d - 1) by
    ext ω; exact setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc) fun p hp ↦ by
      simp [max_eq_left hp.1.1, max_eq_left hp.2.1]]
  exact measurable_doubleIntegral_fun hm (measurable_id.pow_const (2 * d - 1)) hS_fin
    (measurable_id.max measurable_const) (measurable_id.max measurable_const)
    (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)

theorem measurable_canonicalRandomVarianceZ (α d : ℝ) : Measurable (canonicalRandomVarianceZ α d) :=
  (measurable_doubleIntegral_of_uncurry (measurable_stableSubordinator_uncurry α) d).const_mul _

private lemma measurable_uncurry_abs_sub_rpow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {α : ℝ} (h : IsUnitAlphaStableSubordinator P L α) (e : ℝ) :
    Measurable fun q : (ℝ × ℝ) × Ω ↦ |L (max q.1.1 0) q.2 - L (max q.1.2 0) q.2| ^ e :=
  (continuous_abs.measurable.comp
    ((h.measurable_uncurry.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst))).sub
      (h.measurable_uncurry.comp
        (measurable_snd.prodMk (measurable_snd.comp measurable_fst))))).pow_const e

private lemma lintegral_double_kernel {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {L : ℝ → Ω → ℝ} {α : ℝ} (h : IsUnitAlphaStableSubordinator P L α) {r : ℝ}
    (hr : 0 < r) (hrα : r < α) :
    ∫⁻ ω, (∫⁻ p in Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
        ENNReal.ofReal (|L p.1 ω - L p.2 ω| ^ (-r))) ∂P =
      ENNReal.ofReal ((Real.Gamma (r / α) / (α * Real.Gamma r)) *
        (2 / ((1 - r / α) * (2 - r / α)))) := by
  have hP := h.isProbabilityMeasure
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  let K : (ℝ × ℝ) → Ω → ℝ≥0∞ :=
    fun p ω ↦ ENNReal.ofReal (|L (max p.1 0) ω - L (max p.2 0) ω| ^ (-r))
  have hKm : Measurable (uncurry K) :=
    ENNReal.measurable_ofReal.comp (measurable_uncurry_abs_sub_rpow h (-r))
  have hK_eq : ∀ ω, ∀ p ∈ S, ENNReal.ofReal (|L p.1 ω - L p.2 ω| ^ (-r)) = K p ω :=
    fun ω p hp ↦ by simp [K, max_eq_left hp.1.1, max_eq_left hp.2.1]
  have hinner (p : ℝ × ℝ) (hp : p ∈ S) : ∫⁻ ω, K p ω ∂P =
      ENNReal.ofReal ((Real.Gamma (r / α) / (α * Real.Gamma r)) * |p.1 - p.2| ^ (-r / α)) := by
    have heq_p : (fun ω ↦ K p ω) = fun ω ↦ ENNReal.ofReal (|L p.2 ω - L p.1 ω| ^ (-r)) := by
      ext ω; rw [← hK_eq ω p hp, abs_sub_comm]
    rw [heq_p, ← ofReal_integral_eq_lintegral_ofReal
        (h.integrable_abs_sub_rpow_neg hp.1.1 hp.2.1 hr)
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      h.integral_abs_sub_rpow_neg hp.1.1 hp.2.1 hr, abs_sub_comm, mul_comm]
  have hconst_nn : 0 ≤ Real.Gamma (r / α) / (α * Real.Gamma r) :=
    div_nonneg (Real.Gamma_pos_of_pos (div_pos hr h.alpha_pos)).le
      (mul_nonneg h.alpha_pos.le (Real.Gamma_pos_of_pos hr).le)
  have hfac : (fun p : ℝ × ℝ ↦
      ENNReal.ofReal ((Real.Gamma (r / α) / (α * Real.Gamma r)) * |p.1 - p.2| ^ (-r / α))) =
      fun p ↦ ENNReal.ofReal (Real.Gamma (r / α) / (α * Real.Gamma r)) *
        ENNReal.ofReal (|p.1 - p.2| ^ (-r / α)) := by ext p; exact ENNReal.ofReal_mul hconst_nn
  rw [lintegral_congr fun ω ↦ setLIntegral_congr_fun hS_meas fun p hp ↦ hK_eq ω p hp,
    (lintegral_lintegral_swap (μ := volume.restrict S) (ν := P) hKm.aemeasurable).symm,
    setLIntegral_congr_fun hS_meas hinner, hfac,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, show -r / α = -(r / α) by ring,
    lintegral_prod_abs_sub_rpow_neg ((div_lt_one h.alpha_pos).mpr hrα),
    ← ENNReal.ofReal_mul hconst_nn]

namespace IsUnitAlphaStableSubordinator

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ} {α : ℝ}

theorem measurable_subordinatorDoubleIntegral (h : IsUnitAlphaStableSubordinator P L α) (d : ℝ) :
    Measurable (subordinatorDoubleIntegral L d) :=
  measurable_doubleIntegral_of_uncurry h.measurable_uncurry d

theorem measurable_randomVarianceZ (h : IsUnitAlphaStableSubordinator P L α) (d : ℝ) :
    Measurable (randomVarianceZ L α d) := (h.measurable_subordinatorDoubleIntegral d).const_mul _

theorem ae_integrableOn_subordinatorDoubleIntegral (h : IsUnitAlphaStableSubordinator P L α)
    {d : ℝ} (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    ∀ᵐ ω ∂P, IntegrableOn (fun p : ℝ × ℝ ↦ |L p.1 ω - L p.2 ω| ^ (2 * d - 1))
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) volume := by
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hS_meas : MeasurableSet S := measurableSet_Icc.prod measurableSet_Icc
  have hlt : ∫⁻ ω, (∫⁻ p in S, ENNReal.ofReal (|L p.1 ω - L p.2 ω| ^ (2 * d - 1))) ∂P < ∞ := by
    rw [show 2 * d - 1 = -(1 - 2 * d) by ring, lintegral_double_kernel h (by linarith) hrα]
    exact ENNReal.ofReal_lt_top
  have hm_inner : Measurable fun ω ↦
      ∫⁻ p in S, ENNReal.ofReal (|L p.1 ω - L p.2 ω| ^ (2 * d - 1)) := by
    rw [show (fun ω ↦ ∫⁻ p in S, ENNReal.ofReal (|L p.1 ω - L p.2 ω| ^ (2 * d - 1))) =
        fun ω ↦ ∫⁻ p in S, ENNReal.ofReal (|L (max p.1 0) ω - L (max p.2 0) ω| ^ (2 * d - 1)) by
      ext ω; exact setLIntegral_congr_fun hS_meas fun p hp ↦ by
        simp [max_eq_left hp.1.1, max_eq_left hp.2.1]]
    exact (ENNReal.measurable_ofReal.comp
      (measurable_uncurry_abs_sub_rpow h (2 * d - 1))).lintegral_prod_left'
  filter_upwards [ae_lt_top hm_inner hlt.ne] with ω hω
  refine ⟨?_, ?_⟩
  · have hm_ω : Measurable fun p : ℝ × ℝ ↦ |L (max p.1 0) ω - L (max p.2 0) ω| ^ (2 * d - 1) :=
      (continuous_abs.measurable.comp
        ((h.measurable_uncurry.comp ((measurable_const (a := ω)).prodMk measurable_fst)).sub
          (h.measurable_uncurry.comp
            ((measurable_const (a := ω)).prodMk measurable_snd)))).pow_const _
    exact hm_ω.aestronglyMeasurable.congr (ae_restrict_of_forall_mem hS_meas fun p hp ↦ by
      simp [max_eq_left hp.1.1, max_eq_left hp.2.1])
  · simpa only [HasFiniteIntegral,
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) _)] using hω

theorem integrable_randomVarianceZ (h : IsUnitAlphaStableSubordinator P L α) {d : ℝ}
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    Integrable (randomVarianceZ L α d) P := by
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  have hlt : ∫⁻ ω, (∫⁻ p in S, ENNReal.ofReal (|L p.1 ω - L p.2 ω| ^ (2 * d - 1))) ∂P < ∞ := by
    rw [show 2 * d - 1 = -(1 - 2 * d) by ring, lintegral_double_kernel h (by linarith) hrα]
    exact ENNReal.ofReal_lt_top
  have hdbl : Integrable (subordinatorDoubleIntegral L d) P := by
    refine ⟨(h.measurable_subordinatorDoubleIntegral d).aestronglyMeasurable,
      (lintegral_mono_ae ?_).trans_lt hlt⟩
    filter_upwards [h.ae_integrableOn_subordinatorDoubleIntegral hd1 hrα] with ω hω
    rw [Real.eNorm_eq_ofReal (subordinatorDoubleIntegral_nonneg L d ω),
      subordinatorDoubleIntegral_def, ofReal_integral_eq_lintegral_ofReal hω
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  exact hdbl.const_mul _

/-- **Unit expectation**: for `0 < d < 1/2` and `1 - 2*d < α < 1`, `∫ ω, Z(α, d) ω ∂P = 1`. -/
theorem integral_randomVarianceZ (h : IsUnitAlphaStableSubordinator P L α) {d : ℝ}
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    ∫ ω, randomVarianceZ L α d ω ∂P = 1 := by
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let r : ℝ := 1 - 2 * d; have hr : 0 < r := by linarith
  have hc : nvmNormConst α r ≠ 0 := (nvmNormConst_pos hr hrα).ne'
  have hdbl_int : Integrable (subordinatorDoubleIntegral L d) P := by
    simpa [randomVarianceZ_def, r, hc] using
      (h.integrable_randomVarianceZ hd1 hrα).const_mul (nvmNormConst α r)⁻¹
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (subordinatorDoubleIntegral L d ω) ∂P =
      ∫⁻ ω, (∫⁻ p in S, ENNReal.ofReal (|L p.1 ω - L p.2 ω| ^ (-r))) ∂P := by
    refine lintegral_congr_ae ?_
    filter_upwards [h.ae_integrableOn_subordinatorDoubleIntegral hd1 hrα] with ω hω
    rw [subordinatorDoubleIntegral_def, ofReal_integral_eq_lintegral_ofReal hω
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), show 2 * d - 1 = -r by simp [r]]
  have hrα' : r / α < 1 := (div_lt_one h.alpha_pos).mpr hrα
  have hnn_val : 0 ≤ (Real.Gamma (r / α) / (α * Real.Gamma r)) *
      (2 / ((1 - r / α) * (2 - r / α))) :=
    mul_nonneg (div_nonneg (Real.Gamma_pos_of_pos (div_pos hr h.alpha_pos)).le
      (mul_nonneg h.alpha_pos.le (Real.Gamma_pos_of_pos hr).le))
      (div_nonneg zero_le_two (mul_nonneg (sub_nonneg.mpr hrα'.le) (by linarith)))
  rw [show randomVarianceZ L α d = fun ω ↦ nvmNormConst α r * subordinatorDoubleIntegral L d ω from
      rfl, integral_const_mul, integral_eq_lintegral_of_nonneg_ae
      (ae_of_all _ fun ω ↦ subordinatorDoubleIntegral_nonneg L d ω) hdbl_int.aestronglyMeasurable,
    hlint_eq, lintegral_double_kernel h hr hrα, ENNReal.toReal_ofReal hnn_val, nvmNormConst_def]
  have hΓ1 : Real.Gamma r ≠ 0 := (Real.Gamma_pos_of_pos hr).ne'
  have hΓ2 : Real.Gamma (r / α) ≠ 0 := (Real.Gamma_pos_of_pos (div_pos hr h.alpha_pos)).ne'
  have h1rα : 1 - r / α ≠ 0 := (sub_pos.mpr hrα').ne'
  have h2rα : 2 - r / α ≠ 0 := by nlinarith
  have har1 : α - r ≠ 0 := (sub_pos.mpr hrα).ne'
  have har2 : 2 * α - r ≠ 0 := by linarith
  have har2' : α * 2 - r ≠ 0 := by linarith
  field_simp [hΓ1, hΓ2, h.alpha_pos.ne', h1rα, h2rα, har1, har2, har2']

/-- Almost-sure strict positivity `0 < randomVarianceZ L α d ω`. -/
theorem ae_pos_randomVarianceZ (h : IsUnitAlphaStableSubordinator P L α) {d : ℝ}
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) :
    ∀ᵐ ω ∂P, 0 < randomVarianceZ L α d ω := by
  have hC : 0 < nvmNormConst α (1 - 2 * d) := nvmNormConst_pos (by linarith) hrα
  filter_upwards [h.ae_pos_sub (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num : (1 / 4 : ℝ) < 3 / 4),
    h.ae_integrableOn_subordinatorDoubleIntegral hd1 hrα] with ω hinc hint
  have hL1_pos : 0 < L 1 ω := by
    have := h.monotoneOn ω (by norm_num) (by norm_num) (by norm_num : (1 / 4 : ℝ) ≤ 3 / 4)
    have := h.monotoneOn ω (by norm_num) zero_le_one (by norm_num : (3 / 4 : ℝ) ≤ 1)
    linarith [h.nonneg ω (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  let R : Set (ℝ × ℝ) := Icc 0 (1 / 4) ×ˢ Icc (3 / 4) 1
  have hR_sub : R ⊆ Icc 0 1 ×ˢ Icc 0 1 :=
    Set.prod_mono (Icc_subset_Icc_right (by norm_num)) (Icc_subset_Icc_left (by norm_num))
  have hR_vol : (0 : ℝ) < volume.real R := by
    rw [Measure.real, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hlow : ∀ p ∈ R, (L 1 ω) ^ (2 * d - 1) ≤ |L p.1 ω - L p.2 ω| ^ (2 * d - 1) := by
    intro p hp
    have hle1 : L p.1 ω ≤ L (1 / 4) ω := h.monotoneOn ω hp.1.1 (by norm_num) hp.1.2
    have hge2 : L (3 / 4) ω ≤ L p.2 ω :=
      h.monotoneOn ω (by norm_num) (mem_Ici.mpr (by linarith [hp.2.1])) hp.2.1
    have hle2 : L p.2 ω ≤ L 1 ω :=
      h.monotoneOn ω (mem_Ici.mpr (by linarith [hp.2.1])) zero_le_one hp.2.2
    have hnn1 : 0 ≤ L p.1 ω := h.nonneg ω hp.1.1
    exact Real.rpow_le_rpow_of_nonpos
      (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith)
      (by rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith) (by linarith : 2 * d - 1 ≤ 0)
  have hR_int : 0 < ∫ p in R, (L 1 ω) ^ (2 * d - 1) := by
    rw [setIntegral_const, smul_eq_mul]; exact mul_pos hR_vol (Real.rpow_pos_of_pos hL1_pos _)
  refine mul_pos hC (hR_int.trans_le ((setIntegral_mono_on (integrableOn_const (hs := by
    rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
    exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne))
    (hint.mono_set hR_sub) (measurableSet_Icc.prod measurableSet_Icc) hlow).trans
      (setIntegral_mono_set hint (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Eventually.of_forall hR_sub))))

private lemma isCadlag_continuousWithinAt_Ioi {f : ℝ → ℝ}
    (hf : IsCadlag (fun s : ℝ≥0 ↦ f (s : ℝ))) {x : ℝ} (hx : 0 ≤ x) :
    ContinuousWithinAt f (Ioi x) x := by
  let x' : ℝ≥0 := ⟨x, hx⟩
  have hmap : Tendsto Real.toNNReal (𝓝[>] x) (𝓝[>] x') :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by have hc := (continuous_real_toNNReal.tendsto x).mono_left
            (nhdsWithin_le_nhds (s := Ioi x))
          rwa [Real.toNNReal_of_nonneg hx] at hc)
      (by filter_upwards [self_mem_nhdsWithin] with s (hs : x < s)
          change x' < Real.toNNReal s
          rw [← NNReal.coe_lt_coe, Real.coe_toNNReal s (hx.trans hs.le)]; exact hs)
  exact ((hf.isRightContinuous x').tendsto.comp hmap).congr'
    (by filter_upwards [self_mem_nhdsWithin] with s (hs : x < s)
        simp [Real.coe_toNNReal s (hx.trans hs.le)])

private def dyadIdx (m : ℕ) (x : ℝ) : Fin (2 ^ m + 1) :=
  ⟨min (⌊(2 : ℝ) ^ m * max x 0⌋₊ + 1) (2 ^ m), Nat.lt_succ_of_le (min_le_right _ _)⟩

private def dyadGrid (m : ℕ) (k : Fin (2 ^ m + 1)) : ℝ≥0 :=
  ⟨(k.1 : ℝ) / (2 : ℝ) ^ m, by positivity⟩

private def doubleIntEps {Ω : Type*} (r ε : ℝ) (L : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1, (|L (max p.1 0) ω - L (max p.2 0) ω| + ε) ^ (-r)

private def doubleIntEpsGrid {Ω : Type*} (r ε : ℝ) (m : ℕ) (L : ℝ → Ω → ℝ) (ω : Ω) : ℝ :=
  ∫ p in Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1,
    (|L (dyadGrid m (dyadIdx m p.1) : ℝ) ω - L (dyadGrid m (dyadIdx m p.2) : ℝ) ω| + ε) ^ (-r)

private lemma measurable_dyadIdx (m : ℕ) : Measurable (dyadIdx m) :=
  (Measurable.of_discrete (f := fun k ↦ (⟨min k (2 ^ m), Nat.lt_succ_of_le (min_le_right _ _)⟩ :
    Fin (2 ^ m + 1)))).comp
    ((Measurable.nat_floor (measurable_const.mul (measurable_id.max measurable_const))).add_const 1)

private lemma dyadGrid_dyadIdx_eq {m : ℕ} {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    (dyadGrid m (dyadIdx m x) : ℝ) = ((⌊(2 : ℝ) ^ m * x⌋₊ : ℝ) + 1) / (2 : ℝ) ^ m := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hlt : ⌊(2 : ℝ) ^ m * x⌋₊ < 2 ^ m := (Nat.floor_lt (mul_nonneg h2.le hx.1)).mpr
    (by rw [Nat.cast_pow, Nat.cast_ofNat]; nlinarith [hx.2])
  have hmin : (dyadIdx m x).1 = ⌊(2 : ℝ) ^ m * x⌋₊ + 1 := by
    dsimp only [dyadIdx]; rw [max_eq_left hx.1]; exact min_eq_left (Nat.succ_le_of_lt hlt)
  change ((dyadIdx m x).1 : ℝ) / (2 : ℝ) ^ m = _; rw [hmin]; push_cast; rfl

private lemma S₀_fin : volume (Ico (0 : ℝ) 1 ×ˢ Ico (0 : ℝ) 1) < ∞ := by
  rw [Measure.volume_eq_prod, Measure.prod_prod]
  exact ENNReal.mul_lt_top measure_Ico_lt_top measure_Ico_lt_top

private lemma tendsto_laplace_doubleIntEpsGrid {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {L₀ : ℝ → Ω₀ → ℝ} {α r ε lam : ℝ}
    (h₀ : IsUnitAlphaStableSubordinator P₀ L₀ α) (hr : 0 < r) (hε : 0 < ε) (hlam : 0 ≤ lam) :
    Tendsto (fun m : ℕ ↦ ∫ ω, Real.exp (-lam * doubleIntEpsGrid r ε m L₀ ω) ∂P₀)
      atTop (𝓝 (∫ ω, Real.exp (-lam * doubleIntEps r ε L₀ ω) ∂P₀)) := by
  have := h₀.isProbabilityMeasure
  let S₀ : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Ico 0 1
  have hS₀_meas : MeasurableSet S₀ := measurableSet_Ico.prod measurableSet_Ico
  have hgm (m : ℕ) : Measurable fun x : ℝ ↦ (dyadGrid m (dyadIdx m x) : ℝ) :=
    (Measurable.of_discrete (f := fun k ↦ (dyadGrid m k : ℝ))).comp (measurable_dyadIdx m)
  have hinner_tend (ω : Ω₀) :
      Tendsto (fun m : ℕ ↦ doubleIntEpsGrid r ε m L₀ ω) atTop (𝓝 (doubleIntEps r ε L₀ ω)) := by
    have : IsFiniteMeasure (volume.restrict S₀) := ⟨by simpa using S₀_fin⟩
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ ε ^ (-r)) (fun m ↦ ?_)
      (integrable_const _) (fun m ↦ (ae_restrict_iff' hS₀_meas).mpr (ae_of_all _ fun p _ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        have hnn : 0 ≤ |L₀ (dyadGrid m (dyadIdx m p.1) : ℝ) ω -
            L₀ (dyadGrid m (dyadIdx m p.2) : ℝ) ω| := abs_nonneg _
        exact Real.rpow_le_rpow_of_nonpos hε (by linarith) (neg_nonpos.mpr hr.le)))
      ((ae_restrict_iff' hS₀_meas).mpr (ae_of_all _ fun p hp ↦ ?_))
    · have hm_eval (g : ℝ × ℝ → ℝ) (hg : Measurable g) (hgnn : ∀ p, 0 ≤ g p) :
          Measurable fun p : ℝ × ℝ ↦ L₀ (g p) ω := by
        rw [show (fun p : ℝ × ℝ ↦ L₀ (g p) ω) = (fun q : Ω₀ × ℝ ↦ L₀ (max q.2 0) q.1) ∘
            fun p ↦ (ω, g p) by ext p; dsimp only [Function.comp_def]; rw [max_eq_left (hgnn p)]]
        exact h₀.measurable_uncurry.comp ((measurable_const (a := ω)).prodMk hg)
      exact (((continuous_abs.measurable.comp
        ((hm_eval _ ((hgm m).comp measurable_fst) fun _ ↦ (dyadGrid m _).2).sub
          (hm_eval _ ((hgm m).comp measurable_snd) fun _ ↦ (dyadGrid m _).2))).add_const
        ε).pow_const (-r)).aestronglyMeasurable
    · have hrc (x : ℝ) (hx : x ∈ Ico (0 : ℝ) 1) :
          Tendsto (fun m : ℕ ↦ L₀ (dyadGrid m (dyadIdx m x) : ℝ) ω) atTop (𝓝 (L₀ (max x 0) ω)) := by
        rw [max_eq_left hx.1]
        have hgt (m : ℕ) : x < (dyadGrid m (dyadIdx m x) : ℝ) := by
          rw [dyadGrid_dyadIdx_eq hx, lt_div_iff₀ (by positivity), mul_comm]
          exact Nat.lt_floor_add_one _
        have hle (m : ℕ) : (dyadGrid m (dyadIdx m x) : ℝ) ≤ x + ((2 : ℝ) ^ m)⁻¹ := by
          have h2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
          rw [dyadGrid_dyadIdx_eq hx, add_div, one_div]; gcongr
          rw [div_le_iff₀ h2, mul_comm]; exact Nat.floor_le (mul_nonneg hx.1 h2.le)
        exact (isCadlag_continuousWithinAt_Ioi (f := fun r ↦ L₀ r ω)
          (h₀.isLevyProcess.isCadlag ω) hx.1).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
              (by simpa using (tendsto_inv_atTop_zero.comp
                (tendsto_pow_atTop_atTop_of_one_lt one_lt_two)).const_add x)
              (fun m ↦ (hgt m).le) hle) (.of_forall hgt))
      exact ((continuous_abs.continuousAt.tendsto.comp ((hrc p.1 hp.1).sub
        (hrc p.2 hp.2))).add tendsto_const_nhds).rpow tendsto_const_nhds (Or.inl (by positivity))
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun m ↦
    (Real.continuous_exp.measurable.comp ((measurable_doubleIntegral_fun h₀.measurable_uncurry
      ((measurable_id.add_const ε).pow_const (-r)) S₀_fin (hgm m) (hgm m)
      (fun _ ↦ (dyadGrid m _).2)
      (fun _ ↦ (dyadGrid m _).2)).const_mul (-lam))).aestronglyMeasurable)
    (integrable_const 1) (fun _ ↦ ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _))
    (ae_of_all _ fun ω ↦ Real.continuous_exp.continuousAt.tendsto.comp
      (tendsto_const_nhds.mul (hinner_tend ω)))

private lemma tendsto_laplace_doubleIntEps {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} {L₀ : ℝ → Ω₀ → ℝ} {α d lam : ℝ}
    (h₀ : IsUnitAlphaStableSubordinator P₀ L₀ α) (hd1 : d < 1 / 2)
    (hrα : 1 - 2 * d < α) (hlam : 0 ≤ lam) :
    Tendsto (fun n : ℕ ↦
        ∫ ω, Real.exp (-lam * doubleIntEps (1 - 2 * d) ((n : ℝ) + 1)⁻¹ L₀ ω) ∂P₀)
      atTop (𝓝 (∫ ω, Real.exp (-lam * subordinatorDoubleIntegral L₀ d ω) ∂P₀)) := by
  have := h₀.isProbabilityMeasure
  let r : ℝ := 1 - 2 * d; have hr : 0 < r := by linarith
  let S₀ : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Ico 0 1
  have hS₀_meas : MeasurableSet S₀ := measurableSet_Ico.prod measurableSet_Ico
  have hIeps_meas (n : ℕ) : Measurable (doubleIntEps r ((n : ℝ) + 1)⁻¹ L₀) :=
    measurable_doubleIntegral_fun h₀.measurable_uncurry
      ((measurable_id.add_const _).pow_const (-r)) S₀_fin (measurable_id.max measurable_const)
      (measurable_id.max measurable_const) (fun _ ↦ le_max_right _ _) (fun _ ↦ le_max_right _ _)
  have hae_ne : ∀ᵐ ω ∂P₀, ∀ᵐ p ∂(volume.restrict S₀), L₀ p.1 ω ≠ L₀ p.2 ω := by
    have hm_set : MeasurableSet
        {q : (ℝ × ℝ) × Ω₀ | L₀ (max q.1.1 0) q.2 = L₀ (max q.1.2 0) q.2} :=
      measurableSet_eq_fun
        (h₀.measurable_uncurry.comp (measurable_snd.prodMk (measurable_fst.comp measurable_fst)))
        (h₀.measurable_uncurry.comp (measurable_snd.prodMk (measurable_snd.comp measurable_fst)))
    have hdiag : ∀ᵐ p ∂(volume.restrict S₀), p.1 ≠ p.2 := ae_iff.mpr (by
      simpa [ne_eq, not_not] using (by
        rw [Measure.restrict_apply' hS₀_meas]; refine measure_mono_null Set.inter_subset_left ?_
        rw [Measure.volume_eq_prod, Measure.prod_apply
          (measurableSet_eq_fun measurable_fst measurable_snd)]
        simp : (volume.restrict S₀) {p : ℝ × ℝ | p.1 = p.2} = 0))
    have hprod_null : (volume.restrict S₀).prod P₀
        {q : (ℝ × ℝ) × Ω₀ | L₀ (max q.1.1 0) q.2 = L₀ (max q.1.2 0) q.2} = 0 := by
      rw [Measure.prod_apply hm_set]
      refine (lintegral_eq_zero_iff' (measurable_measure_prodMk_left hm_set).aemeasurable).mpr ?_
      filter_upwards [hdiag, ae_restrict_mem hS₀_meas] with p hp_ne hp_mem
      have hne_ae := h₀.ae_ne_sub hp_mem.1.1 hp_mem.2.1 hp_ne; rw [ae_iff] at hne_ae
      simpa [max_eq_left hp_mem.1.1, max_eq_left hp_mem.2.1, ne_eq, not_not] using hne_ae
    filter_upwards [(Measure.ae_ae_comm hm_set.compl).mp
      ((Measure.ae_prod_iff_ae_ae hm_set.compl).mp
        (ae_iff.mpr (by simpa [ne_eq, not_not] using hprod_null)))] with ω hω
    filter_upwards [hω, ae_restrict_mem hS₀_meas] with p hp hp_mem
    simpa [max_eq_left hp_mem.1.1, max_eq_left hp_mem.2.1] using hp
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ)) (fun n ↦
    (Real.continuous_exp.measurable.comp ((hIeps_meas n).const_mul (-lam))).aestronglyMeasurable)
    (integrable_const 1) (fun _ ↦ ae_of_all _ fun _ ↦ by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hlam)
        (integral_nonneg fun _ ↦ Real.rpow_nonneg (by positivity) _)) ?_
  filter_upwards [h₀.ae_integrableOn_subordinatorDoubleIntegral hd1 hrα, hae_ne]
    with ω hω_int hω_ne
  refine Real.continuous_exp.continuousAt.tendsto.comp (tendsto_const_nhds.mul ?_)
  rw [show subordinatorDoubleIntegral L₀ d ω = ∫ p in S₀, |L₀ p.1 ω - L₀ p.2 ω| ^ (-r) by
    rw [subordinatorDoubleIntegral_def, show 2 * d - 1 = -r by simp [r]]
    dsimp only [S₀]; rw [restrict_prod_eq_Icc Ico_ae_eq_Icc]]
  have hint_S₀ : IntegrableOn (fun p : ℝ × ℝ ↦ |L₀ p.1 ω - L₀ p.2 ω| ^ (-r)) S₀ volume := by
    change Integrable (fun p : ℝ × ℝ ↦ |L₀ p.1 ω - L₀ p.2 ω| ^ (-r)) (volume.restrict S₀)
    dsimp only [S₀]; rw [restrict_prod_eq_Icc Ico_ae_eq_Icc]
    rw [show (fun p : ℝ × ℝ ↦ |L₀ p.1 ω - L₀ p.2 ω| ^ (-r)) =
        fun p ↦ |L₀ p.1 ω - L₀ p.2 ω| ^ (2 * d - 1) by
      ext p; rw [show -r = 2 * d - 1 by simp [r]]]
    exact hω_int
  refine tendsto_integral_of_dominated_convergence
    (fun p ↦ |L₀ p.1 ω - L₀ p.2 ω| ^ (-r)) (fun n ↦ ?_) hint_S₀ (fun n ↦ ?_) ?_
  · have h1 : Measurable fun p : ℝ × ℝ ↦ L₀ (max p.1 0) ω :=
      h₀.measurable_uncurry.comp ((measurable_const (a := ω)).prodMk measurable_fst)
    have h2 : Measurable fun p : ℝ × ℝ ↦ L₀ (max p.2 0) ω :=
      h₀.measurable_uncurry.comp ((measurable_const (a := ω)).prodMk measurable_snd)
    exact (((continuous_abs.measurable.comp (h1.sub h2)).add_const
      (((n : ℝ) + 1)⁻¹)).pow_const (-r)).aestronglyMeasurable.congr
      (ae_restrict_of_forall_mem hS₀_meas fun p hp ↦ by
        simp [max_eq_left hp.1.1, max_eq_left hp.2.1, show -r = 2 * d - 1 by simp [r]])
  · filter_upwards [hω_ne, ae_restrict_mem hS₀_meas] with p hp_ne hp_mem
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
      max_eq_left hp_mem.1.1, max_eq_left hp_mem.2.1]
    exact Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (sub_ne_zero.mpr hp_ne))
      (by linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]) (neg_nonpos.mpr hr.le)
  · filter_upwards [hω_ne, ae_restrict_mem hS₀_meas] with p hp_ne hp_mem
    have ht0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have ht_sum :
        Tendsto (fun n : ℕ ↦ |L₀ (max p.1 0) ω - L₀ (max p.2 0) ω| + ((n : ℝ) + 1)⁻¹)
          atTop (𝓝 |L₀ p.1 ω - L₀ p.2 ω|) := by
      simpa [max_eq_left hp_mem.1.1, max_eq_left hp_mem.2.1] using tendsto_const_nhds.add ht0
    exact ht_sum.rpow tendsto_const_nhds (Or.inl (abs_pos.mpr (sub_ne_zero.mpr hp_ne)).ne')

/-- **Distributional invariance of `randomVarianceZ`**: any two unit-Laplace `α`-stable
subordinators produce identically distributed random variances `Z(α, d)`. -/
theorem identDistrib_randomVarianceZ {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    {L' : ℝ → Ω' → ℝ} (h : IsUnitAlphaStableSubordinator P L α)
    (h' : IsUnitAlphaStableSubordinator P' L' α) {d : ℝ} (hd1 : d < 1 / 2)
    (hrα : 1 - 2 * d < α) :
    IdentDistrib (randomVarianceZ L α d) (randomVarianceZ L' α d) P P' := by
  have hP := h.isProbabilityMeasure; have hP' := h'.isProbabilityMeasure
  let r : ℝ := 1 - 2 * d; have hr : 0 < r := by linarith
  let S₀ : Set (ℝ × ℝ) := Ico 0 1 ×ˢ Ico 0 1
  have hIeps_lap (ε : ℝ) (hε : 0 < ε) (lam : ℝ) (hlam : 0 ≤ lam) :
      ∫ ω, Real.exp (-lam * doubleIntEps r ε L ω) ∂P =
        ∫ ω', Real.exp (-lam * doubleIntEps r ε L' ω') ∂P' := by
    have hIepsm_eq (m : ℕ) :
        IdentDistrib (doubleIntEpsGrid r ε m L) (doubleIntEpsGrid r ε m L') P P' := by
      let Φ (v : Fin (2 ^ m + 1) → ℝ) : ℝ :=
        ∫ p in S₀, (|v (dyadIdx m p.1) - v (dyadIdx m p.2)| + ε) ^ (-r)
      have hΦm : Measurable Φ := by
        have : IsFiniteMeasure (volume.restrict S₀) := ⟨by simpa using S₀_fin⟩
        have heval_sum (g : (Fin (2 ^ m + 1) → ℝ) × (ℝ × ℝ) → Fin (2 ^ m + 1)) (hg : Measurable g) :
            Measurable fun q : (Fin (2 ^ m + 1) → ℝ) × (ℝ × ℝ) ↦ q.1 (g q) := by
          rw [show (fun q : (Fin (2 ^ m + 1) → ℝ) × (ℝ × ℝ) ↦ q.1 (g q)) =
              fun q ↦ ∑ k : Fin (2 ^ m + 1), if g q = k then q.1 k else 0 by ext q; simp]
          exact Finset.measurable_sum Finset.univ fun k _ ↦ Measurable.ite
            (measurableSet_eq_fun hg measurable_const) ((measurable_pi_apply k).comp measurable_fst)
            measurable_const
        have h1 := heval_sum _ ((measurable_dyadIdx m).comp (measurable_fst.comp measurable_snd))
        have h2 := heval_sum _ ((measurable_dyadIdx m).comp (measurable_snd.comp measurable_snd))
        exact (((continuous_abs.measurable.comp (h1.sub h2)).add_const ε).pow_const
          (-r)).stronglyMeasurable.integral_prod_right.measurable
      exact (h.identDistrib_fin h' (dyadGrid m) (fun i j hij ↦ by
          change (i.1 : ℝ) / (2 : ℝ) ^ m ≤ (j.1 : ℝ) / (2 : ℝ) ^ m; gcongr; exact_mod_cast hij)
        (Subtype.ext (by simp [dyadGrid]))).comp hΦm
    exact tendsto_nhds_unique (tendsto_laplace_doubleIntEpsGrid h hr hε hlam)
      ((tendsto_laplace_doubleIntEpsGrid h' hr hε hlam).congr fun m ↦ ((hIepsm_eq m).comp
        (Real.continuous_exp.comp
          (continuous_const.mul continuous_id)).measurable).integral_eq.symm)
  have hmap_dbl :
      P.map (subordinatorDoubleIntegral L d) = P'.map (subordinatorDoubleIntegral L' d) := by
    have hm := h.measurable_subordinatorDoubleIntegral d
    have hm' := h'.measurable_subordinatorDoubleIntegral d
    refine ext_of_laplace_nonneg ?_ ?_ fun lam hlam ↦ ?_
    · rw [Measure.map_apply hm measurableSet_Iio]
      exact measure_mono_null (fun ω hω ↦ False.elim (not_lt_of_ge
        (subordinatorDoubleIntegral_nonneg L d ω) hω)) measure_empty
    · rw [Measure.map_apply hm' measurableSet_Iio]
      exact measure_mono_null (fun ω hω ↦ False.elim (not_lt_of_ge
        (subordinatorDoubleIntegral_nonneg L' d ω) hω)) measure_empty
    · rw [integral_map hm.aemeasurable (by fun_prop), integral_map hm'.aemeasurable (by fun_prop)]
      exact tendsto_nhds_unique (tendsto_laplace_doubleIntEps h hd1 hrα hlam)
        ((tendsto_laplace_doubleIntEps h' hd1 hrα hlam).congr fun n ↦
          (hIeps_lap ((n : ℝ) + 1)⁻¹ (by positivity) lam hlam).symm)
  exact (⟨(h.measurable_subordinatorDoubleIntegral d).aemeasurable,
    (h'.measurable_subordinatorDoubleIntegral d).aemeasurable, hmap_dbl⟩ :
    IdentDistrib (subordinatorDoubleIntegral L d) (subordinatorDoubleIntegral L' d) P P').comp
    (measurable_const_mul (nvmNormConst α (1 - 2 * d)))

end IsUnitAlphaStableSubordinator

/-- Normal variance mixture limiting law `Law(√Z(α, d) * N)`. -/
def nvmLimitLaw (α d : ℝ) : Measure ℝ :=
  ((stableSubordinatorProb α).prod (gaussianReal 0 1)).map
    fun p ↦ Real.sqrt (canonicalRandomVarianceZ α d p.1) * p.2

theorem nvmLimitLaw_def (α d : ℝ) :
    nvmLimitLaw α d = ((stableSubordinatorProb α).prod (gaussianReal 0 1)).map
      fun p ↦ Real.sqrt (canonicalRandomVarianceZ α d p.1) * p.2 := rfl

instance instIsProbabilityMeasureNvmLimitLaw (α d : ℝ) :
    IsProbabilityMeasure (nvmLimitLaw α d) := by
  rw [nvmLimitLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (((measurable_canonicalRandomVarianceZ α d).comp measurable_fst).sqrt.mul
      measurable_snd).aemeasurable).mpr inferInstance

theorem hasLaw_sqrt_mul_gaussian_of_indepFun {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {P : Measure Ω} {P' : Measure Ω'} {L : ℝ → Ω → ℝ} {α d : ℝ}
    (h : IsUnitAlphaStableSubordinator P L α) (hd1 : d < 1 / 2)
    (hrα : 1 - 2 * d < α) {Z' N' : Ω' → ℝ} (hind : IndepFun Z' N' P')
    (hZ' : IdentDistrib Z' (randomVarianceZ L α d) P' P)
    (hN' : HasLaw N' (gaussianReal 0 1) P') :
    HasLaw (fun ω' ↦ Real.sqrt (Z' ω') * N' ω') (nvmLimitLaw α d) P' := by
  have hP' : IsProbabilityMeasure P' := isProbabilityMeasure_iff.mpr (by
    have hmap := Measure.map_apply_of_aemeasurable hN'.aemeasurable MeasurableSet.univ
    simp only [preimage_univ, hN'.map_eq, measure_univ] at hmap; exact hmap.symm)
  have hZ_can : IdentDistrib Z' (canonicalRandomVarianceZ α d) P' (stableSubordinatorProb α) := by
    rw [canonicalRandomVarianceZ_def]
    exact hZ'.trans (h.identDistrib_randomVarianceZ
      (isUnitAlphaStableSubordinator_stableSubordinator h.alpha_pos h.alpha_lt_one) hd1 hrα)
  have hm : Measurable fun p : ℝ × ℝ ↦ Real.sqrt p.1 * p.2 :=
    (measurable_fst.sqrt).mul measurable_snd
  have hpair : Measure.map (fun ω' ↦ (Z' ω', N' ω')) P' =
      (Measure.map (canonicalRandomVarianceZ α d) (stableSubordinatorProb α)).prod
        (gaussianReal 0 1) := by
    rw [(indepFun_iff_map_prod_eq_prod_map_map hZ'.aemeasurable_fst hN'.aemeasurable).mp hind,
      hZ_can.map_eq, hN'.map_eq]
  have hprod_map : ((stableSubordinatorProb α).prod (gaussianReal 0 1)).map
      (fun p : Measure (ℝ × ℝ) × ℝ ↦ (canonicalRandomVarianceZ α d p.1, p.2)) =
      (Measure.map (canonicalRandomVarianceZ α d) (stableSubordinatorProb α)).prod
        (gaussianReal 0 1) := by
    change ((stableSubordinatorProb α).prod (gaussianReal 0 1)).map
      (Prod.map (canonicalRandomVarianceZ α d) id) = _
    rw [← Measure.map_prod_map _ _ (measurable_canonicalRandomVarianceZ α d) measurable_id,
      Measure.map_id]
  have h1 : Measure.map (fun ω' ↦ Real.sqrt (Z' ω') * N' ω') P' =
      (Measure.map (fun ω' ↦ (Z' ω', N' ω')) P').map (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * p.2) :=
    (AEMeasurable.map_map_of_aemeasurable hm.aemeasurable
      (hZ'.aemeasurable_fst.prodMk hN'.aemeasurable)).symm
  have h2 : ((stableSubordinatorProb α).prod (gaussianReal 0 1)).map
      (fun p : Measure (ℝ × ℝ) × ℝ ↦ Real.sqrt (canonicalRandomVarianceZ α d p.1) * p.2) =
      (((stableSubordinatorProb α).prod (gaussianReal 0 1)).map
        (fun p : Measure (ℝ × ℝ) × ℝ ↦ (canonicalRandomVarianceZ α d p.1, p.2))).map
        (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * p.2) :=
    (Measure.map_map hm (((measurable_canonicalRandomVarianceZ α d).comp
      measurable_fst).prodMk measurable_snd)).symm
  refine ⟨hm.aemeasurable.comp_aemeasurable (hZ'.aemeasurable_fst.prodMk hN'.aemeasurable), ?_⟩
  rw [nvmLimitLaw_def, h1, h2, hpair, hprod_map]

theorem charFun_nvmLimitLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : ℝ → Ω → ℝ}
    {α d : ℝ} (h : IsUnitAlphaStableSubordinator P L α) (hd1 : d < 1 / 2)
    (hrα : 1 - 2 * d < α) (t : ℝ) :
    charFun (nvmLimitLaw α d) t =
      ((∫ ω, Real.exp (-t ^ 2 * randomVarianceZ L α d ω / 2) ∂P : ℝ) : ℂ) := by
  have hP := h.isProbabilityMeasure
  have hid := h.identDistrib_randomVarianceZ
    (isUnitAlphaStableSubordinator_stableSubordinator h.alpha_pos h.alpha_lt_one) hd1 hrα
  let Φ : Measure (ℝ × ℝ) × ℝ → ℝ := fun p ↦ Real.sqrt (canonicalRandomVarianceZ α d p.1) * p.2
  have hΦm : Measurable Φ :=
    ((measurable_canonicalRandomVarianceZ α d).comp measurable_fst).sqrt.mul measurable_snd
  have hf_int : Integrable
      (fun p : Measure (ℝ × ℝ) × ℝ ↦ Complex.exp ((t : ℂ) * (Φ p : ℂ) * Complex.I))
      ((stableSubordinatorProb α).prod (gaussianReal 0 1)) :=
    Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ by
      rw [show (t : ℂ) * (Φ p : ℂ) * Complex.I = ((t * Φ p : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I])
  rw [charFun_apply_real, nvmLimitLaw_def, integral_map hΦm.aemeasurable (by fun_prop),
    integral_prod _ hf_int]
  have hinner (ω : Measure (ℝ × ℝ)) :
      ∫ x : ℝ, Complex.exp ((t : ℂ) * (Φ (ω, x) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
        ((Real.exp (-t ^ 2 * canonicalRandomVarianceZ α d ω / 2) : ℝ) : ℂ) := by
    have hcf :=
      charFun_gaussianReal (μ := 0) (v := 1) (t * Real.sqrt (canonicalRandomVarianceZ α d ω))
    rw [charFun_apply_real] at hcf
    simp only [NNReal.coe_one, Complex.ofReal_zero, Complex.ofReal_one,
      mul_zero, zero_mul, zero_sub, one_mul] at hcf
    rw [show ∫ x : ℝ, Complex.exp ((t : ℂ) * (Φ (ω, x) : ℂ) * Complex.I) ∂gaussianReal 0 1 =
        ∫ x : ℝ, Complex.exp (↑(t * Real.sqrt (canonicalRandomVarianceZ α d ω)) * ↑x * Complex.I)
          ∂gaussianReal 0 1 by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_); dsimp only [Φ]; push_cast; ring_nf,
      hcf, Complex.ofReal_exp]
    congr 1
    have hsq : Real.sqrt (canonicalRandomVarianceZ α d ω) ^ 2 = canonicalRandomVarianceZ α d ω :=
      Real.sq_sqrt (randomVarianceZ_nonneg _ hd1 hrα ω)
    nth_rw 2 [← hsq]; push_cast; ring
  rw [integral_congr_ae (ae_of_all _ hinner), integral_complex_ofReal]
  congr 1; rw [canonicalRandomVarianceZ_def]
  exact (hid.symm.comp (Real.continuous_exp.comp
    ((continuous_const.mul continuous_id).div_const 2)).measurable).integral_eq

theorem charFun_nvmLimitLaw_canonical {α d : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hd1 : d < 1 / 2) (hrα : 1 - 2 * d < α) (t : ℝ) :
    charFun (nvmLimitLaw α d) t =
      ((∫ ω, Real.exp (-t ^ 2 * canonicalRandomVarianceZ α d ω / 2)
        ∂stableSubordinatorProb α : ℝ) : ℂ) :=
  charFun_nvmLimitLaw (isUnitAlphaStableSubordinator_stableSubordinator hα0 hα1) hd1 hrα t

end RandomVarianceAndNVM

end Papers.arxiv_2409_09498
