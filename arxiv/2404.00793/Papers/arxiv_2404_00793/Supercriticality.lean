module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lourens Touwen, Doina Bucur, Remco van der
   Hofstad, Alessandro Garavaglia, Nelly Litvak, "Learning the mechanisms of network growth",
   arXiv:2404.00793 (v3), https://arxiv.org/abs/2404.00793, DOI:
   https://doi.org/10.1038/s41598-024-61940-4 10.1038/s41598-024-61940-4. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2404_00793.Models

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone
import TauCeti.Analysis.SpecialFunctions.Erf.Basic
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Supercriticality of Standard and Collapsed CTBPs

Supercriticality theory for standard and batch-collapsed continuous-time branching processes (CTBPs)
across all ten mechanism combinations from Touwen, Bucur, van der Hofstad, Garavaglia, and Litvak,
*Learning the mechanisms of network growth* (`arXiv:2404.00793v3`), with sharp repairs and
counterexamples for two discrepancies in the supplementary derivations.

## Main declarations

* `malthusianLIntegral`, `IsMalthusianParam`, `HasMalthusianParam`, `malthusianMeanLIntegral`,
  `IsMalthusianMeanParam`, `HasMalthusianMeanParam` — Laplace–Stieltjes and exponential-sampling
  Malthusian integrals (`malthusianLIntegral_eq_lintegral_expMeasure`), forward supercriticality,
  uniqueness (`IsMalthusianParam.unique`), and sharp existence equivalences
  (`hasMalthusianParam_iff_one_lt_measure_Ioi`, `hasMalthusianMeanParam_iff_one_lt_iSup`).
* `yuleMeanSolution`, `hasDerivAt_yuleMeanSolution`, `eq_yuleMeanSolution_of_hasDerivAt` —
  existence, initial conditions, and uniqueness for `y'(t) = η h(t) (a y(t) + b)`, `y(0) = 0`.
* `condMeanOffspring`, `meanOffspringAt`, `totalMeanOffspring`,
  `totalMeanOffspring_gt_one_of_inSyntheticRange` — cumulative/total mean offspring and
  supercriticality across all ten `MechanismCombination`s (`U`, `P`, `Fpl`, `Fexp`, `FplA`,
  `FexpA`, `FunifP`, `AP`, `FexpAP`, `A`), Malthusian parameters for `U` and `P`, and
  supercriticality on `InSyntheticRange`.
* `unadjustedCollapsedMeanOffspringAt`, `unadjustedCollapsedTotalMeanOffspring`, `sizeBiasedPMF` —
  unadjusted constant-batch collapsed supercriticality without PA, strict convexity discrepancy in
  `AP`, size-biased expectation `1 / E[M]`, `FplA` at `τ = 2.7`, and the `FexpAP` `λ` bound.

## Source correspondence

* `supplementary.tex` Section A.3 (`\label{sup:supercritical}`, lines 217–256, eqs. `(A.1)`
  `\label{eq:supercritical}` and `(A.2)` `\label{eq:supercritical-general}`): `malthusianLIntegral`
  through `totalMeanOffspring_gt_one_of_inSyntheticRange`.
* `supplementary.tex` Section A.4 (`\label{sup:supercritical-collapsed}`, lines 258–280, eq. `(A.3)`
  `\label{eq:supercritical-general-m}`, Fig. A.6 `\label{fig:class4_tau}`):
  `MechanismCombination.collapsedPaParams` through `one_lt_inv_mul_totalMeanOffspring_FexpAP_iff`.

## Formalization notes

1. **Malthusian integral divergence in `FexpAP` (`0 < λ < a`)** (`supplementary.tex` Section A.3,
   lines 225–230, 250–253): For `0 < λ < a` and `0 < b, σ` (including `sampleClassLaw .FexpAP` in
   `InSyntheticRange 10.29`), `H(t) → 1` exceeds `λ / a` for large `t`, so `E[ξ(∞)] = ∞ > 1` while
   `E[ξ(X)] = ∞ ≠ 1` for all `α > 0` (`erratum_fexpAP_no_malthusianParam_of_lam_lt_a`,
   `erratum_sampleClassLaw_fexpAP_no_malthusianParam`); repaired under finite Malthusian integrals.
2. **Constant-batch rate scaling under preferential attachment** (`supplementary.tex` Section A.4,
   lines 261–265, eq. `(A.3)`): Rate scaling by `1 / m` (`m ≥ 2`) scales `E[ξ(∞)]` by `1 / m` when
   `a = 0` (`unadjustedCollapsedTotalMeanOffspring_noPA`), whereas in `AP` (`0 < a, b, σ`) the mean
   `(b / a) (e^{a / m} - 1)` is strictly below `(1 / m) (b / a) (e^a - 1)`
   (`erratum_collapsed_ap_strict_lt`, `erratum_collapsed_ap_counterexample`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2404_00793

/-! ## Section 1: Malthusian Integral, Exponential Sampling, and Sharp Equivalence -/

/-- Malthusian Laplace–Stieltjes integral `∫⁻ t in (0, ∞), exp(-α t) ∂μξ` on `(0, ∞)`. -/
noncomputable def malthusianLIntegral (μξ : Measure ℝ) (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * t)) ∂μξ
@[simp, grind =] theorem malthusianLIntegral_apply (μξ : Measure ℝ) (α : ℝ) :
    malthusianLIntegral μξ α = ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (Real.exp (-α * t)) ∂μξ := by rfl

/-- Predicate that `α > 0` is a Malthusian parameter of `μξ` (`malthusianLIntegral μξ α = 1`). -/
def IsMalthusianParam (μξ : Measure ℝ) (α : ℝ) : Prop := 0 < α ∧ malthusianLIntegral μξ α = 1
@[simp, grind =] theorem isMalthusianParam_iff (μξ : Measure ℝ) (α : ℝ) :
    IsMalthusianParam μξ α ↔ 0 < α ∧ malthusianLIntegral μξ α = 1 := Iff.rfl

/-- Existence of a positive Malthusian parameter `α > 0` for the intensity measure `μξ`. -/
def HasMalthusianParam (μξ : Measure ℝ) : Prop := ∃ α : ℝ, IsMalthusianParam μξ α
@[simp, grind =] theorem hasMalthusianParam_iff (μξ : Measure ℝ) :
    HasMalthusianParam μξ ↔ ∃ α : ℝ, IsMalthusianParam μξ α := Iff.rfl

/-- Exponentially sampled cumulative mean offspring `E[m(X)] = ∫⁻ x, m(x) ∂Exp(α)`. -/
noncomputable def malthusianMeanLIntegral (m : ℝ → ℝ≥0∞) (α : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, m x ∂expMeasure α
@[simp, grind =] theorem malthusianMeanLIntegral_apply (m : ℝ → ℝ≥0∞) (α : ℝ) :
    malthusianMeanLIntegral m α = ∫⁻ x, m x ∂expMeasure α := by rfl

/-- Predicate that `α > 0` is a Malthusian parameter for a cumulative mean function `m`. -/
def IsMalthusianMeanParam (m : ℝ → ℝ≥0∞) (α : ℝ) : Prop := 0 < α ∧ malthusianMeanLIntegral m α = 1
@[simp, grind =] theorem isMalthusianMeanParam_iff (m : ℝ → ℝ≥0∞) (α : ℝ) :
    IsMalthusianMeanParam m α ↔ 0 < α ∧ malthusianMeanLIntegral m α = 1 := Iff.rfl

/-- Existence of a positive Malthusian parameter `α > 0` for a cumulative mean function `m`. -/
def HasMalthusianMeanParam (m : ℝ → ℝ≥0∞) : Prop := ∃ α : ℝ, IsMalthusianMeanParam m α
@[simp, grind =] theorem hasMalthusianMeanParam_iff (m : ℝ → ℝ≥0∞) :
    HasMalthusianMeanParam m ↔ ∃ α : ℝ, IsMalthusianMeanParam m α := Iff.rfl

/-- Explicit Lebesgue integral form `∫_{(0, ∞)} α e^{-α t} m(t) dt` of `malthusianMeanLIntegral`. -/
theorem malthusianMeanLIntegral_eq_lintegral_Ioi {m : ℝ → ℝ≥0∞} (hm : Measurable m) (α : ℝ) :
    malthusianMeanLIntegral m α =
      ∫⁻ t in Set.Ioi 0, ENNReal.ofReal (α * Real.exp (-α * t)) * m t := by
  have hpdf : Measurable (exponentialPDF α) := by
    simp_rw [funext (exponentialPDF_eq α)]
    exact ENNReal.measurable_ofReal.comp (Measurable.ite measurableSet_Ici (by fun_prop)
      measurable_const)
  rw [malthusianMeanLIntegral_apply, TauCeti.Probability.expMeasure_eq_withDensity_restrict_Ioi,
    lintegral_withDensity_eq_lintegral_mul₀ hpdf.aemeasurable hm.aemeasurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  rw [Pi.mul_apply, exponentialPDF_eq, ite_eq_left ht.le]; ring_nf

/-- Rescaling identity `E[m(X_α)] = E[m(X_1 / α)]` under `Exp(1)` for `α > 0`. -/
theorem malthusianMeanLIntegral_eq_expMeasure_one {m : ℝ → ℝ≥0∞} (hm : Measurable m) {α : ℝ}
    (hα : 0 < α) : malthusianMeanLIntegral m α = ∫⁻ y, m (α⁻¹ * y) ∂expMeasure 1 := by
  have hmap : (expMeasure 1).map (α⁻¹ * ·) = expMeasure α := by
    simpa [div_inv_eq_mul] using
      (TauCeti.Probability.expMeasure_map_const_mul (r := 1) (inv_pos.mpr hα))
  rw [malthusianMeanLIntegral_apply, ← hmap, lintegral_map hm (by fun_prop)]

private theorem image_exp_neg_mul_Ioi {α : ℝ} (hα : 0 < α) :
    (fun x : ℝ ↦ Real.exp (-α * x)) '' Set.Ioi 0 = Set.Ioo 0 1 := by
  ext u; simp only [Set.mem_image, Set.mem_Ioi, Set.mem_Ioo]
  refine ⟨fun ⟨x, hx, h⟩ ↦ h ▸ ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩, ?_⟩
  rintro ⟨hu0, hu1⟩; refine ⟨-Real.log u / α, div_pos (neg_pos.mpr (Real.log_neg hu0 hu1)) hα, ?_⟩
  rw [show -α * (-Real.log u / α) = Real.log u by field_simp [hα.ne'], Real.exp_log hu0]

/-- Exponential-sampling identity `∫_{(0, ∞)} e^{-α t} μξ(dt) = E[μξ(0, X]]` (`X ~ Exp(α)`). -/
theorem malthusianLIntegral_eq_lintegral_expMeasure (μξ : Measure ℝ) {α : ℝ} (hα : 0 < α) :
    malthusianLIntegral μξ α = ∫⁻ x, μξ (Set.Ioc 0 x) ∂expMeasure α := by
  let μ₀ : Measure ℝ := μξ.restrict (Set.Ioi 0)
  rw [malthusianLIntegral_apply, MeasureTheory.lintegral_eq_lintegral_meas_le μ₀
    (ae_of_all _ fun _ ↦ Real.exp_nonneg _) (by fun_prop)]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioo 0 1 ∪ Set.Ici 1 := by
    ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioo, Set.mem_Ici]
    exact ⟨fun h ↦ (lt_or_ge u 1).imp (fun h1 ↦ ⟨h, h1⟩) id,
      fun h ↦ h.elim And.left (zero_lt_one.trans_le)⟩
  have hdisj : Disjoint (Set.Ioo (0 : ℝ) 1) (Set.Ici 1) :=
    Set.disjoint_left.mpr fun _ h1 h2 ↦ not_le_of_gt h1.2 h2
  rw [hsplit, lintegral_union measurableSet_Ici hdisj]
  have hzero : ∫⁻ u in Set.Ici (1 : ℝ), μ₀ {t : ℝ | u ≤ Real.exp (-α * t)} = 0 := by
    refine (setLIntegral_congr_fun measurableSet_Ici (g := 0) fun u hu ↦ ?_).trans lintegral_zero
    dsimp only [μ₀, Pi.zero_apply]; rw [Measure.restrict_apply' measurableSet_Ioi]
    have hemp : {t : ℝ | u ≤ Real.exp (-α * t)} ∩ Set.Ioi 0 = ∅ := by
      ext t; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi,
        Set.mem_empty_iff_false, iff_false, not_and]
      exact fun _ ht ↦ by
        linarith [Set.mem_Ici.mp hu, Real.exp_lt_one_iff.mpr (by nlinarith : -α * t < 0)]
    rw [hemp, measure_empty]
  rw [hzero, add_zero, ← image_exp_neg_mul_Ioi hα]
  have hderiv : ∀ x ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun y ↦ Real.exp (-α * y)) (-α * Real.exp (-α * x)) (Set.Ioi 0) x := by
    intro x _; have hexp : HasDerivAt (fun y ↦ Real.exp (-α * y)) (Real.exp (-α * x) * (-α)) x := by
      simpa using ((hasDerivAt_id x).const_mul (-α)).exp
    rw [mul_comm] at hexp; exact hexp.hasDerivWithinAt
  have hinj : Set.InjOn (fun y : ℝ ↦ Real.exp (-α * y)) (Set.Ioi 0) :=
    fun _ _ _ _ h ↦ by have := Real.exp_injective h; nlinarith
  rw [MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hderiv hinj]
  have hm_mono : Monotone (fun x : ℝ ↦ μξ (Set.Ioc 0 x)) :=
    fun _ _ hx ↦ measure_mono (Set.Ioc_subset_Ioc_right hx)
  rw [← malthusianMeanLIntegral_apply, malthusianMeanLIntegral_eq_lintegral_Ioi hm_mono.measurable]
  refine setLIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
  have habs : |-α * Real.exp (-α * x)| = α * Real.exp (-α * x) := by
    rw [abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) (Real.exp_nonneg _))]
    ring
  have hset : μ₀ {t : ℝ | Real.exp (-α * x) ≤ Real.exp (-α * t)} = μξ (Set.Ioc 0 x) := by
    dsimp only [μ₀]; rw [Measure.restrict_apply' measurableSet_Ioi]; congr 1; ext t
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_Ioi, Set.mem_Ioc, Real.exp_le_exp]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h2, by nlinarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by nlinarith, h1⟩⟩
  rw [habs, hset]

/-- Reformulation of `malthusianLIntegral_eq_lintegral_expMeasure` via `malthusianMeanLIntegral`. -/
theorem malthusianLIntegral_eq_malthusianMeanLIntegral (μξ : Measure ℝ) {α : ℝ} (hα : 0 < α) :
    malthusianLIntegral μξ α = malthusianMeanLIntegral (fun x ↦ μξ (Set.Ioc 0 x)) α :=
  malthusianLIntegral_eq_lintegral_expMeasure μξ hα

/-- Unconditional forward supercriticality: `IsMalthusianParam μξ α` implies `1 < μξ (0, ∞)`. -/
theorem one_lt_measure_Ioi_of_isMalthusianParam {μξ : Measure ℝ} {α : ℝ}
    (h : IsMalthusianParam μξ α) : 1 < μξ (Set.Ioi 0) := by
  obtain ⟨hα, h1⟩ := h
  have hpos : μξ (Set.Ioi 0) ≠ 0 := fun h0 ↦ one_ne_zero <| h1.symm.trans <| by
    rw [malthusianLIntegral_apply, Measure.restrict_eq_zero.mpr h0, lintegral_zero_measure]
  have hsub : (∫⁻ t in Set.Ioi 0, (1 - ENNReal.ofReal (Real.exp (-α * t))) ∂μξ) ≠ 0 := by
    rw [ne_eq, lintegral_eq_zero_iff (by fun_prop)]; intro hae
    have hfalse : ∀ᵐ t ∂μξ.restrict (Set.Ioi 0), False := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht0 ht
      exact (tsub_pos_iff_lt.mpr (ENNReal.ofReal_lt_one.mpr
        (Real.exp_lt_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht])))).ne' ht0
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hfalse
    exact hpos hfalse
  have hadd : malthusianLIntegral μξ α +
      (∫⁻ t in Set.Ioi 0, (1 - ENNReal.ofReal (Real.exp (-α * t))) ∂μξ) = μξ (Set.Ioi 0) := by
    rw [malthusianLIntegral_apply, ← lintegral_add_left (by fun_prop)]
    refine (setLIntegral_congr_fun measurableSet_Ioi (g := fun _ ↦ 1) fun t ht ↦
      add_tsub_cancel_of_le (ENNReal.ofReal_le_one.mpr
        (Real.exp_le_one_iff.mpr (by nlinarith [Set.mem_Ioi.mp ht])))).trans ?_
    simp only [lintegral_one, Measure.restrict_apply_univ]
  rw [← hadd, h1]; exact ENNReal.lt_add_right ENNReal.one_ne_top hsub

/-- Existence of a Malthusian parameter implies `1 < μξ (0, ∞)`. -/
theorem one_lt_measure_Ioi_of_hasMalthusianParam {μξ : Measure ℝ} (h : HasMalthusianParam μξ) :
    1 < μξ (Set.Ioi 0) := let ⟨_, hα⟩ := h; one_lt_measure_Ioi_of_isMalthusianParam hα

/-- Uniqueness of the Malthusian parameter `α > 0` for any intensity measure `μξ`. -/
theorem IsMalthusianParam.unique {μξ : Measure ℝ} {α₁ α₂ : ℝ}
    (h₁ : IsMalthusianParam μξ α₁) (h₂ : IsMalthusianParam μξ α₂) : α₁ = α₂ := by
  wlog hlt : α₁ < α₂ generalizing α₁ α₂
  · exact (eq_or_lt_of_le (not_lt.mp hlt)).elim Eq.symm fun hgt ↦ (this h₂ h₁ hgt).symm
  exfalso; have hgt1 := one_lt_measure_Ioi_of_isMalthusianParam h₁
  have hsub : (∫⁻ t in Set.Ioi 0,
      (ENNReal.ofReal (Real.exp (-α₁ * t)) - ENNReal.ofReal (Real.exp (-α₂ * t))) ∂μξ) ≠ 0 := by
    rw [ne_eq, lintegral_eq_zero_iff (by fun_prop)]; intro hae
    have hfalse : ∀ᵐ t ∂μξ.restrict (Set.Ioi 0), False := by
      filter_upwards [hae, ae_restrict_mem measurableSet_Ioi] with t ht_eq ht_pos
      exact (tsub_pos_iff_lt.mpr ((ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _)).mpr
        (Real.exp_lt_exp.mpr (by nlinarith [Set.mem_Ioi.mp ht_pos])))).ne' ht_eq
    rw [Filter.eventually_false_iff_eq_bot, ae_eq_bot, Measure.restrict_eq_zero] at hfalse
    exact (zero_lt_one.trans hgt1).ne' hfalse
  have hadd : malthusianLIntegral μξ α₂ + (∫⁻ t in Set.Ioi 0,
      (ENNReal.ofReal (Real.exp (-α₁ * t)) - ENNReal.ofReal (Real.exp (-α₂ * t))) ∂μξ) =
      malthusianLIntegral μξ α₁ := by
    rw [malthusianLIntegral_apply, malthusianLIntegral_apply, ← lintegral_add_left (by fun_prop)]
    exact setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ add_tsub_cancel_of_le
      (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ioi.mp ht])))
  have hdiff : malthusianLIntegral μξ α₂ < malthusianLIntegral μξ α₁ := by
    rw [← hadd]; exact ENNReal.lt_add_right (h₂.2 ▸ ENNReal.one_ne_top) hsub
  rw [h₁.2, h₂.2] at hdiff; exact lt_irrefl 1 hdiff

private theorem exists_pos_eq_one_of_continuousOn_tendsto_zero {F : ℝ → ℝ≥0∞} {α₁ : ℝ}
    (hα₁ : 0 < α₁) (hge1 : 1 ≤ F α₁) (hcont : ContinuousOn F (Set.Ici α₁))
    (htend0 : Filter.Tendsto F Filter.atTop (nhds 0)) : ∃ α : ℝ, 0 < α ∧ F α = 1 := by
  obtain ⟨α₂, hα₂_lt, hα₂_ge⟩ :=
    ((htend0.eventually (gt_mem_nhds zero_lt_one)).and (eventually_ge_atTop α₁)).exists
  obtain ⟨α, hα_mem, hα_eq⟩ := intermediate_value_Icc' hα₂_ge
    (hcont.mono Set.Icc_subset_Ici_self) ⟨hα₂_lt.le, hge1⟩
  exact ⟨α, hα₁.trans_le hα_mem.1, hα_eq⟩

private theorem hasMalthusianParam_iff_exists_ge_one_lt_top (μξ : Measure ℝ) :
    HasMalthusianParam μξ ↔
      ∃ α₁ : ℝ, 0 < α₁ ∧ 1 ≤ malthusianLIntegral μξ α₁ ∧ malthusianLIntegral μξ α₁ < ⊤ := by
  refine ⟨fun ⟨α, hα, h1⟩ ↦ ⟨α, hα, h1.ge, h1 ▸ ENNReal.one_lt_top⟩, fun ⟨α₁, hα₁, hge1, hfin⟩ ↦ ?_⟩
  let μ₀ : Measure ℝ := μξ.restrict (Set.Ioi 0)
  let bound : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (Real.exp (-α₁ * t))
  have hdom : ∀ α ∈ Set.Ici α₁, ∀ᵐ t ∂μ₀, ENNReal.ofReal (Real.exp (-α * t)) ≤ bound t := by
    intro α hα; rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun t ht ↦ ENNReal.ofReal_le_ofReal
      (Real.exp_le_exp.mpr (by nlinarith [Set.mem_Ici.mp hα, Set.mem_Ioi.mp ht]))
  refine exists_pos_eq_one_of_continuousOn_tendsto_zero hα₁ hge1 (fun β _ ↦ ?_) ?_
  · refine MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun _ ↦ by fun_prop)
      (eventually_nhdsWithin_of_forall fun α hα ↦ hdom α hα) hfin.ne ?_
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun t _ ↦
      ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun α : ℝ ↦ Real.exp (-α * t)))
        |>.continuousAt).tendsto.mono_left nhdsWithin_le_nhds
  · rw [show (0 : ℝ≥0∞) = ∫⁻ _, (0 : ℝ≥0∞) ∂μ₀ from lintegral_zero.symm]
    refine MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun _ ↦ by fun_prop)
      ((eventually_ge_atTop α₁).mono fun α hα ↦ hdom α hα) hfin.ne ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; refine ae_of_all _ fun t ht ↦ ?_
    have hlin : Filter.Tendsto (fun α : ℝ ↦ -α * t) Filter.atTop Filter.atBot := by
      simpa only [Function.comp_def, id_eq, neg_mul] using Filter.tendsto_neg_atTop_atBot.comp
        (Filter.Tendsto.atTop_mul_const (Set.mem_Ioi.mp ht) Filter.tendsto_id)
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp hlin)

private theorem tendsto_exp_neg_inv_nat_mul (t : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1)⁻¹ * t))))
      Filter.atTop (nhds 1) := by
  have h0 : Filter.Tendsto (fun n : ℕ ↦ -(((n : ℝ) + 1)⁻¹ * t)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_inv_atTop_zero.comp
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const t).neg
  simpa only [Function.comp_def, Real.exp_zero, ENNReal.ofReal_one] using
    ENNReal.tendsto_ofReal ((Real.continuous_exp.tendsto 0).comp h0)

/-- Sharp repaired equivalence `HasMalthusianParam μξ ↔ 1 < μξ (0, ∞)` when finite on `(0, ∞)`. -/
theorem hasMalthusianParam_iff_one_lt_measure_Ioi {μξ : Measure ℝ}
    (hfin : ∀ α : ℝ, 0 < α → malthusianLIntegral μξ α < ⊤) :
    HasMalthusianParam μξ ↔ 1 < μξ (Set.Ioi 0) := by
  refine ⟨one_lt_measure_Ioi_of_hasMalthusianParam, fun hgt ↦ ?_⟩
  rw [hasMalthusianParam_iff_exists_ge_one_lt_top]
  let f : ℕ → ℝ → ℝ≥0∞ := fun n t ↦ ENNReal.ofReal (Real.exp (-(((n : ℝ) + 1)⁻¹) * t))
  have hf_mono : ∀ᵐ t ∂μξ.restrict (Set.Ioi 0), Monotone fun n ↦ f n t := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    refine ae_of_all _ fun t ht m n hmn ↦ ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
    have hinv : ((n : ℝ) + 1)⁻¹ ≤ ((m : ℝ) + 1)⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hmn 1)
    nlinarith [Set.mem_Ioi.mp ht]
  have hf_lim : ∀ᵐ t ∂μξ.restrict (Set.Ioi 0),
      Filter.Tendsto (fun n ↦ f n t) Filter.atTop (nhds 1) := by
    rw [ae_restrict_iff' measurableSet_Ioi]
    exact ae_of_all _ fun t _ ↦ by simpa [f, neg_mul] using tendsto_exp_neg_inv_nat_mul t
  have htend := MeasureTheory.lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (by fun_prop : Measurable (f n)).aemeasurable) hf_mono hf_lim
  simp only [lintegral_one, Measure.restrict_apply_univ] at htend
  obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds hgt)).exists
  exact ⟨((n : ℝ) + 1)⁻¹, by positivity, hn.le, hfin _ (by positivity)⟩

/-- Antitonicity of `malthusianMeanLIntegral m` on `(0, ∞)` for monotone `m`. -/
theorem antitoneOn_malthusianMeanLIntegral {m : ℝ → ℝ≥0∞} (hm : Monotone m) :
    AntitoneOn (malthusianMeanLIntegral m) (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hle
  rw [malthusianMeanLIntegral_eq_expMeasure_one hm.measurable hα₁,
    malthusianMeanLIntegral_eq_expMeasure_one hm.measurable hα₂]
  exact lintegral_mono_ae ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hy ↦
    hm (mul_le_mul_of_nonneg_right (inv_anti₀ hα₁ hle) hy.le))

/-- If a monotone cumulative mean `m` reaches `⊤` at `t₀`, `malthusianMeanLIntegral m α = ⊤`. -/
theorem malthusianMeanLIntegral_eq_top_of_eq_top {m : ℝ → ℝ≥0∞} (hm : Monotone m) {t₀ : ℝ}
    (ht₀ : m t₀ = ⊤) {α : ℝ} (hα : 0 < α) : malthusianMeanLIntegral m α = ⊤ := by
  let T : ℝ := max t₀ 0
  have hpos : 0 < expMeasure α (Set.Ioi T) := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure hα T, ite_eq_left (le_max_right t₀ 0)]
    exact ENNReal.ofReal_pos.mpr (Real.exp_pos _)
  refine top_unique ((ENNReal.top_mul hpos.ne').symm.trans_le ?_); rw [← setLIntegral_const]
  exact (setLIntegral_mono hm.measurable fun x hx ↦
    ht₀ ▸ hm ((le_max_left t₀ 0).trans (Set.mem_Ioi.mp hx).le)).trans
    (setLIntegral_le_lintegral _ _)

/-- Unconditional forward direction: if `m → 0` at `0⁺` and `HasMalthusianMeanParam m`, then
`1 < ⨆ t > 0, m t`. -/
theorem one_lt_iSup_of_hasMalthusianMeanParam {m : ℝ → ℝ≥0∞} (hm : Monotone m)
    (hm0 : Filter.Tendsto m (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (h : HasMalthusianMeanParam m) : 1 < ⨆ t > (0 : ℝ), m t := by
  obtain ⟨α, hα, h1⟩ := h; by_contra! hle
  have : IsProbabilityMeasure (expMeasure α) := isProbabilityMeasure_expMeasure hα
  have hseq : Filter.Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) Filter.atTop
      (nhdsWithin 0 (Set.Ioi 0)) := tendsto_nhdsWithin_iff.mpr
    ⟨tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
      Eventually.of_forall fun _ ↦ Set.mem_Ioi.mpr (by positivity)⟩
  obtain ⟨n, hn⟩ := ((hm0.comp hseq).eventually (gt_mem_nhds zero_lt_one)).exists
  set δ : ℝ := ((n : ℝ) + 1)⁻¹; have hδ : 0 < δ := by positivity
  let P : Measure ℝ := expMeasure α
  have hP_sum : P (Set.Ioc 0 δ) + P (Set.Ioi δ) = 1 := by
    rw [← measure_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi,
      Set.Ioc_union_Ioi_eq_Ioi hδ.le, TauCeti.Probability.measure_Ioi_expMeasure hα 0,
      ite_eq_left le_rfl, mul_zero, neg_zero, Real.exp_zero, ENNReal.ofReal_one]
  have hP_B : P (Set.Ioi δ) < 1 := by
    rw [TauCeti.Probability.measure_Ioi_expMeasure hα δ, ite_eq_left hδ.le]
    exact ENNReal.ofReal_lt_one.mpr (Real.exp_lt_one_iff.mpr (by nlinarith))
  have hIoc_ne : P (Set.Ioc 0 δ) ≠ 0 := fun h0 ↦ by
    rw [h0, zero_add] at hP_sum; exact hP_B.ne hP_sum
  have hm1 : Measurable fun x ↦ (1 : ℝ≥0∞) - m x := measurable_const.sub hm.measurable
  have hsub_ne : (∫⁻ x, (1 - m x) ∂P) ≠ 0 := by
    rw [ne_eq, lintegral_eq_zero_iff hm1]; intro hae
    exact hIoc_ne (measure_mono_null
      (fun _ hx ↦ (tsub_pos_iff_lt.mpr ((hm hx.2).trans_lt hn)).ne') (ae_iff.mp hae))
  have hadd : malthusianMeanLIntegral m α + ∫⁻ x, (1 - m x) ∂P = 1 := by
    rw [malthusianMeanLIntegral_apply, ← lintegral_add_left hm.measurable]
    refine (lintegral_congr_ae (g := fun _ ↦ (1 : ℝ≥0∞)) ?_).trans (by simp)
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure α] with x hx
    exact add_tsub_cancel_of_le ((le_iSup₂_of_le x hx le_rfl).trans hle)
  exact lt_irrefl (1 : ℝ≥0∞)
    ((ENNReal.lt_add_right ENNReal.one_ne_top hsub_ne).trans_eq (h1.symm ▸ hadd))

private theorem hasMalthusianMeanParam_iff_exists_ge_one_lt_top {m : ℝ → ℝ≥0∞} (hm : Monotone m)
    (hm0 : Filter.Tendsto m (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) :
    HasMalthusianMeanParam m ↔
      ∃ α₁ : ℝ, 0 < α₁ ∧ 1 ≤ malthusianMeanLIntegral m α₁ ∧ malthusianMeanLIntegral m α₁ < ⊤ := by
  refine ⟨fun ⟨α, hα, h1⟩ ↦ ⟨α, hα, h1.ge, h1 ▸ ENNReal.one_lt_top⟩, fun ⟨α₁, hα₁, hge1, hfin⟩ ↦ ?_⟩
  let P₁ : Measure ℝ := expMeasure 1
  let bound : ℝ → ℝ≥0∞ := fun y ↦ (Set.Ioi 0).indicator (fun z ↦ m (α₁⁻¹ * z)) y
  have hbound_fin : (∫⁻ y, bound y ∂P₁) ≠ ⊤ := by
    have heq : (∫⁻ y, bound y ∂P₁) = malthusianMeanLIntegral m α₁ := by
      rw [malthusianMeanLIntegral_eq_expMeasure_one hm.measurable hα₁]
      exact lintegral_congr_ae ((TauCeti.Probability.ae_pos_expMeasure 1).mono fun _ hy ↦
        Set.indicator_of_mem (Set.mem_Ioi.mpr hy) _)
    exact (heq.trans_lt hfin).ne
  have hdom : ∀ α ∈ Set.Ici α₁, ∀ᵐ y ∂P₁, m (α⁻¹ * y) ≤ bound y := fun α hα ↦ by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
    dsimp only [bound]; rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hy)]
    exact hm (mul_le_mul_of_nonneg_right (inv_anti₀ hα₁ (Set.mem_Ici.mp hα)) hy.le)
  refine exists_pos_eq_one_of_continuousOn_tendsto_zero hα₁ hge1 (fun β hβ ↦ ?_) ?_
  · have hβ_pos : 0 < β := hα₁.trans_le (Set.mem_Ici.mp hβ)
    rw [ContinuousWithinAt, malthusianMeanLIntegral_eq_expMeasure_one hm.measurable hβ_pos]
    refine Filter.Tendsto.congr' (eventually_nhdsWithin_of_forall fun α hα ↦
      (malthusianMeanLIntegral_eq_expMeasure_one hm.measurable
        (hα₁.trans_le (Set.mem_Ici.mp hα))).symm) ?_
    have hD_null : P₁ ((fun x : ℝ ↦ β * x) '' {x : ℝ | ¬ ContinuousAt m x}) = 0 :=
      (hm.countable_not_continuousAt.image _).measure_zero P₁
    refine MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence bound
      (eventually_nhdsWithin_of_forall fun _ _ ↦ hm.measurable.comp (by fun_prop))
      (eventually_nhdsWithin_of_forall fun α hα ↦ hdom α hα) hbound_fin ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1,
      compl_mem_ae_iff.mpr hD_null] with y _ hyD
    have hcont_m : ContinuousAt m (β⁻¹ * y) := by
      by_contra hnc; exact hyD ⟨β⁻¹ * y, hnc, by field_simp [hβ_pos.ne']⟩
    exact (ContinuousAt.comp (g := m) (f := fun α : ℝ ↦ α⁻¹ * y) hcont_m
      ((continuousAt_inv₀ hβ_pos.ne').mul continuousAt_const)).tendsto.mono_left nhdsWithin_le_nhds
  · refine Filter.Tendsto.congr' ((eventually_ge_atTop α₁).mono fun α hα ↦
      (malthusianMeanLIntegral_eq_expMeasure_one hm.measurable (hα₁.trans_le hα)).symm) ?_
    rw [show (0 : ℝ≥0∞) = ∫⁻ _, (0 : ℝ≥0∞) ∂P₁ from lintegral_zero.symm]
    refine MeasureTheory.tendsto_lintegral_filter_of_dominated_convergence bound
      (Eventually.of_forall fun _ ↦ hm.measurable.comp (by fun_prop))
      ((eventually_ge_atTop α₁).mono fun α hα ↦ hdom α hα) hbound_fin ?_
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure 1] with y hy
    exact hm0.comp (tendsto_nhdsWithin_iff.mpr ⟨by simpa using tendsto_inv_atTop_zero.mul_const y,
      (eventually_gt_atTop (0 : ℝ)).mono fun α hα ↦ mul_pos (inv_pos.mpr hα) hy⟩)

/-- Sharp repaired equivalence `HasMalthusianMeanParam m ↔ 1 < ⨆ t > 0, m t` when finite for all
`α > 0`. -/
theorem hasMalthusianMeanParam_iff_one_lt_iSup {m : ℝ → ℝ≥0∞} (hm : Monotone m)
    (hm0 : Filter.Tendsto m (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hfin : ∀ α : ℝ, 0 < α → malthusianMeanLIntegral m α < ⊤) :
    HasMalthusianMeanParam m ↔ 1 < ⨆ t > (0 : ℝ), m t := by
  refine ⟨one_lt_iSup_of_hasMalthusianMeanParam hm hm0, fun hgt ↦ ?_⟩
  rw [hasMalthusianMeanParam_iff_exists_ge_one_lt_top hm hm0]; rw [lt_iSup_iff] at hgt
  obtain ⟨t₀, ht₀⟩ := hgt; rw [lt_iSup_iff] at ht₀; obtain ⟨ht₀_pos, ht₀_gt⟩ := ht₀
  have htend := ENNReal.Tendsto.const_mul (tendsto_exp_neg_inv_nat_mul t₀)
    (a := m t₀) (Or.inl one_ne_zero)
  rw [mul_one] at htend; obtain ⟨n, hn⟩ := (htend.eventually (lt_mem_nhds ht₀_gt)).exists
  set α₁ : ℝ := ((n : ℝ) + 1)⁻¹; have hα₁ : 0 < α₁ := by positivity
  refine ⟨α₁, hα₁, hn.le.trans ?_, hfin α₁ hα₁⟩
  rw [show ENNReal.ofReal (Real.exp (-(α₁ * t₀))) = expMeasure α₁ (Set.Ioi t₀) by
    rw [TauCeti.Probability.measure_Ioi_expMeasure hα₁ t₀, ite_eq_left ht₀_pos.le],
    ← setLIntegral_const]
  exact (setLIntegral_mono hm.measurable fun _ hx ↦ hm (Set.mem_Ioi.mp hx).le).trans
    (setLIntegral_le_lintegral _ _)

/-! ## Section 2: Inhomogeneous Yule Mean ODE and Standard CTBP Supercriticality -/

/-- Closed-form solution `(b / a) * (exp(a * η * ∫_0^t h(s) ds) - 1)` of the Yule mean ODE. -/
noncomputable def yuleMeanSolution (a b η : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  (b / a) * (Real.exp (a * η * ∫ s in (0 : ℝ)..t, h s) - 1)
@[simp, grind =] theorem yuleMeanSolution_apply (a b η : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    yuleMeanSolution a b η h t = (b / a) * (Real.exp (a * η * ∫ s in (0 : ℝ)..t, h s) - 1) := by
  rfl

/-- Initial value `yuleMeanSolution a b η h 0 = 0`. -/
theorem yuleMeanSolution_zero (a b η : ℝ) (h : ℝ → ℝ) :
    yuleMeanSolution a b η h 0 = 0 := by simp [yuleMeanSolution_apply]

/-- For `t ≥ 0`, `yuleMeanSolution` is expressed directly in terms of `cumAging h t`. -/
theorem yuleMeanSolution_eq_of_nonneg (a b η : ℝ) (h : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    yuleMeanSolution a b η h t = (b / a) * (Real.exp (a * η * cumAging h t) - 1) := by
  rw [yuleMeanSolution_apply, intervalIntegral.integral_of_le ht, cumAging_apply]

/-- `yuleMeanSolution a b η h` solves `y'(t) = η h(t) (a y(t) + b)` for continuous `h`, `a ≠ 0`. -/
theorem hasDerivAt_yuleMeanSolution {a : ℝ} (ha : a ≠ 0) (b η : ℝ) {h : ℝ → ℝ} (hh : Continuous h)
    (t : ℝ) :
    HasDerivAt (yuleMeanSolution a b η h) (η * h t * (a * yuleMeanSolution a b η h t + b)) t := by
  have hI := intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 t)
    hh.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
  refine (((hI.const_mul (a * η)).exp.sub_const 1).const_mul (b / a)).congr_deriv ?_
  rw [yuleMeanSolution_apply]; field_simp [ha]; ring

/-- Initial derivative `y'(0) = η h(0) b` of `yuleMeanSolution` for continuous `h` and `a ≠ 0`. -/
theorem hasDerivAt_yuleMeanSolution_zero {a : ℝ} (ha : a ≠ 0) (b η : ℝ) {h : ℝ → ℝ}
    (hh : Continuous h) : HasDerivAt (yuleMeanSolution a b η h) (η * h 0 * b) 0 := by
  simpa [yuleMeanSolution_zero] using hasDerivAt_yuleMeanSolution ha b η hh 0

/-- Uniqueness of solutions `z` to `z'(t) = η h(t) (a z(t) + b)` with `z 0 = 0` (`a ≠ 0`). -/
theorem eq_yuleMeanSolution_of_hasDerivAt {a : ℝ} (ha : a ≠ 0) (b η : ℝ) {h : ℝ → ℝ}
    (hh : Continuous h) {z : ℝ → ℝ} (hz0 : z 0 = 0)
    (hz : ∀ t : ℝ, HasDerivAt z (η * h t * (a * z t + b)) t) : z = yuleMeanSolution a b η h := by
  let F : ℝ → ℝ := fun t ↦ (z t + b / a) * Real.exp (-(a * η * ∫ s in (0 : ℝ)..t, h s))
  have hF_deriv : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦ by
    have hI := intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable 0 t)
      hh.measurable.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt
    exact (((hz t).add_const (b / a)).mul ((hI.const_mul (a * η)).neg.exp)).congr_deriv
      (by field_simp [ha]; ring)
  ext t; have hFt : F t = b / a := by
    simpa [F, hz0] using is_const_of_deriv_eq_zero (fun u ↦ (hF_deriv u).differentiableAt)
      (fun u ↦ (hF_deriv u).deriv) t 0
  have hmul := congrArg (· * Real.exp (a * η * ∫ s in (0 : ℝ)..t, h s)) hFt
  dsimp only [F] at hmul
  rw [mul_assoc, Real.exp_neg, inv_mul_cancel₀ (Real.exp_ne_zero _), mul_one] at hmul
  rw [yuleMeanSolution_apply]; linarith

namespace MechanismCombination

/-- Affine preferential attachment coefficients `(a, b)` (`(0, 1)` when PA is switched off). -/
def paParams : {s : MechanismCombination} → MechanismLaw s → AffineAttachment
  | .U, _ | .Fpl, _ | .Fexp, _ | .FplA, _ | .FexpA, _ | .A, _ => ⟨0, 1⟩
  | .P, pa => pa
  | .FunifP, (pa, _) | .AP, (pa, _) => pa
  | .FexpAP, (pa, _, _) => pa
@[simp, grind =] theorem paParams_U (p : MechanismLaw .U) : paParams p = ⟨0, 1⟩ := by rfl
@[simp, grind =] theorem paParams_P (p : MechanismLaw .P) : paParams p = p := by rfl
@[simp, grind =] theorem paParams_Fpl (p : MechanismLaw .Fpl) : paParams p = ⟨0, 1⟩ := by rfl
@[simp, grind =] theorem paParams_Fexp (p : MechanismLaw .Fexp) : paParams p = ⟨0, 1⟩ := by rfl
@[simp, grind =] theorem paParams_FplA (p : MechanismLaw .FplA) : paParams p = ⟨0, 1⟩ := by rfl
@[simp, grind =] theorem paParams_FexpA (p : MechanismLaw .FexpA) : paParams p = ⟨0, 1⟩ := by rfl
@[simp, grind =] theorem paParams_FunifP (p : MechanismLaw .FunifP) : paParams p = p.1 := by
  rcases p; rfl
@[simp, grind =] theorem paParams_AP (p : MechanismLaw .AP) : paParams p = p.1 := by rcases p; rfl
@[simp, grind =] theorem paParams_FexpAP (p : MechanismLaw .FexpAP) : paParams p = p.1 := by
  rcases p with ⟨_, _, _⟩; rfl
@[simp, grind =] theorem paParams_A (p : MechanismLaw .A) : paParams p = ⟨0, 1⟩ := by rfl

/-- Compatibility between `MechanismCombination.paFn` and `MechanismCombination.paParams`. -/
theorem paFn_eq_paRate_paParams {s : MechanismCombination} (p : MechanismLaw s) :
    s.paFn p = paRate (s.paParams p).a (s.paParams p).b := by
  cases s with
  | U | P | Fpl | Fexp | FplA | FexpA | A => rfl
  | FunifP | AP => rcases p; rfl
  | FexpAP => rcases p with ⟨_, _, _⟩; rfl

/-- Without preferential attachment, `paParams` equals `(0, 1)`. -/
theorem paParams_of_not_hasPA {s : MechanismCombination} (hs : ¬ s.hasPA) (p : MechanismLaw s) :
    s.paParams p = ⟨0, 1⟩ := by cases s <;> simp_all

end MechanismCombination

section MechanismLawHelpers
open MechanismCombination
private theorem agingFn_U (p : MechanismLaw .U) : agingFn p = (Ici 0).indicator fun _ ↦ 1 := rfl
private theorem agingFn_P (p : MechanismLaw .P) : agingFn p = (Ici 0).indicator fun _ ↦ 1 := rfl
private theorem agingFn_Fpl (p : MechanismLaw .Fpl) : agingFn p = (Ici 0).indicator fun _ ↦ 1 := rfl
private theorem agingFn_Fexp (p : MechanismLaw .Fexp) :
    agingFn p = (Ici 0).indicator fun _ ↦ 1 := rfl
private theorem agingFn_FplA (p : MechanismLaw .FplA) :
    agingFn p = logNormalAgingDensity p.2.μ p.2.σ := by rcases p; rfl
private theorem agingFn_FexpA (p : MechanismLaw .FexpA) :
    agingFn p = logNormalAgingDensity p.2.μ p.2.σ := by rcases p; rfl
private theorem agingFn_AP (p : MechanismLaw .AP) :
    agingFn p = logNormalAgingDensity p.2.μ p.2.σ := by rcases p; rfl
private theorem agingFn_FexpAP (p : MechanismLaw .FexpAP) :
    agingFn p = logNormalAgingDensity p.2.2.μ p.2.2.σ := by rcases p with ⟨_, _, _⟩; rfl
private theorem agingFn_A (p : MechanismLaw .A) : agingFn p = logNormalAgingDensity p.μ p.σ := rfl
private theorem fitnessMeasure_U (p : MechanismLaw .U) : fitnessMeasure p = .dirac 1 := rfl
private theorem fitnessMeasure_P (p : MechanismLaw .P) : fitnessMeasure p = .dirac 1 := rfl
private theorem fitnessMeasure_Fpl (p : MechanismLaw .Fpl) :
    fitnessMeasure p = paretoFitnessMeasure p.xMin p.τ := rfl
private theorem fitnessMeasure_Fexp (p : MechanismLaw .Fexp) :
    fitnessMeasure p = expMeasure p.lam := rfl
private theorem fitnessMeasure_FplA (p : MechanismLaw .FplA) :
    fitnessMeasure p = paretoFitnessMeasure p.1.xMin p.1.τ := by rcases p; rfl
private theorem fitnessMeasure_FexpA (p : MechanismLaw .FexpA) :
    fitnessMeasure p = expMeasure p.1.lam := by rcases p; rfl
private theorem fitnessMeasure_AP (p : MechanismLaw .AP) : fitnessMeasure p = .dirac 1 := rfl
private theorem fitnessMeasure_FexpAP (p : MechanismLaw .FexpAP) :
    fitnessMeasure p = expMeasure p.2.1.lam := by rcases p with ⟨_, _, _⟩; rfl
private theorem fitnessMeasure_A (p : MechanismLaw .A) : fitnessMeasure p = .dirac 1 := rfl
end MechanismLawHelpers

/-- Conditional mean offspring at age `t` under fitness `η`, aging `h`, and PA `(a, b)`. -/
noncomputable def condMeanOffspring (a b η : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t ≤ 0 ∨ b ≤ 0 ∨ η ≤ 0 then 0 else if a = 0 then b * η * cumAging h t
  else (b / a) * (Real.exp (a * η * cumAging h t) - 1)
theorem condMeanOffspring_def (a b η : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    condMeanOffspring a b η h t =
      if t ≤ 0 ∨ b ≤ 0 ∨ η ≤ 0 then 0 else if a = 0 then b * η * cumAging h t
      else (b / a) * (Real.exp (a * η * cumAging h t) - 1) := by rfl
@[simp, grind =] theorem condMeanOffspring_of_nonpos_time (a b η : ℝ) (h : ℝ → ℝ) {t : ℝ}
    (ht : t ≤ 0) : condMeanOffspring a b η h t = 0 := ite_eq_left (Or.inl ht)
@[simp, grind =] theorem condMeanOffspring_of_nonpos_b (a : ℝ) {b : ℝ} (hb : b ≤ 0) (η : ℝ)
    (h : ℝ → ℝ) (t : ℝ) : condMeanOffspring a b η h t = 0 := ite_eq_left (Or.inr (Or.inl hb))
@[simp, grind =] theorem condMeanOffspring_of_nonpos_eta (a b : ℝ) {η : ℝ} (hη : η ≤ 0)
    (h : ℝ → ℝ) (t : ℝ) : condMeanOffspring a b η h t = 0 := ite_eq_left (Or.inr (Or.inr hη))

/-- Poisson branch (`a = 0`) of `condMeanOffspring` for positive `b`, `η`, and `t`. -/
theorem condMeanOffspring_zero_a {b η : ℝ} (hb : 0 < b) (hη : 0 < η) (h : ℝ → ℝ) {t : ℝ}
    (ht : 0 < t) : condMeanOffspring 0 b η h t = b * η * cumAging h t := by
  have hcond : ¬ (t ≤ 0 ∨ b ≤ 0 ∨ η ≤ 0) := by push Not; exact ⟨ht, hb, hη⟩
  rw [condMeanOffspring_def, ite_eq_right hcond, ite_eq_left rfl]

/-- Yule branch (`a ≠ 0`) of `condMeanOffspring` for positive `b`, `η`, and `t`. -/
theorem condMeanOffspring_ne_zero_a {a b η : ℝ} (ha : a ≠ 0) (hb : 0 < b) (hη : 0 < η)
    (h : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    condMeanOffspring a b η h t = (b / a) * (Real.exp (a * η * cumAging h t) - 1) := by
  have hcond : ¬ (t ≤ 0 ∨ b ≤ 0 ∨ η ≤ 0) := by push Not; exact ⟨ht, hb, hη⟩
  rw [condMeanOffspring_def, ite_eq_right hcond, ite_eq_right ha]

/-- Bridge between `condMeanOffspring` (`a ≠ 0`) and `yuleMeanSolution` for `t > 0`. -/
theorem condMeanOffspring_eq_yuleMeanSolution {a b η : ℝ} (ha : a ≠ 0) (hb : 0 < b) (hη : 0 < η)
    (h : ℝ → ℝ) {t : ℝ} (ht : 0 < t) :
    condMeanOffspring a b η h t = yuleMeanSolution a b η h t := by
  rw [condMeanOffspring_ne_zero_a ha hb hη h ht, yuleMeanSolution_eq_of_nonneg a b η h ht.le]

private theorem measurable_eta_condMeanOffspring (a b : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    Measurable fun η : ℝ ↦ condMeanOffspring a b η h t := by
  rcases le_or_gt t 0 with ht | ht
  · simp_rw [condMeanOffspring_of_nonpos_time a b _ h ht]; exact measurable_const
  · rcases le_or_gt b 0 with hb | hb
    · simp_rw [condMeanOffspring_of_nonpos_b a hb _ h t]; exact measurable_const
    · have hfn : (fun η : ℝ ↦ condMeanOffspring a b η h t) =
          fun η : ℝ ↦ if η ≤ 0 then 0 else if a = 0 then b * η * cumAging h t
            else (b / a) * (Real.exp (a * η * cumAging h t) - 1) := by
        ext η; rcases le_or_gt η 0 with hη | hη
        · rw [condMeanOffspring_of_nonpos_eta a b hη h t, ite_eq_left hη]
        · rw [ite_eq_right (not_le.mpr hη)]; rcases eq_or_ne a 0 with rfl | ha
          · rw [condMeanOffspring_zero_a hb hη h ht, ite_eq_left rfl]
          · rw [condMeanOffspring_ne_zero_a ha hb hη h ht, ite_eq_right ha]
      rw [hfn]; refine Measurable.ite measurableSet_Iic measurable_const ?_
      by_cases ha : a = 0 <;> [simp_rw [ite_eq_left ha]; simp_rw [ite_eq_right ha]] <;> fun_prop

/-- Unconditional cumulative mean offspring `E[ξ(t)]` at age `t` in the standard CTBP. -/
noncomputable def meanOffspringAt {s : MechanismCombination} (p : MechanismLaw s) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ η in Set.Ioi 0, ENNReal.ofReal (condMeanOffspring (s.paParams p).a (s.paParams p).b
    η (s.agingFn p) t) ∂s.fitnessMeasure p
theorem meanOffspringAt_def {s : MechanismCombination} (p : MechanismLaw s) (t : ℝ) :
    meanOffspringAt p t = ∫⁻ η in Set.Ioi 0, ENNReal.ofReal (condMeanOffspring (s.paParams p).a
      (s.paParams p).b η (s.agingFn p) t) ∂s.fitnessMeasure p := by rfl
@[simp, grind =] theorem meanOffspringAt_of_nonpos {s : MechanismCombination} (p : MechanismLaw s)
    {t : ℝ} (ht : t ≤ 0) : meanOffspringAt p t = 0 := by
  simp [meanOffspringAt_def, condMeanOffspring_of_nonpos_time _ _ _ _ ht]

/-- Total expected lifetime offspring `E[ξ(∞)] = ⨆ t > 0, E[ξ(t)]` in the standard CTBP. -/
noncomputable def totalMeanOffspring {s : MechanismCombination} (p : MechanismLaw s) : ℝ≥0∞ :=
  ⨆ t > (0 : ℝ), meanOffspringAt p t
theorem totalMeanOffspring_def {s : MechanismCombination} (p : MechanismLaw s) :
    totalMeanOffspring p = ⨆ t > (0 : ℝ), meanOffspringAt p t := by rfl

/-- Total expected lifetime offspring `E[ξ(∞)]` for an active `GrowthClass` and its law. -/
noncomputable def GrowthClass.totalMeanOffspring {m : GrowthClass} (p : ClassLaw m) : ℝ≥0∞ :=
  Papers.arxiv_2404_00793.totalMeanOffspring p
@[simp, grind =] theorem GrowthClass.totalMeanOffspring_apply {m : GrowthClass} (p : ClassLaw m) :
    m.totalMeanOffspring p = Papers.arxiv_2404_00793.totalMeanOffspring p := by rfl

private theorem monotone_cumAging_logNormal_any (μ σ : ℝ) :
    Monotone (cumAging (logNormalAgingDensity μ σ)) := by
  rcases eq_or_ne σ 0 with rfl | hσ
  · intro _ _ _; have h0 : logNormalAgingDensity μ 0 = 0 := by
      ext u; rcases le_or_gt u 0 with hu | hu
      · exact logNormalAgingDensity_of_nonpos hu μ 0
      · rw [logNormalAgingDensity_of_pos hu le_rfl μ]; simp
    simp [h0, cumAging_apply]
  · have hpos : 0 < |σ| := abs_pos.mpr hσ
    have heq : logNormalAgingDensity μ σ = logNormalAgingDensity μ |σ| := by
      ext u; simp only [logNormalAgingDensity_def, sq_abs]
    rw [heq, funext (cumAging_logNormal_eq_cdf hpos μ)]; exact ProbabilityTheory.monotone_cdf _

private theorem cumAging_logNormal_lt_one {σ : ℝ} (hσ : 0 < σ) (μ t : ℝ) :
    cumAging (logNormalAgingDensity μ σ) t < 1 := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg _⟩
  have hv : v ≠ 0 := fun hv0 ↦ hσ.ne' (sq_eq_zero_iff.mp (congrArg NNReal.toReal hv0))
  rw [cumAging_logNormal_eq_cdf hσ μ t]
  exact TauCeti.Probability.cdf_logNormalMeasure_lt_one μ hv t

private theorem monotone_cumAging_agingFn :
    ∀ {s : MechanismCombination} (p : MechanismLaw s), Monotone (cumAging (s.agingFn p))
  | .U, _ | .P, _ | .Fpl, _ | .Fexp, _ | .FunifP, _ => fun _ _ h ↦ by
      dsimp [MechanismCombination.agingFn]; rw [cumAging_noAging, cumAging_noAging]; gcongr
  | .FplA, (_, _) | .FexpA, (_, _) | .AP, (_, _) | .A, _ => monotone_cumAging_logNormal_any _ _
  | .FexpAP, (_, _, _) => monotone_cumAging_logNormal_any _ _

/-- Monotonicity of `meanOffspringAt p` whenever `(s.paParams p).a ≥ 0`. -/
theorem monotone_meanOffspringAt {s : MechanismCombination} (p : MechanismLaw s)
    (ha : 0 ≤ (s.paParams p).a) : Monotone (meanOffspringAt p) := by
  intro t₁ t₂ hle; rcases le_or_gt t₁ 0 with ht₁ | ht₁
  · rw [meanOffspringAt_of_nonpos p ht₁]; exact bot_le
  · have ht₂ : 0 < t₂ := ht₁.trans_le hle
    refine setLIntegral_mono
      (ENNReal.measurable_ofReal.comp (measurable_eta_condMeanOffspring _ _ _ _)) fun η hη ↦
      ENNReal.ofReal_le_ofReal ?_
    have hη_pos : 0 < η := Set.mem_Ioi.mp hη
    rcases le_or_gt (s.paParams p).b 0 with hb | hb
    · simp [condMeanOffspring_of_nonpos_b _ hb]
    · have hH := monotone_cumAging_agingFn p hle
      rcases eq_or_lt_of_le ha with ha0 | ha_pos
      · rw [← ha0, condMeanOffspring_zero_a hb hη_pos _ ht₁,
          condMeanOffspring_zero_a hb hη_pos _ ht₂]
        exact mul_le_mul_of_nonneg_left hH (by positivity)
      · rw [condMeanOffspring_ne_zero_a ha_pos.ne' hb hη_pos _ ht₁,
          condMeanOffspring_ne_zero_a ha_pos.ne' hb hη_pos _ ht₂]
        exact mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr
          (mul_le_mul_of_nonneg_left hH (by positivity))) 1) (by positivity)

private theorem biSup_gt_zero_eq_of_monotone_tendsto {g : ℝ → ℝ≥0∞} (hg : Monotone g)
    {L : ℝ≥0∞} (hL : Filter.Tendsto g Filter.atTop (nhds L)) : (⨆ t > (0 : ℝ), g t) = L := by
  have hseq_mono : Monotone fun n : ℕ ↦ g ((n : ℝ) + 1) :=
    fun _ _ hmn ↦ hg (by exact_mod_cast Nat.add_le_add_right hmn 1)
  rw [← tendsto_nhds_unique (tendsto_atTop_iSup hseq_mono)
    (hL.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))]
  refine le_antisymm (iSup₂_le fun t _ ↦ ?_)
    (iSup_le fun n ↦ le_iSup₂_of_le ((n : ℝ) + 1) (by positivity) le_rfl)
  obtain ⟨n, hn⟩ := exists_nat_gt t; exact le_iSup_of_le n (hg (by linarith))

private theorem biSup_gt_zero_eq_top_of_linear_lower {g : ℝ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hle : ∀ t : ℝ, 0 < t → ENNReal.ofReal (c * t) ≤ g t) : (⨆ t > (0 : ℝ), g t) = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  let t : ℝ := ((r : ℝ) + 1) / c; have ht : 0 < t := div_pos (by positivity) hc
  exact ENNReal.ofReal_coe_nnreal.symm.trans_le <|
    (ENNReal.ofReal_le_ofReal (by rw [mul_div_cancel₀ _ hc.ne']; linarith)).trans <|
      (hle t ht).trans (le_iSup₂_of_le t ht le_rfl)

private theorem setLIntegral_Ioi_dirac_one (f : ℝ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ η in Set.Ioi (0 : ℝ), f η ∂Measure.dirac 1) = f 1 := by
  rw [← lintegral_indicator measurableSet_Ioi, lintegral_dirac' _ (hf.indicator measurableSet_Ioi),
    Set.indicator_of_mem (Set.mem_Ioi.mpr zero_lt_one)]

private theorem setLIntegral_Ioi_expMeasure (lam : ℝ) (f : ℝ → ℝ≥0∞) :
    (∫⁻ η in Set.Ioi (0 : ℝ), f η ∂expMeasure lam) = ∫⁻ η, f η ∂expMeasure lam := by
  rw [← lintegral_indicator measurableSet_Ioi]
  exact lintegral_congr_ae ((TauCeti.Probability.ae_pos_expMeasure lam).mono fun η hη ↦
    Set.indicator_of_mem (Set.mem_Ioi.mpr hη) _)

private theorem lintegral_id_expMeasure_ennreal {lam : ℝ} (hlam : 0 < lam) :
    (∫⁻ η, ENNReal.ofReal η ∂expMeasure lam) = ENNReal.ofReal lam⁻¹ := by
  have hint : Integrable (fun x : ℝ ↦ x) (expMeasure lam) :=
    (TauCeti.Probability.integrable_pow_expMeasure hlam 1).congr (ae_of_all _ fun x ↦ pow_one x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((TauCeti.Probability.ae_pos_expMeasure lam).mono fun _ hη ↦ hη.le),
    TauCeti.Probability.integral_id_expMeasure hlam]

private theorem lintegral_exp_sub_one_expMeasure {a b lam c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hlam : 0 < lam) (hc : 0 ≤ c) :
    (∫⁻ η, ENNReal.ofReal ((b / a) * (Real.exp (c * η) - 1)) ∂expMeasure lam) =
      if c < lam then ENNReal.ofReal (b * c / (a * (lam - c))) else ⊤ := by
  have : IsProbabilityMeasure (expMeasure lam) := isProbabilityMeasure_expMeasure hlam
  have hnn : 0 ≤ᵐ[expMeasure lam] fun η ↦ (b / a) * (Real.exp (c * η) - 1) :=
    (TauCeti.Probability.ae_pos_expMeasure lam).mono fun _ hη ↦
      mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg hc hη.le)))
  by_cases hlt : c < lam
  · rw [ite_eq_left hlt]
    have hint_exp : Integrable (fun η ↦ Real.exp (c * η)) (expMeasure lam) :=
      (TauCeti.Probability.integrable_exp_mul_expMeasure_iff hlam).mpr hlt
    have hint : Integrable (fun η ↦ (b / a) * (Real.exp (c * η) - 1)) (expMeasure lam) :=
      (hint_exp.sub (integrable_const 1)).const_mul (b / a)
    rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, integral_const_mul,
      integral_sub hint_exp (integrable_const 1)]
    have hmgf : ∫ η, Real.exp (c * η) ∂expMeasure lam = lam / (lam - c) := by
      simpa [ProbabilityTheory.mgf] using TauCeti.Probability.mgf_id_expMeasure hlam hlt
    rw [hmgf, integral_const, probReal_univ, smul_eq_mul, mul_one]
    congr 1; have hsub : lam - c ≠ 0 := sub_ne_zero.mpr hlt.ne'; field_simp [ha.ne', hsub]; ring
  · rw [ite_eq_right hlt]; by_contra hne
    have hi : Integrable (fun η ↦ (b / a) * (Real.exp (c * η) - 1)) (expMeasure lam) :=
      ⟨by fun_prop, (hasFiniteIntegral_iff_ofReal hnn).mpr (lt_top_iff_ne_top.mpr hne)⟩
    have hexp : Integrable (fun η ↦ Real.exp (c * η)) (expMeasure lam) :=
      ((hi.const_mul (a / b)).add (integrable_const 1)).congr
        (ae_of_all _ fun η ↦ by dsimp only [Pi.add_apply]; field_simp [ha.ne', hb.ne']; ring)
    exact hlt ((TauCeti.Probability.integrable_exp_mul_expMeasure_iff hlam).mp hexp)

private theorem totalMeanOffspring_fitness_logNormal {s : MechanismCombination}
    {p : MechanismLaw s} (hpa : s.paParams p = ⟨0, 1⟩) {μ σ : ℝ} (hσ : 0 < σ)
    (hag : s.agingFn p = logNormalAgingDensity μ σ)
    {E : ℝ} (hE_fin : (∫⁻ η in Set.Ioi (0 : ℝ), ENNReal.ofReal η ∂s.fitnessMeasure p) =
      ENNReal.ofReal E) : totalMeanOffspring p = ENNReal.ofReal E := by
  have hm_eq : ∀ t : ℝ, meanOffspringAt p t =
      ENNReal.ofReal (cumAging (logNormalAgingDensity μ σ) t) * ENNReal.ofReal E := fun t ↦ by
    rcases le_or_gt t 0 with ht | ht
    · rw [meanOffspringAt_of_nonpos p ht, cumAging_of_nonpos _ ht, ENNReal.ofReal_zero, zero_mul]
    · rw [meanOffspringAt_def, hpa, hag, ← hE_fin,
        ← lintegral_const_mul (ENNReal.ofReal (cumAging (logNormalAgingDensity μ σ) t))
          (f := fun η ↦ ENNReal.ofReal η) (by fun_prop)]
      have hH_nn : 0 ≤ cumAging (logNormalAgingDensity μ σ) t := by
        rw [cumAging_apply]
        exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ logNormalAgingDensity_nonneg _ _ _
      refine setLIntegral_congr_fun measurableSet_Ioi fun η hη ↦ ?_
      rw [condMeanOffspring_zero_a zero_lt_one (Set.mem_Ioi.mp hη) _ ht, one_mul,
        mul_comm η _, ENNReal.ofReal_mul hH_nn]
  rw [totalMeanOffspring_def, funext hm_eq]
  refine biSup_gt_zero_eq_of_monotone_tendsto
    (fun _ _ h ↦ by gcongr; exact monotone_cumAging_logNormal_any μ σ h) ?_
  have htendH : Filter.Tendsto
      (fun t ↦ ENNReal.ofReal (cumAging (logNormalAgingDensity μ σ) t)) Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, ENNReal.ofReal_one] using
      ENNReal.tendsto_ofReal (tendsto_cumAging_logNormal_atTop hσ μ)
  simpa only [one_mul] using
    ENNReal.Tendsto.mul_const htendH (b := ENNReal.ofReal E) (Or.inr ENNReal.ofReal_ne_top)

/-! ### Derivations for all 10 `MechanismCombination`s -/

/-- Exact cumulative mean offspring `E[ξ(t)] = ENNReal.ofReal t` for uniform attachment `U`. -/
theorem meanOffspringAt_U (p : MechanismLaw .U) (t : ℝ) :
    meanOffspringAt p t = ENNReal.ofReal t := by
  rcases le_or_gt t 0 with ht | ht
  · rw [meanOffspringAt_of_nonpos p ht, ENNReal.ofReal_of_nonpos ht]
  · rw [meanOffspringAt_def, MechanismCombination.paParams_U, agingFn_U, fitnessMeasure_U,
      setLIntegral_Ioi_dirac_one
        (fun η ↦ ENNReal.ofReal (condMeanOffspring 0 1 η (Set.indicator (Set.Ici 0) (fun _ ↦ 1)) t))
        (ENNReal.measurable_ofReal.comp (measurable_eta_condMeanOffspring _ _ _ _)),
      condMeanOffspring_zero_a zero_lt_one zero_lt_one _ ht,
      cumAging_noAging_of_nonneg ht.le, one_mul, one_mul]

/-- Total mean offspring `E[ξ(∞)] = ⊤` for uniform attachment `U`. -/
theorem totalMeanOffspring_U (p : MechanismLaw .U) : totalMeanOffspring (s := .U) p = ⊤ := by
  rw [totalMeanOffspring_def, funext (meanOffspringAt_U p)]
  exact biSup_gt_zero_eq_top_of_linear_lower zero_lt_one fun _ _ ↦ by simp

/-- Uniform attachment `U` is unconditionally supercritical (`1 < E[ξ(∞)]`). -/
theorem one_lt_totalMeanOffspring_U (p : MechanismLaw .U) :
    1 < totalMeanOffspring (s := .U) p := by rw [totalMeanOffspring_U]; exact ENNReal.one_lt_top

/-- The Malthusian parameter of uniform attachment `U` is `α = 1`. -/
theorem isMalthusianMeanParam_U (p : MechanismLaw .U) :
    IsMalthusianMeanParam (meanOffspringAt (s := .U) p) 1 := by
  refine ⟨zero_lt_one, ?_⟩
  rw [malthusianMeanLIntegral_apply, funext (meanOffspringAt_U p),
    lintegral_id_expMeasure_ennreal zero_lt_one, inv_one, ENNReal.ofReal_one]

/-- Exact cumulative mean offspring `E[ξ(t)]` for affine preferential attachment `P` (`0 < a`). -/
theorem meanOffspringAt_P {p : MechanismLaw .P} (ha : 0 < p.a) (t : ℝ) :
    meanOffspringAt (s := .P) p t =
      if 0 < p.b ∧ 0 < t then ENNReal.ofReal ((p.b / p.a) * (Real.exp (p.a * t) - 1)) else 0 := by
  rcases le_or_gt t 0 with ht | ht
  · rw [meanOffspringAt_of_nonpos p ht, ite_eq_right (fun h ↦ not_lt_of_ge ht h.2)]
  · rw [meanOffspringAt_def, MechanismCombination.paParams_P, agingFn_P, fitnessMeasure_P,
      setLIntegral_Ioi_dirac_one
        (fun η ↦ ENNReal.ofReal
          (condMeanOffspring p.a p.b η (Set.indicator (Set.Ici 0) (fun _ ↦ 1)) t))
        (ENNReal.measurable_ofReal.comp (measurable_eta_condMeanOffspring _ _ _ _))]
    rcases le_or_gt p.b 0 with hb | hb
    · rw [condMeanOffspring_of_nonpos_b _ hb, ENNReal.ofReal_zero,
        ite_eq_right (fun h ↦ not_lt_of_ge hb h.1)]
    · rw [ite_eq_left ⟨hb, ht⟩, condMeanOffspring_ne_zero_a ha.ne' hb zero_lt_one _ ht,
        cumAging_noAging_of_nonneg ht.le, mul_one]

/-- Total mean offspring for `P` (`0 < a`): `⊤` if `0 < b` and `0` otherwise. -/
theorem totalMeanOffspring_P {p : MechanismLaw .P} (ha : 0 < p.a) :
    totalMeanOffspring (s := .P) p = if 0 < p.b then ⊤ else 0 := by
  rcases le_or_gt p.b 0 with hb | hb
  · rw [ite_eq_right (not_lt.mpr hb), totalMeanOffspring_def]
    simp [meanOffspringAt_P ha, not_lt.mpr hb]
  · rw [ite_eq_left hb, totalMeanOffspring_def]
    refine biSup_gt_zero_eq_top_of_linear_lower hb fun t ht ↦ ?_
    rw [meanOffspringAt_P ha, ite_eq_left ⟨hb, ht⟩]; refine ENNReal.ofReal_le_ofReal ?_
    have hexp : p.a * t ≤ Real.exp (p.a * t) - 1 := by linarith [Real.add_one_le_exp (p.a * t)]
    calc p.b * t = (p.b / p.a) * (p.a * t) := by field_simp [ha.ne']
      _ ≤ (p.b / p.a) * (Real.exp (p.a * t) - 1) := mul_le_mul_of_nonneg_left hexp (by positivity)

/-- Supercriticality characterization `1 < E[ξ(∞)] ↔ 0 < b` for `P` (`0 < a`). -/
theorem one_lt_totalMeanOffspring_P_iff {p : MechanismLaw .P} (ha : 0 < p.a) :
    1 < totalMeanOffspring (s := .P) p ↔ 0 < p.b := by
  rw [totalMeanOffspring_P ha]; split_ifs with hb <;> simp [hb]

/-- When `0 < a` and `0 < b`, the Malthusian parameter of `P` is `α = a + b`. -/
theorem isMalthusianMeanParam_P {p : MechanismLaw .P} (ha : 0 < p.a) (hb : 0 < p.b) :
    IsMalthusianMeanParam (meanOffspringAt (s := .P) p) (p.a + p.b) := by
  have hα : 0 < p.a + p.b := by linarith
  refine ⟨hα, ?_⟩; rw [malthusianMeanLIntegral_apply]
  have hae : (fun x ↦ meanOffspringAt (s := .P) p x) =ᵐ[expMeasure (p.a + p.b)]
      fun x ↦ ENNReal.ofReal ((p.b / p.a) * (Real.exp (p.a * x) - 1)) := by
    filter_upwards [TauCeti.Probability.ae_pos_expMeasure (p.a + p.b)] with x hx
    rw [meanOffspringAt_P ha, ite_eq_left ⟨hb, hx⟩]
  rw [lintegral_congr_ae hae, lintegral_exp_sub_one_expMeasure ha hb hα ha.le,
    ite_eq_left (by linarith), show p.b * p.a / (p.a * (p.a + p.b - p.a)) = 1 by
      field_simp [ha.ne', hb.ne']; ring, ENNReal.ofReal_one]

/-- Total mean offspring `E[ξ(∞)] = ⊤` for power-law fitness `Fpl` (`0 < xMin`, `1 < τ`). -/
theorem totalMeanOffspring_Fpl {p : MechanismLaw .Fpl} (hx : 0 < p.xMin) (hτ : 1 < p.τ) :
    totalMeanOffspring (s := .Fpl) p = ⊤ := by
  rw [totalMeanOffspring_def]; refine biSup_gt_zero_eq_top_of_linear_lower hx fun t ht ↦ ?_
  have : IsProbabilityMeasure (paretoFitnessMeasure p.xMin p.τ) :=
    isProbabilityMeasure_paretoFitnessMeasure hx hτ
  have hae : ∀ᵐ η ∂paretoFitnessMeasure p.xMin p.τ, p.xMin ≤ η := by
    rw [paretoFitnessMeasure_apply]
    exact TauCeti.Probability.ae_paretoMeasure_mem_Ici p.xMin (p.τ - 1)
  have hle : (fun _ : ℝ ↦ ENNReal.ofReal (p.xMin * t)) ≤ᵐ[paretoFitnessMeasure p.xMin p.τ]
      (Set.Ioi (0 : ℝ)).indicator fun η ↦
        ENNReal.ofReal (condMeanOffspring 0 1 η (Set.indicator (Set.Ici 0) (fun _ ↦ 1)) t) := by
    filter_upwards [hae] with η hη; have hη_pos : 0 < η := hx.trans_le hη
    rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hη_pos),
      condMeanOffspring_zero_a zero_lt_one hη_pos _ ht, cumAging_noAging_of_nonneg ht.le, one_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hη ht.le)
  rw [show ENNReal.ofReal (p.xMin * t) =
      ∫⁻ _, ENNReal.ofReal (p.xMin * t) ∂paretoFitnessMeasure p.xMin p.τ by
    rw [lintegral_const, measure_univ, mul_one],
    meanOffspringAt_def, MechanismCombination.paParams_Fpl, agingFn_Fpl, fitnessMeasure_Fpl,
    ← lintegral_indicator measurableSet_Ioi]
  exact lintegral_mono_ae hle

/-- Power-law fitness `Fpl` is supercritical (`1 < E[ξ(∞)]`) whenever `0 < xMin` and `1 < τ`. -/
theorem one_lt_totalMeanOffspring_Fpl {p : MechanismLaw .Fpl} (hx : 0 < p.xMin) (hτ : 1 < p.τ) :
    1 < totalMeanOffspring (s := .Fpl) p := totalMeanOffspring_Fpl hx hτ ▸ ENNReal.one_lt_top

/-- Exact cumulative mean offspring `E[ξ(t)] = ENNReal.ofReal (t / λ)` for `Fexp` (`0 < λ`). -/
theorem meanOffspringAt_Fexp {p : MechanismLaw .Fexp} (hlam : 0 < p.lam) (t : ℝ) :
    meanOffspringAt (s := .Fexp) p t = ENNReal.ofReal (t / p.lam) := by
  rcases le_or_gt t 0 with ht | ht
  · rw [meanOffspringAt_of_nonpos p ht,
      ENNReal.ofReal_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht hlam.le)]
  · rw [meanOffspringAt_def, MechanismCombination.paParams_Fexp, agingFn_Fexp, fitnessMeasure_Fexp]
    have hcongr : (∫⁻ η in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (condMeanOffspring 0 1 η (Set.indicator (Set.Ici 0) (fun _ ↦ 1)) t)
        ∂expMeasure p.lam) =
        ENNReal.ofReal t * ∫⁻ η in Set.Ioi (0 : ℝ), ENNReal.ofReal η ∂expMeasure p.lam := by
      rw [← lintegral_const_mul (ENNReal.ofReal t) (f := fun η ↦ ENNReal.ofReal η) (by fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun η hη ↦ ?_
      rw [condMeanOffspring_zero_a zero_lt_one (Set.mem_Ioi.mp hη) _ ht,
        cumAging_noAging_of_nonneg ht.le, one_mul, mul_comm η t, ENNReal.ofReal_mul ht.le]
    rw [hcongr, setLIntegral_Ioi_expMeasure, lintegral_id_expMeasure_ennreal hlam,
      ← ENNReal.ofReal_mul ht.le, div_eq_mul_inv]

/-- Total mean offspring `E[ξ(∞)] = ⊤` for exponential fitness `Fexp` (`0 < λ`). -/
theorem totalMeanOffspring_Fexp {p : MechanismLaw .Fexp} (hlam : 0 < p.lam) :
    totalMeanOffspring (s := .Fexp) p = ⊤ := by
  rw [totalMeanOffspring_def, funext (meanOffspringAt_Fexp hlam)]
  exact biSup_gt_zero_eq_top_of_linear_lower (inv_pos.mpr hlam) fun _ _ ↦ by rw [inv_mul_eq_div]

/-- Exponential fitness `Fexp` is supercritical (`1 < E[ξ(∞)]`) whenever `0 < λ`. -/
theorem one_lt_totalMeanOffspring_Fexp {p : MechanismLaw .Fexp} (hlam : 0 < p.lam) :
    1 < totalMeanOffspring (s := .Fexp) p := totalMeanOffspring_Fexp hlam ▸ ENNReal.one_lt_top

private theorem lintegral_Ioi_id_paretoFitnessMeasure {xMin τ : ℝ} (hx : 0 < xMin) (hτ : 2 < τ) :
    (∫⁻ η in Set.Ioi (0 : ℝ), ENNReal.ofReal η ∂paretoFitnessMeasure xMin τ) =
      ENNReal.ofReal ((τ - 1) * xMin / (τ - 2)) := by
  have hint : Integrable (fun x : ℝ ↦ x) (paretoFitnessMeasure xMin τ) := by
    rw [paretoFitnessMeasure_apply]
    exact (TauCeti.Probability.integrable_id_paretoMeasure_iff hx (by linarith)).mpr (by linarith)
  have hae : ∀ᵐ η ∂paretoFitnessMeasure xMin τ, 0 < η := by
    rw [paretoFitnessMeasure_apply]
    exact (TauCeti.Probability.ae_paretoMeasure_mem_Ici xMin (τ - 1)).mono fun _ h ↦ hx.trans_le h
  rw [← lintegral_indicator measurableSet_Ioi,
    lintegral_congr_ae (hae.mono fun η hη ↦ Set.indicator_of_mem (Set.mem_Ioi.mpr hη) _),
    ← ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun _ hη ↦ hη.le),
    integral_id_paretoFitnessMeasure hx hτ]

/-- Total mean offspring `ENNReal.ofReal ((τ - 1) * xMin / (τ - 2))` for `FplA`. -/
theorem totalMeanOffspring_FplA {p : MechanismLaw .FplA} (hx : 0 < p.1.xMin) (hτ : 2 < p.1.τ)
    (hσ : 0 < p.2.σ) :
    totalMeanOffspring (s := .FplA) p = ENNReal.ofReal ((p.1.τ - 1) * p.1.xMin / (p.1.τ - 2)) :=
  totalMeanOffspring_fitness_logNormal (MechanismCombination.paParams_FplA p) hσ (agingFn_FplA p)
    (by rw [fitnessMeasure_FplA]; exact lintegral_Ioi_id_paretoFitnessMeasure hx hτ)

/-- Supercriticality characterization `1 < E[ξ(∞)] ↔ 1 < (τ - 1) * xMin / (τ - 2)` for `FplA`. -/
theorem one_lt_totalMeanOffspring_FplA_iff {p : MechanismLaw .FplA} (hx : 0 < p.1.xMin)
    (hτ : 2 < p.1.τ) (hσ : 0 < p.2.σ) :
    1 < totalMeanOffspring (s := .FplA) p ↔ 1 < (p.1.τ - 1) * p.1.xMin / (p.1.τ - 2) := by
  rw [totalMeanOffspring_FplA hx hτ hσ, ENNReal.one_lt_ofReal]

/-- Total mean offspring `E[ξ(∞)] = ENNReal.ofReal λ⁻¹` for `FexpA` (`0 < λ`, `0 < σ`). -/
theorem totalMeanOffspring_FexpA {p : MechanismLaw .FexpA} (hlam : 0 < p.1.lam) (hσ : 0 < p.2.σ) :
    totalMeanOffspring (s := .FexpA) p = ENNReal.ofReal p.1.lam⁻¹ :=
  totalMeanOffspring_fitness_logNormal (MechanismCombination.paParams_FexpA p) hσ (agingFn_FexpA p)
    (by rw [fitnessMeasure_FexpA, setLIntegral_Ioi_expMeasure,
      lintegral_id_expMeasure_ennreal hlam])

/-- Supercriticality characterization `1 < E[ξ(∞)] ↔ 1 < λ⁻¹` for `FexpA` (`0 < λ`, `0 < σ`). -/
theorem one_lt_totalMeanOffspring_FexpA_iff {p : MechanismLaw .FexpA} (hlam : 0 < p.1.lam)
    (hσ : 0 < p.2.σ) : 1 < totalMeanOffspring (s := .FexpA) p ↔ 1 < p.1.lam⁻¹ := by
  rw [totalMeanOffspring_FexpA hlam hσ, ENNReal.one_lt_ofReal]

/-- Total mean offspring of a fitness-plus-PA CTBP without aging under fitness measure `μη`. -/
noncomputable def totalMeanOffspringPAFitness (μη : Measure ℝ) (a b : ℝ) : ℝ≥0∞ :=
  ⨆ t > (0 : ℝ), ∫⁻ η in Set.Ioi 0,
    ENNReal.ofReal (condMeanOffspring a b η (Set.indicator (Set.Ici 0) (fun _ ↦ 1)) t) ∂μη
theorem totalMeanOffspringPAFitness_def (μη : Measure ℝ) (a b : ℝ) :
    totalMeanOffspringPAFitness μη a b = ⨆ t > (0 : ℝ), ∫⁻ η in Set.Ioi 0,
      ENNReal.ofReal (condMeanOffspring a b η (Set.indicator (Set.Ici 0) (fun _ ↦ 1)) t) ∂μη := by
  rfl

private theorem ioi_eq_iUnion_Ici_inv_nat :
    Set.Ioi (0 : ℝ) = ⋃ n : ℕ, Set.Ici (((n : ℝ) + 1)⁻¹) := by
  ext t; simp only [Set.mem_Ioi, Set.mem_iUnion, Set.mem_Ici]
  refine ⟨fun ht ↦ ?_, fun ⟨n, hn⟩ ↦ (inv_pos.mpr (by positivity)).trans_le hn⟩
  obtain ⟨n, hn⟩ := exists_nat_gt t⁻¹
  exact ⟨n, (inv_le_comm₀ (by positivity) ht).mpr (by linarith)⟩

/-- Total mean offspring for fitness `μη` with PA (`0 < a`): `⊤` iff `0 < b ∧ μη (0, ∞) ≠ 0`. -/
theorem totalMeanOffspringPAFitness_eq (μη : Measure ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    totalMeanOffspringPAFitness μη a b = if 0 < b ∧ μη (Set.Ioi 0) ≠ 0 then ⊤ else 0 := by
  by_cases hcond : 0 < b ∧ μη (Set.Ioi 0) ≠ 0
  · obtain ⟨hb, hμ⟩ := hcond; rw [ite_eq_left ⟨hb, hμ⟩, totalMeanOffspringPAFitness_def]
    have hex : ∃ n : ℕ, μη (Set.Ici (((n : ℝ) + 1)⁻¹)) ≠ 0 := by
      by_contra! hall; exact hμ (ioi_eq_iUnion_Ici_inv_nat ▸ measure_iUnion_null hall)
    obtain ⟨n, hn_ne⟩ := hex; set δ : ℝ := ((n : ℝ) + 1)⁻¹; have hδ : 0 < δ := by positivity
    let m₀ : ℝ≥0∞ := min 1 (μη (Set.Ici δ))
    have hm₀_top : m₀ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (min_le_left _ _)
    have hc_pos : 0 < b * δ * m₀.toReal :=
      mul_pos (mul_pos hb hδ) (ENNReal.toReal_pos (by simp [m₀, hn_ne]) hm₀_top)
    refine biSup_gt_zero_eq_top_of_linear_lower hc_pos fun t ht ↦ ?_
    calc ENNReal.ofReal (b * δ * m₀.toReal * t) = ENNReal.ofReal (b * δ * t) * m₀ := by
          rw [show b * δ * m₀.toReal * t = (b * δ * t) * m₀.toReal by ring,
            ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hm₀_top]
      _ ≤ ENNReal.ofReal (b * δ * t) * μη (Set.Ici δ) := by gcongr; exact min_le_right 1 _
      _ = ∫⁻ _ in Set.Ici δ, ENNReal.ofReal (b * δ * t) ∂μη := (setLIntegral_const _ _).symm
      _ ≤ ∫⁻ η in Set.Ici δ, ENNReal.ofReal
            (condMeanOffspring a b η (Set.indicator (Set.Ici 0) (fun _ ↦ 1)) t) ∂μη := by
          refine setLIntegral_mono
            (ENNReal.measurable_ofReal.comp (measurable_eta_condMeanOffspring _ _ _ _))
            fun η hη ↦ ENNReal.ofReal_le_ofReal ?_
          have hη_ge : δ ≤ η := Set.mem_Ici.mp hη
          rw [condMeanOffspring_ne_zero_a ha.ne' hb (hδ.trans_le hη_ge) _ ht,
            cumAging_noAging_of_nonneg ht.le]
          have hexp : a * η * t ≤ Real.exp (a * η * t) - 1 := by
            linarith [Real.add_one_le_exp (a * η * t)]
          calc b * δ * t ≤ b * η * t :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη_ge hb.le) ht.le
            _ = (b / a) * (a * η * t) := by field_simp [ha.ne']
            _ ≤ (b / a) * (Real.exp (a * η * t) - 1) :=
                mul_le_mul_of_nonneg_left hexp (by positivity)
      _ ≤ ∫⁻ η in Set.Ioi 0, ENNReal.ofReal
            (condMeanOffspring a b η (Set.indicator (Set.Ici 0) (fun _ ↦ 1)) t) ∂μη :=
          lintegral_mono' (Measure.restrict_mono (Set.Ici_subset_Ioi.mpr hδ) le_rfl) le_rfl
  · rw [ite_eq_right hcond, totalMeanOffspringPAFitness_def]; rcases le_or_gt b 0 with hb | hb
    · simp [condMeanOffspring_of_nonpos_b _ hb]
    · simp [Measure.restrict_eq_zero.mpr (by tauto : μη (Set.Ioi 0) = 0)]

/-- Supercriticality `1 < E[ξ(∞)] ↔ 0 < b ∧ μη (0, ∞) ≠ 0` for fitness plus PA (`0 < a`). -/
theorem one_lt_totalMeanOffspringPAFitness_iff (μη : Measure ℝ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    1 < totalMeanOffspringPAFitness μη a b ↔ 0 < b ∧ μη (Set.Ioi 0) ≠ 0 := by
  rw [totalMeanOffspringPAFitness_eq μη ha b]; split_ifs with h <;> simp [h]

/-- Total mean offspring for `FunifP` (`0 < a`, `c < d`, `0 < d`): `⊤` if `0 < b` else `0`. -/
theorem totalMeanOffspring_FunifP {p : MechanismLaw .FunifP} (ha : 0 < p.1.a)
    (hcd : p.2.c < p.2.d) (hd : 0 < p.2.d) :
    totalMeanOffspring (s := .FunifP) p = if 0 < p.1.b then ⊤ else 0 := by
  have heq : totalMeanOffspring (s := .FunifP) p =
      totalMeanOffspringPAFitness (TauCeti.Probability.uniformMeasure p.2.c p.2.d) p.1.a p.1.b := by
    rcases p; rfl
  have hpos : TauCeti.Probability.uniformMeasure p.2.c p.2.d (Set.Ioi 0) ≠ 0 := by
    rw [TauCeti.Probability.uniformMeasure_apply,
      show Set.Ioi (0 : ℝ) ∩ Set.Ioc p.2.c p.2.d = Set.Ioc (max 0 p.2.c) p.2.d by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_Ioc, max_lt_iff]; tauto,
      Real.volume_Ioc]
    exact mul_ne_zero (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr (max_lt hd hcd))).ne'
  rw [heq, totalMeanOffspringPAFitness_eq _ ha]; simp [hpos]

/-- Supercriticality characterization `1 < E[ξ(∞)] ↔ 0 < b` for `FunifP`. -/
theorem one_lt_totalMeanOffspring_FunifP_iff {p : MechanismLaw .FunifP} (ha : 0 < p.1.a)
    (hcd : p.2.c < p.2.d) (hd : 0 < p.2.d) :
    1 < totalMeanOffspring (s := .FunifP) p ↔ 0 < p.1.b := by
  rw [totalMeanOffspring_FunifP ha hcd hd]; split_ifs with hb <;> simp [hb]

/-- Total mean offspring `ENNReal.ofReal ((b / a) * exp a - b / a)` for `AP` (`0 < a, b, σ`). -/
theorem totalMeanOffspring_AP {p : MechanismLaw .AP} (ha : 0 < p.1.a) (hσ : 0 < p.2.σ) :
    totalMeanOffspring (s := .AP) p =
      if 0 < p.1.b then ENNReal.ofReal ((p.1.b / p.1.a) * Real.exp p.1.a - p.1.b / p.1.a)
      else 0 := by
  rcases le_or_gt p.1.b 0 with hb | hb
  · rw [ite_eq_right (not_lt.mpr hb), totalMeanOffspring_def]
    refine le_antisymm (iSup₂_le fun _ _ ↦ ?_) bot_le
    rw [meanOffspringAt_def, MechanismCombination.paParams_AP]
    simp [condMeanOffspring_of_nonpos_b _ hb]
  · rw [ite_eq_left hb, totalMeanOffspring_def]
    refine biSup_gt_zero_eq_of_monotone_tendsto
      (monotone_meanOffspringAt p (by rw [MechanismCombination.paParams_AP]; exact ha.le)) ?_
    have hev : (fun t ↦ meanOffspringAt (s := .AP) p t) =ᶠ[Filter.atTop] fun t ↦
        ENNReal.ofReal ((p.1.b / p.1.a) *
          (Real.exp (p.1.a * cumAging (logNormalAgingDensity p.2.μ p.2.σ) t) - 1)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [meanOffspringAt_def, MechanismCombination.paParams_AP, agingFn_AP, fitnessMeasure_AP,
        setLIntegral_Ioi_dirac_one (fun η ↦ ENNReal.ofReal
          (condMeanOffspring p.1.a p.1.b η (logNormalAgingDensity p.2.μ p.2.σ) t))
          (ENNReal.measurable_ofReal.comp (measurable_eta_condMeanOffspring _ _ _ _)),
        condMeanOffspring_ne_zero_a ha.ne' hb zero_lt_one _ ht, mul_one]
    refine Filter.Tendsto.congr' hev.symm ?_
    have hcont : Continuous fun x : ℝ ↦
        ENNReal.ofReal ((p.1.b / p.1.a) * (Real.exp (p.1.a * x) - 1)) :=
      ENNReal.continuous_ofReal.comp (by fun_prop)
    have hlim := (hcont.tendsto 1).comp (tendsto_cumAging_logNormal_atTop hσ p.2.μ)
    have hval : (p.1.b / p.1.a) * (Real.exp (p.1.a * 1) - 1) =
        (p.1.b / p.1.a) * Real.exp p.1.a - p.1.b / p.1.a := by rw [mul_one]; ring
    simpa only [Function.comp_def, hval] using hlim

/-- Supercriticality characterization `1 < E[ξ(∞)] ↔ 1 < (b / a) * exp a - b / a` for `AP`. -/
theorem one_lt_totalMeanOffspring_AP_iff {p : MechanismLaw .AP} (ha : 0 < p.1.a) (hσ : 0 < p.2.σ) :
    1 < totalMeanOffspring (s := .AP) p ↔
      1 < (p.1.b / p.1.a) * Real.exp p.1.a - p.1.b / p.1.a := by
  rw [totalMeanOffspring_AP ha hσ]; rcases lt_or_ge 0 p.1.b with hb | hb
  · rw [ite_eq_left hb, ENNReal.one_lt_ofReal]
  · rw [ite_eq_right (not_lt.mpr hb)]
    have hle : (p.1.b / p.1.a) * Real.exp p.1.a - p.1.b / p.1.a ≤ 0 := by
      rw [show (p.1.b / p.1.a) * Real.exp p.1.a - p.1.b / p.1.a =
          (p.1.b / p.1.a) * (Real.exp p.1.a - 1) by ring]
      exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg hb ha.le)
        (sub_nonneg.mpr (Real.one_le_exp ha.le))
    exact ⟨fun h ↦ absurd h (not_lt_of_ge zero_le_one),
      fun h ↦ absurd h (not_lt_of_ge (hle.trans zero_le_one))⟩

/-- Exact cumulative mean offspring `E[ξ(t)]` for `FexpAP` (`0 < a`, `0 < b`, `0 < λ`, `0 < t`). -/
theorem meanOffspringAt_FexpAP {p : MechanismLaw .FexpAP} (ha : 0 < p.1.a) (hb : 0 < p.1.b)
    (hlam : 0 < p.2.1.lam) {t : ℝ} (ht : 0 < t) :
    meanOffspringAt (s := .FexpAP) p t =
      let H := cumAging (logNormalAgingDensity p.2.2.μ p.2.2.σ) t
      if p.1.a * H < p.2.1.lam then ENNReal.ofReal (p.1.b * H / (p.2.1.lam - p.1.a * H))
      else ⊤ := by
  dsimp only; set H := cumAging (logNormalAgingDensity p.2.2.μ p.2.2.σ) t
  have hH_nn : 0 ≤ H := by
    rw [show H = cumAging (logNormalAgingDensity p.2.2.μ p.2.2.σ) t from rfl, cumAging_apply]
    exact setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ logNormalAgingDensity_nonneg _ _ _
  rw [meanOffspringAt_def, MechanismCombination.paParams_FexpAP, agingFn_FexpAP,
    fitnessMeasure_FexpAP]
  have hcongr : (∫⁻ η in Set.Ioi (0 : ℝ), ENNReal.ofReal (condMeanOffspring p.1.a p.1.b η
        (logNormalAgingDensity p.2.2.μ p.2.2.σ) t) ∂expMeasure p.2.1.lam) =
      ∫⁻ η in Set.Ioi (0 : ℝ), ENNReal.ofReal ((p.1.b / p.1.a) * (Real.exp ((p.1.a * H) * η) - 1))
        ∂expMeasure p.2.1.lam :=
    setLIntegral_congr_fun measurableSet_Ioi fun η hη ↦ by
      rw [condMeanOffspring_ne_zero_a ha.ne' hb (Set.mem_Ioi.mp hη) _ ht,
        show p.1.a * η * cumAging (logNormalAgingDensity p.2.2.μ p.2.2.σ) t = (p.1.a * H) * η by
          dsimp [H]; ring]
  rw [hcongr, setLIntegral_Ioi_expMeasure,
    lintegral_exp_sub_one_expMeasure ha hb hlam (mul_nonneg ha.le hH_nn)]
  split_ifs with hlt
  · have hsub : p.2.1.lam - p.1.a * H ≠ 0 := sub_ne_zero.mpr hlt.ne'
    congr 1; field_simp [ha.ne', hsub]
  · rfl

/-- Total mean offspring `E[ξ(∞)] = ⊤` for `FexpAP` when `0 < λ ≤ a`, `0 < b`, and `0 < σ`. -/
theorem totalMeanOffspring_FexpAP_of_le {p : MechanismLaw .FexpAP} (ha : 0 < p.1.a)
    (hb : 0 < p.1.b) (hlam : 0 < p.2.1.lam) (hle : p.2.1.lam ≤ p.1.a) (hσ : 0 < p.2.2.σ) :
    totalMeanOffspring (s := .FexpAP) p = ⊤ := by
  rcases lt_or_eq_of_le hle with hlt | heq
  · obtain ⟨t₀, ht₀_gt, ht₀_pos⟩ := (((tendsto_cumAging_logNormal_atTop hσ p.2.2.μ).eventually
      (lt_mem_nhds ((div_lt_one ha).mpr hlt))).and (eventually_gt_atTop (0 : ℝ))).exists
    have hm_top : meanOffspringAt (s := .FexpAP) p t₀ = ⊤ := by
      rw [meanOffspringAt_FexpAP ha hb hlam ht₀_pos, ite_eq_right]
      exact not_lt.mpr ((div_lt_iff₀' ha).mp ht₀_gt).le
    exact top_unique (hm_top ▸ le_iSup₂_of_le t₀ ht₀_pos le_rfl)
  · rw [totalMeanOffspring_def]; refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    let δ : ℝ := min (2⁻¹ : ℝ) (p.1.b / (2 * p.1.a * ((r : ℝ) + 1)))
    have hδ_pos : 0 < δ := lt_min (by norm_num) (by positivity)
    have hδ_le_half : δ ≤ 2⁻¹ := min_le_left _ _
    obtain ⟨t, htH, ht_pos⟩ := (((tendsto_cumAging_logNormal_atTop hσ p.2.2.μ).eventually
      (lt_mem_nhds (sub_lt_self 1 hδ_pos))).and (eventually_gt_atTop (0 : ℝ))).exists
    set H := cumAging (logNormalAgingDensity p.2.2.μ p.2.2.σ) t
    have hH_lt_one : H < 1 := cumAging_logNormal_lt_one hσ p.2.2.μ t
    have hH_gt_half : (2⁻¹ : ℝ) < H := by linarith
    have haH_lt : p.1.a * H < p.2.1.lam := by rw [heq]; nlinarith
    refine ENNReal.ofReal_coe_nnreal.symm.trans_le <| (ENNReal.ofReal_le_ofReal ?_).trans <|
      (by rw [meanOffspringAt_FexpAP ha hb hlam ht_pos, ite_eq_left haH_lt] :
        ENNReal.ofReal (p.1.b * H / (p.2.1.lam - p.1.a * H)) =
          meanOffspringAt (s := .FexpAP) p t).trans_le (le_iSup₂_of_le t ht_pos le_rfl)
    rw [heq, show p.1.a - p.1.a * H = p.1.a * (1 - H) by ring,
      le_div_iff₀ (mul_pos ha (sub_pos.mpr hH_lt_one))]
    have hden : p.1.a * (1 - H) < p.1.b / (2 * ((r : ℝ) + 1)) :=
      (mul_lt_mul_of_pos_left (by linarith) ha).trans_le <|
        (mul_le_mul_of_nonneg_left (min_le_right _ _) ha.le).trans_eq (by field_simp [ha.ne'])
    have hmul := mul_lt_mul_of_pos_left hden (by positivity : (0 : ℝ) < (r : ℝ) + 1)
    have hne : (r : ℝ) + 1 ≠ 0 := by positivity
    have h2 : ((r : ℝ) + 1) * (p.1.b / (2 * ((r : ℝ) + 1))) = p.1.b * 2⁻¹ := by field_simp [hne]
    rw [h2] at hmul; nlinarith [NNReal.coe_nonneg r]

/-- Total mean offspring `ENNReal.ofReal (b / (λ - a))` for `FexpAP` when `0 < a < λ`. -/
theorem totalMeanOffspring_FexpAP_of_lt {p : MechanismLaw .FexpAP} (ha : 0 < p.1.a)
    (hb : 0 < p.1.b) (hlt : p.1.a < p.2.1.lam) (hσ : 0 < p.2.2.σ) :
    totalMeanOffspring (s := .FexpAP) p = ENNReal.ofReal (p.1.b / (p.2.1.lam - p.1.a)) := by
  have hlam : 0 < p.2.1.lam := ha.trans hlt; rw [totalMeanOffspring_def]
  refine biSup_gt_zero_eq_of_monotone_tendsto
    (monotone_meanOffspringAt p (by rw [MechanismCombination.paParams_FexpAP]; exact ha.le)) ?_
  have hev : (fun t ↦ meanOffspringAt (s := .FexpAP) p t) =ᶠ[Filter.atTop]
      fun t ↦ ENNReal.ofReal (p.1.b * cumAging (logNormalAgingDensity p.2.2.μ p.2.2.σ) t /
        (p.2.1.lam - p.1.a * cumAging (logNormalAgingDensity p.2.2.μ p.2.2.σ) t)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have := cumAging_logNormal_lt_one hσ p.2.2.μ t
    rw [meanOffspringAt_FexpAP ha hb hlam ht, ite_eq_left (by nlinarith)]
  refine Filter.Tendsto.congr' hev.symm ?_
  have hcont : ContinuousAt (fun x : ℝ ↦ ENNReal.ofReal (p.1.b * x / (p.2.1.lam - p.1.a * x))) 1 :=
    ENNReal.continuous_ofReal.continuousAt.comp (((continuousAt_const.mul continuousAt_id).div
      (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) (by linarith)))
  simpa only [Function.comp_def, mul_one] using
    hcont.tendsto.comp (tendsto_cumAging_logNormal_atTop hσ p.2.2.μ)

/-- Supercriticality characterization `1 < E[ξ(∞)] ↔ 1 < b / (λ - a)` for `FexpAP` (`0 < a < λ`). -/
theorem one_lt_totalMeanOffspring_FexpAP_of_lt_iff {p : MechanismLaw .FexpAP} (ha : 0 < p.1.a)
    (hb : 0 < p.1.b) (hlt : p.1.a < p.2.1.lam) (hσ : 0 < p.2.2.σ) :
    1 < totalMeanOffspring (s := .FexpAP) p ↔ 1 < p.1.b / (p.2.1.lam - p.1.a) := by
  rw [totalMeanOffspring_FexpAP_of_lt ha hb hlt hσ, ENNReal.one_lt_ofReal]

/-- Erratum counterexample for `FexpAP` (`0 < λ < a`): `1 < totalMeanOffspring p`, while
`malthusianMeanLIntegral (meanOffspringAt p) α = ⊤` for all `α > 0`. -/
theorem erratum_fexpAP_no_malthusianParam_of_lam_lt_a {p : MechanismLaw .FexpAP}
    (hb : 0 < p.1.b) (hlam : 0 < p.2.1.lam) (hlt : p.2.1.lam < p.1.a) (hσ : 0 < p.2.2.σ) :
    1 < totalMeanOffspring (s := .FexpAP) p ∧
      (∀ α : ℝ, 0 < α → malthusianMeanLIntegral (meanOffspringAt (s := .FexpAP) p) α = ⊤) ∧
      ¬ HasMalthusianMeanParam (meanOffspringAt (s := .FexpAP) p) := by
  have ha : 0 < p.1.a := hlam.trans hlt
  obtain ⟨t₀, ht₀_gt, ht₀_pos⟩ := (((tendsto_cumAging_logNormal_atTop hσ p.2.2.μ).eventually
    (lt_mem_nhds ((div_lt_one ha).mpr hlt))).and (eventually_gt_atTop (0 : ℝ))).exists
  have hm_top : meanOffspringAt (s := .FexpAP) p t₀ = ⊤ := by
    rw [meanOffspringAt_FexpAP ha hb hlam ht₀_pos, ite_eq_right]
    exact not_lt.mpr ((div_lt_iff₀' ha).mp ht₀_gt).le
  have hall : ∀ α : ℝ, 0 < α →
      malthusianMeanLIntegral (meanOffspringAt (s := .FexpAP) p) α = ⊤ := fun _ hα ↦
    malthusianMeanLIntegral_eq_top_of_eq_top
      (monotone_meanOffspringAt p (by rw [MechanismCombination.paParams_FexpAP]; exact ha.le))
      hm_top hα
  refine ⟨?_, hall, fun ⟨α, hα, h1⟩ ↦ ENNReal.one_ne_top (h1.symm.trans (hall α hα))⟩
  rw [totalMeanOffspring_FexpAP_of_le ha hb hlam hlt.le hσ]; exact ENNReal.one_lt_top

/-- Specialization of `erratum_fexpAP_no_malthusianParam_of_lam_lt_a` to `sampleClassLaw .FexpAP`
in `InSyntheticRange 10.29`, reaching `meanOffspringAt = ⊤` at `t = exp 1`. -/
theorem erratum_sampleClassLaw_fexpAP_no_malthusianParam :
    InSyntheticRange 10.29 (sampleClassLaw .FexpAP) ∧
      meanOffspringAt (s := .FexpAP) (sampleClassLaw .FexpAP) (Real.exp 1) = ⊤ ∧
      1 < GrowthClass.totalMeanOffspring (sampleClassLaw .FexpAP) ∧
      ¬ HasMalthusianMeanParam (meanOffspringAt (s := .FexpAP) (sampleClassLaw .FexpAP)) := by
  let p₀ : MechanismLaw .FexpAP := (⟨2, 2⟩, ⟨1⟩, ⟨1, 1⟩)
  have hp₀ : (sampleClassLaw .FexpAP : MechanismLaw .FexpAP) = p₀ := rfl
  have hH_exp1 : cumAging (logNormalAgingDensity 1 1) (Real.exp 1) = 2⁻¹ := by
    rw [cumAging_logNormal_eq zero_lt_one 1 (Real.exp 1),
      ite_eq_right (not_le.mpr (Real.exp_pos 1)), Real.log_exp, sub_self, zero_div,
      TauCeti.Real.erf_zero]; norm_num
  have hm_exp1 : meanOffspringAt (s := .FexpAP) p₀ (Real.exp 1) = ⊤ := by
    rw [meanOffspringAt_FexpAP (p := p₀) two_pos two_pos zero_lt_one (Real.exp_pos 1)]
    dsimp [p₀]; rw [hH_exp1, ite_eq_right (by norm_num)]
  have herr := erratum_fexpAP_no_malthusianParam_of_lam_lt_a (p := p₀)
    two_pos zero_lt_one one_lt_two zero_lt_one
  exact ⟨sampleClassLaw_inSyntheticRange_emp .FexpAP, hp₀ ▸ hm_exp1, herr.1, herr.2.2⟩

/-- Total mean offspring `E[ξ(∞)] = 1` for the aging-only combination `A` (`0 < σ`). -/
theorem totalMeanOffspring_A {p : MechanismLaw .A} (hσ : 0 < p.σ) :
    totalMeanOffspring (s := .A) p = 1 := by
  rw [← ENNReal.ofReal_one]
  exact totalMeanOffspring_fitness_logNormal (MechanismCombination.paParams_A p) hσ (agingFn_A p)
    (by rw [fitnessMeasure_A, setLIntegral_Ioi_dirac_one _ (by fun_prop)])

/-- The aging-only combination `A` (`0 < σ`) is never supercritical (`¬ (1 < E[ξ(∞)])`). -/
theorem not_one_lt_totalMeanOffspring_A {p : MechanismLaw .A} (hσ : 0 < p.σ) :
    ¬ (1 < totalMeanOffspring (s := .A) p) := by rw [totalMeanOffspring_A hσ]; exact lt_irrefl 1

/-- Every active `GrowthClass` law in `InSyntheticRange meanM` (`1 ≤ meanM`) is supercritical. -/
theorem totalMeanOffspring_gt_one_of_inSyntheticRange {m : GrowthClass} {meanM : ℝ}
    (hM : 1 ≤ meanM) {p : ClassLaw m} (hp : InSyntheticRange meanM p) :
    1 < m.totalMeanOffspring p := by
  rw [GrowthClass.totalMeanOffspring_apply]; cases m with
  | U => exact one_lt_totalMeanOffspring_U p
  | P => rw [inSyntheticRange_P] at hp
         exact (one_lt_totalMeanOffspring_P_iff (p := p) (by linarith)).mpr (by linarith)
  | Fpl => rw [inSyntheticRange_Fpl] at hp
           exact one_lt_totalMeanOffspring_Fpl (p := p) (by linarith) (by linarith)
  | Fexp => rw [inSyntheticRange_Fexp] at hp
            exact one_lt_totalMeanOffspring_Fexp (p := p) (by linarith)
  | FplA =>
    rw [inSyntheticRange_FplA] at hp; obtain ⟨hx1, _, hτ1, hτ2, _, _, hσ⟩ := hp
    exact (one_lt_totalMeanOffspring_FplA_iff (p := p) (by linarith) hτ1 (by linarith)).mpr
      ((lt_div_iff₀ (by linarith)).mpr (by nlinarith))
  | FexpA =>
    rw [inSyntheticRange_FexpA] at hp; obtain ⟨hlam1, hlam2, _, _, hσ⟩ := hp
    exact (one_lt_totalMeanOffspring_FexpA_iff (p := p) (by linarith) (by linarith)).mpr
      ((one_lt_inv₀ (by linarith)).mpr hlam2)
  | FunifP =>
    rw [inSyntheticRange_FunifP] at hp; obtain ⟨ha1, _, hb1, _, hc1, hc2, hd1, _⟩ := hp
    exact (one_lt_totalMeanOffspring_FunifP_iff (p := p) (by linarith) (by linarith)
      (by linarith)).mpr (by linarith)
  | AP =>
    rw [inSyntheticRange_AP] at hp; obtain ⟨ha1, _, hb1, _, _, _, hσ⟩ := hp
    have ha_pos : 0 < p.1.a := by linarith
    refine (one_lt_totalMeanOffspring_AP_iff (p := p) ha_pos (by linarith)).mpr ?_
    have hexp : p.1.a < Real.exp p.1.a - 1 := by linarith [Real.add_one_lt_exp ha_pos.ne']
    have hmul : p.1.b < (p.1.b / p.1.a) * (Real.exp p.1.a - 1) := by
      calc p.1.b = (p.1.b / p.1.a) * p.1.a := by field_simp [ha_pos.ne']
        _ < (p.1.b / p.1.a) * (Real.exp p.1.a - 1) := mul_lt_mul_of_pos_left hexp (by positivity)
    linarith
  | FexpAP =>
    rw [inSyntheticRange_FexpAP] at hp; obtain ⟨ha1, _, hb1, _, hlam1, hlam2, _, _, hσ⟩ := hp
    have ⟨ha_pos, hb_pos⟩ : 0 < p.1.a ∧ 0 < p.1.b := ⟨by linarith, by linarith⟩
    have ⟨hlam_pos, hσ_pos⟩ : 0 < p.2.1.lam ∧ 0 < p.2.2.σ := ⟨by linarith, by linarith⟩
    change 1 < totalMeanOffspring (s := .FexpAP) p
    rcases le_or_gt p.2.1.lam p.1.a with hle | hlt
    · rw [totalMeanOffspring_FexpAP_of_le (p := p) ha_pos hb_pos hlam_pos hle hσ_pos]
      exact ENNReal.one_lt_top
    · rw [one_lt_totalMeanOffspring_FexpAP_of_lt_iff (p := p) ha_pos hb_pos hlt hσ_pos,
        one_lt_div (sub_pos.mpr hlt)]; linarith [div_le_self hb_pos.le hM]

/-! ## Section 3: Collapsed CTBP Supercriticality, PA Convexity Erratum, and Size Biasing -/

/-- Effective affine attachment parameters `((1 / m) * a, (1 / m) * b)` under constant batch `m`. -/
noncomputable def MechanismCombination.collapsedPaParams (m : ℕ) {s : MechanismCombination}
    (p : MechanismLaw s) : AffineAttachment :=
  ⟨(m : ℝ)⁻¹ * (s.paParams p).a, (m : ℝ)⁻¹ * (s.paParams p).b⟩
theorem MechanismCombination.collapsedPaParams_def (m : ℕ) {s : MechanismCombination}
    (p : MechanismLaw s) :
    s.collapsedPaParams m p = ⟨(m : ℝ)⁻¹ * (s.paParams p).a, (m : ℝ)⁻¹ * (s.paParams p).b⟩ := by
  rfl

/-- Bridge from `collapsedCtbpOffspringRate` to `ctbpOffspringRate` with `collapsedPaParams`. -/
theorem collapsedCtbpOffspringRate_eq_ctbpOffspringRate_collapsedPaParams (m : ℕ)
    {s : MechanismCombination} (p : MechanismLaw s) (η birthTime t : ℝ) (inDeg : ℕ) :
    collapsedCtbpOffspringRate m η (s.agingFn p) (s.paFn p) birthTime t inDeg =
      ctbpOffspringRate η (s.agingFn p)
        (paRate (s.collapsedPaParams m p).a (s.collapsedPaParams m p).b) birthTime t inDeg := by
  rw [collapsedCtbpOffspringRate_apply, s.paFn_eq_paRate_paParams p]
  rcases lt_or_ge birthTime t with ht | ht
  · rw [ctbpOffspringRate_of_lt _ _ _ ht, ctbpOffspringRate_of_lt _ _ _ ht, paRate_apply,
      paRate_apply, MechanismCombination.collapsedPaParams_def]; ring
  · simp [ctbpOffspringRate_of_le _ _ _ ht]

/-- Cumulative mean offspring `E[ξ_m(t)]` under constant batch size `M = m` without birth shifts. -/
noncomputable def unadjustedCollapsedMeanOffspringAt (m : ℕ) {s : MechanismCombination}
    (p : MechanismLaw s) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ η in Set.Ioi 0, ENNReal.ofReal (condMeanOffspring (s.collapsedPaParams m p).a
    (s.collapsedPaParams m p).b η (s.agingFn p) t) ∂s.fitnessMeasure p
theorem unadjustedCollapsedMeanOffspringAt_def (m : ℕ) {s : MechanismCombination}
    (p : MechanismLaw s) (t : ℝ) : unadjustedCollapsedMeanOffspringAt m p t =
      ∫⁻ η in Set.Ioi 0, ENNReal.ofReal (condMeanOffspring (s.collapsedPaParams m p).a
        (s.collapsedPaParams m p).b η (s.agingFn p) t) ∂s.fitnessMeasure p := by rfl

/-- Total mean offspring `E[ξ_m(∞)]` under constant batch size `M = m` without birth shifts. -/
noncomputable def unadjustedCollapsedTotalMeanOffspring (m : ℕ) {s : MechanismCombination}
    (p : MechanismLaw s) : ℝ≥0∞ := ⨆ t > (0 : ℝ), unadjustedCollapsedMeanOffspringAt m p t
theorem unadjustedCollapsedTotalMeanOffspring_def (m : ℕ) {s : MechanismCombination}
    (p : MechanismLaw s) : unadjustedCollapsedTotalMeanOffspring m p =
      ⨆ t > (0 : ℝ), unadjustedCollapsedMeanOffspringAt m p t := by rfl

/-- Without PA (`¬ s.hasPA`), rate factor `1 / m` (`1 ≤ m`) scales `meanOffspringAt` by `m⁻¹`. -/
theorem unadjustedCollapsedMeanOffspringAt_noPA {m : ℕ} (hm : 1 ≤ m)
    {s : MechanismCombination} (hs : ¬ s.hasPA) (p : MechanismLaw s) (t : ℝ) :
    unadjustedCollapsedMeanOffspringAt m p t = (m : ℝ≥0∞)⁻¹ * meanOffspringAt p t := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  rcases le_or_gt t 0 with ht | ht
  · simp [unadjustedCollapsedMeanOffspringAt_def, meanOffspringAt_of_nonpos p ht,
      condMeanOffspring_of_nonpos_time _ _ _ _ ht]
  · rw [unadjustedCollapsedMeanOffspringAt_def, meanOffspringAt_def,
      ← lintegral_const_mul ((m : ℝ≥0∞)⁻¹) (f := fun η ↦ ENNReal.ofReal
          (condMeanOffspring (s.paParams p).a (s.paParams p).b η (s.agingFn p) t))
        (ENNReal.measurable_ofReal.comp (measurable_eta_condMeanOffspring _ _ _ _))]
    refine setLIntegral_congr_fun measurableSet_Ioi fun η hη ↦ ?_
    have hη_pos : 0 < η := Set.mem_Ioi.mp hη
    rw [MechanismCombination.collapsedPaParams_def, s.paParams_of_not_hasPA hs p]; dsimp only
    rw [mul_zero, mul_one, condMeanOffspring_zero_a (inv_pos.mpr hm_pos) hη_pos _ ht,
      condMeanOffspring_zero_a zero_lt_one hη_pos _ ht, one_mul, mul_assoc,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_inv_of_pos hm_pos, ENNReal.ofReal_natCast]

/-- Without PA (`¬ s.hasPA`), `unadjustedCollapsedTotalMeanOffspring m p = m⁻¹ * E[ξ(∞)]`. -/
theorem unadjustedCollapsedTotalMeanOffspring_noPA {m : ℕ} (hm : 1 ≤ m)
    {s : MechanismCombination} (hs : ¬ s.hasPA) (p : MechanismLaw s) :
    unadjustedCollapsedTotalMeanOffspring m p = (m : ℝ≥0∞)⁻¹ * totalMeanOffspring p := by
  rw [unadjustedCollapsedTotalMeanOffspring_def, totalMeanOffspring_def, ENNReal.mul_iSup]
  refine iSup_congr fun t ↦ ?_
  rw [ENNReal.mul_iSup]; exact iSup_congr fun _ ↦ unadjustedCollapsedMeanOffspringAt_noPA hm hs p t

/-- Supercriticality of the unadjusted constant-`m` collapsed CTBP without PA (`¬ s.hasPA`). -/
theorem one_lt_unadjustedCollapsedTotalMeanOffspring_noPA {m : ℕ} (hm : 1 ≤ m)
    {s : MechanismCombination} (hs : ¬ s.hasPA) (p : MechanismLaw s) :
    1 < unadjustedCollapsedTotalMeanOffspring m p ↔
      1 < (m : ℝ≥0∞)⁻¹ * totalMeanOffspring p := by
  rw [unadjustedCollapsedTotalMeanOffspring_noPA hm hs p]

/-- Exact total mean offspring `(b / a) * (exp (a / m) - 1)` of unadjusted constant-`m` `AP`. -/
theorem unadjustedCollapsedTotalMeanOffspring_AP {m : ℕ} (hm : 1 ≤ m) {p : MechanismLaw .AP}
    (ha : 0 < p.1.a) (hb : 0 < p.1.b) (hσ : 0 < p.2.σ) :
    unadjustedCollapsedTotalMeanOffspring m (s := .AP) p =
      ENNReal.ofReal ((p.1.b / p.1.a) * (Real.exp (p.1.a / (m : ℝ)) - 1)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  let q : MechanismLaw .AP := (⟨(m : ℝ)⁻¹ * p.1.a, (m : ℝ)⁻¹ * p.1.b⟩, p.2)
  have heq : unadjustedCollapsedTotalMeanOffspring m (s := .AP) p =
      totalMeanOffspring (s := .AP) q := by
    rw [unadjustedCollapsedTotalMeanOffspring_def, totalMeanOffspring_def]
    refine iSup_congr fun t ↦ iSup_congr fun _ ↦ ?_
    rw [unadjustedCollapsedMeanOffspringAt_def, meanOffspringAt_def,
      MechanismCombination.collapsedPaParams_def, MechanismCombination.paParams_AP,
      MechanismCombination.paParams_AP, agingFn_AP, agingFn_AP, fitnessMeasure_AP,
      fitnessMeasure_AP]
  rw [heq, totalMeanOffspring_AP (p := q) (mul_pos (inv_pos.mpr hm_pos) ha) hσ,
    ite_eq_left (mul_pos (inv_pos.mpr hm_pos) hb)]
  congr 1; dsimp [q]; field_simp [ha.ne', hm_pos.ne']

/-- Erratum (strict convexity discrepancy under PA): for `0 < a, b` and `2 ≤ m`, the unadjusted
constant-`m` collapsed `AP` mean is strictly below `(1 / m) * E[ξ(∞)]`. -/
theorem erratum_collapsed_ap_strict_lt {m : ℕ} (hm : 2 ≤ m) {p : MechanismLaw .AP}
    (ha : 0 < p.1.a) (hb : 0 < p.1.b) (hσ : 0 < p.2.σ) :
    (p.1.b / p.1.a) * (Real.exp (p.1.a / (m : ℝ)) - 1) <
        (m : ℝ)⁻¹ * ((p.1.b / p.1.a) * (Real.exp p.1.a - 1)) ∧
      unadjustedCollapsedTotalMeanOffspring m (s := .AP) p <
        (m : ℝ≥0∞)⁻¹ * totalMeanOffspring (s := .AP) p := by
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := zero_lt_one.trans hm_gt1
  have hinv_pos : (0 : ℝ) < (m : ℝ)⁻¹ := inv_pos.mpr hm_pos
  have hconv := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ p.1.a) ha.ne
    (sub_pos.mpr (inv_lt_one_of_one_lt₀ hm_gt1)) hinv_pos (sub_add_cancel 1 (m : ℝ)⁻¹)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hexp_lt : Real.exp (p.1.a / (m : ℝ)) - 1 < (m : ℝ)⁻¹ * (Real.exp p.1.a - 1) := by
    rw [div_eq_inv_mul]; linarith
  have hreal_lt : (p.1.b / p.1.a) * (Real.exp (p.1.a / (m : ℝ)) - 1) <
      (m : ℝ)⁻¹ * ((p.1.b / p.1.a) * (Real.exp p.1.a - 1)) := by
    linarith [mul_lt_mul_of_pos_left hexp_lt (div_pos hb ha)]
  refine ⟨hreal_lt, ?_⟩
  rw [unadjustedCollapsedTotalMeanOffspring_AP (by omega) ha hb hσ,
    totalMeanOffspring_AP ha hσ, ite_eq_left hb,
    show (m : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((m : ℝ)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos hm_pos, ENNReal.ofReal_natCast],
    show (p.1.b / p.1.a) * Real.exp p.1.a - p.1.b / p.1.a =
      (p.1.b / p.1.a) * (Real.exp p.1.a - 1) by ring,
    ← ENNReal.ofReal_mul hinv_pos.le]
  exact (ENNReal.ofReal_lt_ofReal_iff
    (mul_pos hinv_pos (mul_pos (div_pos hb ha) (sub_pos.mpr (Real.one_lt_exp_iff.mpr ha))))).mpr
    hreal_lt

/-- Separation witness in `InSyntheticRange 10.29` (`a = 4, b = 2, μ = 1, σ = 1, m = 10`):
`(1 / 10) * E[ξ(∞)] > 1` while `unadjustedCollapsedTotalMeanOffspring 10 p < 1`. -/
theorem erratum_collapsed_ap_counterexample :
    let p : ClassLaw .AP := (⟨4, 2⟩, ⟨1, 1⟩)
    InSyntheticRange 10.29 p ∧
      1 < (10 : ℝ≥0∞)⁻¹ * totalMeanOffspring (s := .AP) p ∧
      unadjustedCollapsedTotalMeanOffspring 10 (s := .AP) p < 1 := by
  intro p; refine ⟨by rw [inSyntheticRange_AP (p := p)]; dsimp [p]; norm_num, ?_, ?_⟩
  · rw [totalMeanOffspring_AP (p := p) (by dsimp [p]; norm_num) (by dsimp [p]; norm_num),
      ite_eq_left (by dsimp [p]; norm_num)]
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 5
    have h4 : (103 / 3 : ℝ) ≤ Real.exp 4 := by
      norm_num [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
    dsimp [p]; rw [show (10 : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((10 : ℝ)⁻¹) by
      rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat],
      ← ENNReal.ofReal_mul (by norm_num), ENNReal.one_lt_ofReal]; linarith
  · rw [unadjustedCollapsedTotalMeanOffspring_AP (p := p) (by norm_num) (by dsimp [p]; norm_num)
      (by dsimp [p]; norm_num) (by dsimp [p]; norm_num)]
    dsimp [p]; rw [ENNReal.ofReal_lt_one]
    have hle := Real.add_one_le_exp (-(4 / 10 : ℝ))
    have hpos : (0 : ℝ) < Real.exp (4 / 10 : ℝ) := Real.exp_pos _
    rw [Real.exp_neg] at hle; have hmul := mul_le_mul_of_nonneg_right hle hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul; linarith

/-- Size-biased probability mass function `m * pM(m) / E[M]` of an out-degree batch law `pM`. -/
noncomputable def sizeBiasedPMF (pM : ℕ → ℝ) (m : ℕ) : ℝ :=
  (m : ℝ) * pM m / ∑' k : ℕ, (k : ℝ) * pM k
@[simp, grind =] theorem sizeBiasedPMF_apply (pM : ℕ → ℝ) (m : ℕ) :
    sizeBiasedPMF pM m = (m : ℝ) * pM m / ∑' k : ℕ, (k : ℝ) * pM k := by rfl

/-- At `m = 0`, `sizeBiasedPMF pM 0 = 0`. -/
theorem sizeBiasedPMF_zero (pM : ℕ → ℝ) : sizeBiasedPMF pM 0 = 0 := by simp

/-- Nonnegativity of `sizeBiasedPMF pM` for nonnegative `pM`. -/
theorem sizeBiasedPMF_nonneg {pM : ℕ → ℝ} (hp : ∀ m : ℕ, 0 ≤ pM m) (m : ℕ) :
    0 ≤ sizeBiasedPMF pM m :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg m) (hp m))
    (tsum_nonneg fun k ↦ mul_nonneg (Nat.cast_nonneg k) (hp k))

/-- Summability of `sizeBiasedPMF pM` when `E[M] = ∑' m, m * pM m` is summable. -/
theorem summable_sizeBiasedPMF {pM : ℕ → ℝ} (hsum : Summable fun m : ℕ ↦ (m : ℝ) * pM m) :
    Summable (sizeBiasedPMF pM) := hsum.div_const _

/-- Normalization `∑' m, sizeBiasedPMF pM m = 1` when `E[M]` is strictly positive. -/
theorem tsum_sizeBiasedPMF_eq_one {pM : ℕ → ℝ} (hpos : 0 < ∑' k : ℕ, (k : ℝ) * pM k) :
    ∑' m : ℕ, sizeBiasedPMF pM m = 1 := by
  simp_rw [sizeBiasedPMF_apply, tsum_div_const, div_self hpos.ne']

/-- Size-biased expectation of `1 / M` over `ℕ`: `∑' m, m⁻¹ * sizeBiasedPMF pM m = (E[M])⁻¹`. -/
theorem tsum_inv_mul_sizeBiasedPMF {pM : ℕ → ℝ} (hp0 : pM 0 = 0) (hp_sum : ∑' m : ℕ, pM m = 1) :
    ∑' m : ℕ, (m : ℝ)⁻¹ * sizeBiasedPMF pM m = (∑' k : ℕ, (k : ℝ) * pM k)⁻¹ := by
  have hterm : ∀ m : ℕ, (m : ℝ)⁻¹ * sizeBiasedPMF pM m = pM m / ∑' k : ℕ, (k : ℝ) * pM k := by
    intro m; rcases eq_or_ne m 0 with rfl | hm
    · simp [hp0]
    · have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
      rw [sizeBiasedPMF_apply]; field_simp [hm_ne]
  simp_rw [hterm, tsum_div_const, hp_sum, one_div]

/-- Positive-integer subtype form `∑' m : {m // 1 ≤ m}, m⁻¹ * sizeBiasedPMF pM m = (E[M])⁻¹`. -/
theorem tsum_subtype_pos_inv_mul_sizeBiasedPMF {pM : ℕ → ℝ} (hp0 : pM 0 = 0)
    (hp_sum : ∑' m : ℕ, pM m = 1) :
    (∑' m : {m : ℕ // 1 ≤ m}, (m.1 : ℝ)⁻¹ * sizeBiasedPMF pM m.1) =
      (∑' k : ℕ, (k : ℝ) * pM k)⁻¹ := by
  rw [← tsum_inv_mul_sizeBiasedPMF hp0 hp_sum]
  refine tsum_subtype_eq_of_support_subset (f := fun m : ℕ ↦ (m : ℝ)⁻¹ * sizeBiasedPMF pM m)
    (s := {m : ℕ | 1 ≤ m}) fun m hm ↦ ?_
  rcases eq_or_ne m 0 with rfl | hm0
  · exact absurd (by simp) (Function.mem_support.mp hm)
  · exact Nat.one_le_iff_ne_zero.mpr hm0

/-- At `τ = 2.7` and `xMin ∈ (0.5, 1)`, `FplA` has mean offspring in `(17 / 14, 17 / 7)`, so it is
supercritical (`1 < E[ξ(∞)]`) while violating `(1 / 10.29) * E[ξ(∞)] > 1`. -/
theorem fplA_totalMeanOffspring_at_tau_27 {p : MechanismLaw .FplA}
    (hx : p.1.xMin ∈ Set.Ioo (0.5 : ℝ) 1) (hτ : p.1.τ = 2.7) (hσ : 0 < p.2.σ) :
    (p.1.τ - 1) * p.1.xMin / (p.1.τ - 2) ∈ Set.Ioo (17 / 14 : ℝ) (17 / 7 : ℝ) ∧
      1 < totalMeanOffspring (s := .FplA) p ∧
      ENNReal.ofReal ((10.29 : ℝ)⁻¹) * totalMeanOffspring (s := .FplA) p < 1 := by
  obtain ⟨hlo, hhi⟩ := hx
  have hx_pos : 0 < p.1.xMin := by linarith
  have hτ_gt2 : 2 < p.1.τ := by linarith
  have hval : (p.1.τ - 1) * p.1.xMin / (p.1.τ - 2) = (17 / 7 : ℝ) * p.1.xMin := by
    rw [hτ]; ring
  refine ⟨by rw [hval]; exact ⟨by linarith, by linarith⟩, ?_, ?_⟩
  · rw [one_lt_totalMeanOffspring_FplA_iff hx_pos hτ_gt2 hσ, hval]; linarith
  · rw [totalMeanOffspring_FplA hx_pos hτ_gt2 hσ, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_lt_one, hval]; linarith

/-- Heuristic collapsed `FexpAP` condition `(1 / meanM) * E[ξ(∞)] > 1 ↔ λ < a + b / meanM`
unifying `λ ≤ a` (`E[ξ(∞)] = ⊤`) and `a < λ` (`E[ξ(∞)] = b / (λ - a)`). -/
theorem one_lt_inv_mul_totalMeanOffspring_FexpAP_iff {p : MechanismLaw .FexpAP} {meanM : ℝ}
    (ha : 0 < p.1.a) (hb : 0 < p.1.b) (hlam : 0 < p.2.1.lam) (hσ : 0 < p.2.2.σ)
    (hM : 0 < meanM) :
    1 < ENNReal.ofReal meanM⁻¹ * totalMeanOffspring (s := .FexpAP) p ↔
      p.2.1.lam < p.1.a + p.1.b / meanM := by
  have hinv : 0 < meanM⁻¹ := inv_pos.mpr hM
  rcases le_or_gt p.2.1.lam p.1.a with hle | hlt
  · rw [totalMeanOffspring_FexpAP_of_le ha hb hlam hle hσ,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hinv).ne']
    exact ⟨fun _ ↦ by linarith [div_pos hb hM], fun _ ↦ ENNReal.one_lt_top⟩
  · rw [totalMeanOffspring_FexpAP_of_lt ha hb hlt hσ, ← ENNReal.ofReal_mul hinv.le,
      ENNReal.one_lt_ofReal, inv_mul_eq_div, div_div, one_lt_div (mul_pos (sub_pos.mpr hlt) hM)]
    exact ⟨fun h ↦ by rw [← sub_lt_iff_lt_add', lt_div_iff₀' hM]; linarith,
      fun h ↦ by linarith [(lt_div_iff₀' hM).mp (sub_lt_iff_lt_add'.mpr h)]⟩

end Papers.arxiv_2404_00793
