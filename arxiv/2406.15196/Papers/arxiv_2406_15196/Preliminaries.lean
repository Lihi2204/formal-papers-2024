module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Kayid, "Stochastic comparisons of
   record values based on their relative aging", arXiv:2406.15196,
   https://arxiv.org/abs/2406.15196. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.TotalPositivity
public import PaperLib.Statistics.Survival.RecordDistributions
public import PaperLib.Statistics.Survival.RelativeAging
public import Mathlib.Probability.ProductMeasure

import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Probability.Independence.InfinitePi

/-!
# Preliminaries for Relative Aging of Record Values

This module formalizes the Section 2 definitions, 1-based upper and lower record laws and
densities, and the shared analytic and total-positivity tools from Section 3 of Mohamed Kayid,
"Stochastic comparisons of record values based on their relative aging" (arXiv:2406.15196):

1. **Relative aging, stochastic orders, and aging classes**: wrappers connecting the paper's
   notations (`relHazardRateOrder`, `relReversedHazardRateOrder`, `hazardRateOrder`,
   `reversedHazardRateOrder`, `stochOrder`, `isIFR`, `isDRHR`) to `ProbabilityTheory`
   definitions.
2. **1-based upper and lower record laws and densities**: `upperRecordLaw`, `lowerRecordLaw`,
   `upperRecordPDF`, and `lowerRecordPDF`, together with invariance across arbitrary i.i.d.
   sequences (`map_nthRecordValue_eq_upperRecordLaw`, `map_nthLowerRecordValue_eq_lowerRecordLaw`),
   survival and CDF series (`survivalFun_upperRecordLaw`, `cdf_lowerRecordLaw`), and Lebesgue
   density representations (`upperRecordLaw_eq_withDensity`, `lowerRecordLaw_eq_withDensity`).
3. **Record-hazard scaling factor `xi`, elasticity `psi`, and ratio kernel `recordRatioKernel`**:
   differentiability and positivity of `xi`, monotonicity of `psi` via reverse-regularity
   expectation monotonicity, monotonicity of `xi m / xi n` via Karlin's `RR_2 * RR_2 → TP_2`
   composition theorem (`psi_le_psi_of_le`, `sup_psi_div_le_one_of_le`), and monotonicity of
   `recordRatioKernel` via `TP_2 * TP_2 → TP_2`.

## Main declarations

* `Papers.arxiv_2406_15196.relHazardRateOrder`,
  `Papers.arxiv_2406_15196.relReversedHazardRateOrder`,
  `Papers.arxiv_2406_15196.hazardRateOrder`,
  `Papers.arxiv_2406_15196.reversedHazardRateOrder`,
  `Papers.arxiv_2406_15196.stochOrder`, `Papers.arxiv_2406_15196.isIFR`,
  `Papers.arxiv_2406_15196.isDRHR`: Section 2 stochastic orders and aging classes.
* `Papers.arxiv_2406_15196.upperRecordLaw`, `Papers.arxiv_2406_15196.lowerRecordLaw`,
  `Papers.arxiv_2406_15196.upperRecordPDF`, `Papers.arxiv_2406_15196.lowerRecordPDF`,
  `Papers.arxiv_2406_15196.survivalFun_upperRecordLaw`,
  `Papers.arxiv_2406_15196.upperRecordLaw_eq_withDensity`,
  `Papers.arxiv_2406_15196.cdf_lowerRecordLaw`,
  `Papers.arxiv_2406_15196.lowerRecordLaw_eq_withDensity`: 1-based record distributions and
  densities.
* `Papers.arxiv_2406_15196.xi`, `Papers.arxiv_2406_15196.xiDeriv`,
  `Papers.arxiv_2406_15196.hasDerivAt_xi`, `Papers.arxiv_2406_15196.psi`,
  `Papers.arxiv_2406_15196.monotoneOn_psi`, `Papers.arxiv_2406_15196.monotoneOn_xi_div`,
  `Papers.arxiv_2406_15196.psi_le_psi_of_le`,
  `Papers.arxiv_2406_15196.sup_psi_div_le_one_of_le`,
  `Papers.arxiv_2406_15196.recordRatioKernel`,
  `Papers.arxiv_2406_15196.monotoneOn_recordRatioKernel`,
  `Papers.arxiv_2406_15196.xi_div_xi_eq_recordRatioKernel`: shared record-hazard factor and
  kernel monotonicity lemmas.

## Source correspondence

Read against `a20243.tex`:

* `\label{sec:2}`: `relHazardRateOrder`, `relReversedHazardRateOrder`, `hazardRateOrder`,
  `reversedHazardRateOrder`, `stochOrder`, `isIFR`, `isDRHR`.
* `\label{eq2}`, `\label{eq3}`: `upperRecordLaw`, `upperRecordPDF`, `survivalFun_upperRecordLaw`,
  `upperRecordLaw_eq_withDensity`.
* `\label{eq6}`, `\label{eq7}`: `lowerRecordLaw`, `lowerRecordPDF`, `cdf_lowerRecordLaw`,
  `lowerRecordLaw_eq_withDensity`.
* `\label{lemm1}`: `xi`, `xiDeriv`, `hasDerivAt_xi`, `psi`, `psi_eq_sum_div`, `monotoneOn_psi`.
* `\label{rem1}`: `monotoneOn_xi_div`, `psi_le_psi_of_le`, `sup_psi_div_le_one_of_le`.
* Proof of `\label{thm1}` and `\label{thm3}`: `recordRatioKernel`,
  `monotoneOn_recordRatioKernel`, `xi_div_xi_eq_recordRatioKernel`.

## Formalization Notes

None.
-/

public section

open Filter Finset Function MeasureTheory PaperLib PaperLib.ProbabilityTheory ProbabilityTheory Set
open scoped ENNReal Topology

namespace Papers.arxiv_2406_15196

/-! ### 1. Section 2 Orders and Aging Classes -/

section SectionTwoDefs

/-- Relative hazard rate order (`X ⪯_c Y`): the hazard-rate ratio `h_X / h_Y` is nondecreasing
on `{t ≥ 0 | 0 < S_μ t ∧ 0 < r_ν t}`. -/
def relHazardRateOrder (μ ν : Measure ℝ) (f g : ℝ → ℝ) : Prop :=
  ProbabilityTheory.RelHazardRateLe μ ν f g

/-- Definitional unfolding of `relHazardRateOrder`. -/
theorem relHazardRateOrder_def {μ ν : Measure ℝ} {f g : ℝ → ℝ} :
    relHazardRateOrder μ ν f g ↔ ProbabilityTheory.RelHazardRateLe μ ν f g :=
  Iff.rfl

/-- Characterization of `relHazardRateOrder`. -/
theorem relHazardRateOrder_iff {μ ν : Measure ℝ} {f g : ℝ → ℝ} :
    relHazardRateOrder μ ν f g ↔ ProbabilityTheory.RelHazardRateLe μ ν f g :=
  Iff.rfl

/-- Relative reversed hazard rate order (`X ⪯_b Y`): the reversed hazard-rate ratio `r_X / r_Y`
is nonincreasing on `{t > 0 | 0 < F_μ t ∧ 0 < τ_ν t}`. -/
def relReversedHazardRateOrder (μ ν : Measure ℝ) (f g : ℝ → ℝ) : Prop :=
  ProbabilityTheory.RelReversedHazardRateLe μ ν f g

/-- Definitional unfolding of `relReversedHazardRateOrder`. -/
theorem relReversedHazardRateOrder_def {μ ν : Measure ℝ} {f g : ℝ → ℝ} :
    relReversedHazardRateOrder μ ν f g ↔ ProbabilityTheory.RelReversedHazardRateLe μ ν f g :=
  Iff.rfl

/-- Characterization of `relReversedHazardRateOrder`. -/
theorem relReversedHazardRateOrder_iff {μ ν : Measure ℝ} {f g : ℝ → ℝ} :
    relReversedHazardRateOrder μ ν f g ↔ ProbabilityTheory.RelReversedHazardRateLe μ ν f g :=
  Iff.rfl

/-- Hazard rate order (`X ⪯_hr Y`). -/
def hazardRateOrder (μ ν : Measure ℝ) : Prop :=
  ProbabilityTheory.HazardRateLe μ ν

/-- Definitional unfolding of `hazardRateOrder`. -/
theorem hazardRateOrder_def {μ ν : Measure ℝ} :
    hazardRateOrder μ ν ↔ ProbabilityTheory.HazardRateLe μ ν :=
  Iff.rfl

/-- Characterization of `hazardRateOrder`. -/
theorem hazardRateOrder_iff {μ ν : Measure ℝ} :
    hazardRateOrder μ ν ↔ ProbabilityTheory.HazardRateLe μ ν :=
  Iff.rfl

/-- Reversed hazard rate order (`X ⪯_rh Y`). -/
def reversedHazardRateOrder (μ ν : Measure ℝ) : Prop :=
  ProbabilityTheory.RevHazardRateLe μ ν

/-- Definitional unfolding of `reversedHazardRateOrder`. -/
theorem reversedHazardRateOrder_def {μ ν : Measure ℝ} :
    reversedHazardRateOrder μ ν ↔ ProbabilityTheory.RevHazardRateLe μ ν :=
  Iff.rfl

/-- Characterization of `reversedHazardRateOrder`. -/
theorem reversedHazardRateOrder_iff {μ ν : Measure ℝ} :
    reversedHazardRateOrder μ ν ↔ ProbabilityTheory.RevHazardRateLe μ ν :=
  Iff.rfl

/-- Usual first-order stochastic order (`X ⪯_st Y`). -/
def stochOrder (μ ν : Measure ℝ) : Prop :=
  ProbabilityTheory.StochOrderLe μ ν

/-- Definitional unfolding of `stochOrder`. -/
theorem stochOrder_def {μ ν : Measure ℝ} :
    stochOrder μ ν ↔ ProbabilityTheory.StochOrderLe μ ν :=
  Iff.rfl

/-- Characterization of `stochOrder`. -/
theorem stochOrder_iff {μ ν : Measure ℝ} :
    stochOrder μ ν ↔ ProbabilityTheory.StochOrderLe μ ν :=
  Iff.rfl

/-- Increasing failure rate (IFR) aging class. -/
def isIFR (μ : Measure ℝ) : Prop :=
  ProbabilityTheory.IsIFR μ

/-- Definitional unfolding of `isIFR`. -/
theorem isIFR_def {μ : Measure ℝ} :
    isIFR μ ↔ ProbabilityTheory.IsIFR μ :=
  Iff.rfl

/-- Characterization of `isIFR`. -/
theorem isIFR_iff {μ : Measure ℝ} :
    isIFR μ ↔ ProbabilityTheory.IsIFR μ :=
  Iff.rfl

/-- Decreasing reversed hazard rate (DRHR) aging class. -/
def isDRHR (μ : Measure ℝ) : Prop :=
  ProbabilityTheory.IsDRHR μ

/-- Definitional unfolding of `isDRHR`. -/
theorem isDRHR_def {μ : Measure ℝ} :
    isDRHR μ ↔ ProbabilityTheory.IsDRHR μ :=
  Iff.rfl

/-- Characterization of `isDRHR`. -/
theorem isDRHR_iff {μ : Measure ℝ} :
    isDRHR μ ↔ ProbabilityTheory.IsDRHR μ :=
  Iff.rfl

end SectionTwoDefs

/-! ### 2. 1-Based Upper and Lower Record Laws and Densities -/

section RecordLaws

/-- Law of the 1-based `m`-th strict upper record value from an i.i.d. sequence with marginal
distribution `μ`, realized on the canonical countable product `Measure.infinitePi`. -/
noncomputable def upperRecordLaw (μ : Measure ℝ) (m : ℕ) : Measure ℝ :=
  (Measure.infinitePi fun _ : ℕ ↦ μ).map (fun y ↦ ProbabilityTheory.nthRecordValue y (m - 1))

/-- Definitional unfolding of `upperRecordLaw`. -/
theorem upperRecordLaw_def (μ : Measure ℝ) (m : ℕ) :
    upperRecordLaw μ m =
      (Measure.infinitePi fun _ : ℕ ↦ μ).map
        (fun y ↦ ProbabilityTheory.nthRecordValue y (m - 1)) := by
  rfl

/-- The 1-based `m`-th upper record law of a probability measure is a probability measure. -/
instance isProbabilityMeasure_upperRecordLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (upperRecordLaw μ m) := by
  rw [upperRecordLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (ProbabilityTheory.measurable_nthRecordValue (m - 1)).aemeasurable).mpr inferInstance

/-- Any i.i.d. sequence with common marginal law `μ` induces `upperRecordLaw μ m` as the law of
its `(m - 1)`-th strict upper record value. -/
theorem map_nthRecordValue_eq_upperRecordLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (m : ℕ) :
    P.map (fun ω ↦ nthRecordValue (fun i ↦ X i ω) (m - 1)) = upperRecordLaw μ m := by
  have hX_pi : HasLaw (fun ω i ↦ X i ω) (Measure.infinitePi fun _ : ℕ ↦ μ) P :=
    hind.hasLaw_infinitePi hlaw (aemeasurable_pi_iff.mpr fun j ↦ (hlaw j).aemeasurable)
  have hrec : HasLaw (fun y : ℕ → ℝ ↦ nthRecordValue y (m - 1)) (upperRecordLaw μ m)
      (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    ⟨(measurable_nthRecordValue (m - 1)).aemeasurable, rfl⟩
  exact (hrec.fun_comp hX_pi).map_eq

/-- Law of the 1-based `m`-th strict lower record value from an i.i.d. sequence with marginal
distribution `μ`, realized on the canonical countable product `Measure.infinitePi`. -/
noncomputable def lowerRecordLaw (μ : Measure ℝ) (m : ℕ) : Measure ℝ :=
  (Measure.infinitePi fun _ : ℕ ↦ μ).map
    (fun y ↦ ProbabilityTheory.nthLowerRecordValue y (m - 1))

/-- Definitional unfolding of `lowerRecordLaw`. -/
theorem lowerRecordLaw_def (μ : Measure ℝ) (m : ℕ) :
    lowerRecordLaw μ m =
      (Measure.infinitePi fun _ : ℕ ↦ μ).map
        (fun y ↦ ProbabilityTheory.nthLowerRecordValue y (m - 1)) := by
  rfl

/-- The 1-based `m`-th lower record law of a probability measure is a probability measure. -/
instance isProbabilityMeasure_lowerRecordLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (m : ℕ) :
    IsProbabilityMeasure (lowerRecordLaw μ m) := by
  rw [lowerRecordLaw_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (ProbabilityTheory.measurable_nthLowerRecordValue (m - 1)).aemeasurable).mpr inferInstance

/-- Any i.i.d. sequence with common marginal law `μ` induces `lowerRecordLaw μ m` as the law of
its `(m - 1)`-th strict lower record value. -/
theorem map_nthLowerRecordValue_eq_lowerRecordLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {μ : Measure ℝ} {X : ℕ → Ω → ℝ}
    (hind : iIndepFun X P) (hlaw : ∀ j, HasLaw (X j) μ P) (m : ℕ) :
    P.map (fun ω ↦ nthLowerRecordValue (fun i ↦ X i ω) (m - 1)) = lowerRecordLaw μ m := by
  have hX_pi : HasLaw (fun ω i ↦ X i ω) (Measure.infinitePi fun _ : ℕ ↦ μ) P :=
    hind.hasLaw_infinitePi hlaw (aemeasurable_pi_iff.mpr fun j ↦ (hlaw j).aemeasurable)
  have hrec : HasLaw (fun y : ℕ → ℝ ↦ nthLowerRecordValue y (m - 1)) (lowerRecordLaw μ m)
      (Measure.infinitePi fun _ : ℕ ↦ μ) :=
    ⟨(measurable_nthLowerRecordValue (m - 1)).aemeasurable, rfl⟩
  exact (hrec.fun_comp hX_pi).map_eq

/-- Lebesgue probability density function of the 1-based `m`-th upper record value for an
absolutely continuous distribution `μ` with density `f`. -/
noncomputable def upperRecordPDF (μ : Measure ℝ) (f : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (-Real.log (ProbabilityTheory.survivalFun μ x)) ^ (m - 1) / ((m - 1).factorial : ℝ) * f x

/-- Definitional unfolding of `upperRecordPDF`. -/
theorem upperRecordPDF_def (μ : Measure ℝ) (f : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    upperRecordPDF μ f m x =
      (-Real.log (ProbabilityTheory.survivalFun μ x)) ^ (m - 1) / ((m - 1).factorial : ℝ) *
        f x := by
  rfl

/-- `upperRecordPDF` is nonnegative wherever `f` is nonnegative. -/
theorem upperRecordPDF_nonneg {μ : Measure ℝ} {f : ℝ → ℝ} {m : ℕ} {x : ℝ} (hf : 0 ≤ f x) :
    0 ≤ upperRecordPDF μ f m x := by
  rw [upperRecordPDF_def]
  have hlog : 0 ≤ -Real.log (survivalFun μ x) :=
    neg_nonneg.mpr (Real.log_nonpos (survivalFun_nonneg μ x) (survivalFun_le_one μ x))
  exact mul_nonneg (div_nonneg (pow_nonneg hlog _) (Nat.cast_nonneg _)) hf

/-- `upperRecordPDF μ f m` is measurable whenever `f` is measurable. -/
@[fun_prop]
theorem measurable_upperRecordPDF {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (upperRecordPDF μ f m) := by
  change Measurable fun x ↦
    (-Real.log (survivalFun μ x)) ^ (m - 1) / ((m - 1).factorial : ℝ) * f x
  exact (((((Real.measurable_log.comp (measurable_survivalFun μ)).neg).pow_const
    (m - 1)).div_const _).mul hf)

private lemma iIndepFun_eval_infinitePi_real (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    iIndepFun (fun j (y : ℕ → ℝ) ↦ y j) (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  TauCeti.Probability.iIndepFun_eval_infinitePi _

private lemma hasLaw_eval_infinitePi_real (μ : Measure ℝ) [IsProbabilityMeasure μ] (j : ℕ) :
    HasLaw (fun y : ℕ → ℝ ↦ y j) μ (Measure.infinitePi fun _ : ℕ ↦ μ) :=
  ⟨(measurable_pi_apply j).aemeasurable, Measure.infinitePi_map_eval _ j⟩

/-- Closed-form survival function of the 1-based `m`-th upper record law (`1 ≤ m`) under
continuous marginal CDF. -/
theorem survivalFun_upperRecordLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    survivalFun (upperRecordLaw μ m) x =
      survivalFun μ x *
        ∑ k ∈ Finset.range m, (-Real.log (survivalFun μ x)) ^ k / (k.factorial : ℝ) := by
  have hsurv := survivalFun_map_nthRecordValue_eq (iIndepFun_eval_infinitePi_real μ)
    (hasLaw_eval_infinitePi_real μ) hcont (m - 1) x
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ μ).map
      (fun ω ↦ nthRecordValue (fun i ↦ ω i) (m - 1)) = upperRecordLaw μ m := by
    rw [upperRecordLaw_def]
  rw [hmap, Nat.sub_add_cancel hm] at hsurv
  rw [hsurv]
  split_ifs with hpos
  · rfl
  · have h0 : survivalFun μ x = 0 := le_antisymm (not_lt.mp hpos) (survivalFun_nonneg μ x)
    rw [h0, zero_mul]

/-- Lebesgue density presentation of the 1-based `m`-th upper record law (`1 ≤ m`) when `μ` has
nonnegative density `f`. -/
theorem upperRecordLaw_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {m : ℕ} (hm : 1 ≤ m) :
    upperRecordLaw μ m = volume.withDensity fun x ↦ ENNReal.ofReal (upperRecordPDF μ f m x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [upperRecordLaw_def, Nat.add_sub_cancel_left]
  have hdens := map_nthRecordValue_eq_withDensity_of_eq_withDensity
    (iIndepFun_eval_infinitePi_real μ) (hasLaw_eval_infinitePi_real μ) hμ hfm hnn k
  convert hdens using 3 with x
  rw [upperRecordPDF_def, Nat.add_sub_cancel_left]

/-- Lebesgue probability density function of the 1-based `m`-th lower record value for an
absolutely continuous distribution `μ` with density `f`. -/
noncomputable def lowerRecordPDF (μ : Measure ℝ) (f : ℝ → ℝ) (m : ℕ) (x : ℝ) : ℝ :=
  (-Real.log (ProbabilityTheory.cdf μ x)) ^ (m - 1) / ((m - 1).factorial : ℝ) * f x

/-- Definitional unfolding of `lowerRecordPDF`. -/
theorem lowerRecordPDF_def (μ : Measure ℝ) (f : ℝ → ℝ) (m : ℕ) (x : ℝ) :
    lowerRecordPDF μ f m x =
      (-Real.log (ProbabilityTheory.cdf μ x)) ^ (m - 1) / ((m - 1).factorial : ℝ) * f x := by
  rfl

/-- `lowerRecordPDF` is nonnegative wherever `f` is nonnegative. -/
theorem lowerRecordPDF_nonneg {μ : Measure ℝ} {f : ℝ → ℝ} {m : ℕ} {x : ℝ} (hf : 0 ≤ f x) :
    0 ≤ lowerRecordPDF μ f m x := by
  rw [lowerRecordPDF_def]
  have hlog : 0 ≤ -Real.log (cdf μ x) :=
    neg_nonneg.mpr (Real.log_nonpos (cdf_nonneg μ x) (cdf_le_one μ x))
  exact mul_nonneg (div_nonneg (pow_nonneg hlog _) (Nat.cast_nonneg _)) hf

/-- `lowerRecordPDF μ f m` is measurable whenever `f` is measurable. -/
@[fun_prop]
theorem measurable_lowerRecordPDF {μ : Measure ℝ} {f : ℝ → ℝ} (hf : Measurable f) (m : ℕ) :
    Measurable (lowerRecordPDF μ f m) := by
  change Measurable fun x ↦ (-Real.log (cdf μ x)) ^ (m - 1) / ((m - 1).factorial : ℝ) * f x
  exact (((((Real.measurable_log.comp (monotone_cdf μ).measurable).neg).pow_const
    (m - 1)).div_const _).mul hf)

/-- Closed-form CDF of the 1-based `m`-th lower record law (`1 ≤ m`) under continuous marginal
CDF. -/
theorem cdf_lowerRecordLaw {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hcont : Continuous (cdf μ)) {m : ℕ} (hm : 1 ≤ m) (x : ℝ) :
    cdf (lowerRecordLaw μ m) x =
      cdf μ x * ∑ k ∈ Finset.range m, (-Real.log (cdf μ x)) ^ k / (k.factorial : ℝ) := by
  have hcdf := cdf_map_nthLowerRecordValue_eq_of_iIndepFun (iIndepFun_eval_infinitePi_real μ)
    (hasLaw_eval_infinitePi_real μ) hcont (m - 1) x
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ μ).map
      (fun ω ↦ nthLowerRecordValue (fun i ↦ ω i) (m - 1)) = lowerRecordLaw μ m := by
    rw [lowerRecordLaw_def]
  rw [hmap, Nat.sub_add_cancel hm] at hcdf
  rw [hcdf]
  split_ifs with hpos
  · rfl
  · have h0 : cdf μ x = 0 := le_antisymm (not_lt.mp hpos) (cdf_nonneg μ x)
    rw [h0, zero_mul]

/-- Lebesgue density presentation of the 1-based `m`-th lower record law (`1 ≤ m`) when `μ` has
nonnegative density `f`. -/
theorem lowerRecordLaw_eq_withDensity {μ : Measure ℝ} [IsProbabilityMeasure μ] {f : ℝ → ℝ}
    (hμ : μ = volume.withDensity fun x ↦ ENNReal.ofReal (f x)) (hfm : AEMeasurable f)
    (hnn : 0 ≤ᵐ[volume] f) {m : ℕ} (hm : 1 ≤ m) :
    lowerRecordLaw μ m = volume.withDensity fun x ↦ ENNReal.ofReal (lowerRecordPDF μ f m x) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [lowerRecordLaw_def, Nat.add_sub_cancel_left]
  have hdens := map_nthLowerRecordValue_eq_withDensity_of_eq_withDensity
    (iIndepFun_eval_infinitePi_real μ) (hasLaw_eval_infinitePi_real μ) hμ hfm hnn k
  convert hdens using 3 with x
  rw [lowerRecordPDF_def, Nat.add_sub_cancel_left]

end RecordLaws

/-! ### 3. Shared Record-Hazard Factor `xi`, `psi`, and Ratio Kernel `K` -/

section RecordFactors

/-- Record-hazard scaling factor `(n - 1)! * ∑_{i=0}^{n-1} (-log u)^{i - n + 1} / i!`. -/
noncomputable def xi (n : ℕ) (u : ℝ) : ℝ :=
  ((n - 1).factorial : ℝ) *
    ∑ i ∈ Finset.range n, (-Real.log u) ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ)

/-- Definitional unfolding of `xi`. -/
theorem xi_def (n : ℕ) (u : ℝ) :
    xi n u = ((n - 1).factorial : ℝ) *
      ∑ i ∈ Finset.range n, (-Real.log u) ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ) := by
  rfl

/-- At `n = 1`, `xi 1 u = 1` identically. -/
@[simp]
theorem xi_one (u : ℝ) : xi 1 u = 1 := by
  simp [xi_def]

/-- Polynomial-quotient representation of `xi n u` for `1 ≤ n` and `u ∈ (0, 1)`. -/
theorem xi_eq_div {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    xi n u =
      ((n - 1).factorial : ℝ) *
        (∑ i ∈ Finset.range n, (-Real.log u) ^ i / (i.factorial : ℝ)) /
        (-Real.log u) ^ (n - 1) := by
  have hlog : -Real.log u ≠ 0 := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).ne'
  rw [xi_def, mul_div_assoc, Finset.sum_div]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hexp : (i : ℤ) - (n : ℤ) + 1 = (i : ℤ) - ((n - 1 : ℕ) : ℤ) := by omega
  rw [hexp, zpow_sub₀ hlog, zpow_natCast, zpow_natCast]
  ring

/-- `xi n u` is strictly positive for `1 ≤ n` and `u ∈ (0, 1)`. -/
theorem xi_pos {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 < xi n u := by
  rw [xi_eq_div hn hu]
  have hlog : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  have hsum : 0 < ∑ i ∈ Finset.range n, (-Real.log u) ^ i / (i.factorial : ℝ) := by
    refine Finset.sum_pos' (fun i _ ↦ div_nonneg (pow_nonneg hlog.le i) (Nat.cast_nonneg _)) ?_
    refine ⟨0, Finset.mem_range.mpr hn, by norm_num⟩
  have hfac : (0 : ℝ) < ((n - 1).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  exact div_pos (mul_pos hfac hsum) (pow_pos hlog _)

/-- Explicit derivative formula for `xi n` on `(0, 1)`. -/
noncomputable def xiDeriv (n : ℕ) (u : ℝ) : ℝ :=
  ((n - 1).factorial : ℝ) *
    (∑ i ∈ Finset.range n,
      ((n : ℝ) - (i : ℝ) - 1) * (-Real.log u) ^ ((i : ℤ) - (n : ℤ)) / (i.factorial : ℝ)) / u

/-- Definitional unfolding of `xiDeriv`. -/
theorem xiDeriv_def (n : ℕ) (u : ℝ) :
    xiDeriv n u =
      ((n - 1).factorial : ℝ) *
        (∑ i ∈ Finset.range n,
          ((n : ℝ) - (i : ℝ) - 1) * (-Real.log u) ^ ((i : ℤ) - (n : ℤ)) / (i.factorial : ℝ)) /
        u := by
  rfl

/-- `xi n` has derivative `xiDeriv n u` at every `u ∈ (0, 1)` (for `1 ≤ n`). -/
theorem hasDerivAt_xi {n : ℕ} (hn : 1 ≤ n) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt (xi n) (xiDeriv n u) u := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  intro u hu
  have hlog_ne : -Real.log u ≠ 0 := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).ne'
  have hlog_deriv : HasDerivAt (fun t ↦ -Real.log t) (-u⁻¹) u :=
    (Real.hasDerivAt_log hu.1.ne').neg
  have hterm : ∀ i ∈ Finset.range (1 + k),
      HasDerivAt (fun t ↦ (-Real.log t) ^ ((i : ℤ) - (k : ℤ)) / (i.factorial : ℝ))
        (((1 + k : ℕ) - (i : ℝ) - 1) * (-Real.log u) ^ ((i : ℤ) - ((1 + k : ℕ) : ℤ)) /
          (i.factorial : ℝ) / u) u := by
    intro i _
    have hz := (hasDerivAt_zpow ((i : ℤ) - (k : ℤ)) (-Real.log u) (Or.inl hlog_ne)).comp u
      hlog_deriv
    have hdiv : HasDerivAt (fun t ↦ (-Real.log t) ^ ((i : ℤ) - (k : ℤ)) / (i.factorial : ℝ))
        (((((i : ℤ) - (k : ℤ) : ℤ) : ℝ) * (-Real.log u) ^ ((i : ℤ) - (k : ℤ) - 1) * (-u⁻¹)) /
          (i.factorial : ℝ)) u := by
      simpa only [Function.comp_def] using hz.div_const (i.factorial : ℝ)
    have hsub : (i : ℤ) - (k : ℤ) - 1 = (i : ℤ) - ((1 + k : ℕ) : ℤ) := by omega
    have hval : ((((i : ℤ) - (k : ℤ) : ℤ) : ℝ) *
        (-Real.log u) ^ ((i : ℤ) - (k : ℤ) - 1) * (-u⁻¹)) / (i.factorial : ℝ) =
        (((1 + k : ℕ) : ℝ) - (i : ℝ) - 1) * (-Real.log u) ^ ((i : ℤ) - ((1 + k : ℕ) : ℤ)) /
          (i.factorial : ℝ) / u := by
      rw [hsub]
      push_cast
      ring
    exact hval ▸ hdiv
  have hsum := (HasDerivAt.fun_sum hterm).const_mul (k.factorial : ℝ)
  have hxi_eq : xi (1 + k) = fun y ↦ (k.factorial : ℝ) *
      ∑ i ∈ Finset.range (1 + k), (-Real.log y) ^ ((i : ℤ) - (k : ℤ)) / (i.factorial : ℝ) := by
    funext y
    rw [xi_def, Nat.add_sub_cancel_left]
    refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
    have hexp : (i : ℤ) - ((1 + k : ℕ) : ℤ) + 1 = (i : ℤ) - (k : ℤ) := by omega
    rw [hexp]
  rw [hxi_eq]
  convert hsum using 1
  rw [xiDeriv_def, Nat.add_sub_cancel_left, mul_div_assoc, Finset.sum_div]

/-- `xiDeriv n u` is nonnegative for all `n : ℕ` and `u ∈ (0, 1)`. -/
theorem xiDeriv_nonneg (n : ℕ) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) : 0 ≤ xiDeriv n u := by
  have hlog : 0 ≤ -Real.log u := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).le
  rw [xiDeriv_def]
  refine div_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i hi ↦ ?_)) hu.1.le
  have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
  have hcoeff : 0 ≤ (n : ℝ) - (i : ℝ) - 1 := by linarith
  exact div_nonneg (mul_nonneg hcoeff (zpow_nonneg hlog _)) (Nat.cast_nonneg _)

/-- Normalized logarithmic elasticity `psi n u = u * xiDeriv n u / xi n u`. -/
noncomputable def psi (n : ℕ) (u : ℝ) : ℝ :=
  u * xiDeriv n u / xi n u

/-- Definitional unfolding of `psi`. -/
theorem psi_def (n : ℕ) (u : ℝ) : psi n u = u * xiDeriv n u / xi n u := by rfl

/-- At `n = 1`, `psi 1 u = 0` identically. -/
@[simp]
theorem psi_one (u : ℝ) : psi 1 u = 0 := by
  simp [psi_def, xiDeriv_def]

/-- `psi n u` is nonnegative for `1 ≤ n` and `u ∈ (0, 1)`. -/
theorem psi_nonneg {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 ≤ psi n u := by
  rw [psi_def]
  exact div_nonneg (mul_nonneg hu.1.le (xiDeriv_nonneg n hu)) (xi_pos hn hu).le

/-- `psi n u` is strictly positive for `2 ≤ n` and `u ∈ (0, 1)`. -/
theorem psi_pos {n : ℕ} (hn : 2 ≤ n) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < psi n u := by
  have hlog : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
  have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
    linarith
  have hsum_pos : 0 < ∑ i ∈ Finset.range n,
      ((n : ℝ) - (i : ℝ) - 1) * (-Real.log u) ^ ((i : ℤ) - (n : ℤ)) / (i.factorial : ℝ) := by
    refine Finset.sum_pos' (fun i hi ↦ ?_) ⟨0, Finset.mem_range.mpr (by omega), ?_⟩
    · have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
      exact div_nonneg (mul_nonneg (by linarith) (zpow_nonneg hlog.le _)) (Nat.cast_nonneg _)
    · simp only [Nat.cast_zero, sub_zero, zero_sub, Nat.factorial_zero, Nat.cast_one, div_one]
      exact mul_pos hn1 (zpow_pos hlog _)
  have hderiv_pos : 0 < xiDeriv n u := by
    rw [xiDeriv_def]
    exact div_pos (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) hsum_pos) hu.1
  rw [psi_def]
  exact div_pos (mul_pos hu.1 hderiv_pos) (xi_pos (by omega) hu)

/-- Normalized sum-quotient expansion of `psi n u` on `(0, 1)`. -/
theorem psi_eq_sum_div {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    psi n u =
      (∑ i ∈ Finset.range n,
        ((n : ℝ) - (i : ℝ) - 1) * (-Real.log u) ^ ((i : ℤ) - (n : ℤ)) / (i.factorial : ℝ)) /
        (∑ i ∈ Finset.range n, (-Real.log u) ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [psi_def, xiDeriv_def, xi_def, Nat.add_sub_cancel_left]
  have hu_cancel : u * ((k.factorial : ℝ) *
      (∑ i ∈ Finset.range (1 + k),
        (((1 + k : ℕ) : ℝ) - (i : ℝ) - 1) * (-Real.log u) ^ ((i : ℤ) - ((1 + k : ℕ) : ℤ)) /
          (i.factorial : ℝ)) / u) =
      (k.factorial : ℝ) *
        ∑ i ∈ Finset.range (1 + k),
          (((1 + k : ℕ) : ℝ) - (i : ℝ) - 1) * (-Real.log u) ^ ((i : ℤ) - ((1 + k : ℕ) : ℤ)) /
            (i.factorial : ℝ) := by
    field_simp [hu.1.ne']
  rw [hu_cancel, mul_div_mul_left _ _ hfac]

private lemma psi_eq_inv_mul_sum_div {n : ℕ} (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    psi n u = (-Real.log u)⁻¹ *
      ((∑ i ∈ Finset.range n, ((-Real.log u) ^ i / (i.factorial : ℝ)) *
          ((n : ℝ) - (i : ℝ) - 1)) /
        (∑ i ∈ Finset.range n, (-Real.log u) ^ i / (i.factorial : ℝ))) := by
  have hlog : -Real.log u ≠ 0 := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).ne'
  have hnum : ∑ i ∈ Finset.range n,
      ((n : ℝ) - (i : ℝ) - 1) * (-Real.log u) ^ ((i : ℤ) - (n : ℤ)) / (i.factorial : ℝ) =
      (-Real.log u)⁻¹ * (-Real.log u) ^ (-((n - 1 : ℕ) : ℤ)) *
        ∑ i ∈ Finset.range n,
          ((-Real.log u) ^ i / (i.factorial : ℝ)) * ((n : ℝ) - (i : ℝ) - 1) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : (i : ℤ) - (n : ℤ) = -1 + (-((n - 1 : ℕ) : ℤ) + (i : ℤ)) := by omega
    rw [hexp, zpow_add₀ hlog, zpow_add₀ hlog, zpow_neg_one, zpow_natCast]
    ring
  have hden : ∑ i ∈ Finset.range n,
      (-Real.log u) ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ) =
      (-Real.log u) ^ (-((n - 1 : ℕ) : ℤ)) *
        ∑ i ∈ Finset.range n, (-Real.log u) ^ i / (i.factorial : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hexp : (i : ℤ) - (n : ℤ) + 1 = -((n - 1 : ℕ) : ℤ) + (i : ℤ) := by omega
    rw [hexp, zpow_add₀ hlog, zpow_natCast]
    ring
  have hpow_ne : (-Real.log u) ^ (-((n - 1 : ℕ) : ℤ)) ≠ 0 := zpow_ne_zero _ hlog
  rw [psi_eq_sum_div hn hu, hnum, hden]
  field_simp [hlog, hpow_ne]

/-- For every `1 ≤ n`, `psi n` is monotone nondecreasing on `(0, 1)`. -/
theorem monotoneOn_psi {n : ℕ} (hn : 1 ≤ n) : MonotoneOn (psi n) (Set.Ioo (0 : ℝ) 1) := by
  let p : ℕ → ℝ → ℝ := fun i u ↦ (-Real.log u) ^ i / (i.factorial : ℝ)
  let f : ℕ → ℝ := fun i ↦ (n : ℝ) - (i : ℝ) - 1
  have hp_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < ∑ i ∈ Finset.range n, p i u := fun u hu ↦ by
    have hlog : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
    refine Finset.sum_pos'
      (fun i _ ↦ div_nonneg (pow_nonneg hlog.le i) (Nat.cast_nonneg _))
      ⟨0, Finset.mem_range.mpr hn, by simp [p]⟩
  have hp_rr2 : ∀ ⦃i₁ i₂⦄, i₁ < n → i₂ < n → i₁ ≤ i₂ →
      ∀ ⦃u₁ u₂⦄, u₁ ∈ Set.Ioo (0 : ℝ) 1 → u₂ ∈ Set.Ioo (0 : ℝ) 1 → u₁ ≤ u₂ →
        p i₁ u₁ * p i₂ u₂ ≤ p i₁ u₂ * p i₂ u₁ := by
    intro i₁ i₂ _ _ hij u₁ u₂ hu₁ hu₂ hu
    have hrr := Convex.neg_log_pow_rr2 hij hu₁.1 hu hu₂.2.le
    have hfac : (0 : ℝ) < (i₁.factorial : ℝ) * (i₂.factorial : ℝ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
    dsimp only [p]
    calc ((-Real.log u₁) ^ i₁ / (i₁.factorial : ℝ)) *
            ((-Real.log u₂) ^ i₂ / (i₂.factorial : ℝ))
        = ((-Real.log u₁) ^ i₁ * (-Real.log u₂) ^ i₂) /
            ((i₁.factorial : ℝ) * (i₂.factorial : ℝ)) := by ring
      _ ≤ ((-Real.log u₁) ^ i₂ * (-Real.log u₂) ^ i₁) /
            ((i₁.factorial : ℝ) * (i₂.factorial : ℝ)) := div_le_div_of_nonneg_right hrr hfac.le
      _ = ((-Real.log u₂) ^ i₁ / (i₁.factorial : ℝ)) *
            ((-Real.log u₁) ^ i₂ / (i₂.factorial : ℝ)) := by ring
  have hf_anti : AntitoneOn f (Set.Iio n) := fun i _ j _ hij ↦ by
    dsimp only [f]
    gcongr
  have hG_mono := Convex.monotoneOn_sum_mul_div_of_rr2_antitone n p f (Set.Ioo (0 : ℝ) 1)
    hp_pos hp_rr2 hf_anti
  have hG_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      0 ≤ (∑ i ∈ Finset.range n, p i u * f i) / (∑ i ∈ Finset.range n, p i u) := by
    intro u hu
    have hlog : 0 ≤ -Real.log u := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).le
    refine div_nonneg (Finset.sum_nonneg fun i hi ↦ mul_nonneg ?_ ?_) (hp_pos u hu).le
    · exact div_nonneg (pow_nonneg hlog i) (Nat.cast_nonneg _)
    · have hin : (i : ℝ) + 1 ≤ n := by exact_mod_cast Finset.mem_range.mp hi
      dsimp only [f]
      linarith
  have hH_mono : MonotoneOn (fun u ↦ (-Real.log u)⁻¹) (Set.Ioo (0 : ℝ) 1) := by
    intro u₁ hu₁ u₂ hu₂ hu
    have hlog₂ : 0 < -Real.log u₂ := neg_pos.mpr (Real.log_neg hu₂.1 hu₂.2)
    exact inv_anti₀ hlog₂ (neg_le_neg (Real.log_le_log hu₁.1 hu))
  have hH_nonneg : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ (-Real.log u)⁻¹ := fun u hu ↦
    inv_nonneg.mpr (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le))
  intro u₁ hu₁ u₂ hu₂ hu
  rw [psi_eq_inv_mul_sum_div hn hu₁, psi_eq_inv_mul_sum_div hn hu₂]
  exact mul_le_mul (hH_mono hu₁ hu₂ hu) (hG_mono hu₁ hu₂ hu) (hG_nonneg u₁ hu₁) (hH_nonneg u₂ hu₂)

private lemma factorial_sub_mul_factorial_le (d : ℕ) {i₁ i₂ : ℕ} (hd : d ≤ i₁) (hi : i₁ ≤ i₂) :
    (i₂ - d).factorial * i₁.factorial ≤ (i₁ - d).factorial * i₂.factorial := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  induction k with
  | zero => simp
  | succ k ih =>
    have hd_k : d ≤ i₁ + k := hd.trans (Nat.le_add_right i₁ k)
    have hsub : i₁ + (k + 1) - d = (i₁ + k - d) + 1 := by omega
    rw [hsub, Nat.factorial_succ, show i₁ + (k + 1) = (i₁ + k) + 1 by omega, Nat.factorial_succ]
    calc ((i₁ + k - d) + 1) * (i₁ + k - d).factorial * i₁.factorial
        = ((i₁ + k - d) + 1) * ((i₁ + k - d).factorial * i₁.factorial) := by ring
      _ ≤ (i₁ + k + 1) * ((i₁ - d).factorial * (i₁ + k).factorial) :=
          Nat.mul_le_mul (by omega) (ih (by omega))
      _ = (i₁ - d).factorial * ((i₁ + k + 1) * (i₁ + k).factorial) := by ring

private lemma inv_factorial_sub_mul_inv_factorial_le (d : ℕ) {i₁ i₂ : ℕ} (hd : d ≤ i₁)
    (hi : i₁ ≤ i₂) :
    ((i₁ - d).factorial : ℝ)⁻¹ * (i₂.factorial : ℝ)⁻¹ ≤
      ((i₂ - d).factorial : ℝ)⁻¹ * (i₁.factorial : ℝ)⁻¹ := by
  have hnat : ((i₂ - d).factorial : ℝ) * (i₁.factorial : ℝ) ≤
      ((i₁ - d).factorial : ℝ) * (i₂.factorial : ℝ) := by
    exact_mod_cast factorial_sub_mul_factorial_le d hd hi
  have h1 : (0 : ℝ) < ((i₂ - d).factorial : ℝ) * (i₁.factorial : ℝ) :=
    mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
  rw [← mul_inv, ← mul_inv]
  exact inv_anti₀ h1 hnat

/-- For `1 ≤ n ≤ m`, the ratio `u ↦ xi m u / xi n u` is monotone nondecreasing on `(0, 1)`. -/
theorem monotoneOn_xi_div {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    MonotoneOn (fun u ↦ xi m u / xi n u) (Set.Ioo (0 : ℝ) 1) := by
  let d : ℕ := m - n
  let q : ℝ → ℕ → ℝ := fun x i ↦
    if x = 0 then (if d ≤ i then ((i - d).factorial : ℝ)⁻¹ else 0) else (i.factorial : ℝ)⁻¹
  let w : ℕ → ℝ → ℝ := fun i u ↦ (-Real.log u) ^ i
  let K : ℝ → ℝ → ℝ := fun x u ↦ ∑ i ∈ Finset.range m, q x i * w i u
  have hq_nn : ∀ x ∈ ({0, 1} : Set ℝ), ∀ i ∈ Finset.range m, 0 ≤ q x i := by
    intro x _ i _
    dsimp only [q]
    split_ifs <;> positivity
  have hq_rr2 : ∀ ⦃x₁ x₂⦄, x₁ ∈ ({0, 1} : Set ℝ) → x₂ ∈ ({0, 1} : Set ℝ) → x₁ ≤ x₂ →
      ∀ ⦃i₁ i₂⦄, i₁ ∈ Finset.range m → i₂ ∈ Finset.range m → i₁ ≤ i₂ →
        q x₁ i₁ * q x₂ i₂ ≤ q x₁ i₂ * q x₂ i₁ := by
    intro x₁ x₂ hx₁ hx₂ hx i₁ i₂ _ _ hij
    rcases Set.mem_insert_iff.mp hx₁ with rfl | hx₁ <;>
      rcases Set.mem_insert_iff.mp hx₂ with rfl | hx₂
    · rw [mul_comm]
    · rw [Set.mem_singleton_iff.mp hx₂]
      dsimp only [q]
      simp only [ite_true, one_ne_zero, ite_false]
      by_cases hd₁ : d ≤ i₁
      · have hd₂ : d ≤ i₂ := hd₁.trans hij
        rw [ite_eq_left hd₁, ite_eq_left hd₂]
        exact inv_factorial_sub_mul_inv_factorial_le d hd₁ hij
      · rw [ite_eq_right hd₁, zero_mul]
        positivity
    · rw [Set.mem_singleton_iff.mp hx₁] at hx
      linarith
    · rw [Set.mem_singleton_iff.mp hx₁, Set.mem_singleton_iff.mp hx₂, mul_comm]
  have hw_nn : ∀ i ∈ Finset.range m, ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ w i u := fun i _ u hu ↦
    pow_nonneg (neg_nonneg.mpr (Real.log_nonpos hu.1.le hu.2.le)) i
  have hw_rr2 : ∀ ⦃i₁ i₂⦄, i₁ ∈ Finset.range m → i₂ ∈ Finset.range m → i₁ ≤ i₂ →
      ∀ ⦃u₁ u₂⦄, u₁ ∈ Set.Ioo (0 : ℝ) 1 → u₂ ∈ Set.Ioo (0 : ℝ) 1 → u₁ ≤ u₂ →
        w i₁ u₁ * w i₂ u₂ ≤ w i₁ u₂ * w i₂ u₁ := by
    intro i₁ i₂ _ _ hij u₁ u₂ hu₁ hu₂ hu
    dsimp only [w]
    rw [mul_comm ((-Real.log u₂) ^ i₁)]
    exact Convex.neg_log_pow_rr2 hij hu₁.1 hu hu₂.2.le
  have hK_tp2 : TauCeti.IsTP2On K {0, 1} (Set.Ioo (0 : ℝ) 1) :=
    Convex.isTP2On_sum_mul_finset_of_rr2 (Finset.range m) q w {0, 1} (Set.Ioo (0 : ℝ) 1)
      hq_nn hq_rr2 hw_nn hw_rr2
  have hK0_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < K 0 u := fun u hu ↦ by
    have hlog : 0 < -Real.log u := neg_pos.mpr (Real.log_neg hu.1 hu.2)
    refine Finset.sum_pos' (fun i hi ↦ mul_nonneg (hq_nn 0 (by simp) i hi) (hw_nn i hi u hu))
      ⟨d, Finset.mem_range.mpr (by omega), ?_⟩
    dsimp only [q, w]
    rw [ite_eq_left rfl, ite_eq_left le_rfl, Nat.sub_self, Nat.factorial_zero, Nat.cast_one,
      inv_one, one_mul]
    exact pow_pos hlog d
  have hK1_nn : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 ≤ K 1 u := fun u hu ↦
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hq_nn 1 (by simp) i hi) (hw_nn i hi u hu)
  have hK_mono : MonotoneOn (fun u ↦ K 1 u / K 0 u) (Set.Ioo (0 : ℝ) 1) :=
    (Convex.isTP2On_pair_iff_monotoneOn_div zero_lt_one hK0_pos hK1_nn).mp hK_tp2
  have hfac_nn : 0 ≤ ((m - 1).factorial : ℝ) / ((n - 1).factorial : ℝ) := by positivity
  have heq : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      xi m u / xi n u = ((m - 1).factorial : ℝ) / ((n - 1).factorial : ℝ) * (K 1 u / K 0 u) := by
    intro u hu
    have hlog : -Real.log u ≠ 0 := (neg_pos.mpr (Real.log_neg hu.1 hu.2)).ne'
    have hm1 : 1 ≤ m := hn.trans hnm
    have hnum_eq : K 1 u = ∑ i ∈ Finset.range m, (-Real.log u) ^ i / (i.factorial : ℝ) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [q, w, div_eq_mul_inv]
      ring
    have hden_eq : K 0 u =
        (-Real.log u) ^ d * ∑ i ∈ Finset.range n, (-Real.log u) ^ i / (i.factorial : ℝ) := by
      have hsplit : Finset.range m = Finset.range d ∪ Finset.Ico d m := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range d) (Finset.Ico d m) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦
          not_lt_of_ge (Finset.mem_Ico.mp h2).1 (Finset.mem_range.mp h1)
      have hzero : ∑ i ∈ Finset.range d, q 0 i * w i u = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hid : ¬ d ≤ i := not_le.mpr (Finset.mem_range.mp hi)
          simp [q, hid]
      have hshift : ∑ i ∈ Finset.Ico d m, q 0 i * w i u =
          (-Real.log u) ^ d * ∑ k ∈ Finset.range n, (-Real.log u) ^ k / (k.factorial : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ ↦ i - d) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
          (fun k hk ↦ ⟨k + d, Finset.mem_Ico.mpr ⟨Nat.le_add_left d k, by
            have := Finset.mem_range.mp hk; omega⟩, by omega⟩) (fun i hi ↦ ?_)
        · have hi' := Finset.mem_Ico.mp hi
          exact Finset.mem_range.mpr (by omega)
        · have h1 := (Finset.mem_Ico.mp hi₁).1
          have h2 := (Finset.mem_Ico.mp hi₂).1
          omega
        · have hid : d ≤ i := (Finset.mem_Ico.mp hi).1
          dsimp only [q, w]
          rw [ite_eq_left rfl, ite_eq_left hid, div_eq_mul_inv,
            show (-Real.log u) ^ i = (-Real.log u) ^ d * (-Real.log u) ^ (i - d) by
              rw [← pow_add, Nat.add_sub_cancel' hid]]
          ring
      dsimp only [K]
      rw [hsplit, Finset.sum_union hdisj, hzero, zero_add, hshift]
    rw [xi_eq_div hm1 hu, xi_eq_div hn hu, hnum_eq, hden_eq]
    have hpow : (-Real.log u) ^ (m - 1) = (-Real.log u) ^ (n - 1) * (-Real.log u) ^ d := by
      rw [← pow_add]
      congr 1
      omega
    rw [hpow]
    have hpow_n : (-Real.log u) ^ (n - 1) ≠ 0 := pow_ne_zero _ hlog
    have hpow_d : (-Real.log u) ^ d ≠ 0 := pow_ne_zero _ hlog
    field_simp [hpow_n, hpow_d]
  intro u₁ hu₁ u₂ hu₂ hu
  dsimp only
  rw [heq u₁ hu₁, heq u₂ hu₂]
  exact mul_le_mul_of_nonneg_left (hK_mono hu₁ hu₂ hu) hfac_nn

/-- Monotonicity of `psi n u` in the record index `n`: `psi n u ≤ psi m u` for `1 ≤ n ≤ m`
and `u ∈ (0, 1)`. -/
theorem psi_le_psi_of_le {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, psi n u ≤ psi m u := by
  intro u hu
  have hm : 1 ≤ m := hn.trans hnm
  have hxm := xi_pos hm hu
  have hxn := xi_pos hn hu
  have hderiv : HasDerivAt (fun t ↦ xi m t / xi n t)
      ((xiDeriv m u * xi n u - xi m u * xiDeriv n u) / (xi n u) ^ 2) u :=
    (hasDerivAt_xi hm u hu).div (hasDerivAt_xi hn u hu) hxn.ne'
  have htend := hderiv.tendsto_slope_zero_right
  have hev_mem : ∀ᶠ t : ℝ in 𝓝[>] 0, u + t ∈ Set.Ioo (0 : ℝ) 1 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ u + t) 0 :=
      (continuous_const.add continuous_id).continuousAt
    have hnhds : ∀ᶠ t : ℝ in 𝓝 0, u + t ∈ Set.Ioo (0 : ℝ) 1 :=
      hcont.eventually_mem (isOpen_Ioo.mem_nhds (by simpa using hu))
    exact hnhds.filter_mono nhdsWithin_le_nhds
  have hev_nonneg :
      ∀ᶠ t : ℝ in 𝓝[>] 0, 0 ≤ t⁻¹ • (xi m (u + t) / xi n (u + t) - xi m u / xi n u) := by
    filter_upwards [hev_mem, self_mem_nhdsWithin] with t ht (ht_pos : 0 < t)
    have hmono := monotoneOn_xi_div hn hnm hu ht (by linarith)
    rw [smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr ht_pos.le) (sub_nonneg.mpr hmono)
  have hderiv_nn : 0 ≤ (xiDeriv m u * xi n u - xi m u * xiDeriv n u) / (xi n u) ^ 2 :=
    ge_of_tendsto htend hev_nonneg
  have hcross : xi m u * xiDeriv n u ≤ xiDeriv m u * xi n u := by
    have hnum_nn : 0 ≤ xiDeriv m u * xi n u - xi m u * xiDeriv n u := by
      have hmul := mul_nonneg hderiv_nn (sq_pos_of_pos hxn).le
      rwa [div_mul_cancel₀ _ (sq_pos_of_pos hxn).ne'] at hmul
    linarith
  rw [psi_def, psi_def, div_le_div_iff₀ hxn hxm]
  nlinarith [hu.1]

/-- Bound `psi n u ≤ 1 * psi m u` for `1 ≤ n ≤ m` and `u ∈ (0, 1)`. -/
theorem sup_psi_div_le_one_of_le {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1, psi n u ≤ 1 * psi m u := by
  intro u hu
  rw [one_mul]
  exact psi_le_psi_of_le hn hnm u hu

/-- Ratio kernel `K(u) = (∑_{i=0}^{n-1} u^{i-n+1}/i!) / (∑_{i=0}^{m-1} u^{i-m+1}/i!)` appearing
in the comparison of `m`-th and `n`-th record hazard rates. -/
noncomputable def recordRatioKernel (m n : ℕ) (u : ℝ) : ℝ :=
  (∑ i ∈ Finset.range n, u ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ)) /
    (∑ i ∈ Finset.range m, u ^ ((i : ℤ) - (m : ℤ) + 1) / (i.factorial : ℝ))

/-- Definitional unfolding of `recordRatioKernel`. -/
theorem recordRatioKernel_def (m n : ℕ) (u : ℝ) :
    recordRatioKernel m n u =
      (∑ i ∈ Finset.range n, u ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ)) /
        (∑ i ∈ Finset.range m, u ^ ((i : ℤ) - (m : ℤ) + 1) / (i.factorial : ℝ)) := by
  rfl

/-- `recordRatioKernel m n` is monotone nondecreasing on `(0, ∞)` for `1 ≤ n ≤ m`. -/
theorem monotoneOn_recordRatioKernel {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    MonotoneOn (recordRatioKernel m n) (Set.Ioi (0 : ℝ)) := by
  let d : ℕ := m - n
  let Q : ℝ → ℕ → ℝ := fun x i ↦
    if x = 0 then (i.factorial : ℝ)⁻¹ else if d ≤ i then ((i - d).factorial : ℝ)⁻¹ else 0
  let W : ℕ → ℝ → ℝ := fun i u ↦ u ^ i
  let Qstar : ℝ → ℝ → ℝ := fun x u ↦ ∑ i ∈ Finset.range m, Q x i * W i u
  have hQ_nn : ∀ x ∈ ({0, 1} : Set ℝ), ∀ i ∈ Finset.range m, 0 ≤ Q x i := by
    intro x _ i _
    dsimp only [Q]
    split_ifs <;> positivity
  have hQ_tp2 : ∀ ⦃x₁ x₂⦄, x₁ ∈ ({0, 1} : Set ℝ) → x₂ ∈ ({0, 1} : Set ℝ) → x₁ ≤ x₂ →
      ∀ ⦃i₁ i₂⦄, i₁ ∈ Finset.range m → i₂ ∈ Finset.range m → i₁ ≤ i₂ →
        Q x₁ i₂ * Q x₂ i₁ ≤ Q x₁ i₁ * Q x₂ i₂ := by
    intro x₁ x₂ hx₁ hx₂ hx i₁ i₂ _ _ hij
    rcases Set.mem_insert_iff.mp hx₁ with rfl | hx₁ <;>
      rcases Set.mem_insert_iff.mp hx₂ with rfl | hx₂
    · rw [mul_comm]
    · rw [Set.mem_singleton_iff.mp hx₂]
      dsimp only [Q]
      simp only [ite_true, one_ne_zero, ite_false]
      by_cases hd₁ : d ≤ i₁
      · have hd₂ : d ≤ i₂ := hd₁.trans hij
        rw [ite_eq_left hd₁, ite_eq_left hd₂, mul_comm ((i₂.factorial : ℝ)⁻¹),
          mul_comm ((i₁.factorial : ℝ)⁻¹)]
        exact inv_factorial_sub_mul_inv_factorial_le d hd₁ hij
      · rw [ite_eq_right hd₁, mul_zero]
        positivity
    · rw [Set.mem_singleton_iff.mp hx₁] at hx
      linarith
    · rw [Set.mem_singleton_iff.mp hx₁, Set.mem_singleton_iff.mp hx₂, mul_comm]
  have hW_nn : ∀ i ∈ Finset.range m, ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ W i u :=
    fun i _ u (hu : 0 < u) ↦ pow_nonneg hu.le i
  have hW_tp2 : ∀ ⦃i₁ i₂⦄, i₁ ∈ Finset.range m → i₂ ∈ Finset.range m → i₁ ≤ i₂ →
      ∀ ⦃u₁ u₂⦄, u₁ ∈ Set.Ioi (0 : ℝ) → u₂ ∈ Set.Ioi (0 : ℝ) → u₁ ≤ u₂ →
        W i₁ u₂ * W i₂ u₁ ≤ W i₁ u₁ * W i₂ u₂ := by
    intro i₁ i₂ _ _ hij u₁ u₂ (hu₁ : 0 < u₁) _ hu
    dsimp only [W]
    rw [mul_comm (u₂ ^ i₁)]
    exact Convex.nat_pow_tp2 hij hu₁.le hu
  have hQstar_tp2 : TauCeti.IsTP2On Qstar {0, 1} (Set.Ioi (0 : ℝ)) :=
    Convex.isTP2On_sum_mul_finset (Finset.range m) Q W {0, 1} (Set.Ioi (0 : ℝ))
      hQ_nn hQ_tp2 hW_nn hW_tp2
  have hQ0_pos : ∀ u ∈ Set.Ioi (0 : ℝ), 0 < Qstar 0 u := fun u (hu : 0 < u) ↦ by
    refine Finset.sum_pos' (fun i hi ↦ mul_nonneg (hQ_nn 0 (by simp) i hi) (hW_nn i hi u hu))
      ⟨0, Finset.mem_range.mpr (by omega), by simp [Q, W]⟩
  have hQ1_nn : ∀ u ∈ Set.Ioi (0 : ℝ), 0 ≤ Qstar 1 u := fun u hu ↦
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hQ_nn 1 (by simp) i hi) (hW_nn i hi u hu)
  have hmono := (Convex.isTP2On_pair_iff_monotoneOn_div zero_lt_one hQ0_pos hQ1_nn).mp hQstar_tp2
  have heq : ∀ u ∈ Set.Ioi (0 : ℝ), recordRatioKernel m n u = Qstar 1 u / Qstar 0 u := by
    intro u (hu : 0 < u)
    have hu_ne : u ≠ 0 := hu.ne'
    have hpow_ne : u ^ (m - 1) ≠ 0 := pow_ne_zero _ hu_ne
    have hnum_eq : u ^ (m - 1) *
        ∑ i ∈ Finset.range n, u ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ) = Qstar 1 u := by
      have hsplit : Finset.range m = Finset.range d ∪ Finset.Ico d m := by
        ext i; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
      have hdisj : Disjoint (Finset.range d) (Finset.Ico d m) :=
        Finset.disjoint_left.mpr fun i h1 h2 ↦
          not_lt_of_ge (Finset.mem_Ico.mp h2).1 (Finset.mem_range.mp h1)
      have hzero : ∑ i ∈ Finset.range d, Q 1 i * W i u = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hid : ¬ d ≤ i := not_le.mpr (Finset.mem_range.mp hi)
          simp [Q, hid]
      have hshift : u ^ (m - 1) *
          ∑ i ∈ Finset.range n, u ^ ((i : ℤ) - (n : ℤ) + 1) / (i.factorial : ℝ) =
          ∑ j ∈ Finset.Ico d m, Q 1 j * W j u := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun i _ ↦ i + d)
          (fun i hi ↦ Finset.mem_Ico.mpr ⟨Nat.le_add_left d i, by
            have := Finset.mem_range.mp hi; omega⟩)
          (fun _ _ _ _ h ↦ by omega)
          (fun j hj ↦ ⟨j - d, Finset.mem_range.mpr (by
            have := Finset.mem_Ico.mp hj; omega), by
            have := Finset.mem_Ico.mp hj; omega⟩)
          (fun i _ ↦ ?_)
        have hid : d ≤ i + d := Nat.le_add_left d i
        dsimp only [Q, W]
        rw [ite_eq_right one_ne_zero, ite_eq_left hid, Nat.add_sub_cancel, ← zpow_natCast u (m - 1),
          ← zpow_natCast u (i + d)]
        have hexp : ((i : ℤ) - (n : ℤ) + 1) + ((m - 1 : ℕ) : ℤ) = ((i + d : ℕ) : ℤ) := by omega
        rw [div_eq_mul_inv, mul_left_comm, ← mul_assoc, ← zpow_add₀ hu_ne, hexp, mul_comm]
      dsimp only [Qstar]
      rw [hsplit, Finset.sum_union hdisj, hzero, zero_add, hshift]
    have hden_eq : u ^ (m - 1) *
        ∑ i ∈ Finset.range m, u ^ ((i : ℤ) - (m : ℤ) + 1) / (i.factorial : ℝ) = Qstar 0 u := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [Q, W]
      rw [ite_eq_left rfl, ← zpow_natCast u (m - 1), ← zpow_natCast u i]
      have hexp : ((i : ℤ) - (m : ℤ) + 1) + ((m - 1 : ℕ) : ℤ) = (i : ℤ) := by omega
      rw [div_eq_mul_inv, mul_left_comm, ← mul_assoc, ← zpow_add₀ hu_ne, hexp, mul_comm]
    rw [recordRatioKernel_def, ← hnum_eq, ← hden_eq, mul_div_mul_left _ _ hpow_ne]
  intro u₁ hu₁ u₂ hu₂ hu
  rw [heq u₁ hu₁, heq u₂ hu₂]
  exact hmono hu₁ hu₂ hu

/-- Relation between `xi n u / xi m u` and `recordRatioKernel m n (-Real.log u)` for `u ∈ (0, 1)`.
-/
theorem xi_div_xi_eq_recordRatioKernel {m n : ℕ} (hn : 1 ≤ n) (hnm : n ≤ m) :
    ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      xi n u / xi m u =
        ((n - 1).factorial : ℝ) / ((m - 1).factorial : ℝ) *
          recordRatioKernel m n (-Real.log u) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  intro u _
  rw [xi_def, xi_def, recordRatioKernel_def, mul_div_mul_comm]

end RecordFactors

end Papers.arxiv_2406_15196
