module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp J. di Dio, "Absolutely Continuous
   Representing Measures of Moment Sequences with an Emphasis on the Regularity of the
   Densities", arXiv:2411.03145v1, https://arxiv.org/abs/2411.03145. Original paper copyright (c)
   2024 Philipp J. di Dio, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2411_03145.CompactUnitCube
public import Papers.arxiv_2411_03145.CompactUnitCubeMultiv
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.MeasureTheory.VectorMeasure.WithDensity

/-!
# Smooth Regularity of Compactly Supported Densities (`C^r([0, 1])`)

This module formalizes the univariate higher-regularity results of Section 3 (`lines 660–726`) of
Philipp J. di Dio, *"Absolutely Continuous Representing Measures of Moment Sequences with an
Emphasis on the Regularity of the Densities"* (`arXiv:2411.03145v1`), proved under standard Lean
axioms. Theorem 3.7 on `[-1/2, 1/2]^n` appears in
`Papers.arxiv_2411_03145.CompactCenteredCube`.

## Main declarations

* `Papers.arxiv_2411_03145.HasGlobalDistDerivOrder`,
  `Papers.arxiv_2411_03145.unitIntervalAntiderivStep`,
  `Papers.arxiv_2411_03145.unitIntervalIterAntideriv`,
  `Papers.arxiv_2411_03145.crAbsCont_right_endpoint_counterexample`,
  `Papers.arxiv_2411_03145.crAbsCont_unitInterval_iff`,
  `Papers.arxiv_2411_03145.crAbsCont_unitInterval_nonneg`,
  `Papers.arxiv_2411_03145.eqOn_Icc_of_forall_integral_pow_mul_eq`.

## Source correspondence

* Antiderivatives and Corollary 3.6 (`\label{eq:antiDeriv}`,
  lines 661–711): `Papers.arxiv_2411_03145.HasGlobalDistDerivOrder`,
  `Papers.arxiv_2411_03145.unitIntervalAntiderivStep`,
  `Papers.arxiv_2411_03145.unitIntervalIterAntideriv`,
  `Papers.arxiv_2411_03145.crAbsCont_right_endpoint_counterexample`,
  `Papers.arxiv_2411_03145.crAbsCont_unitInterval_iff`,
  `Papers.arxiv_2411_03145.crAbsCont_unitInterval_nonneg`.

## Formalization notes

* **Corollary 3.6 (`\label{cor:CrAbsCont}`, lines 679–711, `arXiv:2411.03145v1`)**: Condition (i)
  omits vanishing at `x ≥ 1` (equivalently `f(x) = 0` for `x ≥ 1`), permitting the ramp
  `f(x) = max 0 (min x 1)` whose global 2nd distributional derivative is `δ_0 - δ_1` and whose
  2nd moment derivative `((∂^2 s)_{i+2}) = i + 1` is unbounded in `L¹` Bernstein variation
  (`crAbsCont_right_endpoint_counterexample`). Requiring `∀ x ≥ 1, f x = 0` yields the sharp
  equivalence `crAbsCont_unitInterval_iff`.
-/

public section
noncomputable section

namespace Papers.arxiv_2411_03145

open MeasureTheory Filter Function Metric Set Topology
open scoped NNReal ContDiff Polynomial

/-! ### 1. Global Distributional Derivatives, Iterated Antiderivatives, and Corollary 3.6 -/

section CrAbsContUnitInterval

/-- Global distributional derivative of order `m` of `f : ℝ → ℝ` equal to a signed Radon measure
`μ : RadonSignedMeasure unitInterval` supported on `[0, 1]`. -/
def HasGlobalDistDerivOrder (m : ℕ) (f : ℝ → ℝ)
    (μ : RadonSignedMeasure unitInterval) : Prop :=
  LocallyIntegrable f volume ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (-1 : ℝ) ^ m * ∫ x : ℝ, f x * iteratedDeriv m φ x =
        ∫ᵛ x : unitInterval, φ (x : ℝ)
          ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]

/-- Definitional unfolding of `Papers.arxiv_2411_03145.HasGlobalDistDerivOrder`. -/
theorem hasGlobalDistDerivOrder_def (m : ℕ) (f : ℝ → ℝ)
    (μ : RadonSignedMeasure unitInterval) :
    HasGlobalDistDerivOrder m f μ = (LocallyIntegrable f volume ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (-1 : ℝ) ^ m * ∫ x : ℝ, f x * iteratedDeriv m φ x =
          ∫ᵛ x : unitInterval, φ (x : ℝ)
            ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) := by rfl

@[simp, grind =]
theorem hasGlobalDistDerivOrder_iff {m : ℕ} {f : ℝ → ℝ}
    {μ : RadonSignedMeasure unitInterval} :
    HasGlobalDistDerivOrder m f μ ↔ LocallyIntegrable f volume ∧
      ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
        (-1 : ℝ) ^ m * ∫ x : ℝ, f x * iteratedDeriv m φ x =
          ∫ᵛ x : unitInterval, φ (x : ℝ)
            ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by rfl

/-- Zero-extended integration step `T g x := ∫ y in (0 : ℝ)..x, g y` when `0 < x` (and `0` for
`x ≤ 0`). -/
def unitIntervalAntiderivStep (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then ∫ y in (0 : ℝ)..x, g y else 0

/-- Definitional unfolding of `Papers.arxiv_2411_03145.unitIntervalAntiderivStep`. -/
theorem unitIntervalAntiderivStep_def (g : ℝ → ℝ) :
    unitIntervalAntiderivStep g = fun x ↦ if 0 < x then ∫ y in (0 : ℝ)..x, g y else 0 := by rfl

@[simp, grind =]
theorem unitIntervalAntiderivStep_apply (g : ℝ → ℝ) (x : ℝ) :
    unitIntervalAntiderivStep g x = if 0 < x then ∫ y in (0 : ℝ)..x, g y else 0 := by rfl

/-- Iterated `m`-fold antiderivative of `g` on `ℝ`, starting from `0` on `(-∞, 0]`. -/
def unitIntervalIterAntideriv (m : ℕ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  (unitIntervalAntiderivStep^[m] g) x

/-- Definitional unfolding of `Papers.arxiv_2411_03145.unitIntervalIterAntideriv`. -/
theorem unitIntervalIterAntideriv_def (m : ℕ) (g : ℝ → ℝ) :
    unitIntervalIterAntideriv m g = unitIntervalAntiderivStep^[m] g := by rfl

@[simp, grind =]
theorem unitIntervalIterAntideriv_zero (g : ℝ → ℝ) (x : ℝ) :
    unitIntervalIterAntideriv 0 g x = g x := by rfl

@[simp, grind =]
theorem unitIntervalIterAntideriv_succ (m : ℕ) (g : ℝ → ℝ) (x : ℝ) :
    unitIntervalIterAntideriv (m + 1) g x =
      unitIntervalAntiderivStep (unitIntervalIterAntideriv m g) x := by
  rw [unitIntervalIterAntideriv_def, Function.iterate_succ_apply',
    ← unitIntervalIterAntideriv_def]

private lemma unitIntervalAntiderivStep_of_nonpos {g : ℝ → ℝ} {x : ℝ} (hx : x ≤ 0) :
    unitIntervalAntiderivStep g x = 0 := by
  simp [unitIntervalAntiderivStep_apply, not_lt_of_ge hx]

private lemma integral_Icc_eq_unitInterval {h : ℝ → ℝ} :
    (∫ x in Set.Icc (0 : ℝ) 1, h x) = ∫ x : unitInterval, h (x : ℝ) := by
  rw [← unitInterval.measurePreserving_coe.integral_comp unitInterval.measurableEmbedding_coe h]

private lemma not_mem_Icc_zero_one {h : ℝ → ℝ}
    (h0 : ∀ x ≤ 0, h x = 0) (h1 : ∀ x ≥ 1, h x = 0) :
    ∀ x ∉ Set.Icc (0 : ℝ) 1, h x = 0 := fun x hx ↦
  (not_and_or.mp hx).elim (fun hlt ↦ h0 x (le_of_not_ge hlt)) (fun hgt ↦ h1 x (le_of_not_ge hgt))

private lemma smooth_bump_on_Icc (r : ℝ) :
    ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ HasCompactSupport χ ∧ ∀ x ∈ Set.Icc (-r) r, χ x = 1 := by
  let R : ℝ := max r 1
  let b : ContDiffBump (0 : ℝ) :=
    ⟨R, R + 1, lt_of_lt_of_le zero_lt_one (le_max_right r 1), lt_add_one R⟩
  refine ⟨b, b.contDiff, b.hasCompactSupport, fun x hx ↦ b.one_of_mem_closedBall ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le]
  exact ⟨(neg_le_neg (le_max_left r 1)).trans hx.1, hx.2.trans (le_max_left r 1)⟩

private lemma test_smooth_extension_of_support_Icc {m : ℕ} {f : ℝ → ℝ}
    {μ : RadonSignedMeasure unitInterval}
    (hf_supp : ∀ x : ℝ, x ∉ Set.Icc (0 : ℝ) 1 → f x = 0)
    (hglobal : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (-1 : ℝ) ^ m * ∫ x : ℝ, f x * iteratedDeriv m φ x =
        ∫ᵛ x : unitInterval, φ (x : ℝ) ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure])
    {ψ : ℝ → ℝ} (hψ : ContDiff ℝ ∞ ψ) :
    (-1 : ℝ) ^ m * ∫ x in Set.Icc (0 : ℝ) 1, f x * iteratedDeriv m ψ x =
      ∫ᵛ x : unitInterval, ψ (x : ℝ) ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
  obtain ⟨χ, hχ_sm, hχ_comp, hχ_one⟩ := smooth_bump_on_Icc 2
  let φ : ℝ → ℝ := fun x ↦ χ x * ψ x
  have hφ_eq_on : Set.EqOn φ ψ (Metric.ball 0 2) := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hx
    simp [φ, hχ_one x ⟨by linarith [hx.1], by linarith [hx.2]⟩]
  have hderiv_eq := hφ_eq_on.iteratedDeriv_of_isOpen isOpen_ball m
  have hsub : Set.Icc (0 : ℝ) 1 ⊆ Metric.ball (0 : ℝ) 2 := fun x hx ↦ by
    rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h_all_eq : (fun x : ℝ ↦ f x * iteratedDeriv m φ x) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ f x * iteratedDeriv m ψ x) := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx, hderiv_eq (hsub hx)]
    · rw [Set.indicator_of_notMem hx, hf_supp x hx, zero_mul]
  have hunit_eq : (fun x : unitInterval ↦ φ (x : ℝ)) = fun x : unitInterval ↦ ψ (x : ℝ) :=
    funext fun x ↦ hφ_eq_on (hsub x.2)
  have hmain := hglobal φ (hχ_sm.mul hψ) hχ_comp.mul_right
  rw [h_all_eq, integral_indicator measurableSet_Icc] at hmain
  simpa only [hunit_eq] using hmain

private lemma unitIntervalAntiderivStep_eq_primitive {g : ℝ → ℝ}
    (hg_supp : ∀ x : ℝ, x ≤ 0 → g x = 0) :
    unitIntervalAntiderivStep g = fun x ↦ ∫ y in (0 : ℝ)..x, g y := by
  ext x; by_cases hx : 0 < x
  · simp [unitIntervalAntiderivStep_apply, hx]
  · simp only [unitIntervalAntiderivStep_apply, hx, ite_false]
    rw [intervalIntegral.integral_symm, intervalIntegral.integral_of_le (not_lt.mp hx),
      eq_comm, neg_eq_zero]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hg_supp y hy.2

private lemma continuous_unitIntervalAntiderivStep {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_supp : ∀ x : ℝ, x ≤ 0 → g x = 0) :
    Continuous (unitIntervalAntiderivStep g) :=
  unitIntervalAntiderivStep_eq_primitive hg_supp ▸
    intervalIntegral.continuous_primitive (fun _ _ ↦ hg_int.intervalIntegrable) 0

private lemma hasDerivAt_unitIntervalAntiderivStep {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_supp : ∀ x : ℝ, x ≤ 0 → g x = 0)
    (hg_cont : Continuous g) (x : ℝ) :
    HasDerivAt (unitIntervalAntiderivStep g) (g x) x :=
  unitIntervalAntiderivStep_eq_primitive hg_supp ▸
    intervalIntegral.integral_hasDerivAt_right hg_int.intervalIntegrable
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter hg_cont.continuousAt

private lemma unitIntervalAntiderivStep_support_Icc {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_supp1 : ∀ x ≥ 1, g x = 0)
    (hG1 : unitIntervalAntiderivStep g 1 = 0) :
    ∀ x ∉ Set.Icc (0 : ℝ) 1, unitIntervalAntiderivStep g x = 0 := fun x hx ↦ by
  rcases not_and_or.mp hx with hlt | hgt
  · exact unitIntervalAntiderivStep_of_nonpos (le_of_not_ge hlt)
  · have hge1 : 1 ≤ x := le_of_not_ge hgt
    have hgt0 : 0 < x := lt_of_lt_of_le zero_lt_one hge1
    have hG1' : (∫ y in (0 : ℝ)..1, g y) = 0 := by simpa [unitIntervalAntiderivStep_apply] using hG1
    rw [unitIntervalAntiderivStep_apply, ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hgt0),
      ← intervalIntegral.integral_add_adjacent_intervals hg_int.intervalIntegrable
        hg_int.intervalIntegrable, hG1', zero_add, intervalIntegral.integral_of_le hge1]
    exact setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ hg_supp1 y hy.1.le

private lemma unitIntervalAntiderivStep_eq_setIntegral_unitInterval {g : ℝ → ℝ}
    {x : unitInterval} :
    unitIntervalAntiderivStep g (x : ℝ) =
      ∫ y in Set.Iic x, g (y : ℝ) ∂(volume : Measure unitInterval) := by
  have hpre : (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Icc (0 : ℝ) (x : ℝ) = Set.Iic x := by
    ext y; simp [Subtype.coe_le_coe, y.2.1]
  rw [← hpre, unitInterval.measurePreserving_coe.setIntegral_preimage_emb
    unitInterval.measurableEmbedding_coe g (Set.Icc (0 : ℝ) (x : ℝ)),
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc le_rfl x.2.2),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le x.2.1]
  by_cases hx0 : (0 : ℝ) < x
  · simp [unitIntervalAntiderivStep_apply, hx0]
  · rw [le_antisymm (not_lt.mp hx0) x.2.1, unitIntervalAntiderivStep_of_nonpos le_rfl,
      intervalIntegral.integral_same]

private lemma setIntegral_Ici_unitInterval_eq {h : ℝ → ℝ} (y : unitInterval) :
    (∫ x in Set.Ici y, h (x : ℝ) ∂(volume : Measure unitInterval)) = ∫ t in (y : ℝ)..1, h t := by
  have hpre : (Subtype.val : unitInterval → ℝ) ⁻¹' Set.Icc (y : ℝ) 1 = Set.Ici y := by
    ext z; simp [Subtype.coe_le_coe, z.2.2]
  rw [← hpre, unitInterval.measurePreserving_coe.setIntegral_preimage_emb
    unitInterval.measurableEmbedding_coe h (Set.Icc (y : ℝ) 1),
    Measure.restrict_restrict measurableSet_Icc,
    Set.inter_eq_self_of_subset_left (Set.Icc_subset_Icc y.2.1 le_rfl),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le y.2.2]

private lemma integral_unitIntervalAntiderivStep_mul_cont {g h H : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_supp0 : ∀ x ≤ 0, g x = 0)
    (hg_supp1 : ∀ x ≥ 1, g x = 0) (hG1 : unitIntervalAntiderivStep g 1 = 0)
    (hh_cont : Continuous h)
    (hH_int : ∀ y : unitInterval,
      (∫ x in Set.Ici y, h (x : ℝ) ∂(volume : Measure unitInterval)) = H (y : ℝ)) :
    (∫ x : ℝ, unitIntervalAntiderivStep g x * h x) = ∫ y : ℝ, g y * H y := by
  have hg_not_Icc := not_mem_Icc_zero_one hg_supp0 hg_supp1
  have hG_not_Icc := unitIntervalAntiderivStep_support_Icc hg_int hg_supp1 hG1
  have h_ind_eq (F : ℝ → ℝ) (hF : ∀ x ∉ Set.Icc (0 : ℝ) 1, F x = 0) :
      (∫ x : ℝ, F x) = ∫ x : unitInterval, F (x : ℝ) := by
    have heq : F = (Set.Icc (0 : ℝ) 1).indicator F := by
      ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx, hF]
    conv_lhs => rw [heq, integral_indicator measurableSet_Icc]
    exact integral_Icc_eq_unitInterval (h := F)
  rw [h_ind_eq _ fun x hx ↦ by rw [hG_not_Icc x hx, zero_mul],
    h_ind_eq _ fun y hy ↦ by rw [hg_not_Icc y hy, zero_mul]]
  let gU : unitInterval → ℝ := fun y ↦ g (y : ℝ)
  let hU : unitInterval → ℝ := fun x ↦ h (x : ℝ)
  have hgU_int : Integrable gU volume :=
    (unitInterval.measurePreserving_coe.integrable_comp_emb
      unitInterval.measurableEmbedding_coe).mpr hg_int.integrableOn
  have hhU_cont : Continuous hU := hh_cont.comp continuous_subtype_val
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hhU_cont.continuousOn
  let S : Set (unitInterval × unitInterval) := {p | p.2 ≤ p.1}
  let K : unitInterval × unitInterval → ℝ := S.indicator fun p ↦ gU p.2 * hU p.1
  have hK_meas : AEStronglyMeasurable K (volume.prod volume) :=
    ((hgU_int.1.comp_snd).mul
      ((hhU_cont.measurable.comp measurable_fst).aestronglyMeasurable)).indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  have hK_int : Integrable K (volume.prod volume) := by
    refine Integrable.mono' ((hgU_int.norm.const_mul (max M 0)).comp_snd volume) hK_meas
      (.of_forall fun p ↦ ?_)
    change ‖K p‖ ≤ max M 0 * ‖gU p.2‖
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    by_cases hpS : p ∈ S
    · dsimp only [K]; rw [Set.indicator_of_mem hpS, abs_mul, mul_comm (max M 0)]
      exact mul_le_mul_of_nonneg_left
        ((Real.norm_eq_abs _ ▸ hM p.1 (Set.mem_univ _)).trans (le_max_left M 0)) (abs_nonneg _)
    · dsimp only [K]; rw [Set.indicator_of_notMem hpS, abs_zero]
      exact mul_nonneg (le_max_right M 0) (abs_nonneg _)
  have hlhs_fub : (∫ x : unitInterval, unitIntervalAntiderivStep g (x : ℝ) * h (x : ℝ)) =
      ∫ p : unitInterval × unitInterval, K p ∂(volume.prod volume) := by
    rw [integral_prod K hK_int]; refine integral_congr_ae (.of_forall fun x ↦ ?_)
    have hKx : (fun y : unitInterval ↦ K (x, y)) = (Set.Iic x).indicator fun y ↦ gU y * hU x := by
      ext y; dsimp only [K, S]; by_cases h : y ≤ x <;> simp [h]
    change unitIntervalAntiderivStep g (x : ℝ) * hU x = ∫ y : unitInterval, K (x, y) ∂volume
    rw [unitIntervalAntiderivStep_eq_setIntegral_unitInterval, ← integral_mul_const, hKx,
      integral_indicator measurableSet_Iic]
  have hrhs_fub : (∫ y : unitInterval, g (y : ℝ) * H (y : ℝ)) =
      ∫ p : unitInterval × unitInterval, K p ∂(volume.prod volume) := by
    rw [integral_prod_symm K hK_int]; refine integral_congr_ae (.of_forall fun y ↦ ?_)
    have hKy : (fun x : unitInterval ↦ K (x, y)) = (Set.Ici y).indicator fun x ↦ gU y * hU x := by
      ext x; dsimp only [K, S]; by_cases h : y ≤ x <;> simp [h]
    change gU y * H (y : ℝ) = ∫ x : unitInterval, K (x, y) ∂volume
    rw [hKy, ← hH_int y, integral_indicator measurableSet_Ici, ← integral_const_mul]
  exact hlhs_fub.trans hrhs_fub.symm

private lemma integral_unitIntervalAntiderivStep_mul_deriv {g φ : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_supp0 : ∀ x ≤ 0, g x = 0)
    (hg_supp1 : ∀ x ≥ 1, g x = 0) (hG1 : unitIntervalAntiderivStep g 1 = 0)
    (hφ_sm : ContDiff ℝ ∞ φ) :
    -(∫ x : ℝ, unitIntervalAntiderivStep g x * deriv φ x) = ∫ x : ℝ, g x * φ x := by
  have hIci (y : unitInterval) :
      (∫ x in Set.Ici y, deriv φ (x : ℝ) ∂(volume : Measure unitInterval)) = φ 1 - φ (y : ℝ) := by
    rw [setIntegral_Ici_unitInterval_eq]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ (hφ_sm.differentiable (by simp) x).hasDerivAt)
      ((hφ_sm.continuous_deriv (by simp)).intervalIntegrable (y : ℝ) 1)
  have hfub := integral_unitIntervalAntiderivStep_mul_cont hg_int hg_supp0 hg_supp1 hG1
    (hφ_sm.continuous_deriv (by simp)) (H := fun t ↦ φ 1 - φ t) hIci
  have hg_not_Icc := not_mem_Icc_zero_one hg_supp0 hg_supp1
  have hg_phi_int : Integrable (fun y ↦ g y * φ y) volume := by
    have hmul_eq : (fun y : ℝ ↦ g y * φ y) = (Set.Icc (0 : ℝ) 1).indicator (fun y ↦ g y * φ y) := by
      ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy, hg_not_Icc]
    rw [hmul_eq, integrable_indicator_iff measurableSet_Icc]
    exact hg_int.integrableOn.mul_continuousOn hφ_sm.continuous.continuousOn isCompact_Icc
  have hg_zero : (∫ y : ℝ, g y) = 0 := by
    have h_eq : g = (Set.Icc (0 : ℝ) 1).indicator g := by
      ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 1 <;> simp [hy, hg_not_Icc]
    rw [h_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one]
    simpa [unitIntervalAntiderivStep_apply] using hG1
  have hsub : (fun y : ℝ ↦ g y * (φ 1 - φ y)) = fun y ↦ g y * φ 1 - g y * φ y := by ext y; ring
  rw [hfub]; change -(∫ y : ℝ, g y * (φ 1 - φ y)) = _
  rw [hsub, integral_sub (hg_int.mul_const _) hg_phi_int, integral_mul_const, hg_zero, zero_mul,
    zero_sub, neg_neg]

/-- **Sharp Repaired Corollary 3.6**: two continuous densities on `[0, 1]`
with the same moments agree pointwise on `[0, 1]`. -/
theorem eqOn_Icc_of_forall_integral_pow_mul_eq {f₁ f₂ : ℝ → ℝ}
    (hf₁ : ContinuousOn f₁ (Set.Icc 0 1)) (hf₂ : ContinuousOn f₂ (Set.Icc 0 1))
    (hmom : ∀ i : ℕ, (∫ x in Set.Icc (0 : ℝ) 1, x ^ i * f₁ x) =
      ∫ x in Set.Icc (0 : ℝ) 1, x ^ i * f₂ x) :
    Set.EqOn f₁ f₂ (Set.Icc 0 1) := by
  have hg₁ : Continuous (fun x : unitInterval ↦ f₁ x) :=
    hf₁.comp_continuous continuous_subtype_val fun x ↦ x.2
  have hg₂ : Continuous (fun x : unitInterval ↦ f₂ x) :=
    hf₂.comp_continuous continuous_subtype_val fun x ↦ x.2
  have hae_unit := ae_eq_of_forall_integral_pow_mul_eq
    (hg₁.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (hg₂.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun i ↦ by
      rw [← integral_Icc_eq_unitInterval (h := fun t ↦ t ^ i * f₁ t), hmom i,
        integral_Icc_eq_unitInterval (h := fun t ↦ t ^ i * f₂ t)]
  have hae_Icc : f₁ =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] f₂ := by
    rw [← unitInterval.measurePreserving_coe.map_eq]
    exact (unitInterval.measurableEmbedding_coe.ae_map_iff (p := fun x : ℝ ↦ f₁ x = f₂ x)).mpr
      hae_unit
  exact MeasureTheory.Measure.eqOn_Icc_of_ae_eq (μ := volume) zero_ne_one hae_Icc hf₁ hf₂

private lemma integral_one_radonSignedMeasure_unitInterval
    (μ : RadonSignedMeasure unitInterval) :
    ∫ᵛ _ : unitInterval, (1 : ℝ) ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] =
      μ Set.univ := by
  rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
    (integrable_const 1), integral_const, integral_const, smul_eq_mul, smul_eq_mul,
    mul_one, mul_one, ← μ.toSignedMeasure.apply_eq_posPart_real_sub_negPart_real
      MeasurableSet.univ, RadonSignedMeasure.coe_toSignedMeasure]

private lemma iteratedDeriv_r_represents_momentDeriv_succ {r : ℕ} {f : ℝ → ℝ}
    {μ : RadonSignedMeasure unitInterval} {s : ℕ → ℝ}
    (hf_supp0 : ∀ x ≤ 0, ∀ j ≤ r, iteratedDeriv j f x = 0)
    (hf_supp1 : ∀ x ≥ 1, f x = 0)
    (hdd : HasGlobalDistDerivOrder (r + 2) f μ)
    (hs : ∀ i : ℕ, s i = ∫ x in Set.Icc (0 : ℝ) 1, x ^ i * f x) :
    (∀ k : ℕ, momentDeriv (r + 1) s k =
      ∫ x : unitInterval, (x : ℝ) ^ k * unitIntervalCDF μ x) ∧
    (∀ k : ℕ, momentDeriv (r + 2) s k =
      ∫ᵛ y : unitInterval, (y : ℝ) ^ k
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) := by
  have hf_supp : ∀ x ∉ Set.Icc (0 : ℝ) 1, f x = 0 :=
    not_mem_Icc_zero_one (fun x hx ↦ by simpa using hf_supp0 x hx 0 (Nat.zero_le r)) hf_supp1
  have hmom_r2 (k : ℕ) : momentDeriv (r + 2) s k =
      ∫ᵛ y : unitInterval, (y : ℝ) ^ k ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] := by
    have htest := test_smooth_extension_of_support_Icc hf_supp hdd.2
      (contDiff_id.pow k : ContDiff ℝ ∞ (fun t : ℝ ↦ t ^ k))
    dsimp only [id_eq] at htest; rw [← htest]
    by_cases hk : r + 2 ≤ k
    · rw [momentDeriv_of_le hk, hs (k - (r + 2))]
      simp_rw [iteratedDeriv_pow k (r + 2)]
      have hdesc : (k.descFactorial (r + 2) : ℝ) = ((r + 2).factorial * k.choose (r + 2) : ℝ) := by
        exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose k (r + 2)
      have hfn : (fun x : ℝ ↦ f x * ((k.descFactorial (r + 2) : ℝ) * x ^ (k - (r + 2)))) =
          fun x ↦ ((r + 2).factorial * k.choose (r + 2) : ℝ) * (x ^ (k - (r + 2)) * f x) := by
        ext x; rw [hdesc]; ring
      rw [hfn, MeasureTheory.integral_const_mul]; ring
    · have hlt : k < r + 2 := lt_of_not_ge hk
      rw [momentDeriv_of_lt hlt]
      have hpow_0 (x : ℝ) : iteratedDeriv (r + 2) (fun t : ℝ ↦ t ^ k) x = 0 := by
        rw [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hlt, Nat.cast_zero, zero_mul]
      simp_rw [hpow_0, mul_zero, integral_zero, mul_zero]
  have hμ0 : μ Set.univ = 0 := by
    have h0 := hmom_r2 0; rw [momentDeriv_of_lt (by omega : 0 < r + 2)] at h0
    simpa only [pow_zero, integral_one_radonSignedMeasure_unitInterval, eq_comm] using h0
  have h_F_mom (k : ℕ) : (∫ x : unitInterval, (x : ℝ) ^ k * unitIntervalCDF μ x) =
      (momentDeriv (r + 2) s (k + 1)) / (-(k + 1 : ℝ)) := by
    let Φk : ℝ → ℝ := fun t ↦ t ^ (k + 1) / (k + 1 : ℝ)
    have hΦk_d (t : ℝ) : deriv Φk t = t ^ k := by
      rw [((hasDerivAt_pow (k + 1) t).div_const _).deriv, Nat.add_sub_cancel]
      simp only [Nat.cast_add, Nat.cast_one]; field_simp
    have h_F_int := integral_unitIntervalCDF_mul_deriv μ ((contDiff_id.pow (k + 1)).div_const _ :
      ContDiff ℝ ∞ Φk)
    dsimp only [id_eq] at h_F_int
    rw [hμ0, mul_zero, zero_sub] at h_F_int
    have hΦk_d' : deriv (fun t : ℝ ↦ t ^ (k + 1) / ((k : ℝ) + 1)) = fun t ↦ t ^ k :=
      funext fun t ↦ by simpa [Φk] using hΦk_d t
    rw [hΦk_d'] at h_F_int
    have hpow_int (ρ : Measure unitInterval) [IsFiniteMeasure ρ] :
        Integrable (fun x : unitInterval ↦ (x : ℝ) ^ (k + 1)) ρ :=
      (continuous_subtype_val.pow (k + 1)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have h1 : (∫ᵛ y : unitInterval, Φk (y : ℝ)
        ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) =
        (momentDeriv (r + 2) s (k + 1)) / (k + 1 : ℝ) := by
      rw [hmom_r2 (k + 1),
        VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
          ((hpow_int _).div_const _), integral_div, integral_div, ← sub_div,
        ← VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
          (hpow_int _)]
    have h_F_int' : (∫ x : unitInterval, (x : ℝ) ^ k * unitIntervalCDF μ x) =
        -(∫ᵛ y : unitInterval, Φk (y : ℝ)
          ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure]) := by
      rw [integral_congr_ae (.of_forall fun x ↦ mul_comm _ _), h_F_int]
    rw [h_F_int', h1, div_neg]
  refine ⟨fun k ↦ ?_, hmom_r2⟩
  have hcomp : momentDeriv 1 (momentDeriv (r + 1) s) (k + 1) = momentDeriv (r + 2) s (k + 1) := by
    rw [momentDeriv_momentDeriv, show 1 + (r + 1) = r + 2 by omega]
  have hsucc := momentDeriv_one_succ (momentDeriv (r + 1) s) k
  rw [hcomp] at hsucc
  have hne : (-(k + 1 : ℝ)) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [← (h_F_mom k).symm]; field_simp [hne]; linarith

private lemma unitIntervalIterAntideriv_properties (r : ℕ) {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_supp0 : ∀ x ≤ 0, g x = 0)
    (hg_supp1 : ∀ x ≥ 1, g x = 0)
    (hg_orth : ∀ k : ℕ, k ≤ r → (∫ x in Set.Icc (0 : ℝ) 1, x ^ k * g x) = 0) :
    ∀ m ≤ r + 1,
      (∀ x ≤ 0, unitIntervalIterAntideriv m g x = 0) ∧
      (∀ x ≥ 1, unitIntervalIterAntideriv m g x = 0) ∧
      Integrable (unitIntervalIterAntideriv m g) volume ∧
      (1 ≤ m → Continuous (unitIntervalIterAntideriv m g)) ∧
      (2 ≤ m → ∀ x : ℝ, HasDerivAt (unitIntervalIterAntideriv m g)
        (unitIntervalIterAntideriv (m - 1) g x) x) ∧
      (∀ k : ℕ, (∫ x in Set.Icc (0 : ℝ) 1, x ^ k * unitIntervalIterAntideriv m g x) =
        ((-1 : ℝ) ^ m / (∏ j ∈ Finset.range m, ((k + j + 1 : ℕ) : ℝ))) *
          ∫ x in Set.Icc (0 : ℝ) 1, x ^ (k + m) * g x) := by
  intro m hm; induction m with
  | zero =>
    refine ⟨fun x hx ↦ by simp [hg_supp0 x hx], fun x hx ↦ by simp [hg_supp1 x hx],
      by rw [unitIntervalIterAntideriv_def]; exact hg_int,
      fun hm1 ↦ False.elim (by omega), fun hm2 ↦ False.elim (by omega), fun k ↦ by simp⟩
  | succ m ih =>
    obtain ⟨ih0, ih1, ih_int, ih_cont, _, ih_mom⟩ := ih (Nat.le_of_succ_le hm)
    have hG1 : unitIntervalAntiderivStep (unitIntervalIterAntideriv m g) 1 = 0 := by
      have h_eq := ih_mom 0
      simp only [pow_zero, one_mul, zero_add] at h_eq
      rw [hg_orth m (Nat.lt_succ_iff.mp hm), mul_zero] at h_eq
      rw [unitIntervalAntiderivStep_apply,
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot zero_lt_one),
        intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      exact h_eq
    have hsupp0 : ∀ x ≤ 0, unitIntervalIterAntideriv (m + 1) g x = 0 := fun x hx ↦ by
      rw [unitIntervalIterAntideriv_succ]; exact unitIntervalAntiderivStep_of_nonpos hx
    have hsupp1 : ∀ x ≥ 1, unitIntervalIterAntideriv (m + 1) g x = 0 := fun x hx ↦ by
      rw [unitIntervalIterAntideriv_succ]
      rcases eq_or_lt_of_le hx with rfl | hgt1
      · exact hG1
      · exact unitIntervalAntiderivStep_support_Icc ih_int ih1 hG1 x fun hmem ↦ hgt1.not_ge hmem.2
    have hcont : Continuous (unitIntervalIterAntideriv (m + 1) g) := by
      rw [show unitIntervalIterAntideriv (m + 1) g =
          unitIntervalAntiderivStep (unitIntervalIterAntideriv m g) from
          funext (unitIntervalIterAntideriv_succ m g)]
      exact continuous_unitIntervalAntiderivStep ih_int ih0
    have hint : Integrable (unitIntervalIterAntideriv (m + 1) g) volume :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.intro isCompact_Icc
        (not_mem_Icc_zero_one hsupp0 hsupp1))
    have hderiv : 2 ≤ m + 1 → ∀ x : ℝ, HasDerivAt (unitIntervalIterAntideriv (m + 1) g)
        (unitIntervalIterAntideriv (m + 1 - 1) g x) x := fun hm2 x ↦ by
      rw [Nat.add_sub_cancel, show unitIntervalIterAntideriv (m + 1) g =
          unitIntervalAntiderivStep (unitIntervalIterAntideriv m g) from
          funext (unitIntervalIterAntideriv_succ m g)]
      exact hasDerivAt_unitIntervalAntiderivStep ih_int ih0 (ih_cont (by omega)) x
    have hmom (k : ℕ) :
        (∫ x in Set.Icc (0 : ℝ) 1, x ^ k * unitIntervalIterAntideriv (m + 1) g x) =
          ((-1 : ℝ) ^ (m + 1) / (∏ j ∈ Finset.range (m + 1), ((k + j + 1 : ℕ) : ℝ))) *
            ∫ x in Set.Icc (0 : ℝ) 1, x ^ (k + (m + 1)) * g x := by
      let Φk : ℝ → ℝ := fun y ↦ (1 - y ^ (k + 1)) / (k + 1 : ℝ)
      have hIci (y : unitInterval) :
          (∫ x in Set.Ici y, (x : ℝ) ^ k ∂(volume : Measure unitInterval)) = Φk (y : ℝ) := by
        rw [setIntegral_Ici_unitInterval_eq (h := fun t : ℝ ↦ t ^ k) y, integral_pow]; simp [Φk]
      have hfub := integral_unitIntervalAntiderivStep_mul_cont ih_int ih0 ih1 hG1
        (continuous_pow k) hIci
      have hlhs_eq : (∫ x in Set.Icc (0 : ℝ) 1, x ^ k * unitIntervalIterAntideriv (m + 1) g x) =
          ∫ x : ℝ, unitIntervalAntiderivStep (unitIntervalIterAntideriv m g) x * x ^ k := by
        have h_ind : (fun x : ℝ ↦ unitIntervalAntiderivStep (unitIntervalIterAntideriv m g) x *
            x ^ k) = (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ x ^ k *
              unitIntervalIterAntideriv (m + 1) g x) := by
          ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hx, unitIntervalIterAntideriv_succ, mul_comm]
          · rw [Set.indicator_of_notMem hx, ← unitIntervalIterAntideriv_succ,
              not_mem_Icc_zero_one hsupp0 hsupp1 x hx, zero_mul]
        rw [h_ind, integral_indicator measurableSet_Icc]
      have hrhs_eq : (∫ y : ℝ, unitIntervalIterAntideriv m g y * Φk y) =
          -(1 / (k + 1 : ℝ)) *
            ∫ y in Set.Icc (0 : ℝ) 1, y ^ (k + 1) * unitIntervalIterAntideriv m g y := by
        have h_ind1 : (fun y : ℝ ↦ unitIntervalIterAntideriv m g y * Φk y) =
            (Set.Icc (0 : ℝ) 1).indicator (fun y ↦
              (1 / (k + 1 : ℝ)) * unitIntervalIterAntideriv m g y -
                (1 / (k + 1 : ℝ)) * (y ^ (k + 1) * unitIntervalIterAntideriv m g y)) := by
          ext y; by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
          · rw [Set.indicator_of_mem hy]; simp only [Φk]; ring
          · rw [Set.indicator_of_notMem hy, not_mem_Icc_zero_one ih0 ih1 y hy, zero_mul]
        have h_int2 : IntegrableOn (fun y : ℝ ↦
            (1 / (k + 1 : ℝ)) * (y ^ (k + 1) * unitIntervalIterAntideriv m g y))
            (Set.Icc (0 : ℝ) 1) volume := by
          have hmul := (ih_int.integrableOn (s := Set.Icc (0 : ℝ) 1)).mul_continuousOn
            (Continuous.continuousOn (continuous_pow (k + 1) : Continuous fun t : ℝ ↦ t ^ (k + 1)))
            isCompact_Icc
          exact ((show (fun y : ℝ ↦ (1 / (k + 1 : ℝ)) * (y ^ (k + 1) *
              unitIntervalIterAntideriv m g y)) = fun y ↦ (1 / (k + 1 : ℝ)) *
              (unitIntervalIterAntideriv m g y * y ^ (k + 1)) from funext fun _ ↦ by ring) ▸
            hmul.const_mul _)
        rw [h_ind1, integral_indicator measurableSet_Icc,
          MeasureTheory.integral_sub (ih_int.const_mul _).integrableOn h_int2,
          MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul]
        have h_zero : (∫ y in Set.Icc (0 : ℝ) 1, unitIntervalIterAntideriv m g y) = 0 := by
          rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
          simpa [unitIntervalAntiderivStep_apply] using hG1
        rw [h_zero, mul_zero, zero_sub]; ring
      have hprod_succ : (∏ j ∈ Finset.range (m + 1), ((k + j + 1 : ℕ) : ℝ)) =
          (k + 1 : ℝ) * ∏ j ∈ Finset.range m, ((k + 1 + j + 1 : ℕ) : ℝ) := by
        rw [Finset.prod_range_succ']
        have h1 : ∏ j ∈ Finset.range m, ((k + (j + 1) + 1 : ℕ) : ℝ) =
            ∏ j ∈ Finset.range m, ((k + 1 + j + 1 : ℕ) : ℝ) :=
          Finset.prod_congr rfl fun j _ ↦ by congr 1; omega
        rw [h1, mul_comm]; norm_cast
      have hprod_ne : (∏ j ∈ Finset.range m, ((k + 1 + j + 1 : ℕ) : ℝ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ ↦ by positivity
      have hk1_ne : (k + 1 : ℝ) ≠ 0 := by positivity
      rw [hlhs_eq, hfub, hrhs_eq, ih_mom (k + 1), hprod_succ, show k + 1 + m = k + (m + 1) by omega,
        pow_succ']
      field_simp [hprod_ne, hk1_ne]
    refine ⟨hsupp0, hsupp1, hint, fun _ ↦ hcont, hderiv, hmom⟩

private lemma unitIntervalIterAntideriv_hasGlobalDistDeriv {r : ℕ} {g : ℝ → ℝ}
    {μ : RadonSignedMeasure unitInterval}
    (hg_int : Integrable g volume) (hg_supp0 : ∀ x ≤ 0, g x = 0)
    (hg_supp1 : ∀ x ≥ 1, g x = 0)
    (hg_orth : ∀ k : ℕ, k ≤ r → (∫ x in Set.Icc (0 : ℝ) 1, x ^ k * g x) = 0)
    (hg_dd : HasGlobalDistDerivOrder 1 g μ) :
    ∀ m ≤ r + 1, HasGlobalDistDerivOrder (m + 1) (unitIntervalIterAntideriv m g) μ := by
  intro m hm
  refine ⟨(unitIntervalIterAntideriv_properties r hg_int hg_supp0 hg_supp1 hg_orth
      m hm).2.2.1.locallyIntegrable, fun φ hφ hφ_comp ↦ ?_⟩
  induction m with
  | zero => exact hg_dd.2 φ hφ hφ_comp
  | succ m ih =>
    obtain ⟨ih0, ih1, ih_int, _, _, ih_mom⟩ :=
      unitIntervalIterAntideriv_properties r hg_int hg_supp0 hg_supp1 hg_orth m
        (Nat.le_of_succ_le hm)
    have hG1 : unitIntervalAntiderivStep (unitIntervalIterAntideriv m g) 1 = 0 := by
      have h_eq := ih_mom 0
      simp only [pow_zero, one_mul, zero_add] at h_eq
      rw [hg_orth m (Nat.lt_succ_iff.mp hm), mul_zero] at h_eq
      rw [unitIntervalAntiderivStep_apply,
        ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot zero_lt_one),
        intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
      exact h_eq
    have hiter_sm : ContDiff ℝ ∞ (iteratedDeriv (m + 1) φ) := by
      rw [iteratedDeriv_eq_iterate]; exact hφ.iterate_deriv (m + 1)
    have hstep := integral_unitIntervalAntiderivStep_mul_deriv ih_int ih0 ih1 hG1 hiter_sm
    have hiter_eq2 : (fun x : ℝ ↦ unitIntervalIterAntideriv (m + 1) g x *
        iteratedDeriv (m + 1 + 1) φ x) =
        fun x ↦ unitIntervalAntiderivStep (unitIntervalIterAntideriv m g) x *
          deriv (iteratedDeriv (m + 1) φ) x := by
      ext x; rw [unitIntervalIterAntideriv_succ, iteratedDeriv_succ]
    have hsgn : (-1 : ℝ) ^ (m + 1 + 1) = -((-1 : ℝ) ^ (m + 1)) := by ring
    rw [hiter_eq2, hsgn, neg_mul, ← mul_neg, hstep]
    exact ih (Nat.le_of_succ_le hm)

private def cdfIoo (μ : RadonSignedMeasure unitInterval) (x : ℝ) : ℝ :=
  if hx : x ∈ Set.Ioo (0 : ℝ) 1 then unitIntervalCDF μ ⟨x, hx.1.le, hx.2.le⟩ else 0

private lemma cdfIoo_of_notMem {μ : RadonSignedMeasure unitInterval} {x : ℝ}
    (hx : x ∉ Set.Ioo (0 : ℝ) 1) : cdfIoo μ x = 0 := dite_eq_right hx

private lemma cdfIoo_ae_eq_unitIntervalCDF (μ : RadonSignedMeasure unitInterval) :
    (fun x : unitInterval ↦ cdfIoo μ (x : ℝ)) =ᵐ[volume] unitIntervalCDF μ := by
  have h01 : (volume : Measure unitInterval) ({(0 : unitInterval), 1} : Set unitInterval) = 0 :=
    (Set.toFinite _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr h01] with x hx
  exact dite_eq_left ⟨lt_of_le_of_ne x.2.1 fun h0 ↦ hx (Or.inl (Subtype.ext h0.symm)),
    lt_of_le_of_ne x.2.2 fun h1 ↦ hx (Or.inr (Subtype.ext h1))⟩

private lemma integrable_cdfIoo (μ : RadonSignedMeasure unitInterval) :
    Integrable (cdfIoo μ) volume := by
  have h_ind : cdfIoo μ = (Set.Icc (0 : ℝ) 1).indicator (cdfIoo μ) := by
    ext x; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, cdfIoo_of_notMem fun h ↦ hx ⟨h.1.le, h.2.le⟩]
  rw [h_ind, integrable_indicator_iff measurableSet_Icc, IntegrableOn,
    ← unitInterval.measurePreserving_coe.map_eq,
    unitInterval.measurableEmbedding_coe.integrable_map_iff]
  exact (integrable_unitIntervalCDF μ).congr (cdfIoo_ae_eq_unitIntervalCDF μ).symm

private lemma hasGlobalDistDerivOrder_cdfIoo {μ : RadonSignedMeasure unitInterval}
    (hμ0 : μ Set.univ = 0) : HasGlobalDistDerivOrder 1 (cdfIoo μ) μ := by
  refine ⟨(integrable_cdfIoo μ).locallyIntegrable, fun φ hφ _ ↦ ?_⟩
  have hderiv_eq : (fun x : ℝ ↦ cdfIoo μ x * iteratedDeriv 1 φ x) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x ↦ cdfIoo μ x * deriv φ x) := by
    ext x; rw [iteratedDeriv_one]; by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
    · rw [Set.indicator_of_notMem hx, cdfIoo_of_notMem fun h ↦ hx ⟨h.1.le, h.2.le⟩, zero_mul]
  rw [pow_one, hderiv_eq, integral_indicator measurableSet_Icc, integral_Icc_eq_unitInterval]
  have heq : (fun x : unitInterval ↦ cdfIoo μ (x : ℝ) * deriv φ (x : ℝ)) =ᵐ[volume]
      fun x : unitInterval ↦ unitIntervalCDF μ x * deriv φ (x : ℝ) :=
    (cdfIoo_ae_eq_unitIntervalCDF μ).mono fun x hx ↦ congrArg (· * deriv φ (x : ℝ)) hx
  rw [integral_congr_ae heq, neg_one_mul, integral_unitIntervalCDF_mul_deriv μ hφ, hμ0, mul_zero,
    zero_sub, neg_neg]

private lemma contDiff_unitIntervalIterAntideriv (r : ℕ) {g : ℝ → ℝ}
    (hg_int : Integrable g volume) (hg_supp0 : ∀ x ≤ 0, g x = 0)
    (hg_supp1 : ∀ x ≥ 1, g x = 0)
    (hg_orth : ∀ k : ℕ, k ≤ r → (∫ x in Set.Icc (0 : ℝ) 1, x ^ k * g x) = 0) :
    ContDiff ℝ r (unitIntervalIterAntideriv (r + 1) g) ∧
      ∀ j ≤ r, iteratedDeriv j (unitIntervalIterAntideriv (r + 1) g) =
        unitIntervalIterAntideriv (r + 1 - j) g := by
  have hprop := unitIntervalIterAntideriv_properties r hg_int hg_supp0 hg_supp1 hg_orth
  suffices h : ∀ k ≤ r,
      ContDiff ℝ k (unitIntervalIterAntideriv (r + 1) g) ∧
        ∀ j ≤ k, iteratedDeriv j (unitIntervalIterAntideriv (r + 1) g) =
          unitIntervalIterAntideriv (r + 1 - j) g from h r le_rfl
  intro k hk; induction k with
  | zero =>
    refine ⟨contDiff_zero.mpr ((hprop (r + 1) le_rfl).2.2.2.1 (by omega)), fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj; simp
  | succ k ih =>
    obtain ⟨ih_cd, ih_id⟩ := ih (Nat.le_of_succ_le hk)
    have h_iter_eq : iteratedDeriv (k + 1) (unitIntervalIterAntideriv (r + 1) g) =
        unitIntervalIterAntideriv (r + 1 - (k + 1)) g := by
      rw [iteratedDeriv_succ, ih_id k le_rfl]; ext x
      have hd := (hprop (r + 1 - k) (by omega)).2.2.2.2.1 (by omega) x
      rw [show r + 1 - k - 1 = r + 1 - (k + 1) by omega] at hd
      exact hd.deriv
    have h_cont_succ : Continuous (iteratedDeriv (k + 1) (unitIntervalIterAntideriv (r + 1) g)) :=
      h_iter_eq ▸ (hprop (r + 1 - (k + 1)) (by omega)).2.2.2.1 (by omega)
    have h_cd_succ : ContDiff ℝ (k + 1 : ℕ) (unitIntervalIterAntideriv (r + 1) g) := by
      rw [contDiff_nat_succ_iff_contDiff_one_iteratedDeriv]
      refine ⟨ih_cd, contDiff_one_iff_deriv.mpr ⟨fun x ↦ ?_, ?_⟩⟩
      · rw [ih_id k le_rfl]
        exact ((hprop (r + 1 - k) (by omega)).2.2.2.2.1 (by omega) x).differentiableAt
      · rwa [← iteratedDeriv_succ]
    exact ⟨h_cd_succ, fun j hj ↦ (Nat.lt_or_eq_of_le hj).elim
      (fun hlt ↦ ih_id j (Nat.lt_succ_iff.mp hlt)) (fun h ↦ h ▸ h_iter_eq)⟩

/-- **Sharp Repaired Corollary 3.6**: `s : ℕ → ℝ` is represented on
`[0, 1]` by a global `f ∈ C^r(ℝ)` with `f^{(j)}(x) = 0` for `x ≤ 0` (`j ≤ r`), `f(x) = 0` for
`x ≥ 1`, and global `(r + 2)`-nd distributional derivative equal to a signed Radon measure on
`[0, 1]` iff `bernsteinL1Sum (momentDeriv (r + 1) s) d` and
`bernsteinL1Sum (momentDeriv (r + 2) s) d` are uniformly bounded in `d`. -/
theorem crAbsCont_unitInterval_iff (s : ℕ → ℝ) (r : ℕ) :
    (∃ f : ℝ → ℝ,
      ContDiff ℝ r f ∧
        (∀ x ≤ 0, ∀ j ≤ r, iteratedDeriv j f x = 0) ∧
        (∀ x ≥ 1, f x = 0) ∧
        (∃ μ : RadonSignedMeasure unitInterval, HasGlobalDistDerivOrder (r + 2) f μ) ∧
        ∀ i : ℕ, s i = ∫ x in Set.Icc (0 : ℝ) 1, x ^ i * f x) ↔
      (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ,
        bernsteinL1Sum (momentDeriv (r + 1) s) d < C ∧
          bernsteinL1Sum (momentDeriv (r + 2) s) d < C) := by
  constructor
  · rintro ⟨f, _, hf_supp0, hf_supp1, ⟨μ, hdd⟩, hs⟩
    obtain ⟨hmom_F, hmom_μ⟩ := iteratedDeriv_r_represents_momentDeriv_succ hf_supp0 hf_supp1 hdd hs
    have hμ0 : μ Set.univ = 0 := by
      have h0 := hmom_μ 0; rw [momentDeriv_of_lt (by omega : 0 < r + 2)] at h0
      simpa only [pow_zero, integral_one_radonSignedMeasure_unitInterval, eq_comm] using h0
    have hB_pair := (absCont_unitInterval_iff (momentDeriv (r + 1) s)).mp
      ⟨unitIntervalCDF μ, (measurable_unitIntervalCDF μ).aestronglyMeasurable,
        ⟨‖μ‖, by rintro _ ⟨x, rfl⟩; exact abs_unitIntervalCDF_le_norm μ x⟩,
        ae_continuousAt_unitIntervalCDF μ, ⟨μ, hasUnitIntervalDistDeriv_unitIntervalCDF hμ0⟩,
        hmom_F⟩
    simpa only [momentDeriv_momentDeriv, show 1 + (r + 1) = r + 2 by omega] using hB_pair
  · rintro ⟨C, hC, hB⟩
    obtain ⟨μ, hμ, -⟩ := (signed_hausdorff_radonSignedMeasure_unitInterval
      (momentDeriv (r + 2) s)).mpr ⟨C, hC, fun d ↦ (hB d).2⟩
    have hμ_one : ∀ k : ℕ, momentDeriv 1 (momentDeriv (r + 1) s) k =
        ∫ᵛ y : unitInterval, (y : ℝ) ^ k ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] :=
      fun k ↦ by rw [momentDeriv_momentDeriv, show 1 + (r + 1) = r + 2 by omega]; exact hμ k
    have hμ0 : μ Set.univ = 0 := by
      have h0 := hμ_one 0; rw [momentDeriv_one_zero] at h0; simp only [pow_zero] at h0
      rwa [integral_one_radonSignedMeasure_unitInterval, eq_comm] at h0
    obtain ⟨_, hmom_F⟩ := unitIntervalCDF_distDeriv_and_moments hμ_one
    let g : ℝ → ℝ := cdfIoo μ
    have hg_int : Integrable g volume := integrable_cdfIoo μ
    have hg_supp0 : ∀ x ≤ 0, g x = 0 := fun x hx ↦ cdfIoo_of_notMem fun h ↦ h.1.not_ge hx
    have hg_supp1 : ∀ x ≥ 1, g x = 0 := fun x hx ↦ cdfIoo_of_notMem fun h ↦ h.2.not_ge hx
    have hg_mom (k : ℕ) : (∫ x in Set.Icc (0 : ℝ) 1, x ^ k * g x) = momentDeriv (r + 1) s k := by
      rw [integral_Icc_eq_unitInterval (h := fun x ↦ x ^ k * g x), hmom_F k]
      exact integral_congr_ae ((cdfIoo_ae_eq_unitIntervalCDF μ).mono fun x hx ↦
        congrArg ((x : ℝ) ^ k * ·) hx)
    have hg_orth : ∀ k : ℕ, k ≤ r → (∫ x in Set.Icc (0 : ℝ) 1, x ^ k * g x) = 0 := fun k hk ↦ by
      rw [hg_mom k, momentDeriv_of_lt (Nat.lt_succ_of_le hk)]
    let f : ℝ → ℝ := unitIntervalIterAntideriv (r + 1) g
    have hprop :=
      unitIntervalIterAntideriv_properties r hg_int hg_supp0 hg_supp1 hg_orth (r + 1) le_rfl
    obtain ⟨hf_cd, hf_id⟩ := contDiff_unitIntervalIterAntideriv r hg_int hg_supp0 hg_supp1 hg_orth
    have hf_supp0 : ∀ x ≤ 0, ∀ j ≤ r, iteratedDeriv j f x = 0 := fun x hx j hj ↦ by
      rw [hf_id j hj]
      exact (unitIntervalIterAntideriv_properties r hg_int hg_supp0 hg_supp1 hg_orth
        (r + 1 - j) (by omega)).1 x hx
    refine ⟨f, hf_cd, hf_supp0, hprop.2.1, ⟨μ, unitIntervalIterAntideriv_hasGlobalDistDeriv
      hg_int hg_supp0 hg_supp1 hg_orth (hasGlobalDistDerivOrder_cdfIoo hμ0) (r + 1) le_rfl⟩,
      fun i ↦ ?_⟩
    have hm_eq := hprop.2.2.2.2.2 i
    rw [hg_mom (i + (r + 1)), momentDeriv_of_le (Nat.le_add_left (r + 1) i),
      Nat.add_sub_cancel_right] at hm_eq
    have hprod_nat : ∀ m : ℕ, (∏ j ∈ Finset.range m, (i + j + 1)) = (i + m).descFactorial m := by
      intro m; induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, ih, show i + (m + 1) = (i + m) + 1 by omega,
          Nat.succ_descFactorial_succ, mul_comm]
    have hprod_eq : (∏ j ∈ Finset.range (r + 1), ((i + j + 1 : ℕ) : ℝ)) =
        ((r + 1).factorial * (i + (r + 1)).choose (r + 1) : ℝ) := by
      exact_mod_cast (hprod_nat (r + 1)).trans (Nat.descFactorial_eq_factorial_mul_choose _ _)
    have hden_ne : ((r + 1).factorial * (i + (r + 1)).choose (r + 1) : ℝ) ≠ 0 := by
      have hnat : 0 < (r + 1).factorial * (i + (r + 1)).choose (r + 1) :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.choose_pos (Nat.le_add_left _ _))
      exact_mod_cast hnat.ne'
    have hpow_sgn : (-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ (r + 1) = 1 := by
      rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
    rw [hm_eq, hprod_eq]
    calc s i = ((-1 : ℝ) ^ (r + 1) * (-1 : ℝ) ^ (r + 1)) *
          ((((r + 1).factorial * (i + (r + 1)).choose (r + 1) : ℝ) /
            ((r + 1).factorial * (i + (r + 1)).choose (r + 1) : ℝ)) * s i) := by
          rw [hpow_sgn, div_self hden_ne, one_mul, one_mul]
      _ = ((-1 : ℝ) ^ (r + 1) / ((r + 1).factorial * (i + (r + 1)).choose (r + 1) : ℝ)) *
            ((-1 : ℝ) ^ (r + 1) * ((r + 1).factorial * (i + (r + 1)).choose (r + 1) : ℝ) *
              s i) := by ring

/-- Nonnegativity addendum to Corollary 3.6: Bernstein nonnegativity of
`TauCeti.hausdorffPolyFunctional s` implies `0 ≤ f x` pointwise everywhere on `Set.Icc 0 1`. -/
theorem crAbsCont_unitInterval_nonneg {s : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hs : ∀ i : ℕ, s i = ∫ x in Set.Icc (0 : ℝ) 1, x ^ i * f x)
    (hpos : ∀ k l : ℕ,
      0 ≤ TauCeti.hausdorffPolyFunctional s (Polynomial.X ^ k * (1 - Polynomial.X) ^ l)) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f x := by
  have hae := ae_nonneg_of_hausdorffPolyFunctional_bernstein_nonneg
    ((hf.comp_continuous continuous_subtype_val fun x ↦ x.2).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (fun i ↦ by
      change s i = ∫ x : unitInterval, (x : ℝ) ^ i * f (x : ℝ)
      rw [hs i, integral_Icc_eq_unitInterval (h := fun x ↦ x ^ i * f x)]) hpos
  have hae_Icc : ∀ᵐ x : ℝ ∂(volume.restrict (Set.Icc (0 : ℝ) 1)), 0 ≤ f x := by
    rw [← unitInterval.measurePreserving_coe.map_eq]
    exact (unitInterval.measurableEmbedding_coe.ae_map_iff (p := fun x : ℝ ↦ 0 ≤ f x)).mpr hae
  intro x hx
  have heq_on : Set.EqOn (fun t ↦ max (f t) 0) f (Set.Icc (0 : ℝ) 1) :=
    MeasureTheory.Measure.eqOn_Icc_of_ae_eq (μ := volume) zero_ne_one
      (hae_Icc.mono fun t ht ↦ max_eq_left ht) (hf.sup continuousOn_const) hf
  rw [← heq_on hx]; exact le_max_right _ _

private lemma ramp_integral_Iic_split_aux (f φ : ℝ → ℝ) (R : ℝ) (hR_pos : 1 < R)
    (hφ : ContDiff ℝ ∞ φ) (hf_cont : Continuous f) (hφ_comp : HasCompactSupport φ)
    (hf_zero_le : ∀ x ≤ 0, f x = 0) (hf_id : ∀ x ∈ Set.Icc (0 : ℝ) 1, f x = x)
    (hf_one : ∀ x ≥ 1, f x = 1) (hR_supp : ∀ x : ℝ, R ≤ x → φ x = 0) :
    (∫ x : ℝ, f x * iteratedDeriv 2 φ x) = φ 0 - φ 1 := by
  have hd2_eq : iteratedDeriv 2 φ = deriv (deriv φ) := by
    ext x; rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hdd_phi : Differentiable ℝ (deriv φ) :=
    (contDiff_infty_iff_deriv.mp hφ).2.differentiable (by simp)
  have hcont_dd : Continuous (deriv (deriv φ)) :=
    (contDiff_infty_iff_deriv.mp hφ).2.continuous_deriv (by simp)
  have hint_full : Integrable (fun x : ℝ ↦ f x * iteratedDeriv 2 φ x) volume :=
    (hf_cont.mul (hφ.continuous_iteratedDeriv 2 (by simp))).integrable_of_hasCompactSupport
      (hd2_eq ▸ hφ_comp.deriv.deriv).mul_left
  have hsplit : (∫ x : ℝ, f x * iteratedDeriv 2 φ x) =
      ∫ x in Set.Iic R, f x * iteratedDeriv 2 φ x := by
    rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := R),
      setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi
        hint_full.integrableOn hint_full.integrableOn]
    have h0 : (∫ x in Set.Ioi R, f x * iteratedDeriv 2 φ x) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        have hev : φ =ᶠ[𝓝 x] 0 := by
          filter_upwards [isOpen_Ioi.mem_nhds hx] with y hy using hR_supp y hy.le
        rw [hev.iteratedDeriv_eq 2, iteratedDeriv_const_zero, mul_zero]
    rw [h0, add_zero]
  have h1 : (∫ x in Set.Iic R, f x * iteratedDeriv 2 φ x) =
      (∫ x in Set.Iic 0, f x * iteratedDeriv 2 φ x) +
        ∫ x in Set.Ioc 0 R, f x * iteratedDeriv 2 φ x := by
    rw [← Set.Iic_union_Ioc_eq_Iic (by linarith : (0 : ℝ) ≤ R)]
    exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
      hint_full.integrableOn hint_full.integrableOn
  have h2 : (∫ x in Set.Ioc 0 R, f x * iteratedDeriv 2 φ x) =
      (∫ x in Set.Ioc 0 1, f x * iteratedDeriv 2 φ x) +
        ∫ x in Set.Ioc 1 R, f x * iteratedDeriv 2 φ x := by
    rw [← Set.Ioc_union_Ioc_eq_Ioc zero_le_one hR_pos.le]
    exact setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      hint_full.integrableOn hint_full.integrableOn
  have hpart1 : (∫ x in Set.Iic (0 : ℝ), f x * iteratedDeriv 2 φ x) = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by rw [hf_zero_le x hx, zero_mul]
  have h01 : (∫ x in Set.Ioc (0 : ℝ) 1, f x * iteratedDeriv 2 φ x) = deriv φ 1 - (φ 1 - φ 0) := by
    rw [← intervalIntegral.integral_of_le zero_le_one]
    have h_eq : Set.EqOn (fun x : ℝ ↦ f x * iteratedDeriv 2 φ x)
        (fun x : ℝ ↦ x * deriv (deriv φ) x) (Set.uIcc 0 1) := fun x hx ↦ by
      rw [Set.uIcc_of_le zero_le_one] at hx; dsimp only; rw [hf_id x hx, hd2_eq]
    have hibp : ∫ x in (0 : ℝ)..1, x * deriv (deriv φ) x =
        (1 * deriv φ 1 - 0 * deriv φ 0) - ∫ x in (0 : ℝ)..1, 1 * deriv φ x :=
      intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
        continuous_id.continuousOn (hφ.continuous_deriv (by simp)).continuousOn
        (fun x _ ↦ hasDerivAt_id x) (fun x _ ↦ (hdd_phi x).hasDerivAt)
        (continuous_const.intervalIntegrable 0 1) (hcont_dd.intervalIntegrable 0 1)
    have h_deriv : ∫ x in (0 : ℝ)..1, 1 * deriv φ x = φ 1 - φ 0 := by
      simp only [one_mul]
      exact intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun x _ ↦ (hφ.differentiable (by simp) x).hasDerivAt)
        ((hφ.continuous_deriv (by simp)).intervalIntegrable 0 1)
    rw [intervalIntegral.integral_congr h_eq, hibp, h_deriv]; ring
  have h1R : (∫ x in Set.Ioc (1 : ℝ) R, f x * iteratedDeriv 2 φ x) = -deriv φ 1 := by
    rw [← intervalIntegral.integral_of_le hR_pos.le]
    have h_eq : Set.EqOn (fun x : ℝ ↦ f x * iteratedDeriv 2 φ x)
        (fun x : ℝ ↦ deriv (deriv φ) x) (Set.uIcc 1 R) := fun x hx ↦ by
      rw [Set.uIcc_of_le hR_pos.le] at hx; dsimp only; rw [hf_one x hx.1, one_mul, hd2_eq]
    have hftc : ∫ x in (1 : ℝ)..R, deriv (deriv φ) x = deriv φ R - deriv φ 1 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ (hdd_phi x).hasDerivAt)
        (hcont_dd.intervalIntegrable 1 R)
    have hdR : deriv φ R = 0 := by
      have hev : φ =ᶠ[𝓝[>] R] 0 := by
        filter_upwards [self_mem_nhdsWithin] with y hy using hR_supp y hy.le
      rw [← ((hφ.differentiable (by simp) R).hasDerivAt.hasDerivWithinAt.derivWithin
          (uniqueDiffWithinAt_Ioi R)),
        ((hasDerivWithinAt_const R (Set.Ioi R) (0 : ℝ)).congr_of_eventuallyEq hev
          (hR_supp R le_rfl)).derivWithin (uniqueDiffWithinAt_Ioi R)]
    rw [intervalIntegral.integral_congr h_eq, hftc, hdR, zero_sub]
  have htot : (∫ x : ℝ, f x * iteratedDeriv 2 φ x) =
      (∫ x in Set.Ioc 0 1, f x * iteratedDeriv 2 φ x) +
        ∫ x in Set.Ioc 1 R, f x * iteratedDeriv 2 φ x := by
    rw [hsplit, h1, hpart1, zero_add, h2]
  have hsum : (deriv φ 1 - (φ 1 - φ 0)) + -deriv φ 1 = φ 0 - φ 1 := by ring
  exact Eq.trans htot (Eq.trans (congrArg₂ (· + ·) h01 h1R) hsum)

private lemma dirac0_sub_dirac1_integral_eq (φ : ℝ → ℝ) (hφ : Continuous φ) :
    ∫ᵛ x : unitInterval, φ (x : ℝ)
      ∂[ContinuousLinearMap.mul ℝ ℝ;
        (RadonSignedMeasure.dirac (0 : unitInterval) -
          RadonSignedMeasure.dirac 1).toSignedMeasure] = φ 0 - φ 1 := by
  let μ : RadonSignedMeasure unitInterval := RadonSignedMeasure.dirac 0 - RadonSignedMeasure.dirac 1
  let Φ : C(unitInterval, ℝ) := ⟨fun x ↦ φ (x : ℝ), hφ.comp continuous_subtype_val⟩
  change ∫ᵛ x : unitInterval, Φ x ∂[ContinuousLinearMap.mul ℝ ℝ; μ.toSignedMeasure] = φ 0 - φ 1
  rw [VectorMeasure.integral_mul_eq_integral_posPart_sub_integral_negPart μ.toSignedMeasure
      (Φ.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    ← signedRieszMarkovEquiv_symm_apply_apply]
  change signedRieszMarkovEquiv.symm (RadonSignedMeasure.dirac 0 - RadonSignedMeasure.dirac 1)
    Φ = φ 0 - φ 1
  rw [map_sub, sub_apply, signedRieszMarkovEquiv_symm_dirac, signedRieszMarkovEquiv_symm_dirac]
  rfl

/-- **Counterexample Witness for Corollary 3.6 (`\label{cor:CrAbsCont}`, lines 684–703)**: for
`r = 0`, the continuous ramp `f(x) = max 0 (min x 1)` vanishes for `x ≤ 0`, has global 2nd
distributional derivative `δ_0 - δ_1` supported on `[0, 1]`, and moments `s_i = 1 / (i + 2)`, yet
`momentDeriv 2 s (i + 2) = i + 1` so `bernsteinL1Sum (momentDeriv 2 s) d` is unbounded in `d`. -/
theorem crAbsCont_right_endpoint_counterexample :
    let f : ℝ → ℝ := fun x ↦ max 0 (min x 1)
    let s : ℕ → ℝ := fun i ↦ ∫ x in Set.Icc (0 : ℝ) 1, x ^ i * f x
    ContDiff ℝ 0 f ∧
      (∀ x ≤ 0, iteratedDeriv 0 f x = 0) ∧
      (∃ μ : RadonSignedMeasure unitInterval, HasGlobalDistDerivOrder 2 f μ) ∧
      (∀ i : ℕ, s i = 1 / ((i : ℝ) + 2)) ∧
      ¬ (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum (momentDeriv 2 s) d < C) := by
  intro f s
  have hf_cont : ContDiff ℝ 0 f :=
    contDiff_zero.mpr (continuous_const.max (continuous_id.min continuous_const))
  have hf_supp0 : ∀ x ≤ 0, iteratedDeriv 0 f x = 0 := fun x hx ↦ by
    rw [iteratedDeriv_zero]; exact max_eq_left ((min_le_left x 1).trans hx)
  have hdd : HasGlobalDistDerivOrder 2 f
      (RadonSignedMeasure.dirac 0 - RadonSignedMeasure.dirac 1) := by
    refine ⟨hf_cont.continuous.locallyIntegrable, fun φ hφ hφ_comp ↦ ?_⟩
    obtain ⟨M, hM⟩ := hφ_comp.isCompact.bddAbove
    have hR : ∀ x : ℝ, max M 1 + 1 ≤ x → φ x = 0 := fun x hx ↦ by
      by_contra hne
      linarith [hM (subset_tsupport φ (Function.mem_support.mpr hne)), le_max_left M 1]
    have hlhs := ramp_integral_Iic_split_aux f φ (max M 1 + 1) (by linarith [le_max_right M 1])
      hφ hf_cont.continuous hφ_comp
      (fun x hx ↦ max_eq_left ((min_le_left x 1).trans hx))
      (fun x hx ↦ by dsimp [f]; rw [min_eq_left hx.2, max_eq_right hx.1])
      (fun x hx ↦ by dsimp [f]; rw [min_eq_right hx, max_eq_right zero_le_one]) hR
    rw [pow_two, neg_one_mul, neg_neg, one_mul, hlhs,
      dirac0_sub_dirac1_integral_eq φ hφ.continuous]
  have hs_val (i : ℕ) : s i = 1 / ((i : ℝ) + 2) := by
    dsimp [s]; rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have heq : Set.EqOn (fun x : ℝ ↦ x ^ i * f x) (fun x : ℝ ↦ x ^ (i + 1)) (Set.uIcc 0 1) := by
      intro x hx; rw [Set.uIcc_of_le zero_le_one] at hx
      dsimp only [f]; rw [min_eq_left hx.2, max_eq_right hx.1, pow_succ]
    rw [intervalIntegral.integral_congr heq, integral_pow, zero_pow (Nat.succ_ne_zero _),
      one_pow, sub_zero, Nat.cast_add, Nat.cast_one]
    ring_nf
  have hnot_bern : ¬ (∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, bernsteinL1Sum (momentDeriv 2 s) d < C) := by
    rintro ⟨C, hC, hB⟩
    have hmom_m2 (i : ℕ) : momentDeriv 2 s (i + 2) = (i : ℝ) + 1 := by
      rw [momentDeriv_of_le (Nat.le_add_left 2 i), Nat.add_sub_cancel_right, hs_val i]
      have hch : ((i + 2).choose 2 : ℝ) = ((i + 2 : ℝ) * (i + 1 : ℝ)) / 2 := by
        have hnat : (i + 2).choose 2 * 2 = (i + 2) * (i + 1) := by
          rw [Nat.choose_two_right, show i + 2 - 1 = i + 1 from rfl, Nat.div_mul_cancel]
          exact (Nat.even_mul_succ_self (i + 1)).two_dvd.trans (by rw [mul_comm])
        have : ((i + 2).choose 2 : ℝ) * 2 = ((i + 2 : ℝ) * (i + 1 : ℝ)) := by exact_mod_cast hnat
        linarith
      rw [pow_two, neg_one_mul, neg_neg, one_mul, Nat.factorial_two, Nat.cast_ofNat, hch]
      have hne : (i : ℝ) + 2 ≠ 0 := by positivity
      field_simp [hne]
    obtain ⟨k₀, hk₀⟩ := exists_nat_gt C
    have h_bd := hB (k₀ + 2)
    have h_le : (k₀ : ℝ) + 1 ≤ bernsteinL1Sum (momentDeriv 2 s) (k₀ + 2) := by
      rw [bernsteinL1Sum_def]
      have hterm := Finset.single_le_sum (f := fun k : ℕ ↦ ((k₀ + 2).choose k : ℝ) *
        |TauCeti.hausdorffPolyFunctional (momentDeriv 2 s)
          (Polynomial.X ^ k * (1 - Polynomial.X) ^ (k₀ + 2 - k))|)
        (fun k _ ↦ mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
        (Finset.mem_range.mpr (Nat.lt_succ_self (k₀ + 2)))
      rw [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one,
        TauCeti.hausdorffPolyFunctional_X_pow, hmom_m2 k₀, abs_of_pos (by positivity)] at hterm
      exact hterm
    linarith
  exact ⟨hf_cont, hf_supp0, ⟨_, hdd⟩, hs_val, hnot_bern⟩

end CrAbsContUnitInterval

end Papers.arxiv_2411_03145
