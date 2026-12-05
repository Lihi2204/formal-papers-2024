module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masoud Khalkhali, Nathan Pagliaroli, Luuk
   S. Verhoeven, "Large N limit of fuzzy geometries coupled to fermions", arXiv:2405.05056,
   https://arxiv.org/abs/2405.05056, DOI: https://doi.org/10.1063/5.0220645. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05056.FredholmEquilibrium
public import Papers.arxiv_2405_05056.MasslessDensities
public import Papers.arxiv_2405_05056.TracialEstimatorConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Massless Fredholm Solutions and Self-Convolution Spectral Limits

This module proves that the Gaussian, quartic one-cut, and quartic two-cut densities solve the
reduced `m = 0` Fredholm systems `OneCutMasslessSystem` and `TwoCutMasslessSystem`, defines the
self-convolution Dirac density `selfConvDensity`, connects the measure-based heat-kernel spectral
estimators to `densitySpectralDim (selfConvDensity ρH)` and
`densitySpectralVar (selfConvDensity ρH)` for symmetric compactly supported densities, and proves
the low-energy `t → ∞` limits `d_s(t) → 1` and `v_s(t) → 1` for the Gaussian and quartic one-cut
models in Section 4.1 of Khalkhali, Pagliaroli, and Verhoeven (`arXiv:2405.05056`), under standard
Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2405_05056

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

/-! ## Section 1: Solutions to the Massless Fredholm Systems -/

private theorem sqrt_sq_sub_eq_zero_of_notMem_Icc {a x : ℝ} (ha : 0 ≤ a)
    (hx : x ∉ Icc (-a) a) : Real.sqrt (a ^ 2 - x ^ 2) = 0 := by
  rw [mem_Icc, not_and_or, not_le, not_le] at hx
  have hsq : a ^ 2 < x ^ 2 := by rcases hx with h | h <;> nlinarith
  exact Real.sqrt_eq_zero_of_nonpos (by linarith)

/-- The Gaussian semicircle density `gaussianMasslessDensity (β + β2) g2` solves
`OneCutMasslessSystem` with `g4 = 0`, endpoint `a = √((β + β2) / (4 g2))`, and second moment
`μ2 = (β + β2) / (16 g2)`. -/
theorem gaussianMasslessDensity_solves_oneCutMasslessSystem {β β2 g2 : ℝ} (hβ : β ≠ 0)
    (hB : 0 < β + β2) (hg2 : 0 < g2) :
    OneCutMasslessSystem β β2 0 g2 (Real.sqrt ((β + β2) / (4 * g2)))
      ((β + β2) / (16 * g2)) (gaussianMasslessDensity (β + β2) g2) := by
  have ha0 : 0 ≤ Real.sqrt ((β + β2) / (4 * g2)) := Real.sqrt_nonneg _
  have ha2 : Real.sqrt ((β + β2) / (4 * g2)) ^ 2 = (β + β2) / (4 * g2) :=
    Real.sq_sqrt (by positivity)
  rw [oneCutMasslessSystem_iff]
  refine ⟨fun x _ ↦ ?_, ?_, ?_⟩
  · rw [gaussianMasslessDensity_apply, ha2]
    field_simp [hβ, hB.ne', Real.pi_ne_zero]
    ring
  · simp only [mul_zero, zero_mul, zero_add]
    rw [ha2]
    field_simp [hg2.ne']
  · rw [← integral_sq_mul_gaussianMasslessDensity hB hg2]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [gaussianMasslessDensity_apply, ← ha2, sqrt_sq_sub_eq_zero_of_notMem_Icc ha0 hx, mul_zero,
      mul_zero]

/-- The quartic one-cut density `quarticOneCutDensity (β + β2) g4 g2 a` solves
`OneCutMasslessSystem` whenever `a > 0`, `(β + β2) - 6 g4 a^4 ≠ 0`, and `a` satisfies the
quartic one-cut endpoint polynomial. -/
theorem quarticOneCutDensity_solves_oneCutMasslessSystem {β β2 g4 g2 a : ℝ} (hβ : β ≠ 0)
    (hB : 0 < β + β2) (ha : 0 < a) (hden : (β + β2) - 6 * g4 * a ^ 4 ≠ 0)
    (hpoly : 12 * g4 ^ 2 * a ^ 8 + 12 * (β + β2) * g4 * a ^ 4 +
      4 * (β + β2) * g2 * a ^ 2 - (β + β2) ^ 2 = 0) :
    OneCutMasslessSystem β β2 g4 g2 a (quarticOneCutSecondMoment (β + β2) g4 g2 a)
      (quarticOneCutDensity (β + β2) g4 g2 a) := by
  rw [oneCutMasslessSystem_iff]
  refine ⟨fun x _ ↦ ?_, ?_, ?_⟩
  · rw [quarticOneCutDensity_apply]
    field_simp [hβ, hB.ne', Real.pi_ne_zero]
    ring
  · rw [quarticOneCutSecondMoment_apply]
    field_simp [hden]
    linear_combination -hpoly
  · rw [← integral_sq_mul_quarticOneCutDensity hB ha hden hpoly]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [quarticOneCutDensity_apply, sqrt_sq_sub_eq_zero_of_notMem_Icc ha.le hx, mul_zero, mul_zero]

private theorem twoCut_innerSq_nonneg {B g4 g2 : ℝ} (hB : 0 < B) (hg4 : 0 < g4)
    (hcrit : g2 ≤ -Real.sqrt (8 * g4 * B)) :
    0 ≤ quarticTwoCutRadiusInnerSq B g4 g2 := by
  have hs : Real.sqrt (8 * g4) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hmul : 8 * g4 * Real.sqrt (B / (8 * g4)) = Real.sqrt (8 * g4 * B) := by
    rw [Real.sqrt_div hB.le, Real.sqrt_mul (by positivity) B]
    nth_rw 1 [← Real.mul_self_sqrt (by positivity : 0 ≤ 8 * g4)]
    field_simp [hs]
  refine nonneg_of_mul_nonneg_right ?_ (by positivity : 0 < 8 * g4)
  rw [quarticTwoCutRadiusInnerSq_apply, mul_sub, hmul]
  have hdiv : 8 * g4 * (-g2 / (8 * g4)) = -g2 := by field_simp [hg4.ne']
  rw [hdiv]
  linarith

/-- The quartic two-cut density `quarticTwoCutDensity (β + β2) g4 g2` solves
`TwoCutMasslessSystem` on the critical region `g2 ≤ -√(8 g4 (β + β2))`. -/
theorem quarticTwoCutDensity_solves_twoCutMasslessSystem {β β2 g4 g2 : ℝ} (hβ : β ≠ 0)
    (hB : 0 < β + β2) (hg4 : 0 < g4) (hcrit : g2 ≤ -Real.sqrt (8 * g4 * (β + β2))) :
    TwoCutMasslessSystem β β2 g4 g2
      (Real.sqrt (quarticTwoCutRadiusOuterSq (β + β2) g4 g2))
      (Real.sqrt (quarticTwoCutRadiusInnerSq (β + β2) g4 g2))
      (-(1 / 8 : ℝ) * (g2 / g4)) (quarticTwoCutDensity (β + β2) g4 g2) := by
  have hb_sq_nn : 0 ≤ quarticTwoCutRadiusInnerSq (β + β2) g4 g2 :=
    twoCut_innerSq_nonneg hB hg4 hcrit
  have hb_le_a_sq :
      quarticTwoCutRadiusInnerSq (β + β2) g4 g2 ≤ quarticTwoCutRadiusOuterSq (β + β2) g4 g2 := by
    rw [quarticTwoCutRadiusInnerSq_apply, quarticTwoCutRadiusOuterSq_apply]
    linarith [Real.sqrt_nonneg ((β + β2) / (8 * g4))]
  have hb2 : Real.sqrt (quarticTwoCutRadiusInnerSq (β + β2) g4 g2) ^ 2 =
      quarticTwoCutRadiusInnerSq (β + β2) g4 g2 := Real.sq_sqrt hb_sq_nn
  have ha2 : Real.sqrt (quarticTwoCutRadiusOuterSq (β + β2) g4 g2) ^ 2 =
      quarticTwoCutRadiusOuterSq (β + β2) g4 g2 := Real.sq_sqrt (hb_sq_nn.trans hb_le_a_sq)
  have hr2 : Real.sqrt ((β + β2) / (8 * g4)) ^ 2 = (β + β2) / (8 * g4) :=
    Real.sq_sqrt (by positivity)
  rw [twoCutMasslessSystem_iff]
  refine ⟨fun x _ ↦ ?_, ?_, ?_, ?_⟩
  · rw [quarticTwoCutDensity_apply, hb2, ha2]
    field_simp [hβ, hB.ne', Real.pi_ne_zero]
  · rw [ha2, hb2, quarticTwoCutRadiusOuterSq_apply, quarticTwoCutRadiusInnerSq_apply]
    field_simp [hg4.ne']
    ring
  · rw [show Real.sqrt (quarticTwoCutRadiusOuterSq (β + β2) g4 g2) ^ 4 =
        (Real.sqrt (quarticTwoCutRadiusOuterSq (β + β2) g4 g2) ^ 2) ^ 2 by ring,
      show Real.sqrt (quarticTwoCutRadiusInnerSq (β + β2) g4 g2) ^ 4 =
        (Real.sqrt (quarticTwoCutRadiusInnerSq (β + β2) g4 g2) ^ 2) ^ 2 by ring,
      ha2, hb2, quarticTwoCutRadiusOuterSq_apply, quarticTwoCutRadiusInnerSq_apply]
    have h1 : 3 * (-g2 / (8 * g4) + Real.sqrt ((β + β2) / (8 * g4))) ^ 2 +
        2 * (-g2 / (8 * g4) + Real.sqrt ((β + β2) / (8 * g4))) *
          (-g2 / (8 * g4) - Real.sqrt ((β + β2) / (8 * g4))) +
        3 * (-g2 / (8 * g4) - Real.sqrt ((β + β2) / (8 * g4))) ^ 2 =
        8 * (-g2 / (8 * g4)) ^ 2 + 4 * Real.sqrt ((β + β2) / (8 * g4)) ^ 2 := by ring
    rw [h1, hr2]
    field_simp [hg4.ne']
    ring
  · rw [show -(1 / 8 : ℝ) * (g2 / g4) = -g2 / (8 * g4) by ring,
      ← integral_sq_mul_quarticTwoCutDensity hB hg4 hcrit]
    symm
    refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ ?_
    rw [mem_union, not_or, mem_Icc, mem_Icc, not_and_or, not_and_or, not_le, not_le,
      not_le, not_le] at hx
    let a := Real.sqrt (quarticTwoCutRadiusOuterSq (β + β2) g4 g2)
    let b := Real.sqrt (quarticTwoCutRadiusInnerSq (β + β2) g4 g2)
    have ha0 : 0 ≤ a := Real.sqrt_nonneg _
    have hb0 : 0 ≤ b := Real.sqrt_nonneg _
    have hba2 : b ^ 2 ≤ a ^ 2 := by dsimp [a, b]; rw [hb2, ha2]; exact hb_le_a_sq
    have hprod_np : (x ^ 2 - b ^ 2) * (a ^ 2 - x ^ 2) ≤ 0 := by
      rcases hx with ⟨h1 | h1, h2 | h2⟩
      · have hsq : a ^ 2 < x ^ 2 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      · have hsq : a ^ 2 < x ^ 2 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
      · have hsq : x ^ 2 < b ^ 2 := by nlinarith
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
      · have hsq : a ^ 2 < x ^ 2 := by nlinarith
        exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)
    rw [quarticTwoCutDensity_apply, ← hb2, ← ha2]
    dsimp only [a, b] at hprod_np
    rw [Real.sqrt_eq_zero_of_nonpos hprod_np, mul_zero, mul_zero]

/-! ## Section 2: Self-Convolution Dirac Density and Low-Energy `t → ∞` Limits -/

/-- Self-convolution Dirac spectral density `(ρ_H * ρ_H)(x) = ∫ ρ_H(x - y) ρ_H(y) dy`. -/
def selfConvDensity (ρH : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y : ℝ, ρH (x - y) * ρH y

theorem selfConvDensity_def :
    selfConvDensity = fun (ρH : ℝ → ℝ) (x : ℝ) ↦ ∫ y : ℝ, ρH (x - y) * ρH y := by rfl

@[simp]
theorem selfConvDensity_apply (ρH : ℝ → ℝ) (x : ℝ) :
    selfConvDensity ρH x = ∫ y : ℝ, ρH (x - y) * ρH y := by rfl

private theorem exists_bound_of_continuous_hasCompactSupport {ρ : ℝ → ℝ} (hcont : Continuous ρ)
    (hsupp : HasCompactSupport ρ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, |ρ x| ≤ C := by
  obtain ⟨C, hC⟩ := hsupp.isCompact.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun x ↦ ?_⟩
  by_cases hx : x ∈ tsupport ρ
  · exact (hC x hx).trans (le_max_left _ _)
  · rw [image_eq_zero_of_notMem_tsupport hx, abs_zero]
    exact le_max_right _ _

private theorem continuous_selfConvDensity {ρH : ℝ → ℝ} (hcont : Continuous ρH)
    (hsupp : HasCompactSupport ρH) : Continuous (selfConvDensity ρH) := by
  obtain ⟨C, _, hC⟩ := exists_bound_of_continuous_hasCompactSupport hcont hsupp
  have hint : Integrable ρH volume := hcont.integrable_of_hasCompactSupport hsupp
  rw [selfConvDensity_def]
  refine continuous_of_dominated (fun x ↦ by fun_prop) (fun x ↦ Eventually.of_forall fun y ↦ ?_)
    (hint.norm.const_mul C) (Eventually.of_forall fun y ↦ by fun_prop)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hC (x - y)) (abs_nonneg _)

/-- Low-energy limit `d_s(t) → 1` as `t → ∞` for `densitySpectralDim (selfConvDensity ρH)`. -/
theorem selfConv_tendsto_spectralDim_atTop {ρH : ℝ → ℝ} (hcont : Continuous ρH)
    (hsupp : HasCompactSupport ρH) (hnonneg : ∀ x, 0 ≤ ρH x)
    (hpos : 0 < selfConvDensity ρH 0) :
    Tendsto (densitySpectralDim (selfConvDensity ρH)) atTop (𝓝 1) := by
  have hc : Continuous (selfConvDensity ρH) := continuous_selfConvDensity hcont hsupp
  obtain ⟨C, hC0, hC⟩ := exists_bound_of_continuous_hasCompactSupport hcont hsupp
  have hint : Integrable ρH volume := hcont.integrable_of_hasCompactSupport hsupp
  have hnonneg_conv : ∀ x, 0 ≤ selfConvDensity ρH x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (hnonneg _) (hnonneg _)
  have hbound : ∃ M, ∀ x ≠ 0, |x| ^ (-(0 : ℝ)) * selfConvDensity ρH x ≤ M := by
    refine ⟨C * ∫ y : ℝ, ρH y, fun x _ ↦ ?_⟩
    rw [neg_zero, Real.rpow_zero, one_mul, selfConvDensity_apply]
    calc ∫ y : ℝ, ρH (x - y) * ρH y ≤ ∫ y : ℝ, C * ρH y :=
          integral_mono_of_nonneg (Eventually.of_forall fun y ↦ mul_nonneg (hnonneg _) (hnonneg _))
            (hint.const_mul C) (Eventually.of_forall fun y ↦
              mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC _)) (hnonneg y))
      _ = C * ∫ y : ℝ, ρH y := integral_const_mul _ _
  have htend : Tendsto (fun x : ℝ ↦ |x| ^ (-(0 : ℝ)) * selfConvDensity ρH x) (𝓝[≠] 0)
      (𝓝 (selfConvDensity ρH 0)) :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr fun x ↦ by
      rw [neg_zero, Real.rpow_zero, one_mul]
  simpa only [add_zero] using tendsto_spectralDim_atTop_one_add (by norm_num : (-1 : ℝ) < 0) hpos
    hc.measurable hnonneg_conv hbound htend

/-- Low-energy limit `v_s(t) → 1` as `t → ∞` for `densitySpectralVar (selfConvDensity ρH)`. -/
theorem selfConv_tendsto_spectralVar_atTop {ρH : ℝ → ℝ} (hcont : Continuous ρH)
    (hsupp : HasCompactSupport ρH) (hnonneg : ∀ x, 0 ≤ ρH x)
    (hpos : 0 < selfConvDensity ρH 0) :
    Tendsto (densitySpectralVar (selfConvDensity ρH)) atTop (𝓝 1) := by
  have hc : Continuous (selfConvDensity ρH) := continuous_selfConvDensity hcont hsupp
  obtain ⟨C, _, hC⟩ := exists_bound_of_continuous_hasCompactSupport hcont hsupp
  have hint : Integrable ρH volume := hcont.integrable_of_hasCompactSupport hsupp
  have hnonneg_conv : ∀ x, 0 ≤ selfConvDensity ρH x := fun x ↦
    integral_nonneg fun y ↦ mul_nonneg (hnonneg _) (hnonneg _)
  have hbound : ∃ M, ∀ x ≠ 0, |x| ^ (-(0 : ℝ)) * selfConvDensity ρH x ≤ M := by
    refine ⟨C * ∫ y : ℝ, ρH y, fun x _ ↦ ?_⟩
    rw [neg_zero, Real.rpow_zero, one_mul, selfConvDensity_apply]
    calc ∫ y : ℝ, ρH (x - y) * ρH y ≤ ∫ y : ℝ, C * ρH y :=
          integral_mono_of_nonneg (Eventually.of_forall fun y ↦ mul_nonneg (hnonneg _) (hnonneg _))
            (hint.const_mul C) (Eventually.of_forall fun y ↦
              mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hC _)) (hnonneg y))
      _ = C * ∫ y : ℝ, ρH y := integral_const_mul _ _
  have htend : Tendsto (fun x : ℝ ↦ |x| ^ (-(0 : ℝ)) * selfConvDensity ρH x) (𝓝[≠] 0)
      (𝓝 (selfConvDensity ρH 0)) :=
    (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr fun x ↦ by
      rw [neg_zero, Real.rpow_zero, one_mul]
  simpa only [add_zero] using tendsto_spectralVar_atTop_one_add (by norm_num : (-1 : ℝ) < 0) hpos
    hc.measurable hnonneg_conv hbound htend

private theorem exists_radius_tsupport_subset {ρ : ℝ → ℝ} (hsupp : HasCompactSupport ρ) :
    ∃ R : ℝ, 0 ≤ R ∧ tsupport ρ ⊆ Icc (-R) R := by
  obtain ⟨r, hr⟩ := hsupp.isCompact.isBounded.subset_closedBall (0 : ℝ)
  refine ⟨max r 0, le_max_right _ _, fun x hx ↦ ?_⟩
  have hb := hr hx
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_le] at hb
  exact ⟨by linarith [le_max_left r 0], by linarith [le_max_left r 0]⟩

private theorem integral_withDensity_eq_integral_mul {ρH : ℝ → ℝ} (hcont : Continuous ρH)
    (hnonneg : ∀ x, 0 ≤ ρH x) (f : ℝ → ℝ) :
    (∫ x : ℝ, f x ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ρH x))) =
      ∫ x : ℝ, f x * ρH x := by
  rw [integral_withDensity_eq_integral_toReal_smul hcont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, ENNReal.toReal_ofReal (hnonneg x), mul_comm]

private theorem integral_prod_withDensity_eq_selfConv {ρH g : ℝ → ℝ} (hcont : Continuous ρH)
    (hsupp : HasCompactSupport ρH) (hnonneg : ∀ x, 0 ≤ ρH x) (hsymm : ∀ x, ρH (-x) = ρH x)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (ρH x)))
    (hg : Continuous g) :
    (∫ p : ℝ × ℝ, g (p.1 - p.2)
        ∂((volume.withDensity fun x ↦ ENNReal.ofReal (ρH x)).prod
          (volume.withDensity fun x ↦ ENNReal.ofReal (ρH x)))) =
      ∫ x : ℝ, g x * selfConvDensity ρH x := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρH x)
  obtain ⟨R, hR0, hR⟩ := exists_radius_tsupport_subset hsupp
  have hae_μ : ∀ᵐ x ∂μ, x ∈ Icc (-R) R := by
    rw [ae_iff]
    change μ (Icc (-R) R)ᶜ = 0
    rw [withDensity_apply _ isClosed_Icc.measurableSet.compl]
    trans ∫⁻ _ in (Icc (-R) R)ᶜ, (0 : ℝ≥0∞)
    · refine setLIntegral_congr_fun isClosed_Icc.measurableSet.compl fun x hx ↦ ?_
      have hnt : x ∉ tsupport ρH := fun h ↦ hx (hR h)
      rw [image_eq_zero_of_notMem_tsupport hnt, ENNReal.ofReal_zero]
    · simp
  have hae_prod : ∀ᵐ p : ℝ × ℝ ∂(μ.prod μ), p ∈ Icc (-R) R ×ˢ Icc (-R) R :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod measurableSet_Icc)).mpr
      (hae_μ.mono fun _ hx ↦ hae_μ.mono fun _ hy ↦ ⟨hx, hy⟩)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.comp (continuous_fst.sub continuous_snd)).continuousOn
  have hg_int : Integrable (fun p : ℝ × ℝ ↦ g (p.1 - p.2)) (μ.prod μ) := by
    refine (integrable_const M).mono' (by fun_prop : Continuous _).aestronglyMeasurable ?_
    filter_upwards [hae_prod] with p hp
    exact hM p hp
  have hF1 : Integrable (Function.uncurry fun x y : ℝ ↦ g (x + y) * ρH y * ρH x)
      (volume.prod volume) := by
    refine (by fun_prop : Continuous _).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -R) (b := R) |>.prod (isCompact_Icc (a := -R) (b := R)))
      fun p hp ↦ ?_
    by_contra hnot
    apply hp
    dsimp [Function.uncurry]
    rw [mem_prod, not_and_or] at hnot
    rcases hnot with h1 | h2
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ h1 (hR h), mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ h2 (hR h), mul_zero, zero_mul]
  have hF2 : Integrable (Function.uncurry fun y x : ℝ ↦ g x * (ρH (x - y) * ρH y))
      (volume.prod volume) := by
    refine (by fun_prop : Continuous _).integrable_of_hasCompactSupport ?_
    refine HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -R) (b := R) |>.prod (isCompact_Icc (a := -(2 * R)) (b := 2 * R)))
      fun p hp ↦ ?_
    by_contra hnot
    apply hp
    dsimp [Function.uncurry]
    rw [mem_prod, not_and_or] at hnot
    rcases hnot with hy | hx
    · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy (hR h), mul_zero, mul_zero]
    · by_cases hy' : p.1 ∈ Icc (-R) R
      · have hxy : p.2 - p.1 ∉ tsupport ρH := fun h ↦ hx (by
          have hmem := hR h
          exact ⟨by linarith [hy'.1, hmem.1], by linarith [hy'.2, hmem.2]⟩)
        rw [image_eq_zero_of_notMem_tsupport hxy, zero_mul, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport fun h ↦ hy' (hR h), mul_zero, mul_zero]
  calc (∫ p : ℝ × ℝ, g (p.1 - p.2) ∂(μ.prod μ))
      = ∫ x : ℝ, (∫ y : ℝ, g (x - y) ∂μ) ∂μ := integral_prod _ hg_int
    _ = ∫ x : ℝ, (∫ y : ℝ, g (x - y) * ρH y) * ρH x := by
        rw [integral_withDensity_eq_integral_mul hcont hnonneg]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [integral_withDensity_eq_integral_mul hcont hnonneg]
    _ = ∫ x : ℝ, ∫ y : ℝ, g (x - y) * ρH y * ρH x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← integral_mul_const]
    _ = ∫ x : ℝ, ∫ y : ℝ, g (x + y) * ρH y * ρH x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [← integral_neg_eq_self (μ := volume) (fun y : ℝ ↦ g (x - y) * ρH y * ρH x)]
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [sub_neg_eq_add, hsymm]
    _ = ∫ y : ℝ, ∫ x : ℝ, g (x + y) * ρH y * ρH x := integral_integral_swap hF1
    _ = ∫ y : ℝ, ∫ x : ℝ, g x * (ρH (x - y) * ρH y) := by
        refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
        dsimp only
        rw [← integral_sub_right_eq_self (μ := volume)
          (fun u : ℝ ↦ g u * (ρH (u - y) * ρH y)) (-y)]
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [sub_neg_eq_add, add_sub_cancel_right]
        ring
    _ = ∫ x : ℝ, ∫ y : ℝ, g x * (ρH (x - y) * ρH y) := integral_integral_swap hF2
    _ = ∫ x : ℝ, g x * selfConvDensity ρH x := by
        refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [integral_const_mul, selfConvDensity_apply]

/-- Equality of `heatKernelSpectralDimension` for a symmetric compactly supported probability
density `ρH` and `densitySpectralDim (selfConvDensity ρH)` for `t > 0`. -/
theorem heatKernelSpectralDimension_withDensity_eq_selfConv {ρH : ℝ → ℝ}
    (hcont : Continuous ρH) (hsupp : HasCompactSupport ρH) (hnonneg : ∀ x, 0 ≤ ρH x)
    (hsymm : ∀ x, ρH (-x) = ρH x)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (ρH x)))
    {t : ℝ} (ht : 0 < t) :
    heatKernelSpectralDimension (volume.withDensity fun x ↦ ENNReal.ofReal (ρH x)) t =
      densitySpectralDim (selfConvDensity ρH) t := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρH x)
  let ν : ProbabilityMeasure ℝ := ⟨μ, hprob⟩
  have h0 : measureHeatKernelDSq μ t = ∫ x : ℝ, Real.exp (-(t * x ^ 2)) * selfConvDensity ρH x :=
    by
      rw [measureHeatKernelDSq_apply]
      simpa [neg_mul] using integral_prod_withDensity_eq_selfConv hcont hsupp hnonneg hsymm hprob
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(t * x ^ 2)))
  have h2 : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2) ∂(μ.prod μ)) =
      ∫ x : ℝ, x ^ 2 * Real.exp (-(t * x ^ 2)) * selfConvDensity ρH x := by
    simpa [neg_mul] using integral_prod_withDensity_eq_selfConv hcont hsupp hnonneg hsymm hprob
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 * Real.exp (-(t * x ^ 2)))
  change heatKernelSpectralDimension (ν : Measure ℝ) t = densitySpectralDim (selfConvDensity ρH) t
  rw [heatKernelSpectralDimension_eq_ratio ν ht]
  change 2 * t * ((∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2) ∂(μ.prod μ)) /
      measureHeatKernelDSq μ t) = densitySpectralDim (selfConvDensity ρH) t
  rw [h0, h2, densitySpectralDim_apply]
  ring

/-- Equality of `heatKernelSpectralVariance` for a symmetric compactly supported probability
density `ρH` and `densitySpectralVar (selfConvDensity ρH)` for `t > 0`. -/
theorem heatKernelSpectralVariance_withDensity_eq_selfConv {ρH : ℝ → ℝ}
    (hcont : Continuous ρH) (hsupp : HasCompactSupport ρH) (hnonneg : ∀ x, 0 ≤ ρH x)
    (hsymm : ∀ x, ρH (-x) = ρH x)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (ρH x)))
    {t : ℝ} (ht : 0 < t) :
    heatKernelSpectralVariance (volume.withDensity fun x ↦ ENNReal.ofReal (ρH x)) t =
      densitySpectralVar (selfConvDensity ρH) t := by
  let μ : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (ρH x)
  let ν : ProbabilityMeasure ℝ := ⟨μ, hprob⟩
  have h0 : measureHeatKernelDSq μ t = ∫ x : ℝ, Real.exp (-(t * x ^ 2)) * selfConvDensity ρH x :=
    by
      rw [measureHeatKernelDSq_apply]
      simpa [neg_mul] using integral_prod_withDensity_eq_selfConv hcont hsupp hnonneg hsymm hprob
        (by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-(t * x ^ 2)))
  have h2 : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2) ∂(μ.prod μ)) =
      ∫ x : ℝ, x ^ 2 * Real.exp (-(t * x ^ 2)) * selfConvDensity ρH x := by
    simpa [neg_mul] using integral_prod_withDensity_eq_selfConv hcont hsupp hnonneg hsymm hprob
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 * Real.exp (-(t * x ^ 2)))
  have h4 : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 * Real.exp (-t * (p.1 - p.2) ^ 2) ∂(μ.prod μ)) =
      ∫ x : ℝ, x ^ 4 * Real.exp (-(t * x ^ 2)) * selfConvDensity ρH x := by
    simpa [neg_mul] using integral_prod_withDensity_eq_selfConv hcont hsupp hnonneg hsymm hprob
      (by fun_prop : Continuous fun x : ℝ ↦ x ^ 4 * Real.exp (-(t * x ^ 2)))
  change heatKernelSpectralVariance (ν : Measure ℝ) t = densitySpectralVar (selfConvDensity ρH) t
  rw [heatKernelSpectralVariance_eq_ratio ν ht]
  change 2 * t ^ 2 *
      ((∫ p : ℝ × ℝ, (p.1 - p.2) ^ 4 * Real.exp (-t * (p.1 - p.2) ^ 2) ∂(μ.prod μ)) /
        measureHeatKernelDSq μ t -
      ((∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 * Real.exp (-t * (p.1 - p.2) ^ 2) ∂(μ.prod μ)) /
        measureHeatKernelDSq μ t) ^ 2) = densitySpectralVar (selfConvDensity ρH) t
  rw [h0, h2, h4, densitySpectralVar_apply]
  ring

private theorem selfConvDensity_zero_pos_of_prob {ρH : ℝ → ℝ} (hcont : Continuous ρH)
    (hsupp : HasCompactSupport ρH) (hnonneg : ∀ x, 0 ≤ ρH x) (hsymm : ∀ x, ρH (-x) = ρH x)
    (hprob : IsProbabilityMeasure (volume.withDensity fun x ↦ ENNReal.ofReal (ρH x))) :
    0 < selfConvDensity ρH 0 := by
  have hint1 : (∫ x : ℝ, ρH x) = 1 := by
    have hu : (1 : ℝ) = (∫ _ : ℝ, (1 : ℝ) ∂(volume.withDensity fun x ↦ ENNReal.ofReal (ρH x))) :=
      by simp
    rw [integral_withDensity_eq_integral_mul hcont hnonneg] at hu
    simpa using hu.symm
  have hne : ∃ x₀ : ℝ, ρH x₀ ≠ 0 := by
    by_contra hzero
    push Not at hzero
    simp [hzero] at hint1
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀_pos : 0 < ρH x₀ ^ 2 := sq_pos_of_ne_zero hx₀
  have hsq_eq : selfConvDensity ρH 0 = ∫ y : ℝ, ρH y ^ 2 := by
    rw [selfConvDensity_apply]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [zero_sub, hsymm, sq]
  have hint_sq : Integrable (fun y : ℝ ↦ ρH y ^ 2) volume :=
    (hcont.pow 2).integrable_of_hasCompactSupport (hsupp.comp_left (zero_pow (by decide : 2 ≠ 0)))
  rw [hsq_eq, integral_pos_iff_support_of_nonneg (fun y ↦ sq_nonneg _) hint_sq]
  exact ((hcont.pow 2).isOpen_support).measure_pos volume ⟨x₀, hx₀_pos.ne'⟩

private theorem hasCompactSupport_gaussianMasslessDensity {B g2 : ℝ} (hB : 0 < B) (hg2 : 0 < g2) :
    HasCompactSupport (gaussianMasslessDensity B g2) := by
  let a : ℝ := Real.sqrt (B / (4 * g2))
  have ha2 : a ^ 2 = B / (4 * g2) := Real.sq_sqrt (by positivity)
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a))
    fun x hx ↦ ?_
  by_contra hnot
  apply hx
  rw [gaussianMasslessDensity_apply, ← ha2, sqrt_sq_sub_eq_zero_of_notMem_Icc (Real.sqrt_nonneg _)
    hnot, mul_zero]

/-- Low-energy limit `d_s(t) → 1` as `t → ∞` for `densitySpectralDim` of the Gaussian
self-convolution density (`B > 0`, `g2 > 0`). -/
theorem gaussian_selfConv_tendsto_spectralDim_atTop {B g2 : ℝ} (hB : 0 < B) (hg2 : 0 < g2) :
    Tendsto (densitySpectralDim (selfConvDensity (gaussianMasslessDensity B g2))) atTop (𝓝 1) :=
  selfConv_tendsto_spectralDim_atTop (continuous_gaussianMasslessDensity B g2)
    (hasCompactSupport_gaussianMasslessDensity hB hg2) (gaussianMasslessDensity_nonneg hB hg2)
    (selfConvDensity_zero_pos_of_prob (continuous_gaussianMasslessDensity B g2)
      (hasCompactSupport_gaussianMasslessDensity hB hg2) (gaussianMasslessDensity_nonneg hB hg2)
      (gaussianMasslessDensity_neg B g2)
      (by simpa [gaussianMasslessMeasure_apply] using
        isProbabilityMeasure_gaussianMasslessMeasure hB hg2))

/-- Low-energy limit `v_s(t) → 1` as `t → ∞` for `densitySpectralVar` of the Gaussian
self-convolution density (`B > 0`, `g2 > 0`). -/
theorem gaussian_selfConv_tendsto_spectralVar_atTop {B g2 : ℝ} (hB : 0 < B) (hg2 : 0 < g2) :
    Tendsto (densitySpectralVar (selfConvDensity (gaussianMasslessDensity B g2))) atTop (𝓝 1) :=
  selfConv_tendsto_spectralVar_atTop (continuous_gaussianMasslessDensity B g2)
    (hasCompactSupport_gaussianMasslessDensity hB hg2) (gaussianMasslessDensity_nonneg hB hg2)
    (selfConvDensity_zero_pos_of_prob (continuous_gaussianMasslessDensity B g2)
      (hasCompactSupport_gaussianMasslessDensity hB hg2) (gaussianMasslessDensity_nonneg hB hg2)
      (gaussianMasslessDensity_neg B g2)
      (by simpa [gaussianMasslessMeasure_apply] using
        isProbabilityMeasure_gaussianMasslessMeasure hB hg2))

/-- Low-energy limit `d_s(t) → 1` as `t → ∞` for `heatKernelSpectralDimension` of the Gaussian
massless equilibrium measure (`B > 0`, `g2 > 0`). -/
theorem gaussian_tendsto_heatKernelSpectralDimension_atTop {B g2 : ℝ} (hB : 0 < B)
    (hg2 : 0 < g2) :
    Tendsto (heatKernelSpectralDimension (gaussianMasslessMeasure B g2)) atTop (𝓝 1) := by
  have hprob : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianMasslessDensity B g2 x)) := by
    simpa [gaussianMasslessMeasure_apply] using isProbabilityMeasure_gaussianMasslessMeasure hB hg2
  refine (gaussian_selfConv_tendsto_spectralDim_atTop hB hg2).congr'
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun t ht ↦ ?_)
  rw [gaussianMasslessMeasure_apply]
  exact (heatKernelSpectralDimension_withDensity_eq_selfConv
    (continuous_gaussianMasslessDensity B g2) (hasCompactSupport_gaussianMasslessDensity hB hg2)
    (gaussianMasslessDensity_nonneg hB hg2) (gaussianMasslessDensity_neg B g2) hprob ht).symm

/-- Low-energy limit `v_s(t) → 1` as `t → ∞` for `heatKernelSpectralVariance` of the Gaussian
massless equilibrium measure (`B > 0`, `g2 > 0`). -/
theorem gaussian_tendsto_heatKernelSpectralVariance_atTop {B g2 : ℝ} (hB : 0 < B) (hg2 : 0 < g2) :
    Tendsto (heatKernelSpectralVariance (gaussianMasslessMeasure B g2)) atTop (𝓝 1) := by
  have hprob : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (gaussianMasslessDensity B g2 x)) := by
    simpa [gaussianMasslessMeasure_apply] using isProbabilityMeasure_gaussianMasslessMeasure hB hg2
  refine (gaussian_selfConv_tendsto_spectralVar_atTop hB hg2).congr'
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun t ht ↦ ?_)
  rw [gaussianMasslessMeasure_apply]
  exact (heatKernelSpectralVariance_withDensity_eq_selfConv
    (continuous_gaussianMasslessDensity B g2) (hasCompactSupport_gaussianMasslessDensity hB hg2)
    (gaussianMasslessDensity_nonneg hB hg2) (gaussianMasslessDensity_neg B g2) hprob ht).symm

private theorem hasCompactSupport_quarticOneCutDensity {B g4 g2 a : ℝ} (ha : 0 ≤ a) :
    HasCompactSupport (quarticOneCutDensity B g4 g2 a) := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := -a) (b := a))
    fun x hx ↦ ?_
  by_contra hnot
  apply hx
  rw [quarticOneCutDensity_apply, sqrt_sq_sub_eq_zero_of_notMem_Icc ha hnot, mul_zero]

private theorem isProbabilityMeasure_quarticOneCutMeasure {B g4 g2 a : ℝ} (hB : 0 < B)
    (ha : 0 < a) (hden : B - 6 * g4 * a ^ 4 ≠ 0)
    (hpoly : 12 * g4 ^ 2 * a ^ 8 + 12 * B * g4 * a ^ 4 + 4 * B * g2 * a ^ 2 - B ^ 2 = 0)
    (hnonneg : ∀ x, 0 ≤ quarticOneCutDensity B g4 g2 a x) :
    IsProbabilityMeasure (quarticOneCutMeasure B g4 g2 a) := by
  have hint : Integrable (quarticOneCutDensity B g4 g2 a) volume :=
    (continuous_quarticOneCutDensity B g4 g2 a).integrable_of_hasCompactSupport
      (hasCompactSupport_quarticOneCutDensity ha.le)
  refine ⟨?_⟩
  rw [quarticOneCutMeasure_apply, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg),
    integral_quarticOneCutDensity_eq_one hB ha hden hpoly, ENNReal.ofReal_one]

/-- Low-energy limit `d_s(t) → 1` as `t → ∞` for `densitySpectralDim` of the quartic one-cut
self-convolution density. -/
theorem quarticOneCut_selfConv_tendsto_spectralDim_atTop {B g4 g2 a : ℝ} (hB : 0 < B)
    (ha : 0 < a) (hden : B - 6 * g4 * a ^ 4 ≠ 0)
    (hpoly : 12 * g4 ^ 2 * a ^ 8 + 12 * B * g4 * a ^ 4 + 4 * B * g2 * a ^ 2 - B ^ 2 = 0)
    (hnonneg : ∀ x, 0 ≤ quarticOneCutDensity B g4 g2 a x) :
    Tendsto (densitySpectralDim (selfConvDensity (quarticOneCutDensity B g4 g2 a))) atTop
      (𝓝 1) :=
  selfConv_tendsto_spectralDim_atTop (continuous_quarticOneCutDensity B g4 g2 a)
    (hasCompactSupport_quarticOneCutDensity ha.le) hnonneg
    (selfConvDensity_zero_pos_of_prob (continuous_quarticOneCutDensity B g4 g2 a)
      (hasCompactSupport_quarticOneCutDensity ha.le) hnonneg
      (quarticOneCutDensity_neg B g4 g2 a)
      (by simpa [quarticOneCutMeasure_apply] using
        isProbabilityMeasure_quarticOneCutMeasure hB ha hden hpoly hnonneg))

/-- Low-energy limit `v_s(t) → 1` as `t → ∞` for `densitySpectralVar` of the quartic one-cut
self-convolution density. -/
theorem quarticOneCut_selfConv_tendsto_spectralVar_atTop {B g4 g2 a : ℝ} (hB : 0 < B)
    (ha : 0 < a) (hden : B - 6 * g4 * a ^ 4 ≠ 0)
    (hpoly : 12 * g4 ^ 2 * a ^ 8 + 12 * B * g4 * a ^ 4 + 4 * B * g2 * a ^ 2 - B ^ 2 = 0)
    (hnonneg : ∀ x, 0 ≤ quarticOneCutDensity B g4 g2 a x) :
    Tendsto (densitySpectralVar (selfConvDensity (quarticOneCutDensity B g4 g2 a))) atTop
      (𝓝 1) :=
  selfConv_tendsto_spectralVar_atTop (continuous_quarticOneCutDensity B g4 g2 a)
    (hasCompactSupport_quarticOneCutDensity ha.le) hnonneg
    (selfConvDensity_zero_pos_of_prob (continuous_quarticOneCutDensity B g4 g2 a)
      (hasCompactSupport_quarticOneCutDensity ha.le) hnonneg
      (quarticOneCutDensity_neg B g4 g2 a)
      (by simpa [quarticOneCutMeasure_apply] using
        isProbabilityMeasure_quarticOneCutMeasure hB ha hden hpoly hnonneg))

/-- Low-energy limit `d_s(t) → 1` as `t → ∞` for `heatKernelSpectralDimension` of the quartic
one-cut equilibrium measure. -/
theorem quarticOneCut_tendsto_heatKernelSpectralDimension_atTop {B g4 g2 a : ℝ} (hB : 0 < B)
    (ha : 0 < a) (hden : B - 6 * g4 * a ^ 4 ≠ 0)
    (hpoly : 12 * g4 ^ 2 * a ^ 8 + 12 * B * g4 * a ^ 4 + 4 * B * g2 * a ^ 2 - B ^ 2 = 0)
    (hnonneg : ∀ x, 0 ≤ quarticOneCutDensity B g4 g2 a x) :
    Tendsto (heatKernelSpectralDimension (quarticOneCutMeasure B g4 g2 a)) atTop (𝓝 1) := by
  have hprob : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (quarticOneCutDensity B g4 g2 a x)) := by
    simpa [quarticOneCutMeasure_apply] using
      isProbabilityMeasure_quarticOneCutMeasure hB ha hden hpoly hnonneg
  refine (quarticOneCut_selfConv_tendsto_spectralDim_atTop hB ha hden hpoly hnonneg).congr'
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun t ht ↦ ?_)
  rw [quarticOneCutMeasure_apply]
  exact (heatKernelSpectralDimension_withDensity_eq_selfConv
    (continuous_quarticOneCutDensity B g4 g2 a) (hasCompactSupport_quarticOneCutDensity ha.le)
    hnonneg (quarticOneCutDensity_neg B g4 g2 a) hprob ht).symm

/-- Low-energy limit `v_s(t) → 1` as `t → ∞` for `heatKernelSpectralVariance` of the quartic
one-cut equilibrium measure. -/
theorem quarticOneCut_tendsto_heatKernelSpectralVariance_atTop {B g4 g2 a : ℝ} (hB : 0 < B)
    (ha : 0 < a) (hden : B - 6 * g4 * a ^ 4 ≠ 0)
    (hpoly : 12 * g4 ^ 2 * a ^ 8 + 12 * B * g4 * a ^ 4 + 4 * B * g2 * a ^ 2 - B ^ 2 = 0)
    (hnonneg : ∀ x, 0 ≤ quarticOneCutDensity B g4 g2 a x) :
    Tendsto (heatKernelSpectralVariance (quarticOneCutMeasure B g4 g2 a)) atTop (𝓝 1) := by
  have hprob : IsProbabilityMeasure
      (volume.withDensity fun x ↦ ENNReal.ofReal (quarticOneCutDensity B g4 g2 a x)) := by
    simpa [quarticOneCutMeasure_apply] using
      isProbabilityMeasure_quarticOneCutMeasure hB ha hden hpoly hnonneg
  refine (quarticOneCut_selfConv_tendsto_spectralVar_atTop hB ha hden hpoly hnonneg).congr'
    (Eventually.mono (eventually_gt_atTop (0 : ℝ)) fun t ht ↦ ?_)
  rw [quarticOneCutMeasure_apply]
  exact (heatKernelSpectralVariance_withDensity_eq_selfConv
    (continuous_quarticOneCutDensity B g4 g2 a) (hasCompactSupport_quarticOneCutDensity ha.le)
    hnonneg (quarticOneCutDensity_neg B g4 g2 a) hprob ht).symm

/-- Non-vacuous witness for the quartic one-cut Fredholm solution and `t → ∞` spectral limits at
`B = 4`, `g4 = 1 / 3`, `g2 = -1 / 12`, `a = 1`. -/
theorem quarticOneCut_tendsto_spectralLimits_witness :
    let B : ℝ := 4
    let g4 : ℝ := 1 / 3
    let g2 : ℝ := -1 / 12
    let a : ℝ := 1
    12 * g4 ^ 2 * a ^ 8 + 12 * B * g4 * a ^ 4 + 4 * B * g2 * a ^ 2 - B ^ 2 = 0 ∧
      B - 6 * g4 * a ^ 4 ≠ 0 ∧ (∀ x : ℝ, 0 ≤ quarticOneCutDensity B g4 g2 a x) ∧
      OneCutMasslessSystem 2 2 g4 g2 a (quarticOneCutSecondMoment B g4 g2 a)
        (quarticOneCutDensity B g4 g2 a) ∧
      Tendsto (densitySpectralDim (selfConvDensity (quarticOneCutDensity B g4 g2 a)))
        atTop (𝓝 1) ∧
      Tendsto (densitySpectralVar (selfConvDensity (quarticOneCutDensity B g4 g2 a)))
        atTop (𝓝 1) ∧
      Tendsto (heatKernelSpectralDimension (quarticOneCutMeasure B g4 g2 a)) atTop (𝓝 1) ∧
      Tendsto (heatKernelSpectralVariance (quarticOneCutMeasure B g4 g2 a)) atTop (𝓝 1) := by
  intro B g4 g2 a
  obtain ⟨hpoly, _, hnonneg⟩ := quartic_oneCut_nonvacuous_witness
  have hB : 0 < B := by norm_num
  have ha : 0 < a := by norm_num
  have hden : B - 6 * g4 * a ^ 4 ≠ 0 := by norm_num
  exact ⟨hpoly, hden, hnonneg,
    (by have h4 : (2 : ℝ) + 2 = B := by norm_num
        rw [← h4]
        exact quarticOneCutDensity_solves_oneCutMasslessSystem (β := 2) (β2 := 2) (g4 := g4)
          (g2 := g2) (a := a) (by norm_num) (by norm_num) ha (by norm_num) (by norm_num)),
    quarticOneCut_selfConv_tendsto_spectralDim_atTop hB ha hden hpoly hnonneg,
    quarticOneCut_selfConv_tendsto_spectralVar_atTop hB ha hden hpoly hnonneg,
    quarticOneCut_tendsto_heatKernelSpectralDimension_atTop hB ha hden hpoly hnonneg,
    quarticOneCut_tendsto_heatKernelSpectralVariance_atTop hB ha hden hpoly hnonneg⟩

end Papers.arxiv_2405_05056
