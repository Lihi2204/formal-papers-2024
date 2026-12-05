module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhaolei Cui, Yuebao Wang, "A Breiman's
   theorem for conditional dependent random vector and its applications to risk theory",
   arXiv:2404.17404, https://arxiv.org/abs/2404.17404. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_17404.SarmanovDefs
public import TauCeti.Probability.Distributions.Exponential.Basic
public import TauCeti.Probability.Distributions.Pareto.Basic

import TauCeti.Probability.Quantile

/-!
# Proper Sarmanov Kernel Boundedness and Classical Kernel Families

This module formalizes Proposition 1.C (`prop1_C_bounded`: boundedness of kernels for proper
bivariate Sarmanov distributions) and Cases 1–3 of Section 1 in Cui and Wang (`arXiv:2404.17404`):
Farlie–Gumbel–Morgenstern (FGM) kernels, exponential kernels (with a non-vacuity instantiation on
Pareto and Exponential marginals), and moment kernels (including unbounded-support obstruction).

## Main declarations

- `prop1_C_bounded`: Proposition 1.C boundedness of kernels on `realSupport` and `posSupport`.
- `fgmKernel₁`, `fgmKernel₂`, `fgm_isProbabilityMeasure`, `fgm_isBivariateSarmanov`,
  `fgm_isProperBivariateSarmanov`: Case 1 (FGM kernels).
- `expKernel₁`, `expKernel₂`, `expKernel_isProbabilityMeasure`, `expKernel_isBivariateSarmanov`,
  `expKernel_isProperBivariateSarmanov`, `expKernel_pareto_exp_isProperBivariateSarmanov`:
  Case 2 (exponential kernels).
- `momentKernel`, `momentKernel_isProbabilityMeasure`, `momentKernel_isBivariateSarmanov`,
  `not_isBivariateSarmanov_momentKernel_of_unbounded`,
  `not_isProperBivariateSarmanov_momentKernel_of_unbounded`: Case 3 (moment kernels).

## Source correspondence

- `main.tex` (`arXiv:2404.17404`), lines 230–250 (Cases 1–3 and
  Proposition 1.C).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology TauCeti.Probability
open scoped ENNReal NNReal Interval

namespace Papers.arxiv_2404_17404

/-! ### 1. Boundedness of Proper Sarmanov Kernels (Proposition 1.C) -/

section Proposition1C

private lemma exists_pos_and_neg_of_integral_eq_zero {μ : Measure ℝ} {φ : ℝ → ℝ}
    {S : Set ℝ} (hS : ∀ᵐ x ∂μ, x ∈ S) (hi : Integrable φ μ) (hz : ∫ x, φ x ∂μ = 0)
    (hne : ¬ (φ =ᵐ[μ] 0)) : (∃ x ∈ S, 0 < φ x) ∧ (∃ x ∈ S, φ x < 0) := by
  refine ⟨?_, ?_⟩
  · by_contra hle; push Not at hle
    have hae0 : (fun x ↦ -φ x) =ᵐ[μ] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (hS.mono fun x hx ↦ neg_nonneg.mpr (hle x hx))
        hi.neg).mp (by rw [integral_neg, hz, neg_zero])
    exact hne (hae0.mono fun x hx ↦ by simpa using neg_eq_zero.mp hx)
  · by_contra hge; push Not at hge
    exact hne ((integral_eq_zero_iff_of_nonneg_ae (hS.mono fun x hx ↦ hge x hx) hi).mp hz)

/-- **Proposition 1.C (repaired with a.e. non-vanishing)**: for any proper bivariate Sarmanov
distribution with `0 < Y` a.s., both kernels `φ₁` and `φ₂` are bounded on their respective
supports `realSupport (P.map X)` and `posSupport (P.map Y)`. -/
theorem prop1_C_bounded {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ} {φ₁ φ₂ : ℝ → ℝ}
    (hP : IsProperBivariateSarmanov P X Y θ φ₁ φ₂) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) :
    (∃ b₁ > 0, ∀ x ∈ realSupport (P.map X), |φ₁ x| ≤ b₁) ∧
      (∃ b₂ > 0, ∀ y ∈ ProbabilityTheory.posSupport (P.map Y), |φ₂ y| ≤ b₂) := by
  obtain ⟨hS, hθ, hne₁, hne₂⟩ := hP
  have _ : IsProbabilityMeasure (P.map X) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_fst).mpr inferInstance
  have _ : IsProbabilityMeasure (P.map Y) :=
    (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_snd).mpr inferInstance
  have hYpos_map : ∀ᵐ y ∂(P.map Y), 0 < y :=
    (MeasureTheory.ae_map_iff hS.aemeasurable_snd measurableSet_Ioi).mpr hYpos
  obtain ⟨⟨x₁, hx₁_supp, hx₁_pos⟩, ⟨x₂, hx₂_supp, hx₂_neg⟩⟩ :=
    exists_pos_and_neg_of_integral_eq_zero (ae_mem_realSupport (P.map X))
      hS.integrable_fst hS.integral_fst_eq_zero hne₁
  obtain ⟨⟨y₁, hy₁_supp, hy₁_pos⟩, ⟨y₂, hy₂_supp, hy₂_neg⟩⟩ :=
    exists_pos_and_neg_of_integral_eq_zero (ae_mem_posSupport_of_ae_pos (P.map Y) hYpos_map)
      hS.integrable_snd hS.integral_snd_eq_zero hne₂
  have bound_from_pts : ∀ {a b : ℝ} {f : ℝ → ℝ} {S : Set ℝ},
      0 < a → b < 0 → (∀ z ∈ S, 0 ≤ 1 + θ * f z * a) → (∀ z ∈ S, 0 ≤ 1 + θ * f z * b) →
      ∃ B > 0, ∀ z ∈ S, |f z| ≤ B := fun {a b f S} ha hb hSa hSb ↦ by
    rcases lt_or_gt_of_ne hθ with hθ_neg | hθ_pos
    · have hp1 : 0 < (-θ) * a := mul_pos (neg_pos.mpr hθ_neg) ha
      have hp2 : 0 < (-θ) * (-b) := mul_pos (neg_pos.mpr hθ_neg) (neg_pos.mpr hb)
      refine ⟨max (1 / ((-θ) * a)) (1 / ((-θ) * (-b))),
        lt_max_of_lt_left (div_pos one_pos hp1), fun z hz ↦ abs_le.mpr ⟨?_, ?_⟩⟩
      · have h1 := hSb z hz
        have hle := (le_div_iff₀' hp2).mpr (by linarith : (-θ) * (-b) * (-f z) ≤ 1)
        linarith [le_max_right (1 / ((-θ) * a)) (1 / ((-θ) * (-b)))]
      · have h1 := hSa z hz
        exact ((le_div_iff₀' hp1).mpr (by linarith : (-θ) * a * f z ≤ 1)).trans (le_max_left _ _)
    · have hp1 : 0 < θ * (-b) := mul_pos hθ_pos (neg_pos.mpr hb)
      have hp2 : 0 < θ * a := mul_pos hθ_pos ha
      refine ⟨max (1 / (θ * (-b))) (1 / (θ * a)),
        lt_max_of_lt_left (div_pos one_pos hp1), fun z hz ↦ abs_le.mpr ⟨?_, ?_⟩⟩
      · have h1 := hSa z hz
        have hle := (le_div_iff₀' hp2).mpr (by linarith : θ * a * (-f z) ≤ 1)
        linarith [le_max_right (1 / (θ * (-b))) (1 / (θ * a))]
      · have h1 := hSb z hz
        exact ((le_div_iff₀' hp1).mpr (by linarith : θ * (-b) * f z ≤ 1)).trans (le_max_left _ _)
  exact ⟨bound_from_pts hy₁_pos hy₂_neg
      (fun x hx ↦ hS.nonneg_on_support x hx y₁ hy₁_supp)
      (fun x hx ↦ hS.nonneg_on_support x hx y₂ hy₂_supp),
    bound_from_pts hx₁_pos hx₂_neg
      (fun y hy ↦ by linarith [hS.nonneg_on_support x₁ hx₁_supp y hy])
      (fun y hy ↦ by linarith [hS.nonneg_on_support x₂ hx₂_supp y hy])⟩

end Proposition1C

/-! ### 2. Classical Sarmanov Kernel Families (Cases 1–3) -/

section KernelExamples

/-- First FGM kernel `φ₁(x) = 1 - 2 * F(x)` for `(P, X)`. -/
def fgmKernel₁ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (x : ℝ) : ℝ := 1 - 2 * cdf (P.map X) x

/-- Second FGM kernel `φ₂(y) = 1 - 2 * G(y)` for `(P, Y)`. -/
def fgmKernel₂ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (y : ℝ) : ℝ := 1 - 2 * cdf (P.map Y) y

lemma fgmKernel₁_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    fgmKernel₁ P X = fun x ↦ 1 - 2 * cdf (P.map X) x := rfl

@[simp, grind =]
lemma fgmKernel₁_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) :
    fgmKernel₁ P X x = 1 - 2 * cdf (P.map X) x := rfl

lemma fgmKernel₂_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) :
    fgmKernel₂ P Y = fun y ↦ 1 - 2 * cdf (P.map Y) y := rfl

@[simp, grind =]
lemma fgmKernel₂_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (y : ℝ) :
    fgmKernel₂ P Y y = 1 - 2 * cdf (P.map Y) y := rfl

private lemma measurable_fgm (μ : Measure ℝ) : Measurable (fun x ↦ 1 - 2 * cdf μ x) :=
  measurable_const.sub (measurable_const.mul (monotone_cdf μ).measurable)

private lemma abs_fgm_le_one (μ : Measure ℝ) (x : ℝ) : |1 - 2 * cdf μ x| ≤ 1 := by
  have h0 := cdf_nonneg μ x; have h1 := cdf_le_one μ x
  rw [abs_le]; constructor <;> linarith

private lemma integrable_fgm (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (fun x ↦ 1 - 2 * cdf μ x) μ :=
  Integrable.of_bound (measurable_fgm μ).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_fgm_le_one μ x)

private lemma integral_fgm_eq_zero (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : ∫ x, (1 - 2 * cdf μ x) ∂μ = 0 := by
  have hcdf_int : Integrable (cdf μ) μ :=
    Integrable.of_bound (monotone_cdf μ).measurable.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (cdf_nonneg μ x)]; exact cdf_le_one μ x)
  have hcdf_val : ∫ x, cdf μ x ∂μ = 1 / 2 := by
    rw [← integral_map (f := fun u : ℝ ↦ u) (monotone_cdf μ).measurable.aemeasurable
        aestronglyMeasurable_id, Measure.cdf_map_eq_volume_restrict μ,
      setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le zero_le_one,
      integral_id]
    norm_num
  rw [integral_sub (integrable_const (1 : ℝ)) (hcdf_int.const_mul 2), integral_const,
    probReal_univ, smul_eq_mul, mul_one, integral_const_mul, hcdf_val]
  ring

private lemma not_ae_zero_fgm (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] : ¬ ((fun x ↦ 1 - 2 * cdf μ x) =ᵐ[μ] 0) := by
  intro hae
  have hsq : ∫ x, (1 - 2 * cdf μ x) ^ 2 ∂μ = 0 := by
    rw [integral_congr_ae (g := fun _ : ℝ ↦ (0 : ℝ))
      (hae.mono fun x hx ↦ by simp only [Pi.zero_apply] at hx; simp [hx]), integral_zero]
  have hval : ∫ x, (1 - 2 * cdf μ x) ^ 2 ∂μ = 1 / 3 := by
    have hi1 : IntervalIntegrable (fun u : ℝ ↦ (1 : ℝ) - 4 * u) MeasureTheory.volume 0 1 :=
      (continuous_const.sub (continuous_const.mul continuous_id)).intervalIntegrable 0 1
    have hi2 : IntervalIntegrable (fun u : ℝ ↦ 4 * u ^ 2) MeasureTheory.volume 0 1 :=
      (continuous_const.mul (continuous_pow 2)).intervalIntegrable 0 1
    have hi3 : IntervalIntegrable (fun u : ℝ ↦ (4 : ℝ) * u) MeasureTheory.volume 0 1 :=
      (continuous_const.mul continuous_id).intervalIntegrable 0 1
    rw [← integral_map (f := fun u : ℝ ↦ (1 - 2 * u) ^ 2)
        (monotone_cdf μ).measurable.aemeasurable
        ((continuous_const.sub (continuous_const.mul continuous_id)).pow
          2).aestronglyMeasurable,
      Measure.cdf_map_eq_volume_restrict μ, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
      ← intervalIntegral.integral_of_le zero_le_one,
      show ∫ u in (0 : ℝ)..1, (1 - 2 * u) ^ 2 = ∫ u in (0 : ℝ)..1, (1 - 4 * u + 4 * u ^ 2) from
        intervalIntegral.integral_congr fun u _ ↦ by ring,
      intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_sub intervalIntegrable_const hi3,
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_id, integral_pow]
    norm_num
  linarith

private lemma fgm_nonneg {μ ν : Measure ℝ} {θ : ℝ} (hθ : |θ| ≤ 1) (x y : ℝ) :
    0 ≤ 1 + θ * (1 - 2 * cdf μ x) * (1 - 2 * cdf ν y) := by
  have hbd : |θ * (1 - 2 * cdf μ x) * (1 - 2 * cdf ν y)| ≤ 1 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hθ (abs_fgm_le_one μ x) (abs_nonneg _) zero_le_one)
      (abs_fgm_le_one ν y) (abs_nonneg _) (mul_nonneg zero_le_one zero_le_one)).trans_eq
      (by norm_num)
  linarith [(abs_le.mp hbd).1]

/-- Probability measure instance for the FGM Sarmanov measure. -/
theorem fgm_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) [NullSingletonClass (P.map X)]
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hθ : |θ| ≤ 1) :
    IsProbabilityMeasure
      (sarmanovMeasure (P.map X) (P.map Y) θ (fgmKernel₁ P X) (fgmKernel₂ P Y)) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact sarmanovMeasure_isProbabilityMeasure (P.map X) (P.map Y) θ
    (integrable_fgm (P.map X)) (integrable_fgm (P.map Y)) (integral_fgm_eq_zero (P.map X))
    ((MeasureTheory.ae_map_iff hY measurableSet_Ioi).mpr hYpos) fun x _ y _ ↦ fgm_nonneg hθ x y

/-- **Case 1 (FGM)**: for continuous marginals (`NullSingletonClass`) with `0 < Y` a.s. and
`|θ| ≤ 1`, `sarmanovMeasure` with FGM kernels gives a bivariate Sarmanov vector. -/
theorem fgm_isBivariateSarmanov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    [NullSingletonClass (P.map X)] [NullSingletonClass (P.map Y)]
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hθ : |θ| ≤ 1) :
    let _ := fgm_isProbabilityMeasure P hX hY hYpos hθ
    IsBivariateSarmanov
      (sarmanovMeasure (P.map X) (P.map Y) θ (fgmKernel₁ P X) (fgmKernel₂ P Y))
      Prod.fst Prod.snd θ (fgmKernel₁ P X) (fgmKernel₂ P Y) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact isBivariateSarmanov_sarmanovMeasure (P.map X) (P.map Y) θ
    (measurable_fgm (P.map X)) (measurable_fgm (P.map Y))
    (integrable_fgm (P.map X)) (integrable_fgm (P.map Y))
    (integral_fgm_eq_zero (P.map X)) (integral_fgm_eq_zero (P.map Y))
    ((MeasureTheory.ae_map_iff hY measurableSet_Ioi).mpr hYpos) fun x _ y _ ↦ fgm_nonneg hθ x y

/-- **Case 1 (FGM proper)**: when `θ ≠ 0`, `|θ| ≤ 1`, and marginals are atomless with `0 < Y`
a.s., `sarmanovMeasure` with FGM kernels is a proper bivariate Sarmanov vector. -/
theorem fgm_isProperBivariateSarmanov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    [NullSingletonClass (P.map X)] [NullSingletonClass (P.map Y)]
    (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hθ0 : θ ≠ 0) (hθ : |θ| ≤ 1) :
    let _ := fgm_isProbabilityMeasure P hX hY hYpos hθ
    IsProperBivariateSarmanov
      (sarmanovMeasure (P.map X) (P.map Y) θ (fgmKernel₁ P X) (fgmKernel₂ P Y))
      Prod.fst Prod.snd θ (fgmKernel₁ P X) (fgmKernel₂ P Y) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact isProperBivariateSarmanov_sarmanovMeasure (P.map X) (P.map Y) θ
    (measurable_fgm (P.map X)) (measurable_fgm (P.map Y))
    (integrable_fgm (P.map X)) (integrable_fgm (P.map Y))
    (integral_fgm_eq_zero (P.map X)) (integral_fgm_eq_zero (P.map Y))
    ((MeasureTheory.ae_map_iff hY measurableSet_Ioi).mpr hYpos)
    (fun x _ y _ ↦ fgm_nonneg hθ x y) hθ0
    (not_ae_zero_fgm (P.map X)) (not_ae_zero_fgm (P.map Y))

/-- First exponential Sarmanov kernel `(exp(-x) - c₁) * 1_{[0, ∞)}(x)`. -/
def expKernel₁ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ)
    (x : ℝ) : ℝ :=
  if 0 ≤ x then
    Real.exp (-x) - (∫ ω in {ω | 0 ≤ X ω}, Real.exp (-X ω) ∂P) / P.real {ω | 0 ≤ X ω}
  else 0

/-- Second exponential Sarmanov kernel `exp(-y) - E[exp(-Y)]`. -/
def expKernel₂ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ)
    (y : ℝ) : ℝ :=
  Real.exp (-y) - ∫ ω, Real.exp (-Y ω) ∂P

lemma expKernel₁_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    expKernel₁ P X = fun x ↦ if 0 ≤ x then
      Real.exp (-x) - (∫ ω in {ω | 0 ≤ X ω}, Real.exp (-X ω) ∂P) / P.real {ω | 0 ≤ X ω}
      else 0 := rfl

@[simp, grind =]
lemma expKernel₁_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) (x : ℝ) :
    expKernel₁ P X x = if 0 ≤ x then
      Real.exp (-x) - (∫ ω in {ω | 0 ≤ X ω}, Real.exp (-X ω) ∂P) / P.real {ω | 0 ≤ X ω}
      else 0 := rfl

lemma expKernel₂_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) :
    expKernel₂ P Y = fun y ↦ Real.exp (-y) - ∫ ω, Real.exp (-Y ω) ∂P := rfl

@[simp, grind =]
lemma expKernel₂_apply {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Y : Ω → ℝ) (y : ℝ) :
    expKernel₂ P Y y = Real.exp (-y) - ∫ ω, Real.exp (-Y ω) ∂P := rfl

private lemma integrableOn_exp_neg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IntegrableOn (fun ω ↦ Real.exp (-X ω)) {ω | 0 ≤ X ω} P := by
  refine Integrable.of_bound
    ((Real.measurable_exp.comp measurable_neg).aemeasurable.comp_aemeasurable
      hX).aestronglyMeasurable.restrict 1 ?_
  filter_upwards [ae_restrict_mem₀ (hX.nullMeasurable measurableSet_Ici)] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ X ω from hω])

private lemma abs_expKernel₁_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) (x : ℝ) :
    |expKernel₁ P X x| ≤ 1 := by
  have hc : (∫ ω in {ω | 0 ≤ X ω}, Real.exp (-X ω) ∂P) / P.real {ω | 0 ≤ X ω} ∈
      Set.Icc (0 : ℝ) 1 := by
    by_cases h0 : P.real {ω | 0 ≤ X ω} = 0
    · simp [h0]
    have hpos : 0 < P.real {ω | 0 ≤ X ω} := lt_of_le_of_ne measureReal_nonneg (Ne.symm h0)
    refine ⟨div_nonneg (integral_nonneg fun ω ↦ (Real.exp_pos _).le) hpos.le,
      (div_le_one hpos).mpr ?_⟩
    calc ∫ ω in {ω | 0 ≤ X ω}, Real.exp (-X ω) ∂P
        ≤ ∫ _ in {ω | 0 ≤ X ω}, (1 : ℝ) ∂P := by
          refine integral_mono_ae (integrableOn_exp_neg P hX)
            (integrableOn_const (measure_ne_top _ _)) ?_
          filter_upwards [ae_restrict_mem₀ (hX.nullMeasurable measurableSet_Ici)] with ω hω
          exact Real.exp_le_one_iff.mpr (by linarith [show (0 : ℝ) ≤ X ω from hω])
      _ = P.real {ω | 0 ≤ X ω} := by rw [setIntegral_const, smul_eq_mul, mul_one]
  rw [expKernel₁_apply]
  split_ifs with hx
  · have hexp0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
    have hexp1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [abs_le]; constructor <;> linarith [hc.1, hc.2]
  · simp

private lemma integral_expKernel₁_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P)
    (hpos : 0 < P.real {ω | 0 ≤ X ω}) : ∫ x, expKernel₁ P X x ∂(P.map X) = 0 := by
  let c₁ := (∫ ω in {ω | 0 ≤ X ω}, Real.exp (-X ω) ∂P) / P.real {ω | 0 ≤ X ω}
  have heq : expKernel₁ P X = (Set.Ici (0 : ℝ)).indicator (fun x ↦ Real.exp (-x) - c₁) := by
    ext x; simp [expKernel₁_apply, Set.indicator_apply, c₁]
  have hmeas : Measurable (expKernel₁ P X) := Measurable.ite measurableSet_Ici
    ((Real.measurable_exp.comp measurable_neg).sub measurable_const) measurable_const
  rw [heq, integral_map hX (by rw [← heq]; exact hmeas.aestronglyMeasurable)]
  change ∫ ω, (((Set.Ici (0 : ℝ)).indicator (fun x ↦ Real.exp (-x) - c₁)) ∘ X) ω ∂P = 0
  rw [show (((Set.Ici (0 : ℝ)).indicator (fun x ↦ Real.exp (-x) - c₁)) ∘ X) =
      (X ⁻¹' Set.Ici (0 : ℝ)).indicator (fun ω ↦ Real.exp (-X ω) - c₁) from rfl,
    integral_indicator₀ (hX.nullMeasurable measurableSet_Ici)]
  change ∫ ω in {ω | 0 ≤ X ω}, (Real.exp (-X ω) - c₁) ∂P = 0
  rw [integral_sub (integrableOn_exp_neg P hX) (integrableOn_const (measure_ne_top _ _)),
    setIntegral_const, smul_eq_mul, mul_comm (P.real _)]
  dsimp [c₁]
  rw [div_mul_cancel₀ _ hpos.ne', sub_self]

private lemma integrable_exp_neg_rv {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) :
    Integrable (fun ω ↦ Real.exp (-Y ω)) P := by
  refine Integrable.of_bound
    ((Real.measurable_exp.comp measurable_neg).aemeasurable.comp_aemeasurable
      hY).aestronglyMeasurable 1 ?_
  filter_upwards [hYpos] with ω hω
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  exact Real.exp_le_one_iff.mpr (by linarith)

private lemma abs_expKernel₂_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    {y : ℝ} (hy : 0 ≤ y) : |expKernel₂ P Y y| ≤ 1 := by
  have hc : ∫ ω, Real.exp (-Y ω) ∂P ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨integral_nonneg fun ω ↦ (Real.exp_pos _).le, by
      calc ∫ ω, Real.exp (-Y ω) ∂P ≤ ∫ _ : Ω, (1 : ℝ) ∂P :=
            integral_mono_ae (integrable_exp_neg_rv P hY hYpos) (integrable_const 1)
              (hYpos.mono fun ω hω ↦ Real.exp_le_one_iff.mpr (by linarith))
        _ = 1 := by simp⟩
  rw [expKernel₂_apply, abs_le]
  have hexp0 : 0 ≤ Real.exp (-y) := (Real.exp_pos _).le
  have hexp1 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  constructor <;> linarith [hc.1, hc.2]

private lemma integrable_expKernel₁ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    Integrable (expKernel₁ P X) (P.map X) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  exact Integrable.of_bound (Measurable.ite measurableSet_Ici
    ((Real.measurable_exp.comp measurable_neg).sub measurable_const)
    measurable_const).aestronglyMeasurable 1
    (Eventually.of_forall fun x ↦ by rw [Real.norm_eq_abs]; exact abs_expKernel₁_le_one P hX x)

private lemma integrable_expKernel₂ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) :
    Integrable (expKernel₂ P Y) (P.map Y) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  refine Integrable.of_bound
    ((Real.measurable_exp.comp measurable_neg).sub measurable_const).aestronglyMeasurable 1 ?_
  filter_upwards [(MeasureTheory.ae_map_iff hY measurableSet_Ioi).mpr hYpos] with y hy
  rw [Real.norm_eq_abs]; exact abs_expKernel₂_le_one P hY hYpos hy.le

private lemma integral_expKernel₂_eq_zero {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} (hY : AEMeasurable Y P) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) :
    ∫ y, expKernel₂ P Y y ∂(P.map Y) = 0 := by
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  simp only [expKernel₂_apply]
  rw [integral_map (f := fun y : ℝ ↦ Real.exp (-y) - ∫ ω, Real.exp (-Y ω) ∂P) hY
    ((Real.measurable_exp.comp measurable_neg).sub measurable_const).aestronglyMeasurable,
    integral_sub (integrable_exp_neg_rv P hY hYpos) (integrable_const _), integral_const,
    probReal_univ, smul_eq_mul, one_mul, sub_self]

private lemma expKernel_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ} (hX : AEMeasurable X P)
    (hY : AEMeasurable Y P) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hθ : |θ| ≤ 1)
    {x y : ℝ} (hy : 0 ≤ y) : 0 ≤ 1 + θ * expKernel₁ P X x * expKernel₂ P Y y := by
  have hbd : |θ * expKernel₁ P X x * expKernel₂ P Y y| ≤ 1 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul hθ (abs_expKernel₁_le_one P hX x) (abs_nonneg _) zero_le_one)
      (abs_expKernel₂_le_one P hY hYpos hy) (abs_nonneg _)
      (mul_nonneg zero_le_one zero_le_one)).trans_eq (by norm_num)
  linarith [(abs_le.mp hbd).1]

/-- Probability measure instance for the Case 2 exponential Sarmanov measure. -/
theorem expKernel_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXpos : 0 < P.real {ω | 0 ≤ X ω}) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hθ : |θ| ≤ 1) :
    IsProbabilityMeasure
      (sarmanovMeasure (P.map X) (P.map Y) θ (expKernel₁ P X) (expKernel₂ P Y)) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact sarmanovMeasure_isProbabilityMeasure (P.map X) (P.map Y) θ
    (integrable_expKernel₁ P hX) (integrable_expKernel₂ P hY hYpos)
    (integral_expKernel₁_eq_zero P hX hXpos)
    ((MeasureTheory.ae_map_iff hY measurableSet_Ioi).mpr hYpos)
    fun _ _ _ hy ↦ expKernel_nonneg P hX hY hYpos hθ hy.1.le

/-- **Case 2 (Exponential kernels)**: when `P(X ≥ 0) > 0`, `0 < Y` a.s., and `|θ| ≤ 1`,
`expKernel₁` and `expKernel₂` satisfy (1.5)–(1.6) and yield a bivariate Sarmanov vector. -/
theorem expKernel_isBivariateSarmanov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (hXpos : 0 < P.real {ω | 0 ≤ X ω}) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hθ : |θ| ≤ 1) :
    let _ := expKernel_isProbabilityMeasure P hX hY hXpos hYpos hθ
    IsBivariateSarmanov
      (sarmanovMeasure (P.map X) (P.map Y) θ (expKernel₁ P X) (expKernel₂ P Y))
      Prod.fst Prod.snd θ (expKernel₁ P X) (expKernel₂ P Y) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  exact isBivariateSarmanov_sarmanovMeasure (P.map X) (P.map Y) θ
    (Measurable.ite measurableSet_Ici
      ((Real.measurable_exp.comp measurable_neg).sub measurable_const) measurable_const)
    ((Real.measurable_exp.comp measurable_neg).sub measurable_const)
    (integrable_expKernel₁ P hX) (integrable_expKernel₂ P hY hYpos)
    (integral_expKernel₁_eq_zero P hX hXpos) (integral_expKernel₂_eq_zero P hY hYpos)
    ((MeasureTheory.ae_map_iff hY measurableSet_Ioi).mpr hYpos)
    fun _ _ _ hy ↦ expKernel_nonneg P hX hY hYpos hθ hy.1.le

/-- **Case 2 (Exponential kernels, proper)**: with `NullSingletonClass` marginals and `θ ≠ 0`,
`expKernel₁` and `expKernel₂` give a proper bivariate Sarmanov vector. -/
theorem expKernel_isProperBivariateSarmanov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    [NullSingletonClass (P.map X)] [NullSingletonClass (P.map Y)]
    (hXpos : 0 < P.real {ω | 0 ≤ X ω}) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hθ0 : θ ≠ 0) (hθ : |θ| ≤ 1) :
    let _ := expKernel_isProbabilityMeasure P hX hY hXpos hYpos hθ
    IsProperBivariateSarmanov
      (sarmanovMeasure (P.map X) (P.map Y) θ (expKernel₁ P X) (expKernel₂ P Y))
      Prod.fst Prod.snd θ (expKernel₁ P X) (expKernel₂ P Y) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hne₁ : ¬ (expKernel₁ P X =ᵐ[P.map X] 0) := fun hae ↦ by
    let c₁ := (∫ ω in {ω | 0 ≤ X ω}, Real.exp (-X ω) ∂P) / P.real {ω | 0 ≤ X ω}
    have hzero : (P.map X) (Set.Ici (0 : ℝ)) = 0 := by
      have hsub : Set.Ici (0 : ℝ) ⊆ {x : ℝ | expKernel₁ P X x ≠ 0} ∪ {-Real.log c₁} := fun x hx ↦
        by_cases (fun h : x = -Real.log c₁ ↦ Or.inr h) fun h ↦ Or.inl <| by
          rw [Set.mem_ofPred_eq, expKernel₁_apply, ite_eq_left (Set.mem_Ici.mp hx)]
          intro heq; apply h
          have h0 : Real.exp (-x) = c₁ := sub_eq_zero.mp heq
          have he : -x = Real.log c₁ := by rw [← h0, Real.log_exp]
          linarith
      exact measure_mono_null hsub (measure_union_null (ae_iff.mp hae) (measure_singleton _))
    have hmap_eq : (P.map X).real (Set.Ici (0 : ℝ)) = P.real {ω | 0 ≤ X ω} := by
      rw [map_measureReal_apply_of_aemeasurable hX measurableSet_Ici]; rfl
    have hreal : (P.map X).real (Set.Ici (0 : ℝ)) = 0 := by simp [Measure.real, hzero]
    linarith
  have hne₂ : ¬ (expKernel₂ P Y =ᵐ[P.map Y] 0) := fun hae ↦ by
    let c₂ := ∫ ω, Real.exp (-Y ω) ∂P
    have h1 : (P.map Y) {-Real.log c₂} = 1 :=
      (mem_ae_iff_prob_eq_one (measurableSet_singleton _)).mp (hae.mono fun y hy ↦ by
        simp only [Pi.zero_apply, expKernel₂_apply] at hy
        have h0 : Real.exp (-y) = c₂ := sub_eq_zero.mp hy
        have he : -y = Real.log c₂ := by rw [← h0, Real.log_exp]
        linarith)
    exact one_ne_zero (h1.symm.trans (measure_singleton _))
  exact isProperBivariateSarmanov_sarmanovMeasure (P.map X) (P.map Y) θ
    (Measurable.ite measurableSet_Ici
      ((Real.measurable_exp.comp measurable_neg).sub measurable_const) measurable_const)
    ((Real.measurable_exp.comp measurable_neg).sub measurable_const)
    (integrable_expKernel₁ P hX) (integrable_expKernel₂ P hY hYpos)
    (integral_expKernel₁_eq_zero P hX hXpos) (integral_expKernel₂_eq_zero P hY hYpos)
    ((MeasureTheory.ae_map_iff hY measurableSet_Ioi).mpr hYpos)
    (fun _ _ _ hy ↦ expKernel_nonneg P hX hY hYpos hθ hy.1.le) hθ0 hne₁ hne₂

private lemma nullSingletonClass_paretoMeasure (t r : ℝ) :
    NullSingletonClass (paretoMeasure t r) := by
  rw [paretoMeasure_eq_withDensity_ofReal]; infer_instance

/-- Auxiliary probability-positivity and support-positivity setup for the Pareto–Exponential
Sarmanov realization. -/
lemma pareto_exp_setup {x₀ α r : ℝ} (hx₀ : 0 < x₀) (hα : 0 < α) (hr : 0 < r) :
    let _ := isProbabilityMeasure_paretoMeasure hx₀ hα
    let _ := isProbabilityMeasure_expMeasure hr
    let P₀ := (paretoMeasure x₀ α).prod (expMeasure r)
    0 < P₀.real {p : ℝ × ℝ | 0 ≤ p.1} ∧ ∀ᵐ p ∂P₀, 0 < p.2 := by
  have _ := isProbabilityMeasure_paretoMeasure hx₀ hα
  have _ := isProbabilityMeasure_expMeasure hr
  let P₀ := (paretoMeasure x₀ α).prod (expMeasure r)
  have hfst : P₀.map Prod.fst = paretoMeasure x₀ α := by simp [P₀]
  have hsnd : P₀.map Prod.snd = expMeasure r := by simp [P₀]
  refine ⟨?_, (MeasureTheory.ae_map_iff measurable_snd.aemeasurable measurableSet_Ioi).mp
      (by rw [hsnd]; exact ae_pos_expMeasure r)⟩
  have h1 : (P₀.map Prod.fst).real (Set.Ici 0) = P₀.real {p : ℝ × ℝ | 0 ≤ p.1} := by
    rw [map_measureReal_apply measurable_fst measurableSet_Ici]; rfl
  rw [← h1, hfst, measureReal_def,
    (mem_ae_iff_prob_eq_one measurableSet_Ici).mp
      ((ae_paretoMeasure_mem_Ici x₀ α).mono fun _ hx ↦ hx₀.le.trans hx), ENNReal.toReal_one]
  exact zero_lt_one

/-- Non-vacuity instantiation of Case 2 on Pareto and Exponential marginals. -/
theorem expKernel_pareto_exp_isProperBivariateSarmanov {x₀ α r θ : ℝ}
    (hx₀ : 0 < x₀) (hα : 0 < α) (hr : 0 < r) (hθ0 : θ ≠ 0) (hθ : |θ| ≤ 1) :
    let _ := isProbabilityMeasure_paretoMeasure hx₀ hα
    let _ := isProbabilityMeasure_expMeasure hr
    let P₀ := (paretoMeasure x₀ α).prod (expMeasure r)
    let _ := expKernel_isProbabilityMeasure P₀ measurable_fst.aemeasurable
      measurable_snd.aemeasurable (pareto_exp_setup hx₀ hα hr).1
      (pareto_exp_setup hx₀ hα hr).2 hθ
    IsProperBivariateSarmanov
      (sarmanovMeasure (P₀.map Prod.fst) (P₀.map Prod.snd) θ
        (expKernel₁ P₀ Prod.fst) (expKernel₂ P₀ Prod.snd))
      Prod.fst Prod.snd θ (expKernel₁ P₀ Prod.fst) (expKernel₂ P₀ Prod.snd) := by
  have _ := isProbabilityMeasure_paretoMeasure hx₀ hα
  have _ := isProbabilityMeasure_expMeasure hr
  let P₀ : Measure (ℝ × ℝ) := (paretoMeasure x₀ α).prod (expMeasure r)
  have hfst : P₀.map Prod.fst = paretoMeasure x₀ α := by simp [P₀]
  have hsnd : P₀.map Prod.snd = expMeasure r := by simp [P₀]
  have _ : NullSingletonClass (P₀.map Prod.fst) := by
    rw [hfst]; exact nullSingletonClass_paretoMeasure x₀ α
  have _ : NullSingletonClass (P₀.map Prod.snd) := by
    rw [hsnd]; infer_instance
  exact expKernel_isProperBivariateSarmanov P₀ measurable_fst.aemeasurable
    measurable_snd.aemeasurable (pareto_exp_setup hx₀ hα hr).1
    (pareto_exp_setup hx₀ hα hr).2 hθ0 hθ

/-- Moment kernel `x ^ p - ∫ t, t ^ p ∂μ` for Case 3. -/
def momentKernel (μ : Measure ℝ) (p : ℝ) (x : ℝ) : ℝ :=
  x ^ p - ∫ t, t ^ p ∂μ

lemma momentKernel_def (μ : Measure ℝ) (p : ℝ) :
    momentKernel μ p = fun x ↦ x ^ p - ∫ t, t ^ p ∂μ := rfl

@[simp, grind =]
lemma momentKernel_apply (μ : Measure ℝ) (p : ℝ) (x : ℝ) :
    momentKernel μ p x = x ^ p - ∫ t, t ^ p ∂μ := rfl

private lemma momentKernel_integrable_of_bound {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {p M : ℝ} {S : Set ℝ} (hS : ∀ᵐ x ∂μ, x ∈ S)
    (hM : ∀ x ∈ S, |momentKernel μ p x| ≤ M) : Integrable (momentKernel μ p) μ :=
  Integrable.of_bound ((measurable_id.pow_const p).sub measurable_const).aestronglyMeasurable M
    (hS.mono fun x hx ↦ by rw [Real.norm_eq_abs]; exact hM x hx)

private lemma momentKernel_integral_eq_zero_of_integrable {μ : Measure ℝ}
    [IsProbabilityMeasure μ] {p : ℝ} (hi : Integrable (momentKernel μ p) μ) :
    ∫ x, momentKernel μ p x ∂μ = 0 := by
  have hip : Integrable (fun t : ℝ ↦ t ^ p) μ :=
    (hi.add (integrable_const (∫ t, t ^ p ∂μ))).congr
      (Eventually.of_forall fun t ↦ by simp [momentKernel_apply])
  rw [momentKernel_def, integral_sub hip (integrable_const _), integral_const,
    probReal_univ, smul_eq_mul, one_mul, sub_self]

private lemma momentKernel_nonneg {μ ν : Measure ℝ} {θ p q M₁ M₂ x y : ℝ}
    (hM₁ : |momentKernel μ p x| ≤ M₁) (hM₂ : |momentKernel ν q y| ≤ M₂)
    (hθ : |θ| * M₁ * M₂ ≤ 1) : 0 ≤ 1 + θ * momentKernel μ p x * momentKernel ν q y := by
  have hbd : |θ * momentKernel μ p x * momentKernel ν q y| ≤ 1 := by
    rw [abs_mul, abs_mul]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hM₁ (abs_nonneg θ)) hM₂
      (abs_nonneg _) (mul_nonneg (abs_nonneg θ) ((abs_nonneg _).trans hM₁))).trans hθ
  linarith [(abs_le.mp hbd).1]

/-- Probability measure instance for the bounded Case 3 moment Sarmanov measure. -/
theorem momentKernel_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ p q M₁ M₂ : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hM₁ : ∀ x ∈ realSupport (P.map X), |momentKernel (P.map X) p x| ≤ M₁)
    (hM₂ : ∀ y ∈ ProbabilityTheory.posSupport (P.map Y), |momentKernel (P.map Y) q y| ≤ M₂)
    (hθ : |θ| * M₁ * M₂ ≤ 1) :
    IsProbabilityMeasure
      (sarmanovMeasure (P.map X) (P.map Y) θ
        (momentKernel (P.map X) p) (momentKernel (P.map Y) q)) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hYpos_map := (MeasureTheory.ae_map_iff hY measurableSet_Ioi).mpr hYpos
  have hi₁ := momentKernel_integrable_of_bound (ae_mem_realSupport (P.map X)) hM₁
  have hi₂ := momentKernel_integrable_of_bound (ae_mem_posSupport_of_ae_pos (P.map Y) hYpos_map) hM₂
  exact sarmanovMeasure_isProbabilityMeasure (P.map X) (P.map Y) θ hi₁ hi₂
    (momentKernel_integral_eq_zero_of_integrable hi₁) hYpos_map
    fun x hx y hy ↦ momentKernel_nonneg (hM₁ x hx) (hM₂ y hy) hθ

/-- **Case 3 (Moment kernels, bounded case)**: bounded moment kernels with `|θ| * M₁ * M₂ ≤ 1`
yield a genuine bivariate Sarmanov vector. -/
theorem momentKernel_isBivariateSarmanov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ p q M₁ M₂ : ℝ}
    (hX : AEMeasurable X P) (hY : AEMeasurable Y P) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω)
    (hM₁ : ∀ x ∈ realSupport (P.map X), |momentKernel (P.map X) p x| ≤ M₁)
    (hM₂ : ∀ y ∈ ProbabilityTheory.posSupport (P.map Y), |momentKernel (P.map Y) q y| ≤ M₂)
    (hθ : |θ| * M₁ * M₂ ≤ 1) :
    let _ := momentKernel_isProbabilityMeasure P hX hY hYpos hM₁ hM₂ hθ
    IsBivariateSarmanov
      (sarmanovMeasure (P.map X) (P.map Y) θ
        (momentKernel (P.map X) p) (momentKernel (P.map Y) q))
      Prod.fst Prod.snd θ (momentKernel (P.map X) p) (momentKernel (P.map Y) q) := by
  have _ := (Measure.isProbabilityMeasure_map_iff hX).mpr inferInstance
  have _ := (Measure.isProbabilityMeasure_map_iff hY).mpr inferInstance
  have hYpos_map := (MeasureTheory.ae_map_iff hY measurableSet_Ioi).mpr hYpos
  have hi₁ := momentKernel_integrable_of_bound (ae_mem_realSupport (P.map X)) hM₁
  have hi₂ := momentKernel_integrable_of_bound (ae_mem_posSupport_of_ae_pos (P.map Y) hYpos_map) hM₂
  exact isBivariateSarmanov_sarmanovMeasure (P.map X) (P.map Y) θ
    ((measurable_id.pow_const p).sub measurable_const)
    ((measurable_id.pow_const q).sub measurable_const)
    hi₁ hi₂ (momentKernel_integral_eq_zero_of_integrable hi₁)
    (momentKernel_integral_eq_zero_of_integrable hi₂) hYpos_map
    fun x hx y hy ↦ momentKernel_nonneg (hM₁ x hx) (hM₂ y hy) hθ

/-- **Case 3 (Moment kernels, unbounded obstruction)**: when `p > 0` and `realSupport (P.map X)`
is unbounded above, `momentKernel (P.map X) p` cannot form a bivariate Sarmanov distribution
with `θ ≠ 0` and non-a.e.-zero `φ₂`. -/
theorem not_isBivariateSarmanov_momentKernel_of_unbounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ p : ℝ} {φ₂ : ℝ → ℝ}
    (hp : 0 < p) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hθ : θ ≠ 0) (hne₂ : ¬ (φ₂ =ᵐ[P.map Y] 0))
    (hunb : ¬ BddAbove (realSupport (P.map X))) :
    ¬ IsBivariateSarmanov P X Y θ (momentKernel (P.map X) p) φ₂ := by
  intro hS
  have _ := (Measure.isProbabilityMeasure_map_iff hS.aemeasurable_fst).mpr inferInstance
  let c := ∫ t, t ^ p ∂(P.map X)
  have hne₁ : ¬ (momentKernel (P.map X) p =ᵐ[P.map X] 0) := by
    intro hae
    let M : ℝ := max (1 : ℝ) ((|c| + 1) ^ p⁻¹)
    have hsub : Set.Ioi M ⊆ {x : ℝ | momentKernel (P.map X) p x ≠ 0} := fun x hx ↦ by
      have h1 : (|c| + 1) ^ p⁻¹ < x := (le_max_right (1 : ℝ) _).trans_lt hx
      have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _) h1 hp
      rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp.ne', Real.rpow_one] at hlt
      rw [Set.mem_ofPred_eq, momentKernel_apply]
      linarith [le_abs_self c]
    have hnull : (P.map X) (Set.Ioi M) = 0 := measure_mono_null hsub (ae_iff.mp hae)
    exact hunb ⟨M, fun x hx ↦ by
      by_contra hlt
      have hsub2 : Set.Ioo (x - (x - M)) (x + (x - M)) ⊆ Set.Ioi M := fun z hz ↦ by
        simp only [Set.mem_Ioo, sub_sub_cancel] at hz; exact hz.1
      exact (hx (x - M) (sub_pos.mpr (lt_of_not_ge hlt))).ne' (measure_mono_null hsub2 hnull)⟩
  obtain ⟨⟨b₁, _, hb₁⟩, _⟩ := prop1_C_bounded ⟨hS, hθ, hne₁, hne₂⟩ hYpos
  let R := (b₁ + |c| + 1) ^ p⁻¹
  obtain ⟨x, hx_supp, hx_gt⟩ : ∃ x ∈ realSupport (P.map X), max R 1 < x := by
    by_contra hle; push Not at hle; exact hunb ⟨max R 1, hle⟩
  have hlt := Real.rpow_lt_rpow (Real.rpow_nonneg (by positivity) _)
    ((le_max_left R 1).trans_lt hx_gt) hp
  rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hp.ne', Real.rpow_one] at hlt
  have hle := hb₁ x hx_supp
  rw [momentKernel_apply] at hle
  linarith [le_abs_self c, le_abs_self (x ^ p - c)]

/-- Proper-Sarmanov specialization of `not_isBivariateSarmanov_momentKernel_of_unbounded`. -/
theorem not_isProperBivariateSarmanov_momentKernel_of_unbounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X Y : Ω → ℝ} {θ p : ℝ} {φ₂ : ℝ → ℝ}
    (hp : 0 < p) (hYpos : ∀ᵐ ω ∂P, 0 < Y ω) (hunb : ¬ BddAbove (realSupport (P.map X))) :
    ¬ IsProperBivariateSarmanov P X Y θ (momentKernel (P.map X) p) φ₂ :=
  fun ⟨hS, hθ, _, hne₂⟩ ↦
    not_isBivariateSarmanov_momentKernel_of_unbounded hp hYpos hθ hne₂ hunb hS

end KernelExamples

end Papers.arxiv_2404_17404

end

end
