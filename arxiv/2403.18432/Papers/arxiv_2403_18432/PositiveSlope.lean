module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Torsten Reuter, Rainer Schwabe, "Poisson
   Regression in one Covariate on Massive Data", arXiv:2403.18432,
   https://arxiv.org/abs/2403.18432. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18432.SupportCharacterization
public import Papers.arxiv_2403_18432.Efficiency

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Positive-Slope Support Characterization (Corollary 3.3) and Erratum 2

This module formalizes Section 3 Corollary 3.3 (`\label{cor:support-positiveslope}`, lines 369–395)
of `ManuskriptPoisson.tex` via sign reflection ($a = -1, b = 0$) from
Theorem 3.1 (`\label{theo:support}`) and Theorem 3.2 (`\label{theorem:equivariant}`), together
with an explicit genuine-carrier counterexample and sharp repair for Erratum 2 ($q_\alpha$ versus
$q_{1 - \alpha}$ in Corollary 3.3(ii)).

## Main declarations

* `Papers.«arxiv-2403.18432».covariateCdf_affineDensity_neg_one`,
  `Papers.«arxiv-2403.18432».covariateQuantile_affineDensity_neg_one`,
  `Papers.«arxiv-2403.18432».sensitivity_affine_neg_one`: sign-reflection identities for the
  cumulative distribution function, $(1 - \alpha)$-quantile, and sensitivity function under
  $x \mapsto -x$.
* `Papers.«arxiv-2403.18432».isLocallyDOptimalSubsampling_iff_posSlope_general`,
  `Papers.«arxiv-2403.18432».isLocallyDOptimalSubsampling_iff_posSlope_repaired`: repaired
  Corollary 3.3 (`\label{cor:support-positiveslope}`) characterizing locally $D$-optimal
  subsampling designs for $\beta_1 > 0$.
* `Papers.«arxiv-2403.18432».unrepaired_posSlope_counterexample_witness`,
  `Papers.«arxiv-2403.18432».not_cor_support_positiveslope_unrepaired`: explicit counterexample
  on the standard uniform density $\mathrm{Uniform}(0, 1)$ refuting the unrepaired threshold
  conditions of `arXiv:2403.18432v1` (lines 390–393).

## Source correspondence

From `ManuskriptPoisson.tex`:

- Section 3 (`\label{cor:support-positiveslope}`, lines 366–395):
  `covariateCdf_affineDensity_neg_one`, `covariateQuantile_affineDensity_neg_one`,
  `sensitivity_affine_neg_one`, `isLocallyDOptimalSubsampling_iff_posSlope_general`,
  `isLocallyDOptimalSubsampling_iff_posSlope_repaired`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set Topology
open scoped ENNReal NNReal Matrix

namespace Papers.arxiv_2403_18432

/-! ### 1. Sign-Reflection Helpers ($a = -1, b = 0$) -/

/-- Sign-reflection identity $F_{-X}(z) = 1 - F_X(-z)$ for a continuous covariate density. -/
theorem covariateCdf_affineDensity_neg_one {f_X : ℝ → ℝ} (hf : IsCovariateDensity f_X) (z : ℝ) :
    covariateCdf (affineDensity (-1) 0 f_X) z = 1 - covariateCdf f_X (-z) := by
  have hf_neg : IsCovariateDensity (affineDensity (-1) 0 f_X) :=
    isCovariateDensity_affineDensity 0 (by norm_num) hf
  rw [hf_neg.covariateCdf_eq_setIntegral, hf.covariateCdf_eq_setIntegral,
    ← integral_indicator measurableSet_Iic, ← integral_indicator measurableSet_Iic]
  let g : ℝ → ℝ := (Set.Ici (-z)).indicator f_X
  have hind :
      (Set.Iic z).indicator (affineDensity (-1) 0 f_X) = fun y : ℝ ↦ g (-y) := by
    ext y
    dsimp [g]
    simp only [Set.indicator_apply, Set.mem_Iic, Set.mem_Ici, affineDensity_apply, abs_neg,
      abs_one, inv_one, one_mul, sub_zero, div_neg, div_one]
    by_cases hy : y ≤ z
    · have hy' : -z ≤ -y := neg_le_neg hy
      simp [hy, hy']
    · have hy' : ¬ (-z ≤ -y) := fun h ↦ hy (neg_le_neg_iff.mp h)
      simp [hy, hy']
  have hcomp : ∫ y : ℝ, g (-y) = ∫ x : ℝ, g x :=
    (Measure.measurePreserving_neg volume).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding g
  rw [hind, hcomp]
  dsimp [g]
  rw [integral_indicator measurableSet_Ici, integral_Ici_eq_integral_Ioi]
  have hsplit := integral_add_compl (measurableSet_Iic (a := -z)) hf.integrable
  rw [Set.compl_Iic, hf.integral_eq_one, ← integral_indicator measurableSet_Iic] at hsplit
  linarith

/-- Sign-reflection identity $q_\alpha(-X) = -q_{1 - \alpha}(X)$ when $q_{1 - \alpha}(X)$ is the
unique $(1 - \alpha)$-quantile of $F_X$. -/
theorem covariateQuantile_affineDensity_neg_one {f_X : ℝ → ℝ} {α : ℝ}
    (hf : IsCovariateDensity f_X) (hα0 : 0 < α) (hα1 : α < 1)
    (hq : ∀ x > covariateQuantile f_X (1 - α), 1 - α < covariateCdf f_X x) :
    covariateQuantile (affineDensity (-1) 0 f_X) α = -covariateQuantile f_X (1 - α) := by
  have hf_neg : IsCovariateDensity (affineDensity (-1) 0 f_X) :=
    isCovariateDensity_affineDensity 0 (by norm_num) hf
  have := hf_neg.isProbabilityMeasure
  refine le_antisymm ?_ ?_
  · rw [covariateQuantile_def, Measure.quantile_le_iff (designOfDensity _) hα0 hα1,
      ← covariateCdf_def, covariateCdf_affineDensity_neg_one hf, neg_neg,
      hf.covariateCdf_covariateQuantile ⟨by linarith, by linarith⟩]
    linarith
  · by_contra! hlt
    have hgt : covariateQuantile f_X (1 - α) < -covariateQuantile (affineDensity (-1) 0 f_X) α := by
      linarith
    have hcdf_gt := hq (-covariateQuantile (affineDensity (-1) 0 f_X) α) hgt
    have hcdf_eq := hf_neg.covariateCdf_covariateQuantile ⟨hα0, hα1⟩
    rw [covariateCdf_affineDensity_neg_one hf] at hcdf_eq
    linarith

private theorem designMoment_affineDensity_neg_one (f_ξ : ℝ → ℝ) (β₁ : ℝ) (k : ℕ) :
    designMoment (affineDensity (-1) 0 f_ξ) (-β₁) k = (-1 : ℝ) ^ k * designMoment f_ξ β₁ k := by
  rw [designMoment_def, designMoment_def, ← integral_const_mul]
  let g : ℝ → ℝ := fun y ↦ (-1 : ℝ) ^ k * (y ^ k * Real.exp (β₁ * y) * f_ξ y)
  have heq :
      (fun z : ℝ ↦ z ^ k * Real.exp (-β₁ * z) * affineDensity (-1) 0 f_ξ z) =
        fun z : ℝ ↦ g (-z) := by
    ext z
    dsimp [g]
    have hpow : (-z) ^ k = (-1 : ℝ) ^ k * z ^ k := by
      rw [← neg_one_mul z, mul_pow]
    simp only [affineDensity_apply, abs_neg, abs_one, inv_one, one_mul, sub_zero, div_neg,
      div_one, neg_mul, mul_neg, hpow]
    have hsign : (-1) ^ k * ((-1) ^ k * z ^ k * Real.exp (-(β₁ * z)) * f_ξ (-z)) =
        ((-1 : ℝ) * (-1 : ℝ)) ^ k * (z ^ k * Real.exp (-(β₁ * z)) * f_ξ (-z)) := by
      rw [mul_pow]
      ring
    rw [hsign]
    norm_num
  have hcomp : ∫ z : ℝ, g (-z) = ∫ y : ℝ, g y :=
    (Measure.measurePreserving_neg volume).integral_comp
      (MeasurableEquiv.neg ℝ).measurableEmbedding g
  rw [heq, hcomp]

/-- Sign-reflection invariance $\psi(-x, \zeta, -\beta_1) = \psi(x, \xi, \beta_1)$ of the
sensitivity function under $z = -x$. -/
theorem sensitivity_affine_neg_one (f_ξ : ℝ → ℝ) (β₁ x : ℝ) :
    sensitivity (affineDensity (-1) 0 f_ξ) (-β₁) (-x) = sensitivity f_ξ β₁ x := by
  rw [sensitivity_def, sensitivity_def, sensitivityQuad_def, sensitivityQuad_def,
    stdDet_def, stdDet_def, designMoment_affineDensity_neg_one f_ξ β₁ 0,
    designMoment_affineDensity_neg_one f_ξ β₁ 1,
    designMoment_affineDensity_neg_one f_ξ β₁ 2]
  simp only [pow_zero, pow_one, neg_sq, neg_mul, mul_neg]
  ring_nf

/-! ### 2. Repaired Corollary 3.3 (`\label{cor:support-positiveslope}`) -/

private theorem ae_eq_indicatorDesign_neg_iff (f_X f_ξ : ℝ → ℝ) (𝒴 : Set ℝ) :
    affineDensity (-1) 0 f_ξ =ᵐ[volume] indicatorDesign (affineDensity (-1) 0 f_X) 𝒴 ↔
      f_ξ =ᵐ[volume] indicatorDesign f_X (Neg.neg ⁻¹' 𝒴) := by
  have hmp : MeasurePreserving Neg.neg (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hemb : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hpt : ∀ x : ℝ,
      affineDensity (-1) 0 f_ξ (-x) = indicatorDesign (affineDensity (-1) 0 f_X) 𝒴 (-x) ↔
        f_ξ x = indicatorDesign f_X (Neg.neg ⁻¹' 𝒴) x := by
    intro x
    simp only [affineDensity_apply, indicatorDesign_apply, abs_neg, abs_one, inv_one, one_mul,
      sub_zero, div_neg, div_one, neg_neg]
    by_cases hx : -x ∈ 𝒴 <;> simp [hx]
  simp only [EventuallyEq, ae_iff]
  have hpre :
      Neg.neg ⁻¹'
          {z : ℝ | affineDensity (-1) 0 f_ξ z ≠ indicatorDesign (affineDensity (-1) 0 f_X) 𝒴 z} =
        {x : ℝ | f_ξ x ≠ indicatorDesign f_X (Neg.neg ⁻¹' 𝒴) x} := by
    ext x
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, ne_eq, not_iff_not]
    exact hpt x
  rw [← hpre, hmp.measure_preimage_emb hemb]

/-- **Corollary 3.3 (`\label{cor:support-positiveslope}`, general form)**: when $\beta_1 > 0$, a
subsampling design $f_{\xi^*}$ is locally $D$-optimal at $\boldsymbol{\beta}$ if and only if
$f_{\xi^*} = f_X \mathbf{1}_{\mathcal{X}^*}$ Lebesgue-a.e. for either a two-interval support
$\mathcal{X}^* = [a_1, a_2] \cup [a_3, \infty)$ with equal boundary sensitivities or an upper-tail
support $\mathcal{X}^* = [a_3, \infty)$ with $F_X(a_3) = 1 - \alpha$ and threshold sensitivity
inequalities at $a_3$. -/
theorem isLocallyDOptimalSubsampling_iff_posSlope_general {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα0 : 0 < α) (hα1 : α < 1) (hβ₁ : 0 < β 1)
    {f_ξ_star : ℝ → ℝ} (hstar : IsSubsamplingDesign f_X α f_ξ_star) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      ∃ 𝒳_star : Set ℝ,
        (f_ξ_star =ᵐ[volume] indicatorDesign f_X 𝒳_star) ∧
        ((∃ a₁ a₂ a₃ : ℝ, a₁ < a₂ ∧ a₂ < a₃ ∧
            𝒳_star = Set.Icc a₁ a₂ ∪ Set.Ici a₃ ∧
            covariateCdf f_X a₁ + covariateCdf f_X a₃ - covariateCdf f_X a₂ = 1 - α ∧
            sensitivity f_ξ_star (β 1) a₁ = sensitivity f_ξ_star (β 1) a₂ ∧
            sensitivity f_ξ_star (β 1) a₂ = sensitivity f_ξ_star (β 1) a₃) ∨
         (∃ a₃ : ℝ,
            𝒳_star = Set.Ici a₃ ∧
            covariateCdf f_X a₃ = 1 - α ∧
            (∀ x < a₃, sensitivity f_ξ_star (β 1) x ≤ sensitivity f_ξ_star (β 1) a₃) ∧
            (∀ x > a₃, sensitivity f_ξ_star (β 1) a₃ ≤ sensitivity f_ξ_star (β 1) x))) := by
  have ha : (-1 : ℝ) ≠ 0 := by norm_num
  let f_Z := affineDensity (-1) 0 f_X
  let β_tilde := affineParam (-1) 0 β
  let f_ζ_star := affineDensity (-1) 0 f_ξ_star
  have hf_Z : IsCovariateDensity f_Z := isCovariateDensity_affineDensity 0 ha hf
  have hm_Z : HasFiniteTiltMoment f_Z (β_tilde 1) := hasFiniteTiltMoment_affineDensity 0 ha hf hm
  have hζ_star : IsSubsamplingDesign f_Z α f_ζ_star := isSubsamplingDesign_affineDensity 0 ha hstar
  have hβ_tilde_eq : β_tilde 1 = -β 1 := by
    simp only [β_tilde, affineParam_one, div_neg, div_one]
  have hβ_tilde_neg : β_tilde 1 < 0 := by linarith
  rw [isLocallyDOptimalSubsampling_affine 0 ha β hf hm hα0 f_ξ_star,
    isLocallyDOptimalSubsampling_iff_negSlope_general β_tilde hf_Z hm_Z hα0 hα1 hβ_tilde_neg
      hζ_star]
  constructor
  · rintro ⟨𝒴_star, hae_Y, hcases⟩
    refine ⟨Neg.neg ⁻¹' 𝒴_star, (ae_eq_indicatorDesign_neg_iff f_X f_ξ_star 𝒴_star).mp hae_Y, ?_⟩
    rcases hcases with ⟨b₁, b₂, b₃, hb12, hb23, h𝒴, hcdf_Y, heq12, heq23⟩ |
        ⟨b₁, h𝒴, hcdf_Y, hlo_Y, hhi_Y⟩
    · refine Or.inl ⟨-b₃, -b₂, -b₁, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
      · ext x
        rw [Set.mem_preimage, h𝒴]
        simp only [Set.mem_union, Set.mem_Iic, Set.mem_Icc, Set.mem_Ici]
        constructor
        · rintro (hx3 | ⟨hx2, hx1⟩)
          · exact Or.inr (by linarith)
          · exact Or.inl ⟨by linarith, by linarith⟩
        · rintro (⟨hx3, hx2⟩ | hx1)
          · exact Or.inr ⟨by linarith, by linarith⟩
          · exact Or.inl (by linarith)
      · dsimp [f_Z] at hcdf_Y
        rw [covariateCdf_affineDensity_neg_one hf, covariateCdf_affineDensity_neg_one hf,
          covariateCdf_affineDensity_neg_one hf] at hcdf_Y
        linarith
      · dsimp [f_ζ_star] at heq23
        rw [hβ_tilde_eq] at heq23
        have h2 := sensitivity_affine_neg_one f_ξ_star (β 1) (-b₂)
        have h3 := sensitivity_affine_neg_one f_ξ_star (β 1) (-b₃)
        simp only [neg_neg] at h2 h3
        linarith
      · dsimp [f_ζ_star] at heq12
        rw [hβ_tilde_eq] at heq12
        have h1 := sensitivity_affine_neg_one f_ξ_star (β 1) (-b₁)
        have h2 := sensitivity_affine_neg_one f_ξ_star (β 1) (-b₂)
        simp only [neg_neg] at h1 h2
        linarith
    · refine Or.inr ⟨-b₁, ?_, ?_, ?_, ?_⟩
      · ext x
        rw [Set.mem_preimage, h𝒴]
        simp only [Set.mem_Iic, Set.mem_Ici]
        exact ⟨fun hx ↦ by linarith, fun hx ↦ by linarith⟩
      · dsimp [f_Z] at hcdf_Y
        rw [covariateCdf_affineDensity_neg_one hf] at hcdf_Y
        linarith
      · intro x hx
        have hy := hhi_Y (-x) (by linarith)
        dsimp [f_ζ_star] at hy
        rw [hβ_tilde_eq, sensitivity_affine_neg_one f_ξ_star (β 1) x] at hy
        have hb := sensitivity_affine_neg_one f_ξ_star (β 1) (-b₁)
        simp only [neg_neg] at hb
        linarith
      · intro x hx
        have hy := hlo_Y (-x) (by linarith)
        dsimp [f_ζ_star] at hy
        rw [hβ_tilde_eq, sensitivity_affine_neg_one f_ξ_star (β 1) x] at hy
        have hb := sensitivity_affine_neg_one f_ξ_star (β 1) (-b₁)
        simp only [neg_neg] at hb
        linarith
  · rintro ⟨𝒳_star, hae_X, hcases⟩
    have hae_Y : affineDensity (-1) 0 f_ξ_star =ᵐ[volume]
        indicatorDesign (affineDensity (-1) 0 f_X) (Neg.neg ⁻¹' 𝒳_star) := by
      rw [ae_eq_indicatorDesign_neg_iff]
      have hpre : Neg.neg ⁻¹' (Neg.neg ⁻¹' 𝒳_star) = 𝒳_star := by
        ext x; simp
      rwa [hpre]
    refine ⟨Neg.neg ⁻¹' 𝒳_star, hae_Y, ?_⟩
    rcases hcases with ⟨a₁, a₂, a₃, h12, h23, h𝒳, hcdf_X, heq12, heq23⟩ |
        ⟨a₃, h𝒳, hcdf_X, hlo_X, hhi_X⟩
    · refine Or.inl ⟨-a₃, -a₂, -a₁, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
      · ext y
        rw [Set.mem_preimage, h𝒳]
        simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici, Set.mem_Iic]
        constructor
        · rintro (⟨hy1, hy2⟩ | hy3)
          · exact Or.inr ⟨by linarith, by linarith⟩
          · exact Or.inl (by linarith)
        · rintro (hy3 | ⟨hy2, hy1⟩)
          · exact Or.inr (by linarith)
          · exact Or.inl ⟨by linarith, by linarith⟩
      · dsimp [f_Z]
        rw [covariateCdf_affineDensity_neg_one hf, covariateCdf_affineDensity_neg_one hf,
          covariateCdf_affineDensity_neg_one hf, neg_neg, neg_neg, neg_neg]
        linarith
      · dsimp [f_ζ_star]
        rw [hβ_tilde_eq, sensitivity_affine_neg_one, sensitivity_affine_neg_one]
        exact heq23.symm
      · dsimp [f_ζ_star]
        rw [hβ_tilde_eq, sensitivity_affine_neg_one, sensitivity_affine_neg_one]
        exact heq12.symm
    · refine Or.inr ⟨-a₃, ?_, ?_, ?_, ?_⟩
      · ext y
        rw [Set.mem_preimage, h𝒳]
        simp only [Set.mem_Ici, Set.mem_Iic]
        exact ⟨fun hy ↦ by linarith, fun hy ↦ by linarith⟩
      · dsimp [f_Z]
        rw [covariateCdf_affineDensity_neg_one hf, neg_neg]
        linarith
      · intro y hy
        dsimp [f_ζ_star]
        rw [hβ_tilde_eq, sensitivity_affine_neg_one]
        have hx := hhi_X (-y) (by linarith)
        have hy_eq := sensitivity_affine_neg_one f_ξ_star (β 1) (-y)
        simp only [neg_neg] at hy_eq
        linarith
      · intro y hy
        dsimp [f_ζ_star]
        rw [hβ_tilde_eq, sensitivity_affine_neg_one]
        have hx := hlo_X (-y) (by linarith)
        have hy_eq := sensitivity_affine_neg_one f_ξ_star (β 1) (-y)
        simp only [neg_neg] at hy_eq
        linarith

/-- **Corollary 3.3 (`\label{cor:support-positiveslope}`, repaired unique $(1-\alpha)$-quantile
form)**: when $\beta_1 > 0$ and $q_{1 - \alpha}$ is the unique $(1 - \alpha)$-quantile of $F_X$,
scenario (ii) has support $[q_{1 - \alpha}, \infty)$ with threshold comparisons at
$q_{1 - \alpha}$. -/
theorem isLocallyDOptimalSubsampling_iff_posSlope_repaired {f_X : ℝ → ℝ} {α : ℝ} (β : Fin 2 → ℝ)
    (hf : IsCovariateDensity f_X) (hm : HasFiniteTiltMoment f_X (β 1))
    (hα0 : 0 < α) (hα1 : α < 1) (hβ₁ : 0 < β 1)
    (hq : ∀ x > covariateQuantile f_X (1 - α), 1 - α < covariateCdf f_X x)
    {f_ξ_star : ℝ → ℝ} (hstar : IsSubsamplingDesign f_X α f_ξ_star) :
    IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
      ∃ 𝒳_star : Set ℝ,
        (f_ξ_star =ᵐ[volume] indicatorDesign f_X 𝒳_star) ∧
        ((∃ a₁ a₂ a₃ : ℝ, a₁ < a₂ ∧ a₂ < a₃ ∧
            𝒳_star = Set.Icc a₁ a₂ ∪ Set.Ici a₃ ∧
            covariateCdf f_X a₁ + covariateCdf f_X a₃ - covariateCdf f_X a₂ = 1 - α ∧
            sensitivity f_ξ_star (β 1) a₁ = sensitivity f_ξ_star (β 1) a₂ ∧
            sensitivity f_ξ_star (β 1) a₂ = sensitivity f_ξ_star (β 1) a₃) ∨
         (𝒳_star = Set.Ici (covariateQuantile f_X (1 - α)) ∧
            (∀ x < covariateQuantile f_X (1 - α),
              sensitivity f_ξ_star (β 1) x ≤
                sensitivity f_ξ_star (β 1) (covariateQuantile f_X (1 - α))) ∧
            (∀ x > covariateQuantile f_X (1 - α),
              sensitivity f_ξ_star (β 1) (covariateQuantile f_X (1 - α)) ≤
                sensitivity f_ξ_star (β 1) x))) := by
  have := hf.isProbabilityMeasure
  rw [isLocallyDOptimalSubsampling_iff_posSlope_general β hf hm hα0 hα1 hβ₁ hstar]
  refine exists_congr fun 𝒳_star ↦ and_congr_right fun _ ↦ or_congr_right ?_
  constructor
  · rintro ⟨a₃, h𝒳, hcdf, hlo, hhi⟩
    have hq_le : covariateQuantile f_X (1 - α) ≤ a₃ := by
      rw [covariateQuantile_def,
        Measure.quantile_le_iff (designOfDensity f_X) (by linarith) (by linarith),
        ← covariateCdf_def, hcdf]
    have ha₃_eq : a₃ = covariateQuantile f_X (1 - α) := by
      rcases eq_or_lt_of_le hq_le with heq | hgt
      · exact heq.symm
      · exfalso; linarith [hq a₃ hgt, hcdf]
    subst ha₃_eq
    exact ⟨h𝒳, hlo, hhi⟩
  · rintro ⟨h𝒳, hlo, hhi⟩
    exact ⟨covariateQuantile f_X (1 - α), h𝒳,
      hf.covariateCdf_covariateQuantile ⟨by linarith, by linarith⟩, hlo, hhi⟩

/-! ### 3. Erratum 2 Genuine-Carrier Counterexample -/

private def unifZeroOneDensity : ℝ → ℝ :=
  Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)

private theorem isCovariateDensity_unifZeroOne : IsCovariateDensity unifZeroOneDensity := by
  rw [isCovariateDensity_def]
  refine ⟨measurable_const.indicator measurableSet_Icc,
    Set.indicator_nonneg (fun _ _ ↦ zero_le_one), ?_⟩
  rw [unifZeroOneDensity, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul,
    mul_one, Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private theorem hasFiniteTiltMoment_unifZeroOne (β₁ : ℝ) :
    HasFiniteTiltMoment unifZeroOneDensity β₁ := by
  rw [hasFiniteTiltMoment_def]
  have heq : (fun x : ℝ ↦ x ^ 2 * Real.exp (β₁ * x) * unifZeroOneDensity x) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x : ℝ ↦ x ^ 2 * Real.exp (β₁ * x)) := by
    ext x
    rw [unifZeroOneDensity]
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1 <;> simp [hx]
  rw [heq, integrable_indicator_iff measurableSet_Icc]
  exact (by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 * Real.exp (β₁ * x)).integrableOn_Icc

private theorem covariateCdf_unifZeroOne_of_mem {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    covariateCdf unifZeroOneDensity x = x := by
  rw [isCovariateDensity_unifZeroOne.covariateCdf_eq_setIntegral, unifZeroOneDensity,
    ← integral_indicator measurableSet_Iic, Set.indicator_indicator]
  have hinter : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun ⟨hy, ⟨h0, _⟩⟩ ↦ ⟨h0, hy⟩, fun ⟨h0, hy⟩ ↦ ⟨hy, ⟨h0, hy.trans hx.2⟩⟩⟩
  rw [hinter, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Icc, sub_zero, ENNReal.toReal_ofReal hx.1]

private theorem covariateCdf_unifZeroOne_of_gt_one {x : ℝ} (hx : 1 < x) :
    covariateCdf unifZeroOneDensity x = 1 := by
  rw [isCovariateDensity_unifZeroOne.covariateCdf_eq_setIntegral, unifZeroOneDensity,
    ← integral_indicator measurableSet_Iic, Set.indicator_indicator]
  have hinter : Set.Iic x ∩ Set.Icc (0 : ℝ) 1 = Set.Icc (0 : ℝ) 1 := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.2.trans hx.le, h⟩⟩
  rw [hinter, integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
    Measure.real_def, Real.volume_Icc, ENNReal.toReal_ofReal (by norm_num)]
  norm_num

private theorem covariateQuantile_unifZeroOne {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    covariateQuantile unifZeroOneDensity t = t := by
  have := isCovariateDensity_unifZeroOne.isProbabilityMeasure
  have hle : ∀ z : ℝ, covariateQuantile unifZeroOneDensity t ≤ z ↔ t ≤ z := by
    intro z
    rw [covariateQuantile_def, Measure.quantile_le_iff _ ht.1 ht.2, ← covariateCdf_def]
    rcases lt_or_ge z 0 with hz0 | hz0
    · have hcdf0 : covariateCdf unifZeroOneDensity z = 0 := by
        rw [isCovariateDensity_unifZeroOne.covariateCdf_eq_setIntegral, unifZeroOneDensity,
          ← integral_indicator measurableSet_Iic, Set.indicator_indicator]
        have hempty : Set.Iic z ∩ Set.Icc (0 : ℝ) 1 = ∅ := by
          ext y
          simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Icc, Set.mem_empty_iff_false,
            iff_false, not_and]
          intro hyz hy0 hy1
          linarith
        rw [hempty, Set.indicator_empty, integral_zero]
      rw [hcdf0]
      exact ⟨fun h ↦ by linarith [ht.1], fun h ↦ by linarith [ht.1]⟩
    · rcases le_or_gt z 1 with hz1 | hz1
      · rw [covariateCdf_unifZeroOne_of_mem ⟨hz0, hz1⟩]
      · rw [covariateCdf_unifZeroOne_of_gt_one hz1]
        exact ⟨fun _ ↦ (lt_trans ht.2 hz1).le, fun _ ↦ ht.2.le⟩
  exact le_antisymm ((hle _).mpr le_rfl) ((hle _).mp le_rfl)

private theorem designMoment_unifTail_eq_intervalIntegral (k : ℕ) :
    designMoment (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 k =
      ∫ x in ((9 : ℝ) / 10)..(1 : ℝ), x ^ k * Real.exp (20 * x) := by
  rw [designMoment_def, intervalIntegral.integral_of_le (by norm_num),
    setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
  congr 1
  ext x
  rw [indicatorDesign_apply, unifZeroOneDensity]
  simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Icc]
  by_cases h1 : (9 : ℝ) / 10 ≤ x
  · have h0 : 0 ≤ x := by linarith
    by_cases h2 : x ≤ 1 <;> simp [h0, h1, h2]
  · by_cases h2 : x ≤ 1 <;> simp [h1, h2]

private theorem designMoment_unifTail_zero :
    designMoment (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 0 =
      (Real.exp 20 - Real.exp 18) / 20 := by
  rw [designMoment_unifTail_eq_intervalIntegral]
  have hderiv : ∀ x ∈ Set.uIcc ((9 : ℝ) / 10) 1,
      HasDerivAt (fun t : ℝ ↦ Real.exp (20 * t) / 20) (x ^ 0 * Real.exp (20 * x)) x := by
    intro x _
    have h1 : HasDerivAt (fun t : ℝ ↦ 20 * t) 20 x := by
      simpa using (hasDerivAt_id x).const_mul (20 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (20 * t) / 20) (Real.exp (20 * x) * 20 / 20) x :=
      ((Real.hasDerivAt_exp (20 * x)).comp x h1).div_const 20
    convert h2 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 0 * Real.exp (20 * x)).intervalIntegrable _ _)]
  norm_num
  ring

private theorem designMoment_unifTail_one :
    designMoment (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 1 =
      (19 * Real.exp 20 - 17 * Real.exp 18) / 400 := by
  rw [designMoment_unifTail_eq_intervalIntegral]
  have hderiv : ∀ x ∈ Set.uIcc ((9 : ℝ) / 10) 1,
      HasDerivAt (fun t : ℝ ↦ (20 * t - 1) * Real.exp (20 * t) / 400)
        (x ^ 1 * Real.exp (20 * x)) x := by
    intro x _
    have hlin : HasDerivAt (fun t : ℝ ↦ 20 * t - 1) 20 x := by
      simpa using ((hasDerivAt_id x).const_mul (20 : ℝ)).sub_const (1 : ℝ)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (20 * t)) (Real.exp (20 * x) * 20) x :=
      (Real.hasDerivAt_exp (20 * x)).comp x (by simpa using (hasDerivAt_id x).const_mul (20 : ℝ))
    convert (hlin.mul hexp).div_const 400 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 1 * Real.exp (20 * x)).intervalIntegrable _ _)]
  norm_num
  ring

private theorem designMoment_unifTail_two :
    designMoment (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 2 =
      (362 * Real.exp 20 - 290 * Real.exp 18) / 8000 := by
  rw [designMoment_unifTail_eq_intervalIntegral]
  have hderiv : ∀ x ∈ Set.uIcc ((9 : ℝ) / 10) 1,
      HasDerivAt (fun t : ℝ ↦ (400 * t ^ 2 - 40 * t + 2) * Real.exp (20 * t) / 8000)
        (x ^ 2 * Real.exp (20 * x)) x := by
    intro x _
    have hp1 : HasDerivAt (fun t : ℝ ↦ 400 * t ^ 2 - 40 * t + 2) (400 * (2 * x) - 40) x := by
      simpa using (((hasDerivAt_pow 2 x).const_mul (400 : ℝ)).sub
        ((hasDerivAt_id x).const_mul (40 : ℝ))).add_const (2 : ℝ)
    have hexp : HasDerivAt (fun t : ℝ ↦ Real.exp (20 * t)) (Real.exp (20 * x) * 20) x :=
      (Real.hasDerivAt_exp (20 * x)).comp x (by simpa using (hasDerivAt_id x).const_mul (20 : ℝ))
    convert (hp1.mul hexp).div_const 8000 using 1
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous fun x : ℝ ↦ x ^ 2 * Real.exp (20 * x)).intervalIntegrable _ _)]
  norm_num
  ring

private theorem exp_one_sq_bounds :
    (738 / 100 : ℝ) < Real.exp 1 ^ 2 ∧ Real.exp 1 ^ 2 < 74 / 10 := by
  have hlo_sum := Real.sum_le_exp_of_nonneg zero_le_one 6
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    one_pow] at hlo_sum
  norm_num at hlo_sum
  have hhi_bnd :=
    Real.exp_bound (by norm_num : |(1 : ℝ)| ≤ 1) (by decide : 0 < 6)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one,
    one_pow, abs_one] at hhi_bnd
  norm_num at hhi_bnd
  rw [abs_le] at hhi_bnd
  have hhi : Real.exp 1 < 2719 / 1000 := by linarith [hhi_bnd.2]
  constructor <;> nlinarith

private theorem exp_eighteen_pos : (0 : ℝ) < Real.exp 18 := Real.exp_pos 18

private theorem exp_twenty_eq : Real.exp 20 = Real.exp 1 ^ 2 * Real.exp 18 := by
  have h : (20 : ℝ) = (1 + 1) + 18 := by norm_num
  rw [h, Real.exp_add, Real.exp_add]
  ring

private theorem stdDet_unifTail_eq :
    stdDet (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 =
      Real.exp 18 ^ 2 * (Real.exp 1 ^ 4 - 6 * Real.exp 1 ^ 2 + 1) / 160000 := by
  rw [stdDet_def, designMoment_unifTail_zero, designMoment_unifTail_one, designMoment_unifTail_two,
    exp_twenty_eq]
  ring

private theorem stdDet_unifTail_bounds :
    11 * Real.exp 18 ^ 2 / 160000 <
      stdDet (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 ∧
    stdDet (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 <
      12 * Real.exp 18 ^ 2 / 160000 := by
  obtain ⟨h2_lo, h2_hi⟩ := exp_one_sq_bounds
  have hpos : 0 < Real.exp 18 ^ 2 := sq_pos_of_pos exp_eighteen_pos
  have hpoly_lo : (11 : ℝ) < Real.exp 1 ^ 4 - 6 * Real.exp 1 ^ 2 + 1 := by
    have : Real.exp 1 ^ 4 - 6 * Real.exp 1 ^ 2 + 1 = (Real.exp 1 ^ 2 - 3) ^ 2 - 8 := by ring
    nlinarith
  have hpoly_hi : Real.exp 1 ^ 4 - 6 * Real.exp 1 ^ 2 + 1 < 12 := by
    have : Real.exp 1 ^ 4 - 6 * Real.exp 1 ^ 2 + 1 = (Real.exp 1 ^ 2 - 3) ^ 2 - 8 := by ring
    nlinarith
  rw [stdDet_unifTail_eq]
  constructor
  · exact div_lt_div_of_pos_right (by nlinarith) (by norm_num)
  · exact div_lt_div_of_pos_right (by nlinarith) (by norm_num)

private theorem sensitivityQuad_unifTail_eq (x : ℝ) :
    sensitivityQuad (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 x =
      Real.exp 18 *
        (Real.exp 1 ^ 2 * ((20 * (1 - x) - 1) ^ 2 + 1) -
          ((20 * ((9 : ℝ) / 10 - x) - 1) ^ 2 + 1)) / 8000 := by
  rw [sensitivityQuad_def, designMoment_unifTail_zero, designMoment_unifTail_one,
    designMoment_unifTail_two, exp_twenty_eq]
  ring

private theorem unifTail_sensitivity_nineteen_twentieths_lt :
    sensitivity (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20
        ((19 : ℝ) / 20) <
      sensitivity (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20
        ((9 : ℝ) / 10) := by
  let f_ξ := indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))
  have hd_pos : 0 < stdDet f_ξ 20 := by
    linarith [stdDet_unifTail_bounds.1, sq_pos_of_pos exp_eighteen_pos]
  rw [sensitivity_def, sensitivity_def, mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hd_pos)
  have hexp_step :
      Real.exp (20 * ((19 : ℝ) / 20)) = Real.exp (20 * ((9 : ℝ) / 10)) * Real.exp 1 := by
    have h : (20 : ℝ) * ((19 : ℝ) / 20) = 20 * ((9 : ℝ) / 10) + 1 := by norm_num
    rw [h, Real.exp_add]
  rw [hexp_step, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (Real.exp_pos _)
  rw [sensitivityQuad_unifTail_eq, sensitivityQuad_unifTail_eq]
  obtain ⟨h2_lo, h2_hi⟩ := exp_one_sq_bounds
  have h1_hi : Real.exp 1 < 273 / 100 := by
    have h1_pos : 0 < Real.exp 1 := Real.exp_pos 1
    by_contra! h
    nlinarith
  have he18 := exp_eighteen_pos
  have hq1 : Real.exp 18 *
      (Real.exp 1 ^ 2 * ((20 * (1 - (19 : ℝ) / 20) - 1) ^ 2 + 1) -
        ((20 * ((9 : ℝ) / 10 - (19 : ℝ) / 20) - 1) ^ 2 + 1)) / 8000 <
      Real.exp 18 * 240 / 800000 := by
    nlinarith
  have hq2 : Real.exp 18 * 1276 / 800000 <
      Real.exp 18 *
        (Real.exp 1 ^ 2 * ((20 * (1 - (9 : ℝ) / 10) - 1) ^ 2 + 1) -
          ((20 * ((9 : ℝ) / 10 - (9 : ℝ) / 10) - 1) ^ 2 + 1)) / 8000 := by
    nlinarith
  nlinarith

private theorem unifTail_sensitivity_lt_nine_tenths {x : ℝ} (hx : x < (1 : ℝ) / 10) :
    sensitivity (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 x <
      sensitivity (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20
        ((9 : ℝ) / 10) := by
  let f_ξ := indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))
  have hd_pos : 0 < stdDet f_ξ 20 := by
    linarith [stdDet_unifTail_bounds.1, sq_pos_of_pos exp_eighteen_pos]
  rw [sensitivity_def, sensitivity_def, mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hd_pos)
  obtain ⟨h2_lo, h2_hi⟩ := exp_one_sq_bounds
  have he18 := exp_eighteen_pos
  have he18_sq_pos : 0 < Real.exp 18 ^ 2 := sq_pos_of_pos he18
  have hexp_rhs : Real.exp (20 * ((9 : ℝ) / 10)) = Real.exp 18 := by
    congr 1; norm_num
  have hq_lhs_ub : sensitivityQuad f_ξ 20 x ≤
      Real.exp 18 * (Real.exp 1 ^ 2 * (20 * (1 - x)) ^ 2) / 8000 := by
    rw [sensitivityQuad_unifTail_eq]
    have hsq_ub : (20 * (1 - x) - 1) ^ 2 + 1 ≤ (20 * (1 - x)) ^ 2 := by nlinarith
    have hsq_lb : 0 ≤ (20 * ((9 : ℝ) / 10 - x) - 1) ^ 2 + 1 := by
      nlinarith [sq_nonneg (20 * ((9 : ℝ) / 10 - x) - 1)]
    have hnum : Real.exp 1 ^ 2 * ((20 * (1 - x) - 1) ^ 2 + 1) -
        ((20 * ((9 : ℝ) / 10 - x) - 1) ^ 2 + 1) ≤
        Real.exp 1 ^ 2 * (20 * (1 - x)) ^ 2 := by
      nlinarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hnum he18.le) (by norm_num)
  have hlhs_bound : Real.exp (20 * x) * sensitivityQuad f_ξ 20 x <
      60 * Real.exp 18 ^ 2 / 80000 := by
    let y : ℝ := 20 * (1 - x)
    have hy18 : (18 : ℝ) < y := by dsimp [y]; linarith
    have hy_pos : (0 : ℝ) < y := by linarith
    have hexp_split : Real.exp 20 = Real.exp (20 * x) * Real.exp y := by
      rw [← Real.exp_add]
      congr 1
      dsimp [y]
      ring
    have htaylor : y ^ 4 / 24 ≤ Real.exp y := by
      have h := Real.sum_le_exp_of_nonneg hy_pos.le 5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
        Nat.cast_one] at h
      have hy2 : 0 ≤ y ^ 2 := sq_nonneg y
      have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy_pos.le 3
      linarith
    have hexp_prod : Real.exp (20 * x) * y ^ 2 ≤ 24 * Real.exp 20 / y ^ 2 := by
      have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy_pos
      rw [le_div_iff₀ hy2_pos, hexp_split]
      have h1 : Real.exp (20 * x) * y ^ 2 * y ^ 2 = Real.exp (20 * x) * (24 * (y ^ 4 / 24)) := by
        ring
      rw [h1]
      have h2 : 24 * (y ^ 4 / 24) ≤ 24 * Real.exp y := by linarith
      have h3 : Real.exp (20 * x) * (24 * (y ^ 4 / 24)) ≤ Real.exp (20 * x) * (24 * Real.exp y) :=
        mul_le_mul_of_nonneg_left h2 (Real.exp_nonneg _)
      linarith
    have hexp_prod_lt : Real.exp (20 * x) * y ^ 2 < Real.exp 20 / 10 := by
      have hy2_pos : 0 < y ^ 2 := sq_pos_of_pos hy_pos
      have hy2_gt : (324 : ℝ) < y ^ 2 := by nlinarith
      have h24y : 24 * Real.exp 20 / y ^ 2 < Real.exp 20 / 10 := by
        rw [div_lt_div_iff₀ hy2_pos (by norm_num)]
        have : 0 < Real.exp 20 := Real.exp_pos 20
        nlinarith
      linarith
    have hcomb : Real.exp (20 * x) * sensitivityQuad f_ξ 20 x ≤
        (Real.exp (20 * x) * y ^ 2) * (Real.exp 1 ^ 2 * Real.exp 18 / 8000) := by
      have hrw :
          Real.exp (20 * x) * (Real.exp 18 * (Real.exp 1 ^ 2 * y ^ 2) / 8000) =
            (Real.exp (20 * x) * y ^ 2) * (Real.exp 1 ^ 2 * Real.exp 18 / 8000) := by ring
      calc Real.exp (20 * x) * sensitivityQuad f_ξ 20 x
          ≤ Real.exp (20 * x) * (Real.exp 18 * (Real.exp 1 ^ 2 * y ^ 2) / 8000) :=
            mul_le_mul_of_nonneg_left hq_lhs_ub (Real.exp_nonneg _)
        _ = (Real.exp (20 * x) * y ^ 2) * (Real.exp 1 ^ 2 * Real.exp 18 / 8000) := hrw
    have hcoeff_pos : 0 < Real.exp 1 ^ 2 * Real.exp 18 / 8000 := by
      positivity
    have hstep1 : (Real.exp (20 * x) * y ^ 2) * (Real.exp 1 ^ 2 * Real.exp 18 / 8000) <
        (Real.exp 20 / 10) * (Real.exp 1 ^ 2 * Real.exp 18 / 8000) :=
      mul_lt_mul_of_pos_right hexp_prod_lt hcoeff_pos
    rw [exp_twenty_eq] at hstep1
    have hstep2 :
        (Real.exp 1 ^ 2 * Real.exp 18 / 10) * (Real.exp 1 ^ 2 * Real.exp 18 / 8000) <
          60 * Real.exp 18 ^ 2 / 80000 := by
      have hid :
          (Real.exp 1 ^ 2 * Real.exp 18 / 10) * (Real.exp 1 ^ 2 * Real.exp 18 / 8000) =
            (Real.exp 1 ^ 2) ^ 2 * Real.exp 18 ^ 2 / 80000 := by ring
      rw [hid]
      have h4_lt : (Real.exp 1 ^ 2) ^ 2 < 60 := by nlinarith
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h4_lt he18_sq_pos) (by norm_num)
    linarith
  have hq_rhs_lb : Real.exp 18 * 12 / 8000 < sensitivityQuad f_ξ 20 ((9 : ℝ) / 10) := by
    rw [sensitivityQuad_unifTail_eq]
    nlinarith
  rw [hexp_rhs]
  have hrhs_lb : 12 * Real.exp 18 ^ 2 / 8000 <
      Real.exp 18 * sensitivityQuad f_ξ 20 ((9 : ℝ) / 10) := by
    have hid : 12 * Real.exp 18 ^ 2 / 8000 = Real.exp 18 * (Real.exp 18 * 12 / 8000) := by ring
    rw [hid]
    exact mul_lt_mul_of_pos_left hq_rhs_lb he18
  linarith

private theorem unifTail_sensitivity_gt_one_tenth {x : ℝ} (hx : (1 : ℝ) / 10 < x) :
    sensitivity (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20
        ((1 : ℝ) / 10) <
      sensitivity (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 x := by
  let f_ξ := indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))
  have hd_pos : 0 < stdDet f_ξ 20 := by
    linarith [stdDet_unifTail_bounds.1, sq_pos_of_pos exp_eighteen_pos]
  obtain ⟨h2_lo, h2_hi⟩ := exp_one_sq_bounds
  have he18 := exp_eighteen_pos
  rcases le_or_gt x ((4 : ℝ) / 5) with hle | hgt
  · have hstrict : StrictMonoOn (sensitivity f_ξ 20) (Set.Iic ((4 : ℝ) / 5)) := by
      refine strictMonoOn_of_deriv_pos (convex_Iic _)
        (continuous_sensitivity f_ξ 20).continuousOn fun y hy ↦ ?_
      rw [interior_Iic, Set.mem_Iio] at hy
      have hderiv : HasDerivAt (sensitivity f_ξ 20)
          ((stdDet f_ξ 20)⁻¹ * Real.exp (20 * y) *
            (20 * sensitivityQuad f_ξ 20 y +
              (2 * designMoment f_ξ 20 0 * y - 2 * designMoment f_ξ 20 1))) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (stdDet f_ξ 20)⁻¹ * Real.exp (20 * t))
            ((stdDet f_ξ 20)⁻¹ * (Real.exp (20 * y) * 20)) y :=
          ((Real.hasDerivAt_exp (20 * y)).comp y
            (by simpa using (hasDerivAt_id y).const_mul (20 : ℝ))).const_mul _
        have hq1 : HasDerivAt (fun t : ℝ ↦ designMoment f_ξ 20 0 * t ^ 2)
            (designMoment f_ξ 20 0 * (2 * y)) y := by
          simpa using (hasDerivAt_pow 2 y).const_mul (designMoment f_ξ 20 0)
        have hq2 : HasDerivAt (fun t : ℝ ↦ 2 * designMoment f_ξ 20 1 * t)
            (2 * designMoment f_ξ 20 1) y := by
          simpa using (hasDerivAt_id y).const_mul (2 * designMoment f_ξ 20 1)
        have h2 : HasDerivAt (sensitivityQuad f_ξ 20)
            (2 * designMoment f_ξ 20 0 * y - 2 * designMoment f_ξ 20 1) y := by
          have hq_fn : sensitivityQuad f_ξ 20 = fun t : ℝ ↦
              designMoment f_ξ 20 0 * t ^ 2 - 2 * designMoment f_ξ 20 1 * t +
                designMoment f_ξ 20 2 := funext (sensitivityQuad_def f_ξ 20)
          rw [hq_fn]
          convert (hq1.sub hq2).add_const (designMoment f_ξ 20 2) using 1
          ring
        have hmul := h1.mul h2
        have hfn : sensitivity f_ξ 20 = fun t : ℝ ↦
            ((stdDet f_ξ 20)⁻¹ * Real.exp (20 * t)) * sensitivityQuad f_ξ 20 t :=
          funext (sensitivity_def f_ξ 20)
        rw [hfn]
        convert hmul using 1
        ring
      rw [hderiv.deriv]
      refine mul_pos (mul_pos (inv_pos.mpr hd_pos) (Real.exp_pos _)) ?_
      have halg :
          20 * sensitivityQuad f_ξ 20 y +
            (2 * designMoment f_ξ 20 0 * y - 2 * designMoment f_ξ 20 1) =
            Real.exp 18 *
              (Real.exp 1 ^ 2 * (20 * (1 - y) - 2) ^ 2 -
                (20 * ((9 : ℝ) / 10 - y) - 2) ^ 2) / 400 := by
        rw [sensitivityQuad_unifTail_eq, designMoment_unifTail_zero, designMoment_unifTail_one,
          exp_twenty_eq]
        ring
      rw [halg]
      have hpos1 : (2 : ℝ) < 20 * (1 - y) - 2 := by linarith
      have hpos2 : (0 : ℝ) < 20 * ((9 : ℝ) / 10 - y) - 2 := by linarith
      have hdiff : 20 * ((9 : ℝ) / 10 - y) - 2 < 20 * (1 - y) - 2 := by linarith
      have hsq_pos : 0 < Real.exp 1 ^ 2 * (20 * (1 - y) - 2) ^ 2 -
          (20 * ((9 : ℝ) / 10 - y) - 2) ^ 2 := by
        nlinarith
      exact div_pos (mul_pos he18 hsq_pos) (by norm_num)
    exact hstrict (by norm_num : (1 : ℝ) / 10 ∈ Set.Iic ((4 : ℝ) / 5)) hle hx
  · rw [sensitivity_def, sensitivity_def, mul_assoc, mul_assoc]
    refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hd_pos)
    have hexp_1_10 : Real.exp (20 * ((1 : ℝ) / 10)) = Real.exp 1 ^ 2 := by
      have : (20 : ℝ) * ((1 : ℝ) / 10) = 1 + 1 := by norm_num
      rw [this, Real.exp_add]; ring
    have hexp_x : Real.exp 16 < Real.exp (20 * x) :=
      Real.exp_lt_exp.mpr (by linarith)
    have he16_large : (8000000 : ℝ) < Real.exp 16 := by
      have h16 : Real.exp 16 = (Real.exp 1 ^ 2) ^ 8 := by
        have : (16 : ℝ) = 2 + 2 + 2 + 2 + 2 + 2 + 2 + 2 := by norm_num
        rw [this]
        repeat rw [Real.exp_add]
        have h2 : Real.exp 2 = Real.exp 1 ^ 2 := by
          have : (2 : ℝ) = 1 + 1 := by norm_num
          rw [this, Real.exp_add]; ring
        rw [h2]
        ring
      rw [h16]
      have hpow : ((738 / 100 : ℝ)) ^ 8 ≤ (Real.exp 1 ^ 2) ^ 8 :=
        pow_le_pow_left₀ (by norm_num) h2_lo.le 8
      linarith [show (8000000 : ℝ) < (738 / 100 : ℝ) ^ 8 by norm_num]
    have hq_lhs_ub : sensitivityQuad f_ξ 20 ((1 : ℝ) / 10) < Real.exp 18 * 1920 / 8000 := by
      rw [sensitivityQuad_unifTail_eq]
      nlinarith
    have hq_rhs_lb : Real.exp 18 * 11 / 51200 < sensitivityQuad f_ξ 20 x := by
      have hm0_eq : designMoment f_ξ 20 0 = Real.exp 18 * (Real.exp 1 ^ 2 - 1) / 20 := by
        rw [designMoment_unifTail_zero, exp_twenty_eq]; ring
      have hm0_pos : 0 < designMoment f_ξ 20 0 := by
        rw [hm0_eq]; nlinarith
      have hquad_ge : stdDet f_ξ 20 / designMoment f_ξ 20 0 ≤ sensitivityQuad f_ξ 20 x := by
        rw [div_le_iff₀ hm0_pos, sensitivityQuad_def, stdDet_def]
        nlinarith [sq_nonneg (designMoment f_ξ 20 0 * x - designMoment f_ξ 20 1)]
      have hratio : Real.exp 18 * 11 / 51200 < stdDet f_ξ 20 / designMoment f_ξ 20 0 := by
        rw [lt_div_iff₀ hm0_pos, hm0_eq]
        have hd_lo : 11 * Real.exp 18 ^ 2 / 160000 < stdDet f_ξ 20 := stdDet_unifTail_bounds.1
        have h18_sq : 0 < Real.exp 18 ^ 2 := sq_pos_of_pos he18
        have hcoeff : 11 * (Real.exp 1 ^ 2 - 1) / 1024000 < 11 / 160000 := by linarith
        have hprod_lt :
            (Real.exp 18 * 11 / 51200) * (Real.exp 18 * (Real.exp 1 ^ 2 - 1) / 20) <
              11 * Real.exp 18 ^ 2 / 160000 := by
          have hid :
              (Real.exp 18 * 11 / 51200) * (Real.exp 18 * (Real.exp 1 ^ 2 - 1) / 20) =
                (11 * (Real.exp 1 ^ 2 - 1) / 1024000) * Real.exp 18 ^ 2 := by ring
          have hid2 : 11 * Real.exp 18 ^ 2 / 160000 = (11 / 160000) * Real.exp 18 ^ 2 := by ring
          rw [hid, hid2]
          exact mul_lt_mul_of_pos_right hcoeff h18_sq
        linarith
      linarith
    rw [hexp_1_10]
    have hlhs1 :
        Real.exp 1 ^ 2 * sensitivityQuad f_ξ 20 ((1 : ℝ) / 10) <
          (74 / 10) * (Real.exp 18 * 1920 / 8000) := by
      nlinarith [sq_nonneg (Real.exp 1)]
    have hrhs1 :
        (8000000 : ℝ) * (Real.exp 18 * 11 / 51200) <
          Real.exp (20 * x) * sensitivityQuad f_ξ 20 x := by
      nlinarith
    linarith

private theorem unifTail_sensitivity_gt_nine_tenths_of_one_le {x : ℝ} (hx : 1 ≤ x) :
    sensitivity (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 ((9 : ℝ) / 10) <
      sensitivity (indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))) 20 x := by
  let f_ξ := indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10))
  have hd_pos : 0 < stdDet f_ξ 20 := by
    linarith [stdDet_unifTail_bounds.1, sq_pos_of_pos exp_eighteen_pos]
  obtain ⟨h2_lo, h2_hi⟩ := exp_one_sq_bounds
  have he18 := exp_eighteen_pos
  rw [sensitivity_def, sensitivity_def, mul_assoc, mul_assoc]
  refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr hd_pos)
  have hexp_lhs : Real.exp (20 * ((9 : ℝ) / 10)) = Real.exp 18 := by congr 1; norm_num
  have hexp_rhs : Real.exp 1 ^ 2 * Real.exp 18 ≤ Real.exp (20 * x) := by
    rw [← exp_twenty_eq]
    exact Real.exp_le_exp.mpr (by linarith)
  have hq_lhs_ub : sensitivityQuad f_ξ 20 ((9 : ℝ) / 10) < Real.exp 18 * 13 / 8000 := by
    rw [sensitivityQuad_unifTail_eq]
    nlinarith
  have hq_rhs_lb : Real.exp 18 * 4 / 8000 < sensitivityQuad f_ξ 20 x := by
    rw [sensitivityQuad_unifTail_eq]
    have hsq1 : 1 ≤ (20 * (1 - x) - 1) ^ 2 + 1 := by nlinarith [sq_nonneg (20 * (1 - x) - 1)]
    have hid : 7 * ((20 * (1 - x) - 1) ^ 2 + 1) -
        ((20 * ((9 : ℝ) / 10 - x) - 1) ^ 2 + 1) =
        2400 * (x - 29 / 30) ^ 2 + 4 / 3 := by
      ring
    have hdiff_ge : (1 : ℝ) / 30 ≤ x - 29 / 30 := by linarith
    have hquad_ge : (4 : ℝ) ≤ 2400 * (x - 29 / 30) ^ 2 + 4 / 3 := by nlinarith
    have hmul_ge : (738 / 100) * ((20 * (1 - x) - 1) ^ 2 + 1) ≤
        Real.exp 1 ^ 2 * ((20 * (1 - x) - 1) ^ 2 + 1) :=
      mul_le_mul_of_nonneg_right h2_lo.le (by linarith)
    have hnum_gt : (4 : ℝ) < Real.exp 1 ^ 2 * ((20 * (1 - x) - 1) ^ 2 + 1) -
        ((20 * ((9 : ℝ) / 10 - x) - 1) ^ 2 + 1) := by
      linarith
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hnum_gt he18) (by norm_num)
  have hq_rhs_pos : 0 < sensitivityQuad f_ξ 20 x := by linarith
  rw [hexp_lhs]
  have h1 : Real.exp 18 * sensitivityQuad f_ξ 20 ((9 : ℝ) / 10) <
      Real.exp 18 * (Real.exp 18 * 13 / 8000) :=
    mul_lt_mul_of_pos_left hq_lhs_ub he18
  have h2 : (Real.exp 1 ^ 2 * Real.exp 18) * (Real.exp 18 * 4 / 8000) <
      (Real.exp 1 ^ 2 * Real.exp 18) * sensitivityQuad f_ξ 20 x :=
    mul_lt_mul_of_pos_left hq_rhs_lb (mul_pos (sq_pos_of_pos (Real.exp_pos 1)) he18)
  have h3 : Real.exp 18 * (Real.exp 18 * 13 / 8000) <
      (Real.exp 1 ^ 2 * Real.exp 18) * (Real.exp 18 * 4 / 8000) := by
    have h18_sq : 0 < Real.exp 18 ^ 2 := sq_pos_of_pos he18
    have hid1 : Real.exp 18 * (Real.exp 18 * 13 / 8000) = 13 * Real.exp 18 ^ 2 / 8000 := by ring
    have hid2 : (Real.exp 1 ^ 2 * Real.exp 18) * (Real.exp 18 * 4 / 8000) =
        (4 * Real.exp 1 ^ 2) * Real.exp 18 ^ 2 / 8000 := by ring
    rw [hid1, hid2]
    nlinarith
  have h4 : (Real.exp 1 ^ 2 * Real.exp 18) * sensitivityQuad f_ξ 20 x ≤
      Real.exp (20 * x) * sensitivityQuad f_ξ 20 x :=
    mul_le_mul_of_nonneg_right hexp_rhs hq_rhs_pos.le
  linarith

/-- **Counterexample witness for Erratum 2**: for the standard uniform covariate density
$f_X = \mathbf{1}_{[0, 1]}$, $\alpha = 1/10$, $\boldsymbol{\beta} = (0, 20)^\top$, and
$f_{\xi^*} = f_X \mathbf{1}_{[9/10, \infty)}$, the unrepaired threshold inequalities in Corollary
3.3(ii) (`arXiv:2403.18432v1`, lines 390–393) hold even though $f_{\xi^*}$ is not locally
$D$-optimal (as $\psi(19/20, \xi^*, 20) < \psi(9/10, \xi^*, 20)$). -/
theorem unrepaired_posSlope_counterexample_witness :
    let f_X : ℝ → ℝ := Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1)
    let α : ℝ := 1 / 10
    let β : Fin 2 → ℝ := ![0, 20]
    let f_ξ_star : ℝ → ℝ := indicatorDesign f_X (Set.Ici (9 / 10))
    IsCovariateDensity f_X ∧
      HasFiniteTiltMoment f_X (β 1) ∧
      IsSubsamplingDesign f_X α f_ξ_star ∧
      (∀ x > covariateQuantile f_X (1 - α), 1 - α < covariateCdf f_X x) ∧
      ¬ IsLocallyDOptimalSubsampling f_X α β f_ξ_star ∧
      (∀ x < covariateQuantile f_X α,
        sensitivity f_ξ_star (β 1) x <
          sensitivity f_ξ_star (β 1) (covariateQuantile f_X (1 - α))) ∧
      (∀ x > covariateQuantile f_X α,
        sensitivity f_ξ_star (β 1) (covariateQuantile f_X α) <
          sensitivity f_ξ_star (β 1) x) := by
  intro f_X α β f_ξ_star
  have hfX : f_X = unifZeroOneDensity := rfl
  have hf : IsCovariateDensity f_X := by rw [hfX]; exact isCovariateDensity_unifZeroOne
  have hm : HasFiniteTiltMoment f_X (β 1) := by rw [hfX]; exact hasFiniteTiltMoment_unifZeroOne 20
  have hstar : IsSubsamplingDesign f_X α f_ξ_star := by
    refine isSubsamplingDesign_indicator hf measurableSet_Ici ?_
    have heq : (Set.Ici ((9 : ℝ) / 10)).indicator f_X =
        (Set.Icc ((9 : ℝ) / 10) 1).indicator (fun _ : ℝ ↦ (1 : ℝ)) := by
      ext x
      dsimp [f_X]
      simp only [Set.indicator_apply, Set.mem_Ici, Set.mem_Icc]
      by_cases h1 : (9 : ℝ) / 10 ≤ x
      · have h0 : 0 ≤ x := by linarith
        by_cases h2 : x ≤ 1 <;> simp [h0, h1, h2]
      · by_cases h2 : x ≤ 1 <;> simp [h1, h2]
    rw [← integral_indicator measurableSet_Ici, heq, integral_indicator measurableSet_Icc,
      setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (by norm_num)]
    dsimp [α]
    norm_num
  have hq_lo : covariateQuantile f_X α = 1 / 10 := by
    rw [hfX]; exact covariateQuantile_unifZeroOne (by dsimp [α]; norm_num)
  have hq_hi : covariateQuantile f_X (1 - α) = 9 / 10 := by
    have h1 : (1 : ℝ) - α = 9 / 10 := by dsimp [α]; norm_num
    rw [h1, hfX]
    exact covariateQuantile_unifZeroOne (by norm_num)
  have huniq : ∀ x > covariateQuantile f_X (1 - α), 1 - α < covariateCdf f_X x := by
    rw [hq_hi]
    intro x hx
    have h1 : (1 : ℝ) - α = 9 / 10 := by dsimp [α]; norm_num
    rw [h1, hfX]
    rcases le_or_gt x 1 with hx1 | hx1
    · rw [covariateCdf_unifZeroOne_of_mem ⟨by linarith, hx1⟩]
      exact hx
    · rw [covariateCdf_unifZeroOne_of_gt_one hx1]
      norm_num
  have hnot_opt : ¬ IsLocallyDOptimalSubsampling f_X α β f_ξ_star := by
    intro hopt
    obtain ⟨𝒳_star, hae, hcases⟩ :=
      (isLocallyDOptimalSubsampling_iff_posSlope_repaired β hf hm (by dsimp [α]; norm_num)
        (by dsimp [α]; norm_num) (by dsimp [β]; norm_num) huniq hstar).mp hopt
    have hae_sets : ∀ᵐ x : ℝ,
        indicatorDesign f_X (Set.Ici ((9 : ℝ) / 10)) x = indicatorDesign f_X 𝒳_star x := hae
    rcases hcases with ⟨a₁, a₂, a₃, h12, h23, h𝒳, _, heq12, heq23⟩ | ⟨h𝒳, _, hhi⟩
    · rcases le_or_gt a₂ 0 with ha2_le | ha2_pos
      · have ha1_lt : a₁ < 1 / 10 := by linarith
        have hlt := unifTail_sensitivity_lt_nine_tenths ha1_lt
        have heq13 : sensitivity f_ξ_star (β 1) a₁ = sensitivity f_ξ_star (β 1) a₃ :=
          heq12.trans heq23
        have ha3_eq : a₃ = 9 / 10 := by
          by_contra! hne
          rcases lt_or_gt_of_ne hne with ha3_lt | ha3_gt
          · have hsub : Set.Ioo (max a₃ 0) ((9 : ℝ) / 10) ⊆
                {x : ℝ | indicatorDesign f_X (Set.Ici ((9 : ℝ) / 10)) x ≠
                  indicatorDesign f_X 𝒳_star x} := by
              intro x hx
              rw [Set.mem_Ioo, max_lt_iff] at hx
              rw [Set.mem_ofPred_eq, indicatorDesign_apply, indicatorDesign_apply, h𝒳]
              have hx_in_f : f_X x = 1 :=
                Set.indicator_of_mem (⟨hx.1.2.le, by linarith [hx.2]⟩ : x ∈ Set.Icc (0 : ℝ) 1) _
              have hx_mem : x ∈ Set.Icc a₁ a₂ ∪ Set.Ici a₃ := Or.inr hx.1.1.le
              have hx_nmem : x ∉ Set.Ici ((9 : ℝ) / 10) := not_le.mpr hx.2
              simp [hx_in_f, hx_mem, hx_nmem]
            have hvol0 : volume (Set.Ioo (max a₃ 0) ((9 : ℝ) / 10)) = 0 :=
              measure_mono_null hsub (ae_iff.mp hae_sets)
            rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos, le_max_iff] at hvol0
            rcases hvol0 with h | h <;> linarith
          · have hsub : Set.Ioo ((9 : ℝ) / 10) (min a₃ 1) ⊆
                {x : ℝ | indicatorDesign f_X (Set.Ici ((9 : ℝ) / 10)) x ≠
                  indicatorDesign f_X 𝒳_star x} := by
              intro x hx
              rw [Set.mem_Ioo, lt_min_iff] at hx
              rw [Set.mem_ofPred_eq, indicatorDesign_apply, indicatorDesign_apply, h𝒳]
              have hx_in_f : f_X x = 1 :=
                Set.indicator_of_mem (⟨by linarith [hx.1], hx.2.2.le⟩ : x ∈ Set.Icc (0 : ℝ) 1) _
              have hx_mem : x ∈ Set.Ici ((9 : ℝ) / 10) := hx.1.le
              have hx_nmem : x ∉ Set.Icc a₁ a₂ ∪ Set.Ici a₃ := by
                simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici, not_or, not_and_or, not_le]
                exact ⟨Or.inr (by linarith [hx.1]), hx.2.1⟩
              simp [hx_in_f, hx_mem, hx_nmem]
            have hvol0 : volume (Set.Ioo ((9 : ℝ) / 10) (min a₃ 1)) = 0 :=
              measure_mono_null hsub (ae_iff.mp hae_sets)
            rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos, min_le_iff] at hvol0
            rcases hvol0 with h | h <;> linarith
        rw [ha3_eq] at heq13
        have hβ1 : β 1 = 20 := rfl
        have hfξ : f_ξ_star = indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10)) := rfl
        rw [hβ1, hfξ] at heq13
        linarith
      · rcases le_or_gt 1 a₁ with ha1_ge | ha1_lt
        · have hne1 : ∀ᵐ x : ℝ, x ≠ 1 := by
            rw [ae_iff]; simp only [ne_eq, not_not]; exact measure_singleton 1
          have hae_zero : f_ξ_star =ᵐ[volume] 0 := by
            refine (hae_sets.and hne1).mono fun x ⟨hx, hx1⟩ ↦ ?_
            dsimp [f_ξ_star]
            rw [hx, indicatorDesign_apply, h𝒳]
            by_cases hx01 : x ∈ Set.Icc (0 : ℝ) 1
            · have hx_lt1 : x < 1 := lt_of_le_of_ne hx01.2 hx1
              have hx_nmem : x ∉ Set.Icc a₁ a₂ ∪ Set.Ici a₃ := by
                simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici, not_or, not_and_or, not_le]
                exact ⟨Or.inl (by linarith), by linarith⟩
              simp [hx_nmem]
            · have hf0 : f_X x = 0 := Set.indicator_of_notMem hx01 _
              simp [hf0]
          have hint0 : ∫ x : ℝ, f_ξ_star x = 0 := by
            rw [integral_congr_ae hae_zero]
            exact integral_zero ℝ ℝ
          have hα_eq : α = 0 := hstar.integral_eq.symm.trans hint0
          dsimp [α] at hα_eq
          norm_num at hα_eq
        · have ha2_ge : (9 : ℝ) / 10 ≤ a₂ := by
            by_contra! ha2_lt
            have hsub : Set.Ioo (max a₁ 0) (min a₂ ((9 : ℝ) / 10)) ⊆
                {x : ℝ | indicatorDesign f_X (Set.Ici ((9 : ℝ) / 10)) x ≠
                  indicatorDesign f_X 𝒳_star x} := by
              intro x hx
              rw [Set.mem_Ioo, max_lt_iff, lt_min_iff] at hx
              rw [Set.mem_ofPred_eq, indicatorDesign_apply, indicatorDesign_apply, h𝒳]
              have hx_in_f : f_X x = 1 :=
                Set.indicator_of_mem (⟨hx.1.2.le, by linarith [hx.2.2]⟩ : x ∈ Set.Icc (0 : ℝ) 1) _
              have hx_mem : x ∈ Set.Icc a₁ a₂ ∪ Set.Ici a₃ := Or.inl ⟨hx.1.1.le, hx.2.1.le⟩
              have hx_nmem : x ∉ Set.Ici ((9 : ℝ) / 10) := not_le.mpr hx.2.2
              simp [hx_in_f, hx_mem, hx_nmem]
            have hvol0 : volume (Set.Ioo (max a₁ 0) (min a₂ ((9 : ℝ) / 10))) = 0 :=
              measure_mono_null hsub (ae_iff.mp hae_sets)
            rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos, min_le_iff, le_max_iff,
              le_max_iff] at hvol0
            rcases hvol0 with (h | h) | (h | h) <;> linarith
          have ha3_ge_one : 1 ≤ a₃ := by
            by_contra! ha3_lt_one
            have hsub : Set.Ioo a₂ a₃ ⊆
                {x : ℝ | indicatorDesign f_X (Set.Ici ((9 : ℝ) / 10)) x ≠
                  indicatorDesign f_X 𝒳_star x} := by
              intro x hx
              rw [Set.mem_Ioo] at hx
              rw [Set.mem_ofPred_eq, indicatorDesign_apply, indicatorDesign_apply, h𝒳]
              have hx_in_f : f_X x = 1 :=
                Set.indicator_of_mem
                  (⟨by linarith [hx.1, ha2_ge], by linarith [hx.2, ha3_lt_one]⟩ :
                    x ∈ Set.Icc (0 : ℝ) 1) _
              have hx_mem : x ∈ Set.Ici ((9 : ℝ) / 10) := le_of_lt (lt_of_le_of_lt ha2_ge hx.1)
              have hx_nmem : x ∉ Set.Icc a₁ a₂ ∪ Set.Ici a₃ := by
                simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici, not_or, not_and_or, not_le]
                exact ⟨Or.inr hx.1, hx.2⟩
              simp [hx_in_f, hx_mem, hx_nmem]
            have hvol0 : volume (Set.Ioo a₂ a₃) = 0 :=
              measure_mono_null hsub (ae_iff.mp hae_sets)
            rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos] at hvol0
            linarith
          have hgt3 := unifTail_sensitivity_gt_nine_tenths_of_one_le ha3_ge_one
          have heq13 : sensitivity f_ξ_star (β 1) a₁ = sensitivity f_ξ_star (β 1) a₃ :=
            heq12.trans heq23
          have hβ1 : β 1 = 20 := rfl
          have hfξ : f_ξ_star = indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10)) := rfl
          rw [hβ1, hfξ] at heq13
          rcases lt_or_ge a₁ ((1 : ℝ) / 10) with ha1_small | ha1_ge_tenth
          · linarith [unifTail_sensitivity_lt_nine_tenths ha1_small]
          · have ha1_ge_nine : (9 : ℝ) / 10 ≤ a₁ := by
              by_contra! ha1_lt_nine
              have hsub : Set.Ioo (max a₁ 0) ((9 : ℝ) / 10) ⊆
                  {x : ℝ | indicatorDesign f_X (Set.Ici ((9 : ℝ) / 10)) x ≠
                    indicatorDesign f_X 𝒳_star x} := by
                intro x hx
                rw [Set.mem_Ioo, max_lt_iff] at hx
                rw [Set.mem_ofPred_eq, indicatorDesign_apply, indicatorDesign_apply, h𝒳]
                have hx_in_f : f_X x = 1 :=
                  Set.indicator_of_mem (⟨hx.1.2.le, by linarith [hx.2]⟩ : x ∈ Set.Icc (0 : ℝ) 1) _
                have hx_mem : x ∈ Set.Icc a₁ a₂ ∪ Set.Ici a₃ :=
                  Or.inl ⟨hx.1.1.le, by linarith [hx.2]⟩
                have hx_nmem : x ∉ Set.Ici ((9 : ℝ) / 10) := not_le.mpr hx.2
                simp [hx_in_f, hx_mem, hx_nmem]
              have hvol0 : volume (Set.Ioo (max a₁ 0) ((9 : ℝ) / 10)) = 0 :=
                measure_mono_null hsub (ae_iff.mp hae_sets)
              rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos, le_max_iff] at hvol0
              rcases hvol0 with h | h <;> linarith
            have ha1_le_nine : a₁ ≤ (9 : ℝ) / 10 := by
              by_contra! ha1_gt_nine
              have hsub : Set.Ioo ((9 : ℝ) / 10) (min a₁ 1) ⊆
                  {x : ℝ | indicatorDesign f_X (Set.Ici ((9 : ℝ) / 10)) x ≠
                    indicatorDesign f_X 𝒳_star x} := by
                intro x hx
                rw [Set.mem_Ioo, lt_min_iff] at hx
                rw [Set.mem_ofPred_eq, indicatorDesign_apply, indicatorDesign_apply, h𝒳]
                have hx_in_f : f_X x = 1 :=
                  Set.indicator_of_mem (⟨by linarith [hx.1], hx.2.2.le⟩ : x ∈ Set.Icc (0 : ℝ) 1) _
                have hx_mem : x ∈ Set.Ici ((9 : ℝ) / 10) := hx.1.le
                have hx_nmem : x ∉ Set.Icc a₁ a₂ ∪ Set.Ici a₃ := by
                  simp only [Set.mem_union, Set.mem_Icc, Set.mem_Ici, not_or, not_and_or, not_le]
                  exact ⟨Or.inl hx.2.1, by linarith [hx.2.1]⟩
                simp [hx_in_f, hx_mem, hx_nmem]
              have hvol0 : volume (Set.Ioo ((9 : ℝ) / 10) (min a₁ 1)) = 0 :=
                measure_mono_null hsub (ae_iff.mp hae_sets)
              rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_nonpos, min_le_iff] at hvol0
              rcases hvol0 with h | h <;> linarith
            have ha1_eq : a₁ = (9 : ℝ) / 10 := le_antisymm ha1_le_nine ha1_ge_nine
            rw [ha1_eq] at heq13
            linarith
    · rw [hq_hi] at hhi
      have hge := hhi ((19 : ℝ) / 20) (by norm_num)
      have hlt := unifTail_sensitivity_nineteen_twentieths_lt
      have hβ1 : β 1 = 20 := rfl
      have hfξ : f_ξ_star = indicatorDesign unifZeroOneDensity (Set.Ici ((9 : ℝ) / 10)) := rfl
      rw [hβ1, hfξ] at hge
      linarith
  refine ⟨hf, hm, hstar, huniq, hnot_opt, ?_, ?_⟩
  · rw [hq_lo, hq_hi]
    intro x hx
    exact unifTail_sensitivity_lt_nine_tenths hx
  · rw [hq_lo]
    intro x hx
    exact unifTail_sensitivity_gt_one_tenth hx

/-- **Refutation of the unrepaired Corollary 3.3 (`\label{cor:support-positiveslope}`,
`arXiv:2403.18432v1`, lines 390–393)**: replacing $q_{1 - \alpha}$ by $q_\alpha$ in the threshold
conditions of scenario (ii) makes the stated equivalence false on a genuine continuous covariate
density satisfying all standing hypotheses. -/
theorem not_cor_support_positiveslope_unrepaired :
    ∃ (f_X : ℝ → ℝ) (α : ℝ) (β : Fin 2 → ℝ) (f_ξ_star : ℝ → ℝ),
      IsCovariateDensity f_X ∧
      HasFiniteTiltMoment f_X (β 1) ∧
      0 < α ∧ α < 1 ∧ 0 < β 1 ∧
      IsSubsamplingDesign f_X α f_ξ_star ∧
      (∀ x > covariateQuantile f_X (1 - α), 1 - α < covariateCdf f_X x) ∧
      ¬ (IsLocallyDOptimalSubsampling f_X α β f_ξ_star ↔
          ∃ 𝒳_star : Set ℝ,
            (f_ξ_star =ᵐ[volume] indicatorDesign f_X 𝒳_star) ∧
            ((∃ a₁ a₂ a₃ : ℝ, a₁ < a₂ ∧ a₂ < a₃ ∧
                𝒳_star = Set.Icc a₁ a₂ ∪ Set.Ici a₃ ∧
                covariateCdf f_X a₁ + covariateCdf f_X a₃ - covariateCdf f_X a₂ = 1 - α ∧
                sensitivity f_ξ_star (β 1) a₁ = sensitivity f_ξ_star (β 1) a₂ ∧
                sensitivity f_ξ_star (β 1) a₂ = sensitivity f_ξ_star (β 1) a₃) ∨
             (𝒳_star = Set.Ici (covariateQuantile f_X (1 - α)) ∧
                (∀ x < covariateQuantile f_X α,
                  sensitivity f_ξ_star (β 1) x <
                    sensitivity f_ξ_star (β 1) (covariateQuantile f_X (1 - α))) ∧
                (∀ x > covariateQuantile f_X α,
                  sensitivity f_ξ_star (β 1) (covariateQuantile f_X α) <
                    sensitivity f_ξ_star (β 1) x)))) := by
  obtain ⟨hf, hm, hstar, huniq, hnot_opt, hlo, hhi⟩ :=
    unrepaired_posSlope_counterexample_witness
  refine ⟨_, _, _, _, hf, hm, by norm_num, by norm_num, by norm_num, hstar, huniq, fun hiff ↦ ?_⟩
  apply hnot_opt
  exact hiff.mpr ⟨Set.Ici (covariateQuantile _ (1 - (1 : ℝ) / 10)),
    by have hq : covariateQuantile (Set.indicator (Set.Icc (0 : ℝ) 1) (fun _ ↦ 1))
          (1 - (1 : ℝ) / 10) = 9 / 10 := by
          have h1 : (1 : ℝ) - 1 / 10 = 9 / 10 := by norm_num
          rw [h1]; exact covariateQuantile_unifZeroOne (by norm_num)
       rw [hq],
    Or.inr ⟨rfl, hlo, hhi⟩⟩

end Papers.arxiv_2403_18432
