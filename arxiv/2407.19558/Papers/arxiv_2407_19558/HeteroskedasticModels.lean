module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyunseung Kang, Zijian Guo, Zhonghua Liu,
   Dylan Small, "Identification and Inference with Invalid Instruments", arXiv:2407.19558 (v1),
   https://arxiv.org/abs/2407.19558v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_19558.Defs
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.Moments.ConditionalCovariance

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ConditionalExpectation

/-!
# Heteroskedastic Models: GENIUS and MiSTERI

This module formalizes Section 4 of Kang, Guo, Liu, and Small (`arXiv:2407.19558v1`),
covering heteroskedasticity-based causal identification and estimation with invalid instruments:

1. **GENIUS (G-Estimation under No Interaction with Unmeasured Selection)**:
   model specification with unmeasured confounding, conditional expectation reduction
   `𝔼[D | Z] = gD(Z) + 𝔼[ξD(U)]`, the six-step orthogonality chain proving the GENIUS
   estimating equation, the relevance identity `cov[H_j, D] = 𝔼[(Z_j - 𝔼[Z_j]) Var(D | Z)]`,
   unique identification under exposure heteroskedasticity even when all instruments have direct
   outcome effects, a concrete non-degenerate eight-atom witness, and the sample GENIUS estimator.
2. **MiSTERI (Mixed-Scale Treatment Effect Robust Identification)**:
   conditional Gaussian outcome specification with heteroskedastic variance `exp(η₀ + Zᵀ η)`,
   exact conditional mean and conditional variance formulas, unique parameter identification from
   `(μ_Y, σ²)` under `η ≠ 0`, implication of no additive interaction from constant treatment
   effects, and the conditional Gaussian log-likelihood objective.

## Source correspondence

Compiled source: `Revision_vFinal.tex` (`arXiv:2407.19558v1`),
Section 4 (lines 526–578):

- Equations (18) and (19) (lines 529–531, 545): `GeniusModel`,
  `GeniusModel.ofLinear`.
- Equation (20) and proof chain (lines 533–545): `geniusInstrument`,
  `condExpGiven_exposure_ae`, `integral_geniusInstrument_mul_sub_eq_add`,
  `integral_geniusInstrument_mul_add_eq_mul_ξY`,
  `integral_geniusInstrument_mul_ξY_eq_factorized`, `genius_estimating_equation`.
- Relevance covariance identity and unique identification (lines 550–557):
  `integral_geniusInstrument_eq_zero`, `covariance_geniusInstrument_exposure`,
  `genius_unique_identification`.
- Eight-atom non-degenerate witness: `geniusWitnessMeasure`, `geniusWitnessModel`,
  `geniusWitness_condVar_heteroskedastic`.
- Sample GENIUS objective and estimator (lines 559–562): `geniusSampleObjective`,
  `geniusSampleEstimator`, `isMinOn_geniusSampleObjective`.
- Equation (21) and ATT identification (lines 568–577): `MisteriModel`,
  `misteriCondVar`, `misteriCondMean`, `misteri_condMean_eq`, `misteri_condVar_eq`,
  `misteri_unique_identification`, `constantEffect_implies_noAdditiveInteraction`,
  `misteriLogLikelihood`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19558

open MeasureTheory ProbabilityTheory Filter Finset
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal

section GENIUS

/-- GENIUS heteroskedastic structural model with unmeasured confounder `U`, instrument vector
`Z`, exposure `D`, and outcome `Y`. The conditional mean functions `gY` and `gD` may be general
measurable maps (specialization `GeniusModel.ofLinear` recovers the linear forms `Zᵀ π` and
`Zᵀ γ`), while `Z` and `U` are independent and `L^4`/`L^2` integrability guards every
moment and covariance identity. -/
structure GeniusModel (Ω ι υ : Type*) [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] where
  /-- Underlying probability measure. -/
  μ : Measure Ω
  /-- Candidate instrument vector `Z`. -/
  Z : Ω → ι → ℝ
  /-- Unmeasured confounder `U`. -/
  U : Ω → υ
  /-- Scalar exposure variable `D`. -/
  D : Ω → ℝ
  /-- Scalar outcome variable `Y`. -/
  Y : Ω → ℝ
  /-- Structural causal effect `β` of the exposure on the outcome. -/
  β : ℝ
  /-- Measurable direct instrument component `gY(Z)` in `𝔼[Y | D, Z, U]`. -/
  gY : (ι → ℝ) → ℝ
  /-- Measurable exposure component `gD(Z)` in `𝔼[D | Z, U]`. -/
  gD : (ι → ℝ) → ℝ
  /-- Measurable unmeasured confounder effect `ξ_y(U)` on the outcome. -/
  ξY : υ → ℝ
  /-- Measurable unmeasured confounder effect `ξ_d(U)` on the exposure. -/
  ξD : υ → ℝ
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The instrument vector `Z` is measurable. -/
  measurable_Z : Measurable Z
  /-- The unmeasured confounder `U` is measurable. -/
  measurable_U : Measurable U
  /-- The exposure `D` is measurable. -/
  measurable_D : Measurable D
  /-- The outcome `Y` is measurable. -/
  measurable_Y : Measurable Y
  /-- `gY` is measurable. -/
  measurable_gY : Measurable gY
  /-- `gD` is measurable. -/
  measurable_gD : Measurable gD
  /-- `ξ_y` is measurable. -/
  measurable_ξY : Measurable ξY
  /-- `ξ_d` is measurable. -/
  measurable_ξD : Measurable ξD
  /-- Each instrument component `Z_j` is in `L^4(μ)`. -/
  memLp_Z : ∀ j : ι, MemLp (fun ω ↦ Z ω j) 4 μ
  /-- The exposure `D` is in `L^4(μ)`. -/
  memLp_D : MemLp D 4 μ
  /-- The outcome `Y` is in `L^2(μ)`. -/
  memLp_Y : MemLp Y 2 μ
  /-- `gY(Z)` is in `L^2(μ)`. -/
  memLp_gY : MemLp (fun ω ↦ gY (Z ω)) 2 μ
  /-- `gD(Z)` is in `L^2(μ)`. -/
  memLp_gD : MemLp (fun ω ↦ gD (Z ω)) 2 μ
  /-- `ξ_y(U)` is in `L^2(μ)`. -/
  memLp_ξY : MemLp (fun ω ↦ ξY (U ω)) 2 μ
  /-- `ξ_d(U)` is in `L^2(μ)`. -/
  memLp_ξD : MemLp (fun ω ↦ ξD (U ω)) 2 μ
  /-- Independence `Z ⊥ U` between instruments and unmeasured confounder. -/
  indep_Z_U : IndepFun Z U μ
  /-- Structural outcome conditional expectation `𝔼[Y | D, Z, U] = β D + gY(Z) + ξ_y(U)`. -/
  condExp_Y_ae :
    condExpGiven (fun ω ↦ (D ω, Z ω, U ω)) Y μ =ᵐ[μ] fun ω ↦ β * D ω + gY (Z ω) + ξY (U ω)
  /-- Structural exposure conditional expectation `𝔼[D | Z, U] = gD(Z) + ξ_d(U)`. -/
  condExp_D_ae :
    condExpGiven (fun ω ↦ (Z ω, U ω)) D μ =ᵐ[μ] fun ω ↦ gD (Z ω) + ξD (U ω)

attribute [instance] GeniusModel.isProbabilityMeasure

/-- Linear specialization of `GeniusModel` with `gY(z) = ∑ j, z_j π_j` and
`gD(z) = ∑ j, z_j γ_j`. -/
noncomputable def GeniusModel.ofLinear {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : Ω → ι → ℝ) (U : Ω → υ)
    (D Y : Ω → ℝ) (β : ℝ) (π γ : ι → ℝ) (ξY ξD : υ → ℝ)
    (hZm : Measurable Z) (hUm : Measurable U) (hDm : Measurable D) (hYm : Measurable Y)
    (hξYm : Measurable ξY) (hξDm : Measurable ξD)
    (hZlp : ∀ j : ι, MemLp (fun ω ↦ Z ω j) 4 μ) (hDlp : MemLp D 4 μ) (hYlp : MemLp Y 2 μ)
    (hξYlp : MemLp (fun ω ↦ ξY (U ω)) 2 μ) (hξDlp : MemLp (fun ω ↦ ξD (U ω)) 2 μ)
    (hindep : IndepFun Z U μ)
    (hcondY : condExpGiven (fun ω ↦ (D ω, Z ω, U ω)) Y μ =ᵐ[μ]
      fun ω ↦ β * D ω + (∑ j : ι, Z ω j * π j) + ξY (U ω))
    (hcondD : condExpGiven (fun ω ↦ (Z ω, U ω)) D μ =ᵐ[μ]
      fun ω ↦ (∑ j : ι, Z ω j * γ j) + ξD (U ω)) : GeniusModel Ω ι υ where
  μ := μ
  Z := Z
  U := U
  D := D
  Y := Y
  β := β
  gY := fun z ↦ ∑ j : ι, z j * π j
  gD := fun z ↦ ∑ j : ι, z j * γ j
  ξY := ξY
  ξD := ξD
  isProbabilityMeasure := inferInstance
  measurable_Z := hZm
  measurable_U := hUm
  measurable_D := hDm
  measurable_Y := hYm
  measurable_gY := Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_pi_apply (X := fun _ : ι ↦ ℝ) j).mul_const (π j)
  measurable_gD := Finset.measurable_sum Finset.univ fun j _ ↦
    (measurable_pi_apply (X := fun _ : ι ↦ ℝ) j).mul_const (γ j)
  measurable_ξY := hξYm
  measurable_ξD := hξDm
  memLp_Z := hZlp
  memLp_D := hDlp
  memLp_Y := hYlp
  memLp_gY := by
    refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((hZlp j).mono_exponent (by norm_num)).mul_const (π j)
  memLp_gD := by
    refine memLp_finsetSum Finset.univ fun j _ ↦ ?_
    exact ((hZlp j).mono_exponent (by norm_num)).mul_const (γ j)
  memLp_ξY := hξYlp
  memLp_ξD := hξDlp
  indep_Z_U := hindep
  condExp_Y_ae := hcondY
  condExp_D_ae := hcondD

/-- The GENIUS interaction instrument `(Z_j - 𝔼[Z_j]) * (D - 𝔼[D | Z])` for coordinate `j`. -/
noncomputable def geniusInstrument {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) (ω : Ω) : ℝ :=
  (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * (M.D ω - condExpGiven M.Z M.D M.μ ω)

theorem geniusInstrument_def {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    geniusInstrument M j =
      fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * (M.D ω - condExpGiven M.Z M.D M.μ ω) := by rfl

@[simp, grind =]
theorem geniusInstrument_apply {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) (ω : Ω) :
    geniusInstrument M j ω =
      (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * (M.D ω - condExpGiven M.Z M.D M.μ ω) := by rfl

section GeniusProofChain

private lemma holderTriple_four_four_two : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 where
  inv_add_inv_eq_inv := by
    have h1 : (2 : ℝ≥0∞) * 2 = 4 := by norm_num
    rw [← h1, ENNReal.mul_inv (by simp) (by simp)]
    have : ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) + ((2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹) =
        (2 : ℝ≥0∞)⁻¹ * ((2 : ℝ≥0∞)⁻¹ * 2) := by ring
    rw [this, ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

private lemma holderTriple_four_two_fourThree :
    ENNReal.HolderTriple (4 : ℝ≥0∞) 2 ((4 / 3 : ℝ≥0∞)) where
  inv_add_inv_eq_inv := by
    have h43 : ((4 / 3 : ℝ≥0∞))⁻¹ = (3 : ℝ≥0∞) / 4 := by
      rw [ENNReal.inv_div (by simp) (by simp)]
    rw [h43]
    have h2 : (2 : ℝ≥0∞)⁻¹ = 2 * (4 : ℝ≥0∞)⁻¹ := by
      rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel (by simp) (by simp), one_mul]
    have h1 : (4 : ℝ≥0∞)⁻¹ + 2 * (4 : ℝ≥0∞)⁻¹ = 3 / 4 := by
      rw [div_eq_mul_inv]
      ring
    rw [h2, h1]

private lemma holderTriple_fourThree_four_one :
    ENNReal.HolderTriple (4 / 3 : ℝ≥0∞) 4 1 where
  inv_add_inv_eq_inv := by
    have h43 : ((4 / 3 : ℝ≥0∞))⁻¹ = (3 : ℝ≥0∞) / 4 := by
      rw [ENNReal.inv_div (by simp) (by simp)]
    rw [h43, inv_one, div_eq_mul_inv]
    have h4 : (3 : ℝ≥0∞) * (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = 4 * (4 : ℝ≥0∞)⁻¹ := by ring
    rw [h4, ENNReal.mul_inv_cancel (by simp) (by simp)]

private lemma memLp_centered_Z_four {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    MemLp (fun ω ↦ M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) 4 M.μ :=
  (M.memLp_Z j).sub (memLp_const _)

private lemma memLp_centered_Z_two {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    MemLp (fun ω ↦ M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) 2 M.μ :=
  (memLp_centered_Z_four M j).mono_exponent (by norm_num)

private lemma memLp_residual_D_four {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) :
    MemLp (fun ω ↦ M.D ω - condExpGiven M.Z M.D M.μ ω) 4 M.μ := by
  have hCE : MemLp (condExpGiven M.Z M.D M.μ) 4 M.μ := by
    rw [condExpGiven_def]
    exact M.memLp_D.condExp (by norm_num)
  exact M.memLp_D.sub hCE

private lemma memLp_residual_D_two {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) :
    MemLp (fun ω ↦ M.D ω - condExpGiven M.Z M.D M.μ ω) 2 M.μ :=
  (memLp_residual_D_four M).mono_exponent (by norm_num)

private lemma memLp_geniusInstrument_two {Ω ι υ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace υ] [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    MemLp (geniusInstrument M j) 2 M.μ := by
  have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := holderTriple_four_four_two
  have hprod := (memLp_centered_Z_four M j).mul (r := 2) (memLp_residual_D_four M)
  exact hprod.ae_eq (EventuallyEq.of_eq (by ext ω; simp [geniusInstrument_apply]))

private lemma integrable_geniusInstrument {Ω ι υ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace υ] [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    Integrable (geniusInstrument M j) M.μ :=
  (memLp_geniusInstrument_two M j).integrable one_le_two

private lemma measurable_prod_ZU {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) :
    Measurable (fun ω ↦ (M.Z ω, M.U ω)) :=
  M.measurable_Z.prodMk M.measurable_U

private lemma measurable_prod_DZU {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) :
    Measurable (fun ω ↦ (M.D ω, M.Z ω, M.U ω)) :=
  M.measurable_D.prodMk (M.measurable_Z.prodMk M.measurable_U)

private lemma comap_Z_le_comap_ZU {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) :
    (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z ≤
      (inferInstance : MeasurableSpace ((ι → ℝ) × υ)).comap (fun ω ↦ (M.Z ω, M.U ω)) := by
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  refine ⟨Prod.fst ⁻¹' t, ht.preimage measurable_fst, ?_⟩
  ext ω
  simp

private lemma comap_Z_le_comap_DZU {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) :
    (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z ≤
      (inferInstance : MeasurableSpace (ℝ × (ι → ℝ) × υ)).comap
        (fun ω ↦ (M.D ω, M.Z ω, M.U ω)) := by
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  refine ⟨(fun p : ℝ × (ι → ℝ) × υ ↦ p.2.1) ⁻¹' t,
    ht.preimage (measurable_fst.comp measurable_snd), ?_⟩
  ext ω
  simp

private lemma comap_D_le_comap_DZU {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) :
    (inferInstance : MeasurableSpace ℝ).comap M.D ≤
      (inferInstance : MeasurableSpace (ℝ × (ι → ℝ) × υ)).comap
        (fun ω ↦ (M.D ω, M.Z ω, M.U ω)) := by
  intro s hs
  rcases hs with ⟨t, ht, rfl⟩
  refine ⟨Prod.fst ⁻¹' t, ht.preimage measurable_fst, ?_⟩
  ext ω
  simp

private lemma stronglyMeasurable_Z_comp {Ω ι υ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace υ] [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    StronglyMeasurable[(inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z]
      (fun ω ↦ M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) := by
  have hm : Measurable (fun z : ι → ℝ ↦ z j - ∫ ω', M.Z ω' j ∂M.μ) :=
    (measurable_pi_apply j).sub_const _
  exact (hm.comp (comap_measurable M.Z)).stronglyMeasurable

private lemma stronglyMeasurable_geniusInstrument_DZU {Ω ι υ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace υ] [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × (ι → ℝ) × υ)).comap
        (fun ω ↦ (M.D ω, M.Z ω, M.U ω))]
      (geniusInstrument M j) := by
  have hZsm : StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × (ι → ℝ) × υ)).comap
        (fun ω ↦ (M.D ω, M.Z ω, M.U ω))]
      (fun ω ↦ M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) :=
    (stronglyMeasurable_Z_comp M j).mono (comap_Z_le_comap_DZU M)
  have hDsm : StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × (ι → ℝ) × υ)).comap
        (fun ω ↦ (M.D ω, M.Z ω, M.U ω))] M.D :=
    ((measurable_id.comp (comap_measurable M.D)).stronglyMeasurable).mono (comap_D_le_comap_DZU M)
  have hCEsm : StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × (ι → ℝ) × υ)).comap
        (fun ω ↦ (M.D ω, M.Z ω, M.U ω))] (condExpGiven M.Z M.D M.μ) := by
    rw [condExpGiven_def]
    exact stronglyMeasurable_condExp.mono (comap_Z_le_comap_DZU M)
  have hmul : StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × (ι → ℝ) × υ)).comap
        (fun ω ↦ (M.D ω, M.Z ω, M.U ω))]
      (fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * (M.D ω - condExpGiven M.Z M.D M.μ ω)) :=
    hZsm.mul (hDsm.sub hCEsm)
  simpa only [geniusInstrument_def] using hmul

/-- **Conditional exposure reduction** under `𝔼[D | Z, U] = gD(Z) + ξ_d(U)` and `Z ⊥ U`:
`𝔼[D | Z] = gD(Z) + 𝔼[ξ_d(U)]` almost surely. -/
theorem condExpGiven_exposure_ae {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) :
    condExpGiven M.Z M.D M.μ =ᵐ[M.μ]
      fun ω ↦ M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ := by
  have hmZ : (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z ≤ ‹MeasurableSpace Ω› :=
    M.measurable_Z.comap_le
  have hmZU : (inferInstance : MeasurableSpace ((ι → ℝ) × υ)).comap (fun ω ↦ (M.Z ω, M.U ω)) ≤
      ‹MeasurableSpace Ω› := (measurable_prod_ZU M).comap_le
  have hfinZU : IsFiniteMeasure (M.μ.trim hmZU) := isFiniteMeasure_trim hmZU
  have htower : condExpGiven M.Z M.D M.μ =ᵐ[M.μ]
      condExpGiven M.Z (condExpGiven (fun ω ↦ (M.Z ω, M.U ω)) M.D M.μ) M.μ := by
    rw [condExpGiven_def, condExpGiven_def, condExpGiven_def]
    exact (condExp_condExp_of_le (comap_Z_le_comap_ZU M) hmZU).symm
  have hsub : condExpGiven M.Z (condExpGiven (fun ω ↦ (M.Z ω, M.U ω)) M.D M.μ) M.μ =ᵐ[M.μ]
      condExpGiven M.Z (fun ω ↦ M.gD (M.Z ω) + M.ξD (M.U ω)) M.μ := by
    have hD_ae := M.condExp_D_ae
    simp_rw [condExpGiven_def] at hD_ae ⊢
    exact condExp_congr_ae hD_ae
  have hgD_sm : StronglyMeasurable[(inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z]
      (fun ω ↦ M.gD (M.Z ω)) :=
    (M.measurable_gD.comp (comap_measurable M.Z)).stronglyMeasurable
  have hadd : condExpGiven M.Z (fun ω ↦ M.gD (M.Z ω) + M.ξD (M.U ω)) M.μ =ᵐ[M.μ]
      fun ω ↦ condExpGiven M.Z (fun ω' ↦ M.gD (M.Z ω')) M.μ ω +
        condExpGiven M.Z (fun ω' ↦ M.ξD (M.U ω')) M.μ ω := by
    rw [condExpGiven_def, condExpGiven_def, condExpGiven_def]
    exact condExp_add (M.memLp_gD.integrable one_le_two) (M.memLp_ξD.integrable one_le_two) _
  have hgD_eq : condExpGiven M.Z (fun ω' ↦ M.gD (M.Z ω')) M.μ = fun ω ↦ M.gD (M.Z ω) := by
    rw [condExpGiven_def]
    exact condExp_of_stronglyMeasurable hmZ hgD_sm (M.memLp_gD.integrable one_le_two)
  have hξD_eq : condExpGiven M.Z (fun ω' ↦ M.ξD (M.U ω')) M.μ =ᵐ[M.μ]
      fun _ ↦ ∫ ω', M.ξD (M.U ω') ∂M.μ := by
    have hmU : (inferInstance : MeasurableSpace υ).comap M.U ≤ ‹MeasurableSpace Ω› :=
      M.measurable_U.comap_le
    have hξU_sm : StronglyMeasurable[(inferInstance : MeasurableSpace υ).comap M.U]
        (fun ω ↦ M.ξD (M.U ω)) :=
      (M.measurable_ξD.comp (comap_measurable M.U)).stronglyMeasurable
    have hind : Indep ((inferInstance : MeasurableSpace υ).comap M.U)
        ((inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z) M.μ :=
      (IndepFun_iff_Indep _ _ _).mp M.indep_Z_U.symm
    rw [condExpGiven_def]
    exact condExp_indep_eq hmU hmZ hξU_sm hind
  filter_upwards [htower, hsub, hadd, hξD_eq] with ω h1 h2 h3 h4
  rw [h1, h2, h3, hgD_eq, h4]

/-- **GENIUS Moment Step 1 (outcome tower property)**:
`𝔼[H_j * (Y - β D)] = 𝔼[H_j * (gY(Z) + ξ_y(U))]`. -/
theorem integral_geniusInstrument_mul_sub_eq_add {Ω ι υ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace υ] [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    ∫ ω, geniusInstrument M j ω * (M.Y ω - M.β * M.D ω) ∂M.μ =
      ∫ ω, geniusInstrument M j ω * (M.gY (M.Z ω) + M.ξY (M.U ω)) ∂M.μ := by
  have hmDZU : (inferInstance : MeasurableSpace (ℝ × (ι → ℝ) × υ)).comap
      (fun ω ↦ (M.D ω, M.Z ω, M.U ω)) ≤ ‹MeasurableSpace Ω› :=
    (measurable_prod_DZU M).comap_le
  have hfinDZU : IsFiniteMeasure (M.μ.trim hmDZU) := isFiniteMeasure_trim hmDZU
  have hH_lp : MemLp (geniusInstrument M j) 2 M.μ := memLp_geniusInstrument_two M j
  have hD_lp : MemLp M.D 2 M.μ := M.memLp_D.mono_exponent (by norm_num)
  have hH_sm := stronglyMeasurable_geniusInstrument_DZU M j
  have hHY_int : Integrable (fun ω ↦ geniusInstrument M j ω * M.Y ω) M.μ :=
    hH_lp.integrable_mul M.memLp_Y
  have hHD_int : Integrable (fun ω ↦ geniusInstrument M j ω * (M.β * M.D ω)) M.μ :=
    hH_lp.integrable_mul (hD_lp.const_mul M.β)
  have hCE_mul : condExpGiven (fun ω ↦ (M.D ω, M.Z ω, M.U ω))
      (fun ω ↦ geniusInstrument M j ω * M.Y ω) M.μ =ᵐ[M.μ]
      fun ω ↦ geniusInstrument M j ω *
        condExpGiven (fun ω' ↦ (M.D ω', M.Z ω', M.U ω')) M.Y M.μ ω := by
    rw [condExpGiven_def, condExpGiven_def]
    exact condExp_mul_of_stronglyMeasurable_left hH_sm hHY_int (M.memLp_Y.integrable one_le_two)
  have hHY_eq : ∫ ω, geniusInstrument M j ω * M.Y ω ∂M.μ =
      ∫ ω, geniusInstrument M j ω *
        condExpGiven (fun ω' ↦ (M.D ω', M.Z ω', M.U ω')) M.Y M.μ ω ∂M.μ := by
    calc
      ∫ ω, geniusInstrument M j ω * M.Y ω ∂M.μ
          = ∫ ω, condExpGiven (fun ω ↦ (M.D ω, M.Z ω, M.U ω))
              (fun ω' ↦ geniusInstrument M j ω' * M.Y ω') M.μ ω ∂M.μ := by
            rw [condExpGiven_def]
            exact (integral_condExp hmDZU).symm
      _ = ∫ ω, geniusInstrument M j ω *
            condExpGiven (fun ω' ↦ (M.D ω', M.Z ω', M.U ω')) M.Y M.μ ω ∂M.μ :=
            integral_congr_ae hCE_mul
  have hsplit_lhs : (fun ω ↦ geniusInstrument M j ω * (M.Y ω - M.β * M.D ω)) =
      fun ω ↦ (geniusInstrument M j ω * M.Y ω) -
        geniusInstrument M j ω * (M.β * M.D ω) := by
    ext ω; ring
  have hsplit_rhs : (fun ω ↦ geniusInstrument M j ω * (M.gY (M.Z ω) + M.ξY (M.U ω))) =
      fun ω ↦ (geniusInstrument M j ω *
        (M.β * M.D ω + M.gY (M.Z ω) + M.ξY (M.U ω))) -
        geniusInstrument M j ω * (M.β * M.D ω) := by
    ext ω; ring
  have hrhs_int : Integrable (fun ω ↦ geniusInstrument M j ω *
      (M.β * M.D ω + M.gY (M.Z ω) + M.ξY (M.U ω))) M.μ :=
    hH_lp.integrable_mul (((hD_lp.const_mul M.β).add M.memLp_gY).add M.memLp_ξY)
  have hcongr_Y : (fun ω ↦ geniusInstrument M j ω *
      condExpGiven (fun ω' ↦ (M.D ω', M.Z ω', M.U ω')) M.Y M.μ ω) =ᵐ[M.μ]
      fun ω ↦ geniusInstrument M j ω * (M.β * M.D ω + M.gY (M.Z ω) + M.ξY (M.U ω)) := by
    filter_upwards [M.condExp_Y_ae] with ω hω
    rw [hω]
  rw [hsplit_lhs, integral_sub hHY_int hHD_int, hHY_eq, integral_congr_ae hcongr_Y,
    ← integral_sub hrhs_int hHD_int, ← hsplit_rhs]

/-- **GENIUS Moment Step 2 (orthogonality to `gY(Z)`)**:
`𝔼[H_j * (gY(Z) + ξ_y(U))] = 𝔼[H_j * ξ_y(U)]`. -/
theorem integral_geniusInstrument_mul_add_eq_mul_ξY {Ω ι υ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace υ] [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    ∫ ω, geniusInstrument M j ω * (M.gY (M.Z ω) + M.ξY (M.U ω)) ∂M.μ =
      ∫ ω, geniusInstrument M j ω * M.ξY (M.U ω) ∂M.μ := by
  have hmZ : (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z ≤ ‹MeasurableSpace Ω› :=
    M.measurable_Z.comap_le
  have hH_lp := memLp_geniusInstrument_two M j
  have hHgY_int : Integrable (fun ω ↦ geniusInstrument M j ω * M.gY (M.Z ω)) M.μ :=
    hH_lp.integrable_mul M.memLp_gY
  have hHξ_int : Integrable (fun ω ↦ geniusInstrument M j ω * M.ξY (M.U ω)) M.μ :=
    hH_lp.integrable_mul M.memLp_ξY
  have hortho : ∫ ω, geniusInstrument M j ω * M.gY (M.Z ω) ∂M.μ = 0 := by
    let f : Ω → ℝ := fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * M.gY (M.Z ω)
    have hf_sm : StronglyMeasurable[(inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] f :=
      (stronglyMeasurable_Z_comp M j).mul
        (M.measurable_gY.comp (comap_measurable M.Z)).stronglyMeasurable
    have hf_lp : MemLp f (4 / 3 : ℝ≥0∞) M.μ := by
      have : ENNReal.HolderTriple (4 : ℝ≥0∞) 2 (4 / 3 : ℝ≥0∞) := holderTriple_four_two_fourThree
      exact (memLp_centered_Z_four M j).mul (r := (4 / 3 : ℝ≥0∞)) M.memLp_gY
    have hf_prod_int : Integrable (fun ω ↦ f ω * (M.D ω - condExpGiven M.Z M.D M.μ ω)) M.μ := by
      have : ENNReal.HolderTriple (4 / 3 : ℝ≥0∞) 4 1 := holderTriple_fourThree_four_one
      rw [← memLp_one_iff_integrable]
      exact hf_lp.mul (r := 1) (memLp_residual_D_four M)
    have hD_res_int : Integrable (fun ω ↦ M.D ω - condExpGiven M.Z M.D M.μ ω) M.μ :=
      (memLp_residual_D_two M).integrable one_le_two
    have hCE_prod : condExpGiven M.Z
        (fun ω ↦ f ω * (M.D ω - condExpGiven M.Z M.D M.μ ω)) M.μ =ᵐ[M.μ]
        fun ω ↦ f ω * condExpGiven M.Z (fun ω' ↦ M.D ω' - condExpGiven M.Z M.D M.μ ω') M.μ ω := by
      simp_rw [condExpGiven_def]
      let g : Ω → ℝ := fun ω ↦
        M.D ω - M.μ[M.D | (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] ω
      have hfg : (fun ω ↦
          f ω * (M.D ω - M.μ[M.D | (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] ω)) =
          f * g := rfl
      have hfg_int : Integrable (f * g) M.μ := by
        simpa only [← hfg, ← condExpGiven_def] using hf_prod_int
      have hg_int : Integrable g M.μ := by
        simpa only [g, ← condExpGiven_def] using hD_res_int
      have hpull := condExp_mul_of_stronglyMeasurable_left hf_sm hfg_int hg_int
      rw [hfg]
      exact hpull
    have hCE_res_zero : condExpGiven M.Z
        (fun ω' ↦ M.D ω' - condExpGiven M.Z M.D M.μ ω') M.μ =ᵐ[M.μ] 0 := by
      rw [condExpGiven_def, condExpGiven_def]
      have hD_int : Integrable M.D M.μ :=
        (M.memLp_D.mono_exponent (by norm_num)).integrable one_le_two
      have hidem : (M.μ[M.μ[M.D | (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] |
          (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z]) =
          M.μ[M.D | (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] :=
        condExp_of_stronglyMeasurable hmZ stronglyMeasurable_condExp integrable_condExp
      filter_upwards [condExp_sub hD_int integrable_condExp
          ((inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z)] with ω hω
      simp only [Pi.sub_apply, Pi.zero_apply] at hω ⊢
      change M.μ[M.D - M.μ[M.D | (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] |
        (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] ω = 0
      rw [hω, hidem, sub_self]
    have hCE_zero : condExpGiven M.Z
        (fun ω ↦ f ω * (M.D ω - condExpGiven M.Z M.D M.μ ω)) M.μ =ᵐ[M.μ] 0 := by
      filter_upwards [hCE_prod, hCE_res_zero] with ω h1 h2
      simp only [Pi.zero_apply] at h2 ⊢
      rw [h1, h2, mul_zero]
    have hrew : (fun ω ↦ geniusInstrument M j ω * M.gY (M.Z ω)) =
        fun ω ↦ f ω * (M.D ω - condExpGiven M.Z M.D M.μ ω) := by
      ext ω; simp only [f, geniusInstrument_apply]; ring
    rw [hrew, ← integral_condExp (m := (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z) hmZ]
    have hCE_zero' : M.μ[fun ω ↦ f ω * (M.D ω - condExpGiven M.Z M.D M.μ ω) |
        (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] =ᵐ[M.μ] fun _ ↦ 0 := by
      rw [condExpGiven_def] at hCE_zero
      exact hCE_zero
    exact (integral_congr_ae hCE_zero').trans (integral_zero _ _)
  have hadd : (fun ω ↦ geniusInstrument M j ω * (M.gY (M.Z ω) + M.ξY (M.U ω))) =
      fun ω ↦ geniusInstrument M j ω * M.gY (M.Z ω) +
        geniusInstrument M j ω * M.ξY (M.U ω) := by
    ext ω; ring
  rw [hadd, integral_add hHgY_int hHξ_int, hortho, zero_add]

/-- **GENIUS Moment Step 3 (exposure tower property and `Z ⊥ U` factorization)**:
`𝔼[H_j * ξ_y(U)] = 𝔼[Z_j - 𝔼[Z_j]] * 𝔼[(ξ_d(U) - 𝔼[ξ_d(U)]) * ξ_y(U)]`. -/
theorem integral_geniusInstrument_mul_ξY_eq_factorized {Ω ι υ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace υ] [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    ∫ ω, geniusInstrument M j ω * M.ξY (M.U ω) ∂M.μ =
      (∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) ∂M.μ) *
        ∫ ω, (M.ξD (M.U ω) - ∫ ω', M.ξD (M.U ω') ∂M.μ) * M.ξY (M.U ω) ∂M.μ := by
  have hmZU : (inferInstance : MeasurableSpace ((ι → ℝ) × υ)).comap (fun ω ↦ (M.Z ω, M.U ω)) ≤
      ‹MeasurableSpace Ω› := (measurable_prod_ZU M).comap_le
  have hfinZU : IsFiniteMeasure (M.μ.trim hmZU) := isFiniteMeasure_trim hmZU
  have hZ_lp := memLp_centered_Z_two M j
  have hH_lp := memLp_geniusInstrument_two M j
  have hξD_c_lp : MemLp (fun ω ↦ M.ξD (M.U ω) - ∫ ω', M.ξD (M.U ω') ∂M.μ) 2 M.μ :=
    M.memLp_ξD.sub (memLp_const _)
  have hstep_ae : (fun ω ↦ geniusInstrument M j ω * M.ξY (M.U ω)) =ᵐ[M.μ]
      fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * M.ξY (M.U ω) *
        (M.D ω - (M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ)) := by
    filter_upwards [condExpGiven_exposure_ae M] with ω hω
    simp only [geniusInstrument_apply]
    rw [hω]
    ring
  have hstep_eq : ∫ ω, geniusInstrument M j ω * M.ξY (M.U ω) ∂M.μ =
      ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * M.ξY (M.U ω) *
        (M.D ω - (M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ)) ∂M.μ :=
    integral_congr_ae hstep_ae
  have hZξY_sm : StronglyMeasurable[(inferInstance : MeasurableSpace ((ι → ℝ) × υ)).comap
        (fun ω ↦ (M.Z ω, M.U ω))]
      (fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * M.ξY (M.U ω)) := by
    have hm : Measurable (fun p : (ι → ℝ) × υ ↦
        (p.1 j - ∫ ω', M.Z ω' j ∂M.μ) * M.ξY p.2) :=
      (((measurable_pi_apply j).comp measurable_fst).sub_const _).mul
        (M.measurable_ξY.comp measurable_snd)
    exact (hm.comp (comap_measurable (fun ω ↦ (M.Z ω, M.U ω)))).stronglyMeasurable
  have hD_tail_lp : MemLp (fun ω ↦ M.D ω - (M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ)) 2 M.μ :=
    (M.memLp_D.mono_exponent (by norm_num)).sub (M.memLp_gD.add (memLp_const _))
  have hprod_int : Integrable (fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * M.ξY (M.U ω) *
      (M.D ω - (M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ))) M.μ := by
    refine (hH_lp.integrable_mul M.memLp_ξY).congr ?_
    filter_upwards [hstep_ae] with ω hω
    exact hω
  have htail_int : Integrable
      (fun ω ↦ M.D ω - (M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ)) M.μ :=
    hD_tail_lp.integrable one_le_two
  have hCE_pull : condExpGiven (fun ω ↦ (M.Z ω, M.U ω))
      (fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * M.ξY (M.U ω) *
        (M.D ω - (M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ))) M.μ =ᵐ[M.μ]
      fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * M.ξY (M.U ω) *
        condExpGiven (fun ω' ↦ (M.Z ω', M.U ω'))
          (fun ω' ↦ M.D ω' - (M.gD (M.Z ω') + ∫ ω'', M.ξD (M.U ω'') ∂M.μ)) M.μ ω := by
    rw [condExpGiven_def, condExpGiven_def]
    exact condExp_mul_of_stronglyMeasurable_left hZξY_sm hprod_int htail_int
  have hCE_tail : condExpGiven (fun ω ↦ (M.Z ω, M.U ω))
      (fun ω' ↦ M.D ω' - (M.gD (M.Z ω') + ∫ ω'', M.ξD (M.U ω'') ∂M.μ)) M.μ =ᵐ[M.μ]
      fun ω ↦ M.ξD (M.U ω) - ∫ ω', M.ξD (M.U ω') ∂M.μ := by
    have hsm_shift : StronglyMeasurable[(inferInstance : MeasurableSpace ((ι → ℝ) × υ)).comap
          (fun ω ↦ (M.Z ω, M.U ω))]
        (fun ω ↦ M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ) := by
      have hm : Measurable (fun p : (ι → ℝ) × υ ↦
          M.gD p.1 + ∫ ω', M.ξD (M.U ω') ∂M.μ) :=
        (M.measurable_gD.comp measurable_fst).add_const _
      exact (hm.comp (comap_measurable (fun ω ↦ (M.Z ω, M.U ω)))).stronglyMeasurable
    have hshift_int : Integrable (fun ω ↦ M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ) M.μ :=
      (M.memLp_gD.add (memLp_const _)).integrable one_le_two
    have hshift_eq := condExp_of_stronglyMeasurable hmZU hsm_shift hshift_int
    have hD_int : Integrable M.D M.μ :=
      (M.memLp_D.mono_exponent (by norm_num)).integrable one_le_two
    let shift : Ω → ℝ := fun ω ↦ M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ
    have hD_ae := M.condExp_D_ae
    rw [condExpGiven_def] at hD_ae ⊢
    filter_upwards [condExp_sub hD_int hshift_int
        ((inferInstance : MeasurableSpace ((ι → ℝ) × υ)).comap (fun ω ↦ (M.Z ω, M.U ω))),
      hD_ae] with ω hsub hD
    simp only [Pi.sub_apply] at hsub ⊢
    change M.μ[M.D - shift | (inferInstance : MeasurableSpace ((ι → ℝ) × υ)).comap
      (fun ω ↦ (M.Z ω, M.U ω))] ω = M.ξD (M.U ω) - ∫ ω', M.ξD (M.U ω') ∂M.μ
    rw [hsub, hshift_eq, hD]
    ring
  have hZU_eq : ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * M.ξY (M.U ω) *
      (M.D ω - (M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ)) ∂M.μ =
      ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
        ((M.ξD (M.U ω) - ∫ ω', M.ξD (M.U ω') ∂M.μ) * M.ξY (M.U ω)) ∂M.μ := by
    calc
      ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * M.ξY (M.U ω) *
          (M.D ω - (M.gD (M.Z ω) + ∫ ω', M.ξD (M.U ω') ∂M.μ)) ∂M.μ
          = ∫ ω, condExpGiven (fun ω ↦ (M.Z ω, M.U ω))
              (fun ω' ↦ (M.Z ω' j - ∫ ω'', M.Z ω'' j ∂M.μ) * M.ξY (M.U ω') *
                (M.D ω' - (M.gD (M.Z ω') + ∫ ω'', M.ξD (M.U ω'') ∂M.μ))) M.μ ω ∂M.μ := by
            rw [condExpGiven_def]
            exact (integral_condExp hmZU).symm
      _ = ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
            ((M.ξD (M.U ω) - ∫ ω', M.ξD (M.U ω') ∂M.μ) * M.ξY (M.U ω)) ∂M.μ := by
          refine integral_congr_ae ?_
          filter_upwards [hCE_pull, hCE_tail] with ω h1 h2
          rw [h1, h2]
          ring
  have hindep_comp : (fun ω ↦ M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) ⟂ᵢ[M.μ]
      fun ω ↦ (M.ξD (M.U ω) - ∫ ω', M.ξD (M.U ω') ∂M.μ) * M.ξY (M.U ω) := by
    have hφ : Measurable (fun z : ι → ℝ ↦ z j - ∫ ω', M.Z ω' j ∂M.μ) :=
      (measurable_pi_apply j).sub_const _
    have hψ : Measurable (fun u : υ ↦ (M.ξD u - ∫ ω', M.ξD (M.U ω') ∂M.μ) * M.ξY u) :=
      ((M.measurable_ξD.sub_const _).mul M.measurable_ξY)
    exact M.indep_Z_U.comp hφ hψ
  have hfactor : ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
      ((M.ξD (M.U ω) - ∫ ω', M.ξD (M.U ω') ∂M.μ) * M.ξY (M.U ω)) ∂M.μ =
      (∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) ∂M.μ) *
        ∫ ω, (M.ξD (M.U ω) - ∫ ω', M.ξD (M.U ω') ∂M.μ) * M.ξY (M.U ω) ∂M.μ :=
    hindep_comp.integral_fun_mul_eq_mul_integral
      (hZ_lp.aestronglyMeasurable) ((hξD_c_lp.integrable_mul M.memLp_ξY).aestronglyMeasurable)
  exact hstep_eq.trans (hZU_eq.trans hfactor)

/-- **GENIUS Moment Identity** (Equation (20)):
`𝔼[(Z_j - 𝔼[Z_j]) (D - 𝔼[D | Z]) (Y - β D)] = 0` for every instrument `j`. -/
theorem genius_estimating_equation {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    ∫ ω, geniusInstrument M j ω * (M.Y ω - M.β * M.D ω) ∂M.μ = 0 := by
  rw [integral_geniusInstrument_mul_sub_eq_add, integral_geniusInstrument_mul_add_eq_mul_ξY,
    integral_geniusInstrument_mul_ξY_eq_factorized]
  have hmean_zero : ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) ∂M.μ = 0 := by
    have hZ_int : Integrable (fun ω ↦ M.Z ω j) M.μ :=
      ((M.memLp_Z j).mono_exponent (by norm_num)).integrable one_le_two
    rw [integral_sub hZ_int (integrable_const _), integral_const, probReal_univ, one_smul,
      sub_self]
  rw [hmean_zero, zero_mul]

/-- The GENIUS interaction instrument `H_j = (Z_j - 𝔼[Z_j]) (D - 𝔼[D | Z])` has mean zero. -/
theorem integral_geniusInstrument_eq_zero {Ω ι υ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace υ] [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    ∫ ω, geniusInstrument M j ω ∂M.μ = 0 := by
  have hmZ : (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z ≤ ‹MeasurableSpace Ω› :=
    M.measurable_Z.comap_le
  have hZ_sm := stronglyMeasurable_Z_comp M j
  have hH_int := integrable_geniusInstrument M j
  have hD_res_int : Integrable (fun ω ↦ M.D ω - condExpGiven M.Z M.D M.μ ω) M.μ :=
    (memLp_residual_D_two M).integrable one_le_two
  have hCE_mul : condExpGiven M.Z (geniusInstrument M j) M.μ =ᵐ[M.μ]
      fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
        condExpGiven M.Z (fun ω' ↦ M.D ω' - condExpGiven M.Z M.D M.μ ω') M.μ ω := by
    have hfun : geniusInstrument M j =
        (fun ω ↦ M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
          (fun ω ↦ M.D ω - condExpGiven M.Z M.D M.μ ω) := by
      ext ω; simp [geniusInstrument_apply]
    rw [condExpGiven_def, condExpGiven_def, hfun]
    have hint : Integrable ((fun ω ↦ M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
        fun ω ↦ M.D ω - condExpGiven M.Z M.D M.μ ω) M.μ := by
      simpa only [← hfun] using hH_int
    exact condExp_mul_of_stronglyMeasurable_left hZ_sm hint hD_res_int
  have hCE_res_zero : condExpGiven M.Z
      (fun ω' ↦ M.D ω' - condExpGiven M.Z M.D M.μ ω') M.μ =ᵐ[M.μ] 0 := by
    rw [condExpGiven_def, condExpGiven_def]
    have hD_int : Integrable M.D M.μ :=
      (M.memLp_D.mono_exponent (by norm_num)).integrable one_le_two
    have hidem : (M.μ[M.μ[M.D | (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] |
        (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z]) =
        M.μ[M.D | (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] :=
      condExp_of_stronglyMeasurable hmZ stronglyMeasurable_condExp integrable_condExp
    filter_upwards [condExp_sub hD_int integrable_condExp
        ((inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z)] with ω hω
    simp only [Pi.sub_apply, Pi.zero_apply] at hω ⊢
    change M.μ[M.D - M.μ[M.D | (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] |
      (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] ω = 0
    rw [hω, hidem, sub_self]
  rw [← integral_condExp (m := (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z) hmZ]
  refine (integral_congr_ae ?_).trans (integral_zero _ _)
  filter_upwards [hCE_mul, hCE_res_zero] with ω h1 h2
  simp only [condExpGiven_def, Pi.zero_apply] at h1 h2 ⊢
  rw [h1, h2, mul_zero]

/-- **GENIUS Relevance Covariance Identity**:
`cov[H_j, D] = 𝔼[H_j * D] = 𝔼[(Z_j - 𝔼[Z_j]) * Var(D | Z)]` and equals
`cov[Z_j, Var(D | Z)]`. -/
theorem covariance_geniusInstrument_exposure {Ω ι υ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace υ] [Fintype ι] (M : GeniusModel Ω ι υ) (j : ι) :
    cov[geniusInstrument M j, M.D; M.μ] =
        ∫ ω, geniusInstrument M j ω * M.D ω ∂M.μ ∧
      ∫ ω, geniusInstrument M j ω * M.D ω ∂M.μ =
        ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condVarGiven M.Z M.D M.μ ω ∂M.μ ∧
      ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condVarGiven M.Z M.D M.μ ω ∂M.μ =
        cov[fun ω ↦ M.Z ω j, condVarGiven M.Z M.D M.μ; M.μ] := by
  have hmZ : (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z ≤ ‹MeasurableSpace Ω› :=
    M.measurable_Z.comap_le
  have hH_lp := memLp_geniusInstrument_two M j
  have hD_lp : MemLp M.D 2 M.μ := M.memLp_D.mono_exponent (by norm_num)
  have hZ_lp := memLp_centered_Z_two M j
  have hZ_four := memLp_centered_Z_four M j
  have hDres_four := memLp_residual_D_four M
  have hDres_two := memLp_residual_D_two M
  have hcov : cov[geniusInstrument M j, M.D; M.μ] = ∫ ω, geniusInstrument M j ω * M.D ω ∂M.μ := by
    rw [covariance_eq_sub hH_lp hD_lp]
    change (∫ ω, geniusInstrument M j ω * M.D ω ∂M.μ) -
        (∫ ω, geniusInstrument M j ω ∂M.μ) * (∫ ω, M.D ω ∂M.μ) =
      ∫ ω, geniusInstrument M j ω * M.D ω ∂M.μ
    rw [integral_geniusInstrument_eq_zero, zero_mul, sub_zero]
  have hD_split : (fun ω ↦ geniusInstrument M j ω * M.D ω) =
      fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * (M.D ω - condExpGiven M.Z M.D M.μ ω) ^ 2 +
        (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condExpGiven M.Z M.D M.μ ω *
          (M.D ω - condExpGiven M.Z M.D M.μ ω) := by
    ext ω; simp only [geniusInstrument_apply]; ring
  have hsq_lp : MemLp (fun ω ↦ (M.D ω - condExpGiven M.Z M.D M.μ ω) ^ 2) 2 M.μ := by
    have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := holderTriple_four_four_two
    exact (hDres_four.mul (r := 2) hDres_four).ae_eq (EventuallyEq.of_eq (by ext ω; simp [sq]))
  have hterm1_int : Integrable (fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
      (M.D ω - condExpGiven M.Z M.D M.μ ω) ^ 2) M.μ :=
    hZ_lp.integrable_mul hsq_lp
  have hCE_D_four : MemLp (condExpGiven M.Z M.D M.μ) 4 M.μ := by
    rw [condExpGiven_def]
    exact M.memLp_D.condExp (by norm_num)
  have hZCE_lp : MemLp (fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
      condExpGiven M.Z M.D M.μ ω) 2 M.μ := by
    have : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := holderTriple_four_four_two
    exact (hZ_four.mul (r := 2) hCE_D_four).ae_eq (EventuallyEq.of_eq (by ext ω; simp))
  have hterm2_int : Integrable (fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
      condExpGiven M.Z M.D M.μ ω * (M.D ω - condExpGiven M.Z M.D M.μ ω)) M.μ :=
    hZCE_lp.integrable_mul hDres_two
  have hterm2_zero : ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
      condExpGiven M.Z M.D M.μ ω * (M.D ω - condExpGiven M.Z M.D M.μ ω) ∂M.μ = 0 := by
    have hsm : StronglyMeasurable[(inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z]
        (fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condExpGiven M.Z M.D M.μ ω) := by
      rw [condExpGiven_def]
      exact (stronglyMeasurable_Z_comp M j).mul stronglyMeasurable_condExp
    simpa only [condExpGiven_def] using
      integral_mul_sub_condExp_eq_zero hmZ hD_lp hZCE_lp hsm.aestronglyMeasurable
  have hterm1_eq : ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
      (M.D ω - condExpGiven M.Z M.D M.μ ω) ^ 2 ∂M.μ =
      ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condVarGiven M.Z M.D M.μ ω ∂M.μ := by
    let cZ : Ω → ℝ := fun ω ↦ M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ
    let rsq : Ω → ℝ := fun ω ↦ (M.D ω - condExpGiven M.Z M.D M.μ ω) ^ 2
    have hprod_eq : (fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
          (M.D ω - condExpGiven M.Z M.D M.μ ω) ^ 2) = cZ * rsq := rfl
    have hCE_mul : M.μ[(fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
          (M.D ω - condExpGiven M.Z M.D M.μ ω) ^ 2) |
          (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] =ᵐ[M.μ]
        fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condVarGiven M.Z M.D M.μ ω := by
      have hpull := condExp_mul_of_stronglyMeasurable_left (stronglyMeasurable_Z_comp M j)
        (show Integrable (cZ * rsq) M.μ from hterm1_int)
        (hsq_lp.integrable one_le_two)
      have hvar_eq : M.μ[rsq | (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] =
          condVarGiven M.Z M.D M.μ := by
        rw [condVarGiven_def, condVar]
        congr 1
        ext ω
        simp [rsq, condExpGiven_def]
      rw [hprod_eq]
      filter_upwards [hpull] with ω hω
      simpa only [Pi.mul_apply, hvar_eq] using hω
    calc
      ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
          (M.D ω - condExpGiven M.Z M.D M.μ ω) ^ 2 ∂M.μ
          = ∫ ω, M.μ[(fun ω' ↦ (M.Z ω' j - ∫ ω'', M.Z ω'' j ∂M.μ) *
              (M.D ω' - condExpGiven M.Z M.D M.μ ω') ^ 2) |
              (inferInstance : MeasurableSpace (ι → ℝ)).comap M.Z] ω ∂M.μ :=
            (integral_condExp hmZ).symm
      _ = ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condVarGiven M.Z M.D M.μ ω ∂M.μ :=
          integral_congr_ae hCE_mul
  have hcov_var : ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condVarGiven M.Z M.D M.μ ω ∂M.μ =
      cov[fun ω ↦ M.Z ω j, condVarGiven M.Z M.D M.μ; M.μ] := by
    have hVar_lp : MemLp (condVarGiven M.Z M.D M.μ) 2 M.μ := by
      rw [condVarGiven_def, condVar]
      exact (hsq_lp.ae_eq (EventuallyEq.of_eq (by ext ω; simp [condExpGiven_def]))).condExp
        one_le_two
    have hZ_j_lp : MemLp (fun ω ↦ M.Z ω j) 2 M.μ := (M.memLp_Z j).mono_exponent (by norm_num)
    rw [covariance_eq_sub hZ_j_lp hVar_lp]
    have hsub : (fun ω ↦ (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condVarGiven M.Z M.D M.μ ω) =
        fun ω ↦ M.Z ω j * condVarGiven M.Z M.D M.μ ω -
          (∫ ω', M.Z ω' j ∂M.μ) * condVarGiven M.Z M.D M.μ ω := by
      ext ω; ring
    have h1_int : Integrable (fun ω ↦ M.Z ω j * condVarGiven M.Z M.D M.μ ω) M.μ :=
      hZ_j_lp.integrable_mul hVar_lp
    have h2_int : Integrable (fun ω ↦ (∫ ω', M.Z ω' j ∂M.μ) * condVarGiven M.Z M.D M.μ ω) M.μ :=
      (hVar_lp.integrable one_le_two).const_mul _
    rw [hsub, integral_sub h1_int h2_int, integral_const_mul]
    rfl
  refine ⟨hcov, ?_, hcov_var⟩
  calc
    ∫ ω, geniusInstrument M j ω * M.D ω ∂M.μ
        = ∫ ω, ((M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * (M.D ω - condExpGiven M.Z M.D M.μ ω) ^ 2 +
            (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condExpGiven M.Z M.D M.μ ω *
              (M.D ω - condExpGiven M.Z M.D M.μ ω)) ∂M.μ := by
          rw [hD_split]
    _ = (∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) *
            (M.D ω - condExpGiven M.Z M.D M.μ ω) ^ 2 ∂M.μ) +
          ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condExpGiven M.Z M.D M.μ ω *
            (M.D ω - condExpGiven M.Z M.D M.μ ω) ∂M.μ :=
          integral_add hterm1_int hterm2_int
    _ = ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condVarGiven M.Z M.D M.μ ω ∂M.μ := by
          rw [hterm2_zero, add_zero, hterm1_eq]

/-- **GENIUS Unique Identification**: if exposure heteroskedasticity correlates with some
instrument coordinate `j` (`𝔼[(Z_j - 𝔼[Z_j]) Var(D | Z)] ≠ 0`), then `M.β` is the unique real
parameter `b` solving `𝔼[H_k (Y - b D)] = 0` for all `k` — even when all instruments have
non-zero direct effects on `Y`. -/
theorem genius_unique_identification {Ω ι υ : Type*} [MeasurableSpace Ω] [MeasurableSpace υ]
    [Fintype ι] (M : GeniusModel Ω ι υ)
    (hhet : ∃ j : ι,
      ∫ ω, (M.Z ω j - ∫ ω', M.Z ω' j ∂M.μ) * condVarGiven M.Z M.D M.μ ω ∂M.μ ≠ 0) :
    ∀ b : ℝ, (∀ k : ι, ∫ ω, geniusInstrument M k ω * (M.Y ω - b * M.D ω) ∂M.μ = 0) ↔
      b = M.β := by
  intro b
  constructor
  · intro hb
    rcases hhet with ⟨j, hj⟩
    have htrue := genius_estimating_equation M j
    have hcand := hb j
    have hH_lp := memLp_geniusInstrument_two M j
    have hD_lp : MemLp M.D 2 M.μ := M.memLp_D.mono_exponent (by norm_num)
    have hHY : Integrable (fun ω ↦ geniusInstrument M j ω * M.Y ω) M.μ :=
      hH_lp.integrable_mul M.memLp_Y
    have hHD : Integrable (fun ω ↦ geniusInstrument M j ω * M.D ω) M.μ :=
      hH_lp.integrable_mul hD_lp
    have hdiff : ∫ ω, geniusInstrument M j ω * (M.Y ω - b * M.D ω) ∂M.μ -
        ∫ ω, geniusInstrument M j ω * (M.Y ω - M.β * M.D ω) ∂M.μ =
        (M.β - b) * ∫ ω, geniusInstrument M j ω * M.D ω ∂M.μ := by
      have h1 : (fun ω ↦ geniusInstrument M j ω * (M.Y ω - b * M.D ω)) =
          fun ω ↦ geniusInstrument M j ω * M.Y ω - b * (geniusInstrument M j ω * M.D ω) := by
        ext ω; ring
      have h2 : (fun ω ↦ geniusInstrument M j ω * (M.Y ω - M.β * M.D ω)) =
          fun ω ↦ geniusInstrument M j ω * M.Y ω - M.β * (geniusInstrument M j ω * M.D ω) := by
        ext ω; ring
      rw [h1, h2, integral_sub hHY (hHD.const_mul b), integral_sub hHY (hHD.const_mul M.β),
        integral_const_mul, integral_const_mul]
      ring
    have hHD_ne : ∫ ω, geniusInstrument M j ω * M.D ω ∂M.μ ≠ 0 := by
      rw [(covariance_geniusInstrument_exposure M j).2.1]
      exact hj
    have hprod0 : (M.β - b) * ∫ ω, geniusInstrument M j ω * M.D ω ∂M.μ = 0 := by
      rw [← hdiff, hcand, htrue, sub_zero]
    rcases mul_eq_zero.mp hprod0 with hsub0 | h0
    · linarith
    · exact absurd h0 hHD_ne
  · rintro rfl k
    exact genius_estimating_equation M k

end GeniusProofChain

section GeniusSampleEstimator

/-- Finite-sample GENIUS quadratic objective (Section 4, lines 560–561):
`∑ i, ∑ k, ((Z_{i,k} - Z̄_k)(D_i - D̂_i)(Y_i - b D_i)) ^ 2`. -/
noncomputable def geniusSampleObjective {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (D Y Dhat : Fin n → ℝ) (b : ℝ) : ℝ :=
  ∑ i : Fin n, ∑ k : Fin p,
    ((Z i k - (∑ i' : Fin n, Z i' k) / n) * (D i - Dhat i) * (Y i - b * D i)) ^ 2

theorem geniusSampleObjective_def {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (D Y Dhat : Fin n → ℝ) (b : ℝ) :
    geniusSampleObjective Z D Y Dhat b =
      ∑ i : Fin n, ∑ k : Fin p,
        ((Z i k - (∑ i' : Fin n, Z i' k) / n) * (D i - Dhat i) * (Y i - b * D i)) ^ 2 := by
  rfl

/-- Closed-form minimizer of the sample GENIUS quadratic objective. -/
noncomputable def geniusSampleEstimator {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (D Y Dhat : Fin n → ℝ) : ℝ :=
  let H : Fin n → Fin p → ℝ := fun i k ↦
    (Z i k - (∑ i' : Fin n, Z i' k) / n) * (D i - Dhat i)
  (∑ i : Fin n, ∑ k : Fin p, H i k ^ 2 * D i * Y i) /
    (∑ i : Fin n, ∑ k : Fin p, (H i k * D i) ^ 2)

theorem geniusSampleEstimator_def {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (D Y Dhat : Fin n → ℝ) :
    geniusSampleEstimator Z D Y Dhat =
      (∑ i : Fin n, ∑ k : Fin p,
        ((Z i k - (∑ i' : Fin n, Z i' k) / n) * (D i - Dhat i)) ^ 2 * D i * Y i) /
        (∑ i : Fin n, ∑ k : Fin p,
          ((Z i k - (∑ i' : Fin n, Z i' k) / n) * (D i - Dhat i) * D i) ^ 2) := by
  rfl

/-- Global quadratic optimality of `geniusSampleEstimator` for `geniusSampleObjective`. -/
theorem isMinOn_geniusSampleObjective {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (D Y Dhat : Fin n → ℝ)
    (hden : ∑ i : Fin n, ∑ k : Fin p,
      ((Z i k - (∑ i' : Fin n, Z i' k) / n) * (D i - Dhat i) * D i) ^ 2 ≠ 0) :
    IsMinOn (geniusSampleObjective Z D Y Dhat) Set.univ
      (geniusSampleEstimator Z D Y Dhat) := by
  intro b _
  let H : Fin n → Fin p → ℝ := fun i k ↦
    (Z i k - (∑ i' : Fin n, Z i' k) / n) * (D i - Dhat i)
  let A : ℝ := ∑ i : Fin n, ∑ k : Fin p, (H i k * D i) ^ 2
  let B : ℝ := ∑ i : Fin n, ∑ k : Fin p, H i k ^ 2 * D i * Y i
  let bhat : ℝ := B / A
  have hA : A ≠ 0 := hden
  have hsum_exp : ∀ t : ℝ, geniusSampleObjective Z D Y Dhat t =
      (∑ i : Fin n, ∑ k : Fin p, (H i k * Y i) ^ 2) - 2 * t * B + t ^ 2 * A := by
    intro t
    have hterm : ∀ i : Fin n, ∀ k : Fin p,
        ((Z i k - (∑ i' : Fin n, Z i' k) / n) * (D i - Dhat i) * (Y i - t * D i)) ^ 2 =
          (H i k * Y i) ^ 2 - 2 * t * (H i k ^ 2 * D i * Y i) + t ^ 2 * (H i k * D i) ^ 2 := by
      intro i k; simp only [H]; ring
    rw [geniusSampleObjective_def]
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rfl
  have hquad : ∀ t : ℝ, geniusSampleObjective Z D Y Dhat t =
      geniusSampleObjective Z D Y Dhat bhat + A * (t - bhat) ^ 2 := by
    intro t
    rw [hsum_exp t, hsum_exp bhat]
    have hBA : B = bhat * A := by
      simp only [bhat]
      field_simp [hA]
    rw [hBA]
    ring
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  change geniusSampleObjective Z D Y Dhat bhat ≤ geniusSampleObjective Z D Y Dhat b
  rw [hquad b]
  linarith [mul_nonneg hA_nonneg (sq_nonneg (b - bhat))]

end GeniusSampleEstimator

section GeniusWitness

private def rademacher (b : Bool) : ℝ := if b then 1 else -1

/-- Uniform 8-atom product probability measure on `Bool × Bool × Bool`, representing independent
`(Z, U, W)` for the non-degenerate GENIUS witness. -/
noncomputable def geniusWitnessMeasure : Measure (Bool × Bool × Bool) :=
  (uniformOn (Set.univ : Set Bool)).prod
    ((uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set Bool)))

instance instIsProbabilityMeasureGeniusWitness :
    IsProbabilityMeasure geniusWitnessMeasure := by
  rw [geniusWitnessMeasure]
  infer_instance

private lemma integral_geniusWitness (f : Bool × Bool × Bool → ℝ) :
    ∫ ω, f ω ∂geniusWitnessMeasure =
      (∑ z : Bool, ∑ u : Bool, ∑ w : Bool, f (z, u, w)) / 8 := by
  rw [geniusWitnessMeasure, integral_prod _ Integrable.of_finite]
  simp_rw [integral_prod _ Integrable.of_finite]
  have hsum : ∀ g : Bool → ℝ,
      ∫ b : Bool, g b ∂(uniformOn (Set.univ : Set Bool)) = (g false + g true) / 2 := by
    intro g
    rw [integral_fintype Integrable.of_finite]
    simp only [Fintype.sum_bool, Measure.real_def, uniformOn_univ, Fintype.card_bool,
      Nat.cast_ofNat, Measure.count_singleton, ENNReal.toReal_div, ENNReal.toReal_one,
      ENNReal.toReal_ofNat, smul_eq_mul]
    ring
  simp_rw [hsum, Fintype.sum_bool]
  ring

private lemma geniusWitness_indep_Z_U :
    (fun ω : Bool × Bool × Bool ↦ (fun _ : Unit ↦ rademacher ω.1)) ⟂ᵢ[geniusWitnessMeasure]
      fun ω : Bool × Bool × Bool ↦ ω.2.1 := by
  have hfst : (fun ω : Bool × Bool × Bool ↦ rademacher ω.1) ⟂ᵢ[geniusWitnessMeasure]
      fun ω : Bool × Bool × Bool ↦ ω.2 := by
    rw [geniusWitnessMeasure]
    exact indepFun_prod (measurable_of_finite rademacher)
      (measurable_of_finite (id : Bool × Bool → _))
  exact hfst.comp (measurable_pi_iff.mpr fun _ ↦ measurable_id) measurable_fst

private lemma geniusWitness_condExp_D_ZU :
    condExpGiven (fun ω : Bool × Bool × Bool ↦ ((fun _ : Unit ↦ rademacher ω.1), ω.2.1))
      (fun ω : Bool × Bool × Bool ↦
        2 * rademacher ω.1 + rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2)
      geniusWitnessMeasure =ᵐ[geniusWitnessMeasure]
      fun ω : Bool × Bool × Bool ↦ 2 * rademacher ω.1 + rademacher ω.2.1 := by
  have hZU_m : Measurable
      (fun ω : Bool × Bool × Bool ↦ ((fun _ : Unit ↦ rademacher ω.1), ω.2.1)) :=
    measurable_of_finite _
  rw [condExpGiven_def]
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hZU_m.comap_le Integrable.of_finite
    (fun _ _ _ ↦ Integrable.of_finite) ?_ ?_
  · rintro s ⟨t, ht, rfl⟩ _
    have hs_m : MeasurableSet
        ((fun ω : Bool × Bool × Bool ↦ ((fun _ : Unit ↦ rademacher ω.1), ω.2.1)) ⁻¹' t) :=
      hZU_m ht
    rw [← integral_indicator hs_m, ← integral_indicator hs_m,
      integral_geniusWitness, integral_geniusWitness]
    refine congrArg (· / 8) ?_
    refine Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
    rw [Fintype.sum_bool, Fintype.sum_bool]
    by_cases hzu : ((fun _ : Unit ↦ rademacher z), u) ∈ t
    · have ht1 : (z, u, true) ∈
          (fun ω : Bool × Bool × Bool ↦ ((fun _ : Unit ↦ rademacher ω.1), ω.2.1)) ⁻¹' t := hzu
      have hf1 : (z, u, false) ∈
          (fun ω : Bool × Bool × Bool ↦ ((fun _ : Unit ↦ rademacher ω.1), ω.2.1)) ⁻¹' t := hzu
      rw [Set.indicator_of_mem ht1, Set.indicator_of_mem hf1,
        Set.indicator_of_mem ht1, Set.indicator_of_mem hf1]
      dsimp only
      norm_num [rademacher]
      ring
    · have ht1 : (z, u, true) ∉
          (fun ω : Bool × Bool × Bool ↦ ((fun _ : Unit ↦ rademacher ω.1), ω.2.1)) ⁻¹' t := hzu
      have hf1 : (z, u, false) ∉
          (fun ω : Bool × Bool × Bool ↦ ((fun _ : Unit ↦ rademacher ω.1), ω.2.1)) ⁻¹' t := hzu
      rw [Set.indicator_of_notMem ht1, Set.indicator_of_notMem hf1,
        Set.indicator_of_notMem ht1, Set.indicator_of_notMem hf1]
  · let φ : (Unit → ℝ) × Bool → ℝ := fun p ↦ 2 * p.1 () + rademacher p.2
    have hφ : Measurable φ :=
      ((measurable_pi_apply (X := fun _ : Unit ↦ ℝ) ()).comp measurable_fst |>.const_mul 2).add
        ((measurable_of_finite rademacher).comp measurable_snd)
    exact (hφ.comp (comap_measurable _)).stronglyMeasurable.aestronglyMeasurable

/-- Concrete eight-atom GENIUS witness on `Bool × Bool × Bool` with `Z = ±1`, `U = ±1`,
independent noise `W = ±1`, `D = 2 Z + U + (2 + Z) W`, and `Y = 3 D + 5 Z + 2 U`: all
instruments are invalid (`π = 5 ≠ 0`), `𝔼[D | Z, U] = 2 Z + U`, and `Var(D | Z) = 1 + (2 + Z)^2`
is strictly heteroskedastic. -/
noncomputable def geniusWitnessModel : GeniusModel (Bool × Bool × Bool) Unit Bool :=
  GeniusModel.ofLinear geniusWitnessMeasure
    (fun ω _ ↦ rademacher ω.1) (fun ω ↦ ω.2.1)
    (fun ω ↦ 2 * rademacher ω.1 + rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2)
    (fun ω ↦
      3 * (2 * rademacher ω.1 + rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2) +
        5 * rademacher ω.1 + 2 * rademacher ω.2.1)
    3 (fun _ ↦ 5) (fun _ ↦ 2) (fun u ↦ 2 * rademacher u) (fun u ↦ rademacher u)
    (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
    (measurable_of_finite _) (measurable_of_finite _) (measurable_of_finite _)
    (fun _ ↦ MemLp.of_discrete) MemLp.of_discrete MemLp.of_discrete MemLp.of_discrete
    MemLp.of_discrete geniusWitness_indep_Z_U
    (by
      have hmDZU : Measurable (fun ω : Bool × Bool × Bool ↦
          (2 * rademacher ω.1 + rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2,
            (fun _ : Unit ↦ rademacher ω.1), ω.2.1)) :=
        measurable_of_finite _
      let φ : ℝ × (Unit → ℝ) × Bool → ℝ := fun p ↦
        3 * p.1 + p.2.1 () * 5 + 2 * rademacher p.2.2
      have hφ : Measurable φ := by
        have h1 : Measurable (fun p : ℝ × (Unit → ℝ) × Bool ↦ 3 * p.1) :=
          measurable_fst.const_mul 3
        have h2 : Measurable (fun p : ℝ × (Unit → ℝ) × Bool ↦ p.2.1 () * 5) :=
          ((measurable_pi_apply (X := fun _ : Unit ↦ ℝ) ()).comp
            (measurable_fst.comp measurable_snd)).mul_const 5
        have h3 : Measurable (fun p : ℝ × (Unit → ℝ) × Bool ↦ 2 * rademacher p.2.2) :=
          ((measurable_of_finite rademacher).comp
            (measurable_snd.comp measurable_snd)).const_mul 2
        exact (h1.add h2).add h3
      have hsm : StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × (Unit → ℝ) × Bool)).comap
            (fun ω : Bool × Bool × Bool ↦
              (2 * rademacher ω.1 + rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2,
                (fun _ : Unit ↦ rademacher ω.1), ω.2.1))]
          (fun ω : Bool × Bool × Bool ↦
            3 * (2 * rademacher ω.1 + rademacher ω.2.1 +
              (2 + rademacher ω.1) * rademacher ω.2.2) +
              (∑ _ : Unit, rademacher ω.1 * 5) + 2 * rademacher ω.2.1) := by
        have heq : (fun ω : Bool × Bool × Bool ↦
              3 * (2 * rademacher ω.1 + rademacher ω.2.1 +
                (2 + rademacher ω.1) * rademacher ω.2.2) +
                (∑ _ : Unit, rademacher ω.1 * 5) + 2 * rademacher ω.2.1) =
            φ ∘ (fun ω : Bool × Bool × Bool ↦
              (2 * rademacher ω.1 + rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2,
                (fun _ : Unit ↦ rademacher ω.1), ω.2.1)) := by
          ext ω; simp [φ]
        rw [heq]
        exact (hφ.comp (comap_measurable _)).stronglyMeasurable
      have hsum_eq : (fun ω : Bool × Bool × Bool ↦
            3 * (2 * rademacher ω.1 + rademacher ω.2.1 +
              (2 + rademacher ω.1) * rademacher ω.2.2) +
              (∑ _ : Unit, rademacher ω.1 * 5) + 2 * rademacher ω.2.1) =
          fun ω : Bool × Bool × Bool ↦
            3 * (2 * rademacher ω.1 + rademacher ω.2.1 +
              (2 + rademacher ω.1) * rademacher ω.2.2) +
              5 * rademacher ω.1 + 2 * rademacher ω.2.1 := by
        ext ω; simp [mul_comm]
      have hsm' : StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × (Unit → ℝ) × Bool)).comap
            (fun ω : Bool × Bool × Bool ↦
              (2 * rademacher ω.1 + rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2,
                (fun _ : Unit ↦ rademacher ω.1), ω.2.1))]
          (fun ω : Bool × Bool × Bool ↦
            3 * (2 * rademacher ω.1 + rademacher ω.2.1 +
              (2 + rademacher ω.1) * rademacher ω.2.2) +
              5 * rademacher ω.1 + 2 * rademacher ω.2.1) := by
        rw [← hsum_eq]; exact hsm
      rw [condExpGiven_def, hsum_eq]
      exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (μ := geniusWitnessMeasure)
        hmDZU.comap_le hsm' Integrable.of_finite))
    (by
      have heq : (fun ω : Bool × Bool × Bool ↦
            (∑ _ : Unit, rademacher ω.1 * 2) + rademacher ω.2.1) =
          fun ω : Bool × Bool × Bool ↦ 2 * rademacher ω.1 + rademacher ω.2.1 := by
        ext ω; simp [mul_comm]
      rw [heq]
      exact geniusWitness_condExp_D_ZU)

private lemma geniusWitness_condExp_D_Z :
    condExpGiven geniusWitnessModel.Z geniusWitnessModel.D geniusWitnessModel.μ =ᵐ[
      geniusWitnessModel.μ] fun ω ↦ 2 * rademacher ω.1 := by
  have hξ_zero : ∫ ω', geniusWitnessModel.ξD (geniusWitnessModel.U ω') ∂geniusWitnessModel.μ =
      0 := by
    change ∫ ω', rademacher ω'.2.1 ∂geniusWitnessMeasure = 0
    rw [integral_geniusWitness]
    simp [rademacher]
  filter_upwards [condExpGiven_exposure_ae geniusWitnessModel] with ω hω
  rw [hω, hξ_zero, add_zero]
  change (∑ _ : Unit, rademacher ω.1 * 2) = 2 * rademacher ω.1
  simp [mul_comm]

private lemma geniusWitness_condVar_D_Z :
    condVarGiven geniusWitnessModel.Z geniusWitnessModel.D geniusWitnessModel.μ =ᵐ[
      geniusWitnessModel.μ] fun ω ↦ 1 + (2 + rademacher ω.1) ^ 2 := by
  have hZ_m : Measurable geniusWitnessModel.Z := geniusWitnessModel.measurable_Z
  have hmZ : (inferInstance : MeasurableSpace (Unit → ℝ)).comap geniusWitnessModel.Z ≤
      (inferInstance : MeasurableSpace (Bool × Bool × Bool)) := hZ_m.comap_le
  have hfinZ : IsFiniteMeasure (geniusWitnessModel.μ.trim hmZ) := isFiniteMeasure_trim hmZ
  have hres_sq_ae : (fun ω ↦ (geniusWitnessModel.D ω -
      condExpGiven geniusWitnessModel.Z geniusWitnessModel.D geniusWitnessModel.μ ω) ^ 2) =ᵐ[
      geniusWitnessModel.μ] fun ω ↦ (rademacher ω.2.1 +
        (2 + rademacher ω.1) * rademacher ω.2.2) ^ 2 := by
    filter_upwards [geniusWitness_condExp_D_Z] with ω hω
    rw [hω]
    change (2 * rademacher ω.1 + rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2 -
      2 * rademacher ω.1) ^ 2 = (rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2) ^ 2
    ring
  have hCE_congr : condVarGiven geniusWitnessModel.Z geniusWitnessModel.D geniusWitnessModel.μ =ᵐ[
      geniusWitnessModel.μ] condExpGiven geniusWitnessModel.Z
        (fun ω ↦ (rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2) ^ 2)
        geniusWitnessModel.μ := by
    rw [condVarGiven_def, condVar, condExpGiven_def]
    refine condExp_congr_ae ?_
    filter_upwards [hres_sq_ae] with ω hω
    simpa [condExpGiven_def] using hω
  have hCE_eval : condExpGiven geniusWitnessModel.Z
      (fun ω ↦ (rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2) ^ 2)
      geniusWitnessModel.μ =ᵐ[geniusWitnessModel.μ]
      fun ω ↦ 1 + (2 + rademacher ω.1) ^ 2 := by
    rw [condExpGiven_def]
    symm
    refine ae_eq_condExp_of_forall_setIntegral_eq hmZ Integrable.of_finite
      (fun _ _ _ ↦ Integrable.of_finite) ?_ ?_
    · rintro s ⟨t, ht, rfl⟩ _
      have hs_m : MeasurableSet (geniusWitnessModel.Z ⁻¹' t) := hZ_m ht
      change ∫ ω in geniusWitnessModel.Z ⁻¹' t, (1 + (2 + rademacher ω.1) ^ 2)
          ∂geniusWitnessMeasure =
        ∫ ω in geniusWitnessModel.Z ⁻¹' t,
          (rademacher ω.2.1 + (2 + rademacher ω.1) * rademacher ω.2.2) ^ 2
          ∂geniusWitnessMeasure
      rw [← integral_indicator hs_m, ← integral_indicator hs_m,
        integral_geniusWitness, integral_geniusWitness]
      refine congrArg (· / 8) ?_
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      simp_rw [Fintype.sum_bool]
      by_cases hz : geniusWitnessModel.Z (z, false, false) ∈ t
      · have hmem : ∀ u w : Bool, (z, u, w) ∈ geniusWitnessModel.Z ⁻¹' t := fun _ _ ↦ hz
        rw [Set.indicator_of_mem (hmem true true), Set.indicator_of_mem (hmem true false),
          Set.indicator_of_mem (hmem false true), Set.indicator_of_mem (hmem false false),
          Set.indicator_of_mem (hmem true true), Set.indicator_of_mem (hmem true false),
          Set.indicator_of_mem (hmem false true), Set.indicator_of_mem (hmem false false)]
        cases z <;> norm_num [rademacher]
      · have hnot : ∀ u w : Bool, (z, u, w) ∉ geniusWitnessModel.Z ⁻¹' t := fun _ _ ↦ hz
        rw [Set.indicator_of_notMem (hnot true true), Set.indicator_of_notMem (hnot true false),
          Set.indicator_of_notMem (hnot false true), Set.indicator_of_notMem (hnot false false),
          Set.indicator_of_notMem (hnot true true), Set.indicator_of_notMem (hnot true false),
          Set.indicator_of_notMem (hnot false true), Set.indicator_of_notMem (hnot false false)]
    · let φ : (Unit → ℝ) → ℝ := fun z ↦ 1 + (2 + z ()) ^ 2
      have hφ : Measurable φ :=
        measurable_const.add
          ((measurable_const.add (measurable_pi_apply (X := fun _ : Unit ↦ ℝ) ())).pow_const 2)
      exact (hφ.comp (comap_measurable geniusWitnessModel.Z)).stronglyMeasurable
        |>.aestronglyMeasurable
  exact hCE_congr.trans hCE_eval

/-- The concrete witness satisfies the GENIUS heteroskedasticity condition
`𝔼[(Z - 𝔼[Z]) Var(D | Z)] = 4 ≠ 0` while `π () = 5 ≠ 0`. -/
theorem geniusWitness_condVar_heteroskedastic :
    ∫ ω, (geniusWitnessModel.Z ω () - ∫ ω', geniusWitnessModel.Z ω' () ∂geniusWitnessModel.μ) *
      condVarGiven geniusWitnessModel.Z geniusWitnessModel.D geniusWitnessModel.μ ω
      ∂geniusWitnessModel.μ = 4 := by
  have hmeanZ : ∫ ω', geniusWitnessModel.Z ω' () ∂geniusWitnessModel.μ = 0 := by
    change ∫ ω', rademacher ω'.1 ∂geniusWitnessMeasure = 0
    rw [integral_geniusWitness]
    simp [rademacher]
    ring
  rw [hmeanZ]
  have hcongr : (fun ω ↦ (geniusWitnessModel.Z ω () - 0) *
      condVarGiven geniusWitnessModel.Z geniusWitnessModel.D geniusWitnessModel.μ ω) =ᵐ[
      geniusWitnessModel.μ] fun ω ↦ rademacher ω.1 * (1 + (2 + rademacher ω.1) ^ 2) := by
    filter_upwards [geniusWitness_condVar_D_Z] with ω hω
    rw [hω, sub_zero]
    rfl
  rw [integral_congr_ae hcongr]
  change ∫ ω, rademacher ω.1 * (1 + (2 + rademacher ω.1) ^ 2) ∂geniusWitnessMeasure = 4
  rw [integral_geniusWitness]
  simp only [Fintype.sum_bool, rademacher]
  norm_num

end GeniusWitness

end GENIUS

section MiSTERI

/-- MiSTERI conditional Gaussian outcome model (Equation (21)):
`Y = β₀ + β D + ∑ j, Z_j π_j + α D exp(η₀ + ∑ j, Z_j η_j) + ξ`, where `ξ | (D, Z) ~ N(0, σ²(Z))`
with `σ²(z) = exp(η₀ + ∑ j, z_j η_j)` and `η ≠ 0`. -/
structure MisteriModel (ι : Type*) [Fintype ι] where
  /-- Baseline outcome intercept `β₀`. -/
  β₀ : ℝ
  /-- Average treatment effect on the treated `β`. -/
  β : ℝ
  /-- Direct effect vector `π` of the instruments on the outcome. -/
  π : ι → ℝ
  /-- Confounding-bias scale parameter `α`. -/
  α : ℝ
  /-- Baseline log-variance intercept `η₀`. -/
  η₀ : ℝ
  /-- Heteroskedasticity slope vector `η`. -/
  η : ι → ℝ
  /-- Outcome heteroskedasticity assumption `η ≠ 0`. -/
  η_ne_zero : η ≠ 0

/-- Heteroskedastic conditional variance function `σ²(z) = exp(η₀ + ∑ j, z_j η_j)` in MiSTERI. -/
noncomputable def misteriCondVar {ι : Type*} [Fintype ι]
    (M : MisteriModel ι) (z : ι → ℝ) : ℝ≥0 :=
  ⟨Real.exp (M.η₀ + ∑ j : ι, z j * M.η j), (Real.exp_pos _).le⟩

theorem misteriCondVar_def {ι : Type*} [Fintype ι] (M : MisteriModel ι) (z : ι → ℝ) :
    ((misteriCondVar M z : ℝ≥0) : ℝ) = Real.exp (M.η₀ + ∑ j : ι, z j * M.η j) := by
  rfl

/-- Conditional mean function `μ_Y(d, z) = β₀ + β d + ∑ j, z_j π_j + α d exp(η₀ + ∑ j, z_j η_j)`
in MiSTERI. -/
noncomputable def misteriCondMean {ι : Type*} [Fintype ι]
    (M : MisteriModel ι) (d : ℝ) (z : ι → ℝ) : ℝ :=
  M.β₀ + M.β * d + (∑ j : ι, z j * M.π j) +
    M.α * d * Real.exp (M.η₀ + ∑ j : ι, z j * M.η j)

theorem misteriCondMean_def {ι : Type*} [Fintype ι]
    (M : MisteriModel ι) (d : ℝ) (z : ι → ℝ) :
    misteriCondMean M d z =
      M.β₀ + M.β * d + (∑ j : ι, z j * M.π j) +
        M.α * d * Real.exp (M.η₀ + ∑ j : ι, z j * M.η j) := by
  rfl

/-- Conditional distribution of `Y` given `(D, Z) = (d, z)` under Equation (21),
shifted from the mean-zero Gaussian error `ξ ~ N(0, exp(η₀ + zᵀ η))` by `misteriCondMean`. -/
noncomputable def misteriCondDistrib {ι : Type*} [Fintype ι]
    (M : MisteriModel ι) (d : ℝ) (z : ι → ℝ) : Measure ℝ :=
  (gaussianReal 0 (misteriCondVar M z)).map (fun ξ ↦ misteriCondMean M d z + ξ)

theorem misteriCondDistrib_eq_gaussianReal {ι : Type*} [Fintype ι]
    (M : MisteriModel ι) (d : ℝ) (z : ι → ℝ) :
    misteriCondDistrib M d z = gaussianReal (misteriCondMean M d z) (misteriCondVar M z) := by
  rw [misteriCondDistrib, gaussianReal_map_const_add, zero_add]

/-- Exact conditional mean formula implied by `gaussianReal` for `Y | (D = d, Z = z)` in
Equation (21). -/
theorem misteri_condMean_eq {ι : Type*} [Fintype ι]
    (M : MisteriModel ι) (d : ℝ) (z : ι → ℝ) :
    ∫ y, y ∂(misteriCondDistrib M d z) =
      M.β₀ + M.β * d + (∑ j : ι, z j * M.π j) +
        M.α * d * Real.exp (M.η₀ + ∑ j : ι, z j * M.η j) := by
  rw [misteriCondDistrib_eq_gaussianReal, integral_id_gaussianReal, misteriCondMean_def]

/-- Exact conditional variance formula implied by `gaussianReal` for `Y | (D = d, Z = z)` in
Equation (21). -/
theorem misteri_condVar_eq {ι : Type*} [Fintype ι]
    (M : MisteriModel ι) (d : ℝ) (z : ι → ℝ) :
    Var[id; misteriCondDistrib M d z] = Real.exp (M.η₀ + ∑ j : ι, z j * M.η j) := by
  rw [misteriCondDistrib_eq_gaussianReal, variance_id_gaussianReal, misteriCondVar_def]

/-- **MiSTERI Unique Parameter Identification** (Equation (21)):
if two MiSTERI models `M₁, M₂` produce the same conditional mean `μ_Y(d, z)` on `d ∈ {0, 1}`
and the same conditional variance `σ²(z)` for all `z : ι → ℝ`, then all parameters
`(β₀, β, π, α, η₀, η)` coincide — even when every instrument has a direct effect (`π j ≠ 0`). -/
theorem misteri_unique_identification {ι : Type*} [Fintype ι]
    (M₁ M₂ : MisteriModel ι)
    (hmean : ∀ d : ℝ, d ∈ ({0, 1} : Set ℝ) → ∀ z : ι → ℝ,
      misteriCondMean M₁ d z = misteriCondMean M₂ d z)
    (hvar : ∀ z : ι → ℝ, (misteriCondVar M₁ z : ℝ) = (misteriCondVar M₂ z : ℝ)) :
    M₁.β₀ = M₂.β₀ ∧ M₁.β = M₂.β ∧ M₁.π = M₂.π ∧ M₁.α = M₂.α ∧
      M₁.η₀ = M₂.η₀ ∧ M₁.η = M₂.η := by
  classical
  have hη₀ : M₁.η₀ = M₂.η₀ := by
    have hv0 := hvar 0
    simp only [misteriCondVar_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hv0
    exact Real.exp_injective hv0
  have hη : M₁.η = M₂.η := by
    ext j
    have hvj := hvar (Pi.single j (1 : ℝ))
    simp only [misteriCondVar_def] at hvj
    have hsum1 : ∑ k : ι, (Pi.single j (1 : ℝ) : ι → ℝ) k * M₁.η k = M₁.η j := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
      simp
    have hsum2 : ∑ k : ι, (Pi.single j (1 : ℝ) : ι → ℝ) k * M₂.η k = M₂.η j := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
      simp
    rw [hsum1, hsum2, hη₀] at hvj
    linarith [Real.exp_injective hvj]
  have hβ₀ : M₁.β₀ = M₂.β₀ := by
    have hm0 := hmean 0 (by simp) 0
    simpa [misteriCondMean_def] using hm0
  have hπ : M₁.π = M₂.π := by
    ext j
    have hmj := hmean 0 (by simp) (Pi.single j (1 : ℝ))
    simp only [misteriCondMean_def, mul_zero, add_zero, zero_mul] at hmj
    have hsum1 : ∑ k : ι, (Pi.single j (1 : ℝ) : ι → ℝ) k * M₁.π k = M₁.π j := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
      simp
    have hsum2 : ∑ k : ι, (Pi.single j (1 : ℝ) : ι → ℝ) k * M₂.π k = M₂.π j := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
      simp
    rw [hsum1, hsum2, hβ₀] at hmj
    linarith
  have hex_z : ∃ z₁ z₂ : ι → ℝ, (misteriCondVar M₁ z₁ : ℝ) ≠ (misteriCondVar M₁ z₂ : ℝ) := by
    have hne : ∃ j : ι, M₁.η j ≠ 0 := by
      by_contra h
      push Not at h
      exact M₁.η_ne_zero (funext h)
    rcases hne with ⟨j, hj⟩
    refine ⟨0, Pi.single j (1 : ℝ), fun heq ↦ ?_⟩
    simp only [misteriCondVar_def, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at heq
    have hsum : ∑ k : ι, (Pi.single j (1 : ℝ) : ι → ℝ) k * M₁.η k = M₁.η j := by
      rw [Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]
      simp
    rw [hsum] at heq
    have hinj := Real.exp_injective heq
    exact hj (by linarith)
  rcases hex_z with ⟨z₁, z₂, hzv⟩
  have hdiff : ∀ z : ι → ℝ, M₁.β + M₁.α * (misteriCondVar M₁ z : ℝ) =
      M₂.β + M₂.α * (misteriCondVar M₁ z : ℝ) := by
    intro z
    have h1 := hmean 1 (by simp) z
    have h0 := hmean 0 (by simp) z
    simp only [misteriCondMean_def, mul_one, mul_zero, add_zero] at h1 h0
    have hvar_z := hvar z
    simp only [misteriCondVar_def] at hvar_z ⊢
    rw [← hvar_z] at h1
    have hsub1 : (∑ j : ι, z j * M₁.π j) = (∑ j : ι, z j * M₂.π j) := by
      rw [hπ]
    linarith
  have hd1 := hdiff z₁
  have hd2 := hdiff z₂
  have hα : M₁.α = M₂.α := by
    have hfac : (M₁.α - M₂.α) * ((misteriCondVar M₁ z₁ : ℝ) - (misteriCondVar M₁ z₂ : ℝ)) = 0 := by
      linarith
    rcases mul_eq_zero.mp hfac with h | h
    · linarith
    · exact absurd (sub_eq_zero.mp h) hzv
  have hβ : M₁.β = M₂.β := by
    rw [hα] at hd1
    linarith
  exact ⟨hβ₀, hβ, hπ, hα, hη₀, hη⟩

/-- MiSTERI identification condition (a) ("no additive interaction between `D` and `Z` on the
ATT", line 572): `𝔼[Y(d, z) - Y(0, z) | D = d, Z = z] = d * β` for all `d, z`, formalized on
the realized diagonal as `𝔼[Y(D, Z) - Y(0, Z) | D, Z] = D * β` almost surely (with
integrability of `Y(D, Z) - Y(0, Z)`). -/
def SatisfiesNoAdditiveInteraction {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Ω → ℝ) (Z : Ω → ι → ℝ)
    (Ypot : ℝ → (ι → ℝ) → Ω → ℝ) (β : ℝ) : Prop :=
  Integrable (fun ω ↦ Ypot (D ω) (Z ω) ω - Ypot 0 (Z ω) ω) μ ∧
    condExpGiven (fun ω ↦ (D ω, Z ω)) (fun ω ↦ Ypot (D ω) (Z ω) ω - Ypot 0 (Z ω) ω) μ =ᵐ[μ]
      fun ω ↦ D ω * β

theorem satisfiesNoAdditiveInteraction_def {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (D : Ω → ℝ) (Z : Ω → ι → ℝ)
    (Ypot : ℝ → (ι → ℝ) → Ω → ℝ) (β : ℝ) :
    SatisfiesNoAdditiveInteraction μ D Z Ypot β =
      (Integrable (fun ω ↦ Ypot (D ω) (Z ω) ω - Ypot 0 (Z ω) ω) μ ∧
        condExpGiven (fun ω ↦ (D ω, Z ω))
          (fun ω ↦ Ypot (D ω) (Z ω) ω - Ypot 0 (Z ω) ω) μ =ᵐ[μ] fun ω ↦ D ω * β) := by
  rfl

/-- Constant treatment effect `∀ d z ω, Y(d, z, ω) - Y(0, z, ω) = d * β` implies the MiSTERI
no-additive-interaction condition (line 573) when `D` is integrable. -/
theorem constantEffect_implies_noAdditiveInteraction {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (D : Ω → ℝ) (Z : Ω → ι → ℝ)
    (hD : Measurable D) (hZ : Measurable Z) (hD_int : Integrable D μ)
    (Ypot : ℝ → (ι → ℝ) → Ω → ℝ) (β : ℝ)
    (hconst : ∀ (d : ℝ) (z : ι → ℝ) (ω : Ω), Ypot d z ω - Ypot 0 z ω = d * β) :
    SatisfiesNoAdditiveInteraction μ D Z Ypot β := by
  have hfun : (fun ω ↦ Ypot (D ω) (Z ω) ω - Ypot 0 (Z ω) ω) = fun ω ↦ D ω * β := by
    ext ω
    exact hconst (D ω) (Z ω) ω
  have h_int : Integrable (fun ω ↦ Ypot (D ω) (Z ω) ω - Ypot 0 (Z ω) ω) μ := by
    rw [hfun]
    exact hD_int.mul_const β
  refine ⟨h_int, ?_⟩
  rw [condExpGiven_def, hfun]
  have hsm : StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × (ι → ℝ))).comap
        (fun ω ↦ (D ω, Z ω))] (fun ω ↦ D ω * β) := by
    have hcomp : (fun ω ↦ D ω * β) =
        (fun p : ℝ × (ι → ℝ) ↦ p.1 * β) ∘ (fun ω ↦ (D ω, Z ω)) := rfl
    rw [hcomp]
    exact ((measurable_fst.mul_const β).comp (comap_measurable _)).stronglyMeasurable
  exact EventuallyEq.of_eq
    (condExp_of_stronglyMeasurable (hD.prodMk hZ).comap_le hsm (hD_int.mul_const β))

/-- `SatisfiesNoAdditiveInteraction` is strictly weaker than constant treatment effects and
allows treatment-effect heterogeneity by `D` (`ATT = 2`, `ATU = 5`). -/
theorem satisfiesNoAdditiveInteraction_strictly_weaker_witness :
    let μ : Measure Bool := uniformOn (Set.univ : Set Bool)
    let D : Bool → ℝ := fun b ↦ if b then 1 else 0
    let Z : Bool → Fin 1 → ℝ := fun _ _ ↦ 0
    let Ypot : ℝ → (Fin 1 → ℝ) → Bool → ℝ := fun d _ b ↦ if b then d * 2 else d * 5
    SatisfiesNoAdditiveInteraction μ D Z Ypot 2 ∧
      ¬ (∀ (d : ℝ) (z : Fin 1 → ℝ) (ω : Bool), Ypot d z ω - Ypot 0 z ω = d * 2) ∧
      ¬ (∀ (d : ℝ) (z : Fin 1 → ℝ),
        condExpGiven (fun ω ↦ (D ω, Z ω)) (fun ω ↦ Ypot d z ω - Ypot 0 z ω) μ =ᵐ[μ]
          fun _ ↦ d * 2) := by
  intro μ D Z Ypot
  have hm : Measurable (fun ω ↦ (D ω, Z ω)) := measurable_of_finite _
  refine ⟨⟨Integrable.of_finite, ?_⟩, ?_, ?_⟩
  · have hfun : (fun ω ↦ Ypot (D ω) (Z ω) ω - Ypot 0 (Z ω) ω) = fun ω ↦ D ω * 2 := by
      ext b
      cases b <;> simp [D, Ypot]
    have hsm : StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × (Fin 1 → ℝ))).comap
          (fun ω ↦ (D ω, Z ω))] (fun ω ↦ D ω * 2) := by
      have hcomp : (fun ω ↦ D ω * 2) =
          (fun p : ℝ × (Fin 1 → ℝ) ↦ p.1 * 2) ∘ (fun ω ↦ (D ω, Z ω)) := rfl
      rw [hcomp]
      exact ((measurable_fst.mul_const 2).comp (comap_measurable _)).stronglyMeasurable
    rw [condExpGiven_def, hfun, condExp_of_stronglyMeasurable hm.comap_le hsm Integrable.of_finite]
  · intro h
    have hfalse := h 1 0 false
    norm_num [Ypot] at hfalse
  · intro h
    have h1 := h 1 0
    have hfun : (fun ω ↦ Ypot 1 0 ω - Ypot 0 0 ω) = fun ω ↦ if ω then (2 : ℝ) else 5 := by
      ext b
      cases b <;> norm_num [Ypot]
    have hsm : StronglyMeasurable[(inferInstance : MeasurableSpace (ℝ × (Fin 1 → ℝ))).comap
          (fun ω ↦ (D ω, Z ω))] (fun ω ↦ if ω then (2 : ℝ) else 5) := by
      have hcomp : (fun ω ↦ if ω then (2 : ℝ) else 5) =
          (fun p : ℝ × (Fin 1 → ℝ) ↦ if p.1 = 1 then (2 : ℝ) else 5) ∘
            (fun ω ↦ (D ω, Z ω)) := by
        ext b
        cases b <;> simp [D]
      rw [hcomp]
      exact ((Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        measurable_const measurable_const).comp (comap_measurable _)).stronglyMeasurable
    rw [condExpGiven_def, hfun, condExp_of_stronglyMeasurable hm.comap_le hsm Integrable.of_finite]
      at h1
    have hne : ¬ ((fun ω : Bool ↦ if ω then (2 : ℝ) else 5) =ᵐ[μ] fun _ ↦ (1 : ℝ) * 2) := by
      intro hae
      have hint := integral_congr_ae hae
      have hlhs : ∫ ω : Bool, (if ω then (2 : ℝ) else 5) ∂μ = 7 / 2 := by
        rw [integral_fintype Integrable.of_finite]
        simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true, smul_eq_mul,
          Measure.real, μ, uniformOn_univ]
        norm_num
      have hrhs : ∫ _ : Bool, (1 : ℝ) * 2 ∂μ = 2 := by
        have : IsProbabilityMeasure μ := inferInstance
        rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
        norm_num
      linarith
    exact hne h1

/-- Conditional Gaussian log-likelihood for `n` observations `(Y_i, D_i, Z_i)` under
Equation (21) (line 577). -/
noncomputable def misteriLogLikelihood {n : ℕ} {ι : Type*} [Fintype ι]
    (M : MisteriModel ι) (Y D : Fin n → ℝ) (Z : Fin n → ι → ℝ) : ℝ :=
  ∑ i : Fin n, Real.log (gaussianPDFReal (misteriCondMean M (D i) (Z i))
    (misteriCondVar M (Z i)) (Y i))

theorem misteriLogLikelihood_def {n : ℕ} {ι : Type*} [Fintype ι]
    (M : MisteriModel ι) (Y D : Fin n → ℝ) (Z : Fin n → ι → ℝ) :
    misteriLogLikelihood M Y D Z =
      ∑ i : Fin n, Real.log (gaussianPDFReal (misteriCondMean M (D i) (Z i))
        (misteriCondVar M (Z i)) (Y i)) := by
  rfl

end MiSTERI

end Papers.arxiv_2407_19558

end
