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
public import Papers.arxiv_2407_19558.LinearEstimation
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Independence.Integration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Nonlinear Instrumental-Variable Models: TSCI and Higher-Order G-Estimation

This module formalizes Section 3 of Kang, Guo, Liu, and Small
(`arXiv:2407.19558v1`):

1. **Two-Stage Curvature Identification (TSCI)** (Guo & Bühlmann 2022): population exposure and
   outcome models where `f(Z)` has positive curvature variance beyond linear combinations of `Z`,
   moment orthogonality against linear invalidity `Zᵀ π`, identification via the curvature
   residual `𝒫_Z^⊥ f(Z)`, equivalence between normal equations and best linear $L^2$ approximation,
   a concrete all-invalid-instrument probability witness, and the sample-split bias-corrected TSCI
   estimator `\hat{\beta}_{\rm tsci}` with positive semidefiniteness, projection annihilation, and
   exact noiseless recovery.
2. **Higher-Order Interaction Instruments and G-Estimation** (Sun et al. 2023): interaction subset
   families `𝒞_j` of size `p - j` for `j < v`, exact dimension formula
   `∑ j ∈ Finset.range v, Nat.choose p j`, pigeonhole intersection with the valid instrument set
   `𝒱(π)` when `|𝒱(π)| ≥ v ≥ 1`, orthogonality of centered product interaction instruments under
   mutual independence for arbitrary measurable nonlinear invalidity `g(Z_{𝒱^c})`, unique
   identification from the G-estimating equation, and the `p = 2, v = 1` specialization and sample
   estimator `\hat{\beta}_{\rm g}^{[1]}`.

## Main declarations

- `Papers.arxiv_2407_19558.CurvatureExposureModel`: population TSCI model with centered
  instruments and nonlinear exposure `f(Z)`, normal equations for `γTilde`, and positive
  curvature variance.
- `Papers.arxiv_2407_19558.curvatureResidual`: orthogonalized exposure curvature
  `f(Z) - Zᵀ γTilde`.
- `Papers.arxiv_2407_19558.tsci_moment_eq_zero`,
  `Papers.arxiv_2407_19558.tsci_relevance_eq_variance`,
  `Papers.arxiv_2407_19558.tsci_unique_identification`: population TSCI orthogonality,
  relevance positivity, and unique identification of `β`.
- `Papers.arxiv_2407_19558.allInvalidCurvatureModel`: concrete probability witness where every
  instrument is invalid (`∀ j, π j ≠ 0`) yet `β` is uniquely identified.
- `Papers.arxiv_2407_19558.residualProjMatrix_posSemidef`,
  `Papers.arxiv_2407_19558.tsciWeightMatrix`,
  `Papers.arxiv_2407_19558.tsciInitialEstimator`, `Papers.arxiv_2407_19558.tsciEstimator`:
  sample-split bias-corrected TSCI estimator and algebraic properties.
- `Papers.arxiv_2407_19558.interactionSubsets`,
  `Papers.arxiv_2407_19558.higherOrderInteractionIndex`,
  `Papers.arxiv_2407_19558.interactionInstrument`: higher-order interaction subsets, centered
  product instruments, dimension formula, pigeonhole intersection, general nonlinear invalidity
  orthogonality, unique identification, and `p = 2, v = 1` specialization.

## Source correspondence

Compiled source: `Revision_vFinal.tex` (`arXiv:2407.19558v1`),
Section `\ref{sec:nonlinearX}` (lines 432–518).

- TSCI population equations and identification (lines 435–451): `CurvatureExposureModel`,
  `normal_eq_iff_isMin_l2`, `curvatureResidual`, `tsci_moment_eq_zero`,
  `tsci_relevance_eq_variance`, `tsci_unique_identification`.
- Sample-split TSCI estimator `\hat{\beta}_{\rm tsci}` (Equation `\ref{eq: ML corrected hetero}`,
  lines 452–482): `residualProjMatrix_posSemidef`, `tsciWeightMatrix`, `tsciInitialEstimator`,
  `tsciEstimator`, `tsciWeightMatrix_posSemidef`, `tsciWeightMatrix_mulVec_transform_eq_zero`,
  `tsciEstimator_noiseless_eq`.
- Higher-order interaction G-estimation (Equation `\ref{eq:sun_esteq}`, lines 486–517):
  `interactionSubsets`, `higherOrderInteractionIndex`, `card_higherOrderInteractionIndex`,
  `exists_valid_mem_of_mem_higherOrderInteractionIndex`, `interactionInstrument`,
  `integral_interactionInstrument_mul_residual_eq_zero`, `gEstimation_unique_identification`,
  `gInteractionEstimatorTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_19558

open MeasureTheory ProbabilityTheory Finset Matrix

section TSCIPopulation

/-- Population Two-Stage Curvature Identification (TSCI) model:
`D = f(Z) + δ` with `𝔼[δ | Z] = 0`, `Y = D β + Zᵀ π + ε` with `𝔼[ε | Z] = 0`,
centered `f(Z)` and `Z`, best linear approximation `γTilde` satisfying the normal equations
`𝔼[Z_j (f(Z) - Zᵀ γTilde)] = 0`, and positive curvature variance
`Var(f(Z) - Zᵀ γTilde) > 0`. -/
structure CurvatureExposureModel (Ω : Type*) (ι : Type*) [MeasurableSpace Ω] [Fintype ι] where
  /-- Underlying probability measure. -/
  μ : Measure Ω
  /-- Vector of `p` candidate instruments. -/
  Z : Ω → ι → ℝ
  /-- Scalar exposure variable. -/
  D : Ω → ℝ
  /-- Scalar outcome variable. -/
  Y : Ω → ℝ
  /-- Nonlinear exposure conditional expectation function `f(Z)`. -/
  f : (ι → ℝ) → ℝ
  /-- Best linear approximation coefficient vector `γ̃` of `f(Z)` on `Z`. -/
  γTilde : ι → ℝ
  /-- Structural causal effect `β` of the exposure on the outcome. -/
  β : ℝ
  /-- Direct effect / invalidity parameter vector `π`. -/
  π : ι → ℝ
  /-- First-stage error term `δ`. -/
  δ : Ω → ℝ
  /-- Structural outcome error term `ε`. -/
  ε : Ω → ℝ
  /-- `μ` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure μ
  /-- The instrument vector `Z` is measurable. -/
  measurable_Z : Measurable Z
  /-- The exposure function `f` is Borel measurable. -/
  measurable_f : Measurable f
  /-- `f(Z)` is square-integrable. -/
  memLp_fZ : MemLp (fun ω ↦ f (Z ω)) 2 μ
  /-- Each instrument component `Z_j` is square-integrable. -/
  memLp_Z : ∀ j : ι, MemLp (fun ω ↦ Z ω j) 2 μ
  /-- The first-stage error `δ` is square-integrable. -/
  memLp_δ : MemLp δ 2 μ
  /-- The structural error `ε` is square-integrable. -/
  memLp_ε : MemLp ε 2 μ
  /-- First-stage exposure equation `D = f(Z) + δ`. -/
  exposure_eq : ∀ ω : Ω, D ω = f (Z ω) + δ ω
  /-- Structural outcome equation `Y = D β + Zᵀ π + ε`. -/
  outcome_eq : ∀ ω : Ω, Y ω = D ω * β + (∑ j : ι, Z ω j * π j) + ε ω
  /-- The nonlinear exposure mean `𝔼[f(Z)]` is zero. -/
  centered_fZ : ∫ ω, f (Z ω) ∂μ = 0
  /-- Each instrument component is centered to mean zero. -/
  centered_Z : ∀ j : ι, ∫ ω, Z ω j ∂μ = 0
  /-- Conditional mean-zero first-stage error `𝔼[δ | Z] = 0` almost surely. -/
  condExp_δ_ae : condExpGiven Z δ μ =ᵐ[μ] 0
  /-- Conditional mean-zero structural error `𝔼[ε | Z] = 0` almost surely. -/
  condExp_ε_ae : condExpGiven Z ε μ =ᵐ[μ] 0
  /-- Normal equations for best linear approximation `γ̃` of `f(Z)` on `Z`. -/
  normal_eq : ∀ j : ι, ∫ ω, Z ω j * (f (Z ω) - ∑ k : ι, Z ω k * γTilde k) ∂μ = 0
  /-- Positive curvature variance `Var(f(Z) - Zᵀ γ̃) > 0`. -/
  curvature_var_pos : 0 < variance (fun ω ↦ f (Z ω) - ∑ k : ι, Z ω k * γTilde k) μ

attribute [instance] CurvatureExposureModel.isProbabilityMeasure

private lemma memLp_linearComb {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {μ : Measure Ω} {Z : Ω → ι → ℝ} (hZ : ∀ j : ι, MemLp (fun ω ↦ Z ω j) 2 μ) (c : ι → ℝ) :
    MemLp (fun ω ↦ ∑ k : ι, Z ω k * c k) 2 μ := by
  have hc : (fun ω ↦ ∑ k : ι, Z ω k * c k) =
      fun ω ↦ ∑ k ∈ Finset.univ, (c k • (fun ω' ↦ Z ω' k)) ω := by
    ext ω
    simp [Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hc]
  exact memLp_finsetSum Finset.univ fun k _ ↦ (hZ k).const_smul (c k)

/-- The normal equations `𝔼[Z_j (f(Z) - ∑ k, Z_k γ̃_k)] = 0` characterize the global $L^2$
minimizer `γ̃ = argmin_γ 𝔼[(f(Z) - ∑ k, Z_k γ_k)²]`. -/
theorem normal_eq_iff_isMin_l2 {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) (Z : Ω → ι → ℝ) (fZ : Ω → ℝ)
    (hfZ : MemLp fZ 2 μ) (hZ : ∀ j : ι, MemLp (fun ω ↦ Z ω j) 2 μ) (γTilde : ι → ℝ) :
    (∀ j : ι, ∫ ω, Z ω j * (fZ ω - ∑ k : ι, Z ω k * γTilde k) ∂μ = 0) ↔
      (∀ γ : ι → ℝ, ∫ ω, (fZ ω - ∑ k : ι, Z ω k * γTilde k) ^ 2 ∂μ ≤
        ∫ ω, (fZ ω - ∑ k : ι, Z ω k * γ k) ^ 2 ∂μ) := by
  have hmem_lin := memLp_linearComb hZ
  refine ⟨fun hnorm γ ↦ ?_, fun hmin j ↦ ?_⟩
  · let r : Ω → ℝ := fun ω ↦ fZ ω - ∑ k : ι, Z ω k * γTilde k
    let d : Ω → ℝ := fun ω ↦ ∑ k : ι, Z ω k * (γTilde k - γ k)
    have hr : MemLp r 2 μ := hfZ.sub (hmem_lin γTilde)
    have hd : MemLp d 2 μ := hmem_lin (fun k ↦ γTilde k - γ k)
    have hsplit : (fun ω ↦ (fZ ω - ∑ k : ι, Z ω k * γ k) ^ 2) =
        fun ω ↦ (r ω ^ 2 + 2 * (d ω * r ω)) + d ω ^ 2 := by
      ext ω
      have hdiff : fZ ω - ∑ k : ι, Z ω k * γ k = r ω + d ω := by
        simp only [r, d]
        have hsum : ∑ k : ι, Z ω k * γ k =
            (∑ k : ι, Z ω k * γTilde k) - ∑ k : ι, Z ω k * (γTilde k - γ k) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
        linarith
      rw [hdiff]
      ring
    have hcross : ∫ ω, d ω * r ω ∂μ = 0 := by
      have hsum : (fun ω ↦ d ω * r ω) =
          fun ω ↦ ∑ k ∈ Finset.univ, (γTilde k - γ k) * (Z ω k * r ω) := by
        ext ω
        simp only [d, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      have hint_k : ∀ k : ι, Integrable (fun ω ↦ (γTilde k - γ k) * (Z ω k * r ω)) μ :=
        fun k ↦ ((hZ k).integrable_mul hr).const_mul _
      rw [hsum, integral_finsetSum _ fun k _ ↦ hint_k k]
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [integral_const_mul, hnorm k, mul_zero]
    have hr2 : Integrable (fun ω ↦ r ω ^ 2) μ := hr.integrable_sq
    have h2dr : Integrable (fun ω ↦ 2 * (d ω * r ω)) μ := (hd.integrable_mul hr).const_mul 2
    have hd2 : Integrable (fun ω ↦ d ω ^ 2) μ := hd.integrable_sq
    have hadd : ∫ ω, (r ω ^ 2 + 2 * (d ω * r ω)) + d ω ^ 2 ∂μ =
        (∫ ω, r ω ^ 2 ∂μ) + 2 * (∫ ω, d ω * r ω ∂μ) + ∫ ω, d ω ^ 2 ∂μ := by
      have h1 : ∫ ω, (r ω ^ 2 + 2 * (d ω * r ω)) + d ω ^ 2 ∂μ =
          (∫ ω, r ω ^ 2 + 2 * (d ω * r ω) ∂μ) + ∫ ω, d ω ^ 2 ∂μ :=
        integral_add (hr2.add h2dr) hd2
      have h2 : ∫ ω, r ω ^ 2 + 2 * (d ω * r ω) ∂μ =
          (∫ ω, r ω ^ 2 ∂μ) + 2 * ∫ ω, d ω * r ω ∂μ := by
        rw [integral_add hr2 h2dr, integral_const_mul]
      linarith
    have hsplit_int : ∫ ω, (fZ ω - ∑ k : ι, Z ω k * γ k) ^ 2 ∂μ =
        ∫ ω, (r ω ^ 2 + 2 * (d ω * r ω)) + d ω ^ 2 ∂μ :=
      congrArg (integral μ) hsplit
    rw [hsplit_int, hadd, hcross, mul_zero, add_zero]
    exact le_add_of_nonneg_right (integral_nonneg fun _ ↦ sq_nonneg _)
  · let r : Ω → ℝ := fun ω ↦ fZ ω - ∑ k : ι, Z ω k * γTilde k
    have hr : MemLp r 2 μ := hfZ.sub (hmem_lin γTilde)
    have hr2 : Integrable (fun ω ↦ r ω ^ 2) μ := hr.integrable_sq
    have hZ2 : Integrable (fun ω ↦ Z ω j ^ 2) μ := (hZ j).integrable_sq
    have hZr : Integrable (fun ω ↦ Z ω j * r ω) μ := (hZ j).integrable_mul hr
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * (∫ ω, Z ω j ^ 2 ∂μ) -
        2 * t * (∫ ω, Z ω j * r ω ∂μ) := by
      intro t
      classical
      let γt : ι → ℝ := fun k ↦ if k = j then γTilde j + t else γTilde k
      have hsplit : (fun ω ↦ (fZ ω - ∑ k : ι, Z ω k * γt k) ^ 2) =
          fun ω ↦ (r ω ^ 2 - 2 * t * (Z ω j * r ω)) + t ^ 2 * Z ω j ^ 2 := by
        ext ω
        have hsum_eq : ∑ k : ι, Z ω k * γt k = (∑ k : ι, Z ω k * γTilde k) + t * Z ω j := by
          have hsub : ∑ k : ι, (Z ω k * γt k - Z ω k * γTilde k) = t * Z ω j := by
            rw [Finset.sum_eq_single j]
            · simp [γt]
              ring
            · intro k _ hkj
              simp [γt, hkj]
            · simp
          rw [← hsub, Finset.sum_sub_distrib]
          ring
        rw [hsum_eq]
        dsimp only [r]
        ring
      have hle := hmin γt
      have hsplit_int : ∫ ω, (fZ ω - ∑ k : ι, Z ω k * γt k) ^ 2 ∂μ =
          (∫ ω, r ω ^ 2 ∂μ) - 2 * t * (∫ ω, Z ω j * r ω ∂μ) +
            t ^ 2 * (∫ ω, Z ω j ^ 2 ∂μ) := by
        rw [hsplit]
        have h1 : ∫ ω, (r ω ^ 2 - 2 * t * (Z ω j * r ω)) + t ^ 2 * Z ω j ^ 2 ∂μ =
            (∫ ω, r ω ^ 2 - 2 * t * (Z ω j * r ω) ∂μ) +
              ∫ ω, t ^ 2 * Z ω j ^ 2 ∂μ :=
          integral_add (hr2.sub (hZr.const_mul (2 * t))) (hZ2.const_mul (t ^ 2))
        have h2 : ∫ ω, r ω ^ 2 - 2 * t * (Z ω j * r ω) ∂μ =
            (∫ ω, r ω ^ 2 ∂μ) - 2 * t * ∫ ω, Z ω j * r ω ∂μ := by
          rw [integral_sub hr2 (hZr.const_mul (2 * t)), integral_const_mul]
        have h3 : ∫ ω, t ^ 2 * Z ω j ^ 2 ∂μ = t ^ 2 * ∫ ω, Z ω j ^ 2 ∂μ :=
          integral_const_mul _ _
        linarith
      rw [hsplit_int] at hle
      change ∫ ω, r ω ^ 2 ∂μ ≤ _ at hle
      linarith
    set A := ∫ ω, Z ω j ^ 2 ∂μ
    set B := ∫ ω, Z ω j * r ω ∂μ
    have hA_nonneg : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
    rcases hA_nonneg.eq_or_lt with hA0 | hApos
    · have hquad1 := hquad 1
      have hquad_neg1 := hquad (-1)
      rw [← hA0] at hquad1 hquad_neg1
      linarith
    · have hdisc := hquad (B / A)
      have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B = -(B ^ 2 / A) := by
        field_simp [hApos.ne']
        ring
      rw [hsimp] at hdisc
      have hB2_div : B ^ 2 / A ≤ 0 := by linarith
      have hB2 : B ^ 2 ≤ 0 := by
        calc
          B ^ 2 = (B ^ 2 / A) * A := by field_simp [hApos.ne']
          _ ≤ 0 * A := mul_le_mul_of_nonneg_right hB2_div hApos.le
          _ = 0 := zero_mul A
      nlinarith [sq_nonneg B]

/-- The orthogonalized curvature residual `𝒫_Z^⊥ f(Z) = f(Z) - Zᵀ γ̃`. -/
def curvatureResidual {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : CurvatureExposureModel Ω ι) (ω : Ω) : ℝ :=
  M.f (M.Z ω) - ∑ k : ι, M.Z ω k * M.γTilde k

theorem curvatureResidual_def {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : CurvatureExposureModel Ω ι) :
    curvatureResidual M = fun ω ↦ M.f (M.Z ω) - ∑ k : ι, M.Z ω k * M.γTilde k := by rfl

@[simp, grind =]
theorem curvatureResidual_apply {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : CurvatureExposureModel Ω ι) (ω : Ω) :
    curvatureResidual M ω = M.f (M.Z ω) - ∑ k : ι, M.Z ω k * M.γTilde k := by rfl

private lemma curvatureResidual_measurable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : CurvatureExposureModel Ω ι) : Measurable (curvatureResidual M) := by
  have hsum : Measurable (fun ω ↦ ∑ k : ι, M.Z ω k * M.γTilde k) :=
    Finset.measurable_sum Finset.univ fun k _ ↦ ((measurable_pi_apply k).comp M.measurable_Z).mul
      measurable_const
  exact (M.measurable_f.comp M.measurable_Z).sub hsum

private lemma curvatureResidual_memLp {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : CurvatureExposureModel Ω ι) : MemLp (curvatureResidual M) 2 M.μ :=
  M.memLp_fZ.sub (memLp_linearComb M.memLp_Z M.γTilde)

private lemma curvatureResidual_aeStronglyMeasurable_comap {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (M : CurvatureExposureModel Ω ι) :
    AEStronglyMeasurable[MeasurableSpace.comap M.Z inferInstance] (curvatureResidual M) M.μ := by
  let g : (ι → ℝ) → ℝ := fun z ↦ M.f z - ∑ k : ι, z k * M.γTilde k
  have hg : Measurable g := M.measurable_f.sub
    (Finset.measurable_sum Finset.univ fun k _ ↦ (measurable_pi_apply k).mul measurable_const)
  have hcomp : curvatureResidual M = g ∘ M.Z := rfl
  rw [hcomp]
  exact (hg.comp (comap_measurable M.Z)).stronglyMeasurable.aestronglyMeasurable

private lemma integral_curvatureResidual_mul_condExpZero {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (M : CurvatureExposureModel Ω ι) {E : Ω → ℝ} (hE_lp : MemLp E 2 M.μ)
    (hE_ce : condExpGiven M.Z E M.μ =ᵐ[M.μ] 0) :
    ∫ ω, curvatureResidual M ω * E ω ∂M.μ = 0 := by
  have hr := curvatureResidual_memLp M
  have hr_m := curvatureResidual_aeStronglyMeasurable_comap M
  have hce : M.μ[fun ω ↦ curvatureResidual M ω * E ω | MeasurableSpace.comap M.Z inferInstance]
      =ᵐ[M.μ] 0 := by
    have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_left hr_m
      (hr.integrable_mul hE_lp) (hE_lp.integrable one_le_two)
    have hE_ce' : M.μ[E | MeasurableSpace.comap M.Z inferInstance] =ᵐ[M.μ] 0 := by
      simpa only [condExpGiven_def] using hE_ce
    filter_upwards [hpull, hE_ce'] with ω h1 h2
    simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2
    change M.μ[curvatureResidual M * E | MeasurableSpace.comap M.Z inferInstance] ω = 0
    rw [h1, h2, mul_zero]
  calc
    ∫ ω, curvatureResidual M ω * E ω ∂M.μ
      = ∫ ω, M.μ[fun ω' ↦ curvatureResidual M ω' * E ω' |
          MeasurableSpace.comap M.Z inferInstance] ω ∂M.μ :=
        (integral_condExp (μ := M.μ) M.measurable_Z.comap_le).symm
    _ = ∫ _, (0 : ℝ) ∂M.μ := integral_congr_ae hce
    _ = 0 := integral_zero _ _

/-- The centered curvature residual `𝒫_Z^⊥ f(Z)` has mean zero. -/
theorem integral_curvatureResidual_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : CurvatureExposureModel Ω ι) :
    ∫ ω, curvatureResidual M ω ∂M.μ = 0 := by
  have hlin_int : Integrable (fun ω ↦ ∑ k : ι, M.Z ω k * M.γTilde k) M.μ :=
    integrable_finsetSum _ fun k _ ↦ ((M.memLp_Z k).integrable one_le_two).mul_const _
  have hf_int : Integrable (fun ω ↦ M.f (M.Z ω)) M.μ := M.memLp_fZ.integrable one_le_two
  rw [show curvatureResidual M = fun ω ↦ M.f (M.Z ω) - ∑ k : ι, M.Z ω k * M.γTilde k from rfl,
    integral_sub hf_int hlin_int, M.centered_fZ, zero_sub,
    integral_finsetSum _ fun k _ ↦ ((M.memLp_Z k).integrable one_le_two).mul_const _]
  simp only [integral_mul_const, M.centered_Z, zero_mul, Finset.sum_const_zero, neg_zero]

/-- The curvature residual is orthogonal to every candidate instrument `Z_j`. -/
theorem integral_curvatureResidual_mul_instrument_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (M : CurvatureExposureModel Ω ι) (j : ι) :
    ∫ ω, curvatureResidual M ω * M.Z ω j ∂M.μ = 0 := by
  simpa only [mul_comm, curvatureResidual_apply] using M.normal_eq j

/-- The curvature residual is orthogonal to any linear combination `∑ j, Z_j π_j` of potentially
invalid instruments. -/
theorem integral_curvatureResidual_mul_linearInvalidity_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] (M : CurvatureExposureModel Ω ι) :
    ∫ ω, curvatureResidual M ω * (∑ j : ι, M.Z ω j * M.π j) ∂M.μ = 0 := by
  have hr := curvatureResidual_memLp M
  have hpt : (fun ω ↦ curvatureResidual M ω * ∑ j : ι, M.Z ω j * M.π j) =
      fun ω ↦ ∑ j ∈ Finset.univ, M.π j * (curvatureResidual M ω * M.Z ω j) := by
    ext ω
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hint : ∀ j : ι, Integrable (fun ω ↦ M.π j * (curvatureResidual M ω * M.Z ω j)) M.μ :=
    fun j ↦ (hr.integrable_mul (M.memLp_Z j)).const_mul _
  rw [hpt, integral_finsetSum _ fun j _ ↦ hint j]
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [integral_const_mul, integral_curvatureResidual_mul_instrument_eq_zero, mul_zero]

/-- **TSCI population moment equation** (Section 3, lines 448–450):
`𝔼[(𝒫_Z^⊥ f(Z)) (Y - D β)] = 𝔼[(𝒫_Z^⊥ f(Z)) (Zᵀ π)] = 0`. -/
theorem tsci_moment_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : CurvatureExposureModel Ω ι) :
    ∫ ω, curvatureResidual M ω * (M.Y ω - M.D ω * M.β) ∂M.μ =
        ∫ ω, curvatureResidual M ω * (∑ j : ι, M.Z ω j * M.π j) ∂M.μ ∧
      ∫ ω, curvatureResidual M ω * (M.Y ω - M.D ω * M.β) ∂M.μ = 0 := by
  have hr := curvatureResidual_memLp M
  have hZπ : MemLp (fun ω ↦ ∑ j : ι, M.Z ω j * M.π j) 2 M.μ := memLp_linearComb M.memLp_Z M.π
  have hsep : (fun ω ↦ curvatureResidual M ω * (M.Y ω - M.D ω * M.β)) =
      fun ω ↦ curvatureResidual M ω * (∑ j : ι, M.Z ω j * M.π j) +
        curvatureResidual M ω * M.ε ω := by
    ext ω
    rw [M.outcome_eq ω]
    ring
  have h1 : ∫ ω, curvatureResidual M ω * (M.Y ω - M.D ω * M.β) ∂M.μ =
      ∫ ω, curvatureResidual M ω * (∑ j : ι, M.Z ω j * M.π j) ∂M.μ := by
    have hsplit_int : ∫ ω, curvatureResidual M ω * (M.Y ω - M.D ω * M.β) ∂M.μ =
        ∫ ω, curvatureResidual M ω * (∑ j : ι, M.Z ω j * M.π j) +
          curvatureResidual M ω * M.ε ω ∂M.μ :=
      congrArg (integral M.μ) hsep
    have hadd : ∫ ω, curvatureResidual M ω * (∑ j : ι, M.Z ω j * M.π j) +
          curvatureResidual M ω * M.ε ω ∂M.μ =
        (∫ ω, curvatureResidual M ω * (∑ j : ι, M.Z ω j * M.π j) ∂M.μ) +
          ∫ ω, curvatureResidual M ω * M.ε ω ∂M.μ :=
      integral_add (hr.integrable_mul hZπ) (hr.integrable_mul M.memLp_ε)
    rw [hsplit_int, hadd, integral_curvatureResidual_mul_condExpZero M M.memLp_ε M.condExp_ε_ae,
      add_zero]
  exact ⟨h1, h1.trans (integral_curvatureResidual_mul_linearInvalidity_eq_zero M)⟩

/-- **TSCI curvature relevance identity**:
`𝔼[(𝒫_Z^⊥ f(Z)) D] = Var(𝒫_Z^⊥ f(Z))`, hence `0 < 𝔼[(𝒫_Z^⊥ f(Z)) D]`. -/
theorem tsci_relevance_eq_variance {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : CurvatureExposureModel Ω ι) :
    ∫ ω, curvatureResidual M ω * M.D ω ∂M.μ = variance (curvatureResidual M) M.μ ∧
      0 < ∫ ω, curvatureResidual M ω * M.D ω ∂M.μ := by
  have hr := curvatureResidual_memLp M
  have hlin : MemLp (fun ω ↦ ∑ k : ι, M.Z ω k * M.γTilde k) 2 M.μ :=
    memLp_linearComb M.memLp_Z M.γTilde
  have hf_split : (fun ω ↦ curvatureResidual M ω * M.D ω) =
      fun ω ↦ (curvatureResidual M ω ^ 2 +
        curvatureResidual M ω * (∑ k : ι, M.Z ω k * M.γTilde k)) +
        curvatureResidual M ω * M.δ ω := by
    ext ω
    rw [M.exposure_eq ω]
    dsimp only [curvatureResidual]
    ring
  have hlin_zero : ∫ ω, curvatureResidual M ω * (∑ k : ι, M.Z ω k * M.γTilde k) ∂M.μ = 0 := by
    have hpt : (fun ω ↦ curvatureResidual M ω * ∑ k : ι, M.Z ω k * M.γTilde k) =
        fun ω ↦ ∑ k ∈ Finset.univ,
          (fun ω' ↦ M.γTilde k * (curvatureResidual M ω' * M.Z ω' k)) ω := by
      ext ω
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    have hsum_int : ∫ ω, curvatureResidual M ω * ∑ k : ι, M.Z ω k * M.γTilde k ∂M.μ =
        ∫ ω, ∑ k ∈ Finset.univ,
          (fun ω' ↦ M.γTilde k * (curvatureResidual M ω' * M.Z ω' k)) ω ∂M.μ :=
      congrArg (integral M.μ) hpt
    have hfin : ∫ ω, ∑ k ∈ Finset.univ,
          (fun ω' ↦ M.γTilde k * (curvatureResidual M ω' * M.Z ω' k)) ω ∂M.μ =
        ∑ k ∈ Finset.univ, ∫ ω, M.γTilde k * (curvatureResidual M ω * M.Z ω k) ∂M.μ :=
      integral_finsetSum Finset.univ fun k _ ↦ (hr.integrable_mul (M.memLp_Z k)).const_mul _
    rw [hsum_int, hfin]
    exact Finset.sum_eq_zero fun k _ ↦ by
      rw [integral_const_mul, integral_curvatureResidual_mul_instrument_eq_zero, mul_zero]
  have hrel : ∫ ω, curvatureResidual M ω * M.D ω ∂M.μ =
      variance (curvatureResidual M) M.μ := by
    have hsplit_int : ∫ ω, curvatureResidual M ω * M.D ω ∂M.μ =
        ∫ ω, (curvatureResidual M ω ^ 2 +
          curvatureResidual M ω * (∑ k : ι, M.Z ω k * M.γTilde k)) +
          curvatureResidual M ω * M.δ ω ∂M.μ :=
      congrArg (integral M.μ) hf_split
    have h1 : ∫ ω, (curvatureResidual M ω ^ 2 +
          curvatureResidual M ω * (∑ k : ι, M.Z ω k * M.γTilde k)) +
          curvatureResidual M ω * M.δ ω ∂M.μ =
        (∫ ω, curvatureResidual M ω ^ 2 +
          curvatureResidual M ω * (∑ k : ι, M.Z ω k * M.γTilde k) ∂M.μ) +
          ∫ ω, curvatureResidual M ω * M.δ ω ∂M.μ :=
      integral_add ((hr.integrable_sq).add (hr.integrable_mul hlin)) (hr.integrable_mul M.memLp_δ)
    have h2 : ∫ ω, curvatureResidual M ω ^ 2 +
          curvatureResidual M ω * (∑ k : ι, M.Z ω k * M.γTilde k) ∂M.μ =
        (∫ ω, curvatureResidual M ω ^ 2 ∂M.μ) +
          ∫ ω, curvatureResidual M ω * (∑ k : ι, M.Z ω k * M.γTilde k) ∂M.μ :=
      integral_add hr.integrable_sq (hr.integrable_mul hlin)
    rw [hsplit_int, h1, h2, hlin_zero,
      integral_curvatureResidual_mul_condExpZero M M.memLp_δ M.condExp_δ_ae, add_zero, add_zero,
      variance_of_integral_eq_zero (curvatureResidual_measurable M).aemeasurable
        (integral_curvatureResidual_eq_zero M)]
  exact ⟨hrel, hrel ▸ M.curvature_var_pos⟩

/-- **Unique identification in the population TSCI model**: even when every candidate instrument
is invalid, `b = β` is the unique root of `𝔼[(𝒫_Z^⊥ f(Z)) (Y - D b)] = 0`, and
`β = 𝔼[(𝒫_Z^⊥ f(Z)) Y] / 𝔼[(𝒫_Z^⊥ f(Z)) D]`. -/
theorem tsci_unique_identification {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (M : CurvatureExposureModel Ω ι) :
    (∀ b : ℝ, ∫ ω, curvatureResidual M ω * (M.Y ω - M.D ω * b) ∂M.μ = 0 ↔ b = M.β) ∧
      M.β = (∫ ω, curvatureResidual M ω * M.Y ω ∂M.μ) /
        (∫ ω, curvatureResidual M ω * M.D ω ∂M.μ) := by
  have hr := curvatureResidual_memLp M
  have hD : MemLp M.D 2 M.μ := by
    have hEq : M.D = fun ω ↦ M.f (M.Z ω) + M.δ ω := funext M.exposure_eq
    rw [hEq]
    exact M.memLp_fZ.add M.memLp_δ
  have hZπ : MemLp (fun ω ↦ ∑ j : ι, M.Z ω j * M.π j) 2 M.μ := memLp_linearComb M.memLp_Z M.π
  have hY : MemLp M.Y 2 M.μ := by
    have hEq : M.Y = fun ω ↦ M.D ω * M.β + (∑ j : ι, M.Z ω j * M.π j) + M.ε ω :=
      funext M.outcome_eq
    rw [hEq]
    exact ((hD.mul_const M.β).add hZπ).add M.memLp_ε
  have hrY : Integrable (fun ω ↦ curvatureResidual M ω * M.Y ω) M.μ := hr.integrable_mul hY
  have hrD : Integrable (fun ω ↦ curvatureResidual M ω * M.D ω) M.μ := hr.integrable_mul hD
  have hmom := (tsci_moment_eq_zero M).2
  have hpos := (tsci_relevance_eq_variance M).2
  have hlin_b : ∀ b : ℝ, ∫ ω, curvatureResidual M ω * (M.Y ω - M.D ω * b) ∂M.μ =
      (∫ ω, curvatureResidual M ω * M.Y ω ∂M.μ) -
        b * (∫ ω, curvatureResidual M ω * M.D ω ∂M.μ) := by
    intro b
    have hpt : (fun ω ↦ curvatureResidual M ω * (M.Y ω - M.D ω * b)) =
        fun ω ↦ curvatureResidual M ω * M.Y ω - b * (curvatureResidual M ω * M.D ω) := by
      ext ω
      ring
    rw [hpt, integral_sub hrY (hrD.const_mul b), integral_const_mul]
  have hβ_formula : M.β = (∫ ω, curvatureResidual M ω * M.Y ω ∂M.μ) /
      (∫ ω, curvatureResidual M ω * M.D ω ∂M.μ) := by
    have hzero := (hlin_b M.β).symm.trans hmom
    field_simp [hpos.ne']
    linarith
  refine ⟨fun b ↦ ?_, hβ_formula⟩
  rw [hlin_b b]
  constructor
  · intro hb
    field_simp [hpos.ne'] at hβ_formula
    nlinarith
  · rintro rfl
    rw [hβ_formula]
    field_simp [hpos.ne']
    ring

section TSCIConcreteWitness

private def threeStateZ (i : Fin 3) : Fin 1 → ℝ :=
  fun _ ↦ if i = 0 then -1 else if i = 1 then 0 else 1

private noncomputable def threeStateF (z : Fin 1 → ℝ) : ℝ :=
  z 0 ^ 2 - (2 / 3 : ℝ)

private lemma integral_uniformFin3 (g : Fin 3 → ℝ) :
    ∫ i : Fin 3, g i ∂(uniformOn (Set.univ : Set (Fin 3))) = (g 0 + g 1 + g 2) / 3 := by
  rw [integral_fintype]
  · simp only [Fin.sum_univ_three, Measure.real, uniformOn_univ, Measure.count_singleton,
      Fintype.card_fin, ENNReal.toReal_div, ENNReal.toReal_one, smul_eq_mul]
    norm_num
    ring
  · exact Integrable.of_finite

/-- Concrete non-degenerate three-state probability witness for `CurvatureExposureModel` on
`Fin 3` (`uniformOn Set.univ`), with `Z` supported on `{-1, 0, 1}`, `f(z) = z₀² - 2/3`,
`γ̃ = 0`, `β = 2`, and invalid instrument `π₀ = 5 ≠ 0`. -/
noncomputable def allInvalidCurvatureModel : CurvatureExposureModel (Fin 3) (Fin 1) where
  μ := uniformOn (Set.univ : Set (Fin 3))
  Z := threeStateZ
  D := fun i ↦ threeStateF (threeStateZ i)
  Y := fun i ↦ threeStateF (threeStateZ i) * 2 + threeStateZ i 0 * 5
  f := threeStateF
  γTilde := 0
  β := 2
  π := fun _ ↦ 5
  δ := 0
  ε := 0
  isProbabilityMeasure := inferInstance
  measurable_Z := measurable_of_finite _
  measurable_f := ((measurable_pi_apply 0).pow_const 2).sub measurable_const
  memLp_fZ := MemLp.of_discrete
  memLp_Z := fun _ ↦ MemLp.of_discrete
  memLp_δ := MemLp.of_discrete
  memLp_ε := MemLp.of_discrete
  exposure_eq := fun _ ↦ (add_zero _).symm
  outcome_eq := fun _ ↦ by simp
  centered_fZ := by
    rw [integral_uniformFin3]
    norm_num [threeStateF, threeStateZ]
  centered_Z := fun j ↦ by
    fin_cases j
    rw [integral_uniformFin3]
    norm_num [threeStateZ]
  condExp_δ_ae := by rw [condExpGiven_zero]
  condExp_ε_ae := by rw [condExpGiven_zero]
  normal_eq := fun j ↦ by
    fin_cases j
    simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, sub_zero]
    rw [integral_uniformFin3]
    norm_num [threeStateF, threeStateZ]
  curvature_var_pos := by
    let r : Fin 3 → ℝ := fun i ↦ threeStateF (threeStateZ i) - ∑ k : Fin 1, threeStateZ i k * 0
    have hr_eq : r = fun i ↦ threeStateF (threeStateZ i) := by
      ext i
      simp [r]
    have hmean : ∫ i : Fin 3, r i ∂(uniformOn (Set.univ : Set (Fin 3))) = 0 := by
      rw [hr_eq, integral_uniformFin3]
      norm_num [threeStateF, threeStateZ]
    change 0 < variance r (uniformOn (Set.univ : Set (Fin 3)))
    rw [variance_of_integral_eq_zero (Measurable.of_discrete).aemeasurable hmean, hr_eq,
      integral_uniformFin3]
    norm_num [threeStateF, threeStateZ]

/-- In `allInvalidCurvatureModel`, every instrument is invalid (`¬ IsValidInstrument _ j`), yet
the structural causal effect `β = 2` is uniquely identified. -/
theorem allInvalidCurvatureModel_all_invalid_and_identified :
    (∀ j : Fin 1, ¬ IsValidInstrument allInvalidCurvatureModel.π j) ∧
      (∀ b : ℝ, ∫ ω, curvatureResidual allInvalidCurvatureModel ω *
          (allInvalidCurvatureModel.Y ω - allInvalidCurvatureModel.D ω * b)
          ∂allInvalidCurvatureModel.μ = 0 ↔ b = 2) := by
  refine ⟨fun j ↦ ?_, (tsci_unique_identification allInvalidCurvatureModel).1⟩
  rw [isValidInstrument_iff]
  norm_num [allInvalidCurvatureModel]

end TSCIConcreteWitness

end TSCIPopulation

section TSCISampleSplit

/-- Positive semidefiniteness of `residualProjMatrix X` when `(gramMatrix X).det` is a unit. -/
theorem residualProjMatrix_posSemidef {n₁ ι : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype ι] [DecidableEq ι] {X : Matrix n₁ ι ℝ} (hX : IsUnit (gramMatrix X).det) :
    (residualProjMatrix X).PosSemidef := by
  have hsym := residualProjMatrix_isSymm X
  have hidem := residualProjMatrix_mul_self hX
  have hsq : residualProjMatrix X = (residualProjMatrix X)ᴴ * residualProjMatrix X := by
    have hH : (residualProjMatrix X)ᴴ = residualProjMatrix X := hsym.eq
    rw [hH, hidem]
  rw [hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- TSCI weight matrix `M = Qᵀ P_{Q Z}^⊥ Q` from Equation `\ref{eq: ML corrected hetero}`. -/
noncomputable def tsciWeightMatrix {n₁ ι : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype ι] [DecidableEq ι] (Q : Matrix n₁ n₁ ℝ) (Zmat : Matrix n₁ ι ℝ) :
    Matrix n₁ n₁ ℝ :=
  Qᵀ * residualProjMatrix (Q * Zmat) * Q

theorem tsciWeightMatrix_def {n₁ ι : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype ι] [DecidableEq ι] (Q : Matrix n₁ n₁ ℝ) (Zmat : Matrix n₁ ι ℝ) :
    tsciWeightMatrix Q Zmat = Qᵀ * residualProjMatrix (Q * Zmat) * Q := by rfl

/-- Symmetry of the TSCI weight matrix `M = Qᵀ P_{Q Z}^⊥ Q`. -/
theorem tsciWeightMatrix_isSymm {n₁ ι : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype ι] [DecidableEq ι] (Q : Matrix n₁ n₁ ℝ) (Zmat : Matrix n₁ ι ℝ) :
    (tsciWeightMatrix Q Zmat).IsSymm := by
  rw [tsciWeightMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, residualProjMatrix_transpose (Q * Zmat), Matrix.mul_assoc]

/-- Positive semidefiniteness of `M = Qᵀ P_{Q Z}^⊥ Q` when `(gramMatrix (Q * Zmat)).det`
is a unit. -/
theorem tsciWeightMatrix_posSemidef {n₁ ι : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype ι] [DecidableEq ι] {Q : Matrix n₁ n₁ ℝ} {Zmat : Matrix n₁ ι ℝ}
    (hQZ : IsUnit (gramMatrix (Q * Zmat)).det) :
    (tsciWeightMatrix Q Zmat).PosSemidef := by
  rw [tsciWeightMatrix_def]
  have hQ_H : Qᴴ = Qᵀ := rfl
  rw [← hQ_H]
  exact (residualProjMatrix_posSemidef hQZ).conjTranspose_mul_mul_same Q

/-- Annihilation of linear invalidity: `M *ᵥ (Zmat *ᵥ π) = 0` whenever
`(gramMatrix (Q * Zmat)).det` is a unit. -/
theorem tsciWeightMatrix_mulVec_transform_eq_zero {n₁ ι : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype ι] [DecidableEq ι] {Q : Matrix n₁ n₁ ℝ} {Zmat : Matrix n₁ ι ℝ}
    (hQZ : IsUnit (gramMatrix (Q * Zmat)).det) (π : ι → ℝ) :
    tsciWeightMatrix Q Zmat *ᵥ (Zmat *ᵥ π) = 0 := by
  calc
    tsciWeightMatrix Q Zmat *ᵥ (Zmat *ᵥ π)
      = (Qᵀ * residualProjMatrix (Q * Zmat)) *ᵥ (Q *ᵥ (Zmat *ᵥ π)) := by
        rw [tsciWeightMatrix_def, ← Matrix.mulVec_mulVec]
    _ = Qᵀ *ᵥ (residualProjMatrix (Q * Zmat) *ᵥ (Q *ᵥ (Zmat *ᵥ π))) := by
        rw [← Matrix.mulVec_mulVec]
    _ = Qᵀ *ᵥ (residualProjMatrix (Q * Zmat) *ᵥ ((Q * Zmat) *ᵥ π)) :=
        congrArg (fun v ↦ Qᵀ *ᵥ (residualProjMatrix (Q * Zmat) *ᵥ v))
          (Matrix.mulVec_mulVec π Q Zmat)
    _ = Qᵀ *ᵥ 0 := by rw [residualProjMatrix_mulVec_mulVec hQZ π]
    _ = 0 := Matrix.mulVec_zero _

/-- Initial plug-in TSCI estimator `β̃ = (Yᵀ M D) / (Dᵀ M D)` from Equation
`\ref{eq: ML corrected hetero}`. -/
noncomputable def tsciInitialEstimator {n₁ ι : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype ι] [DecidableEq ι] (Q : Matrix n₁ n₁ ℝ) (Zmat : Matrix n₁ ι ℝ)
    (Dvec Yvec : n₁ → ℝ) : ℝ :=
  let M := tsciWeightMatrix Q Zmat
  (Yvec ⬝ᵥ (M *ᵥ Dvec)) / (Dvec ⬝ᵥ (M *ᵥ Dvec))

theorem tsciInitialEstimator_def {n₁ ι : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype ι] [DecidableEq ι] (Q : Matrix n₁ n₁ ℝ) (Zmat : Matrix n₁ ι ℝ)
    (Dvec Yvec : n₁ → ℝ) :
    tsciInitialEstimator Q Zmat Dvec Yvec =
      (Yvec ⬝ᵥ (tsciWeightMatrix Q Zmat *ᵥ Dvec)) /
        (Dvec ⬝ᵥ (tsciWeightMatrix Q Zmat *ᵥ Dvec)) := by rfl

/-- Bias-corrected TSCI estimator `β̂_tsci = β̃ - (∑ i, M_{i,i} δ̂_i ε̂_i) / (Dᵀ M D)` from
Equation `\ref{eq: ML corrected hetero}`, where `δ̂ = D - Q D` and `ε̂ = P_Z^⊥ (Y - β̃ D)`. -/
noncomputable def tsciEstimator {n₁ ι : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype ι] [DecidableEq ι] (Q : Matrix n₁ n₁ ℝ) (Zmat : Matrix n₁ ι ℝ)
    (Dvec Yvec : n₁ → ℝ) : ℝ :=
  let M := tsciWeightMatrix Q Zmat
  let betaTilde := tsciInitialEstimator Q Zmat Dvec Yvec
  let deltaHat := Dvec - Q *ᵥ Dvec
  let epsHat := residualProjMatrix Zmat *ᵥ (Yvec - betaTilde • Dvec)
  betaTilde - (∑ i : n₁, M i i * deltaHat i * epsHat i) / (Dvec ⬝ᵥ (M *ᵥ Dvec))

theorem tsciEstimator_def {n₁ ι : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype ι] [DecidableEq ι] (Q : Matrix n₁ n₁ ℝ) (Zmat : Matrix n₁ ι ℝ)
    (Dvec Yvec : n₁ → ℝ) :
    tsciEstimator Q Zmat Dvec Yvec =
      tsciInitialEstimator Q Zmat Dvec Yvec -
        (∑ i : n₁, tsciWeightMatrix Q Zmat i i * (Dvec - Q *ᵥ Dvec) i *
          (residualProjMatrix Zmat *ᵥ (Yvec - tsciInitialEstimator Q Zmat Dvec Yvec • Dvec)) i) /
          (Dvec ⬝ᵥ (tsciWeightMatrix Q Zmat *ᵥ Dvec)) := by rfl

/-- Exact noiseless recovery: when `Y = β D + Z π + ε` with `ε = 0`, `Q D = D` (zero first-stage
residual `δ̂ = 0`), `gramMatrix (Q * Zmat)` invertible, and `Dᵀ M D ≠ 0`, both
`tsciInitialEstimator` and `tsciEstimator` recover `β` exactly. -/
theorem tsciEstimator_noiseless_eq {n₁ ι : Type*} [Fintype n₁] [DecidableEq n₁]
    [Fintype ι] [DecidableEq ι] {Q : Matrix n₁ n₁ ℝ} {Zmat : Matrix n₁ ι ℝ}
    {Dvec Yvec : n₁ → ℝ} {β : ℝ} {π : ι → ℝ}
    (hQZ : IsUnit (gramMatrix (Q * Zmat)).det)
    (hY : Yvec = β • Dvec + Zmat *ᵥ π)
    (hQD : Q *ᵥ Dvec = Dvec)
    (hDMD : Dvec ⬝ᵥ (tsciWeightMatrix Q Zmat *ᵥ Dvec) ≠ 0) :
    tsciInitialEstimator Q Zmat Dvec Yvec = β ∧
      tsciEstimator Q Zmat Dvec Yvec = β := by
  let M := tsciWeightMatrix Q Zmat
  have hM_sym : M.IsSymm := tsciWeightMatrix_isSymm Q Zmat
  have hM_pi : M *ᵥ (Zmat *ᵥ π) = 0 := tsciWeightMatrix_mulVec_transform_eq_zero hQZ π
  have hZpi_MD : (Zmat *ᵥ π) ⬝ᵥ (M *ᵥ Dvec) = 0 := by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hM_sym.eq, hM_pi, zero_dotProduct]
  have hY_MD : Yvec ⬝ᵥ (M *ᵥ Dvec) = β * (Dvec ⬝ᵥ (M *ᵥ Dvec)) := by
    rw [hY, add_dotProduct, smul_dotProduct, smul_eq_mul, hZpi_MD, add_zero]
  have hinit : tsciInitialEstimator Q Zmat Dvec Yvec = β := by
    rw [tsciInitialEstimator_def]
    change (Yvec ⬝ᵥ (M *ᵥ Dvec)) / (Dvec ⬝ᵥ (M *ᵥ Dvec)) = β
    rw [hY_MD]
    exact mul_div_cancel_right₀ β hDMD
  refine ⟨hinit, ?_⟩
  rw [tsciEstimator_def, hinit]
  have hdelta : ∀ i : n₁, (Dvec - Q *ᵥ Dvec) i = 0 := fun i ↦ by
    simp [Pi.sub_apply, hQD]
  simp [hdelta]

end TSCISampleSplit

section HigherOrderInteraction

/-- Subset family `𝒞_j = {C ⊆ {1, ..., p} | |C| = p - j}` of candidate instrument subsets of size
`p - j` (Section 3, line 496). -/
def interactionSubsets (ι : Type*) [Fintype ι] (j : ℕ) : Finset (Finset ι) :=
  Finset.univ.powersetCard (Fintype.card ι - j)

theorem interactionSubsets_def (ι : Type*) [Fintype ι] (j : ℕ) :
    interactionSubsets ι j = Finset.univ.powersetCard (Fintype.card ι - j) := by rfl

@[simp, grind =]
theorem mem_interactionSubsets_iff {ι : Type*} [Fintype ι] (j : ℕ) (C : Finset ι) :
    C ∈ interactionSubsets ι j ↔ C.card = Fintype.card ι - j := by
  simp [interactionSubsets, Finset.mem_powersetCard, Finset.subset_univ]

/-- Index family `⋃_{j < v} 𝒞_j` of all instrument subsets of cardinality `p - j` for
`0 ≤ j < v` (Section 3, lines 488–497). -/
def higherOrderInteractionIndex (ι : Type*) [Fintype ι] [DecidableEq ι] (v : ℕ) :
    Finset (Finset ι) :=
  (Finset.range v).biUnion (interactionSubsets ι)

theorem higherOrderInteractionIndex_def (ι : Type*) [Fintype ι] [DecidableEq ι] (v : ℕ) :
    higherOrderInteractionIndex ι v = (Finset.range v).biUnion (interactionSubsets ι) := by rfl

@[simp, grind =]
theorem mem_higherOrderInteractionIndex_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ℕ)
    (C : Finset ι) :
    C ∈ higherOrderInteractionIndex ι v ↔ ∃ j < v, C.card = Fintype.card ι - j := by
  simp [higherOrderInteractionIndex]

/-- Dimension formula (Section 3, line 488): for `v ≤ p + 1`, the number of higher-order
interaction instruments of order at least `v` is `∑ j ∈ Finset.range v, Nat.choose p j`. -/
theorem card_higherOrderInteractionIndex {ι : Type*} [Fintype ι] [DecidableEq ι] {v : ℕ}
    (hv : v ≤ Fintype.card ι + 1) :
    (higherOrderInteractionIndex ι v).card =
      ∑ j ∈ Finset.range v, Nat.choose (Fintype.card ι) j := by
  rw [higherOrderInteractionIndex_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_lt : j < v := Finset.mem_range.mp hj
    have hj_le : j ≤ Fintype.card ι := by omega
    rw [interactionSubsets_def, Finset.card_powersetCard, Finset.card_univ, Nat.choose_symm hj_le]
  · intro j₁ hj₁ j₂ hj₂ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro C hC₁ hC₂
    have h1 := (mem_interactionSubsets_iff j₁ C).mp hC₁
    have h2 := (mem_interactionSubsets_iff j₂ C).mp hC₂
    have hj₁_le : j₁ ≤ Fintype.card ι := by
      have := Finset.mem_range.mp hj₁
      omega
    have hj₂_le : j₂ ≤ Fintype.card ι := by
      have := Finset.mem_range.mp hj₂
      omega
    apply hne
    omega

/-- Pigeonhole intersection lemma: if `1 ≤ v ≤ #𝒱(π)` and `C ∈ higherOrderInteractionIndex ι v`,
then `C` contains at least one valid instrument. -/
theorem exists_valid_mem_of_mem_higherOrderInteractionIndex {ι : Type*} [Fintype ι]
    [DecidableEq ι] {π : ι → ℝ} {v : ℕ} (hv_pos : 1 ≤ v)
    (hv : v ≤ (validInstruments π).card)
    {C : Finset ι} (hC : C ∈ higherOrderInteractionIndex ι v) :
    ∃ k ∈ C, IsValidInstrument π k := by
  rw [mem_higherOrderInteractionIndex_iff] at hC
  obtain ⟨j, hjv, hC_card⟩ := hC
  have hv_ge_one : 1 ≤ v := hv_pos
  by_contra h_none
  push Not at h_none
  have hdisj : Disjoint C (validInstruments π) := by
    rw [Finset.disjoint_left]
    intro k hkC hkV
    rw [mem_validInstruments_iff] at hkV
    exact h_none k hkC hkV
  have hunion : (C ∪ validInstruments π).card = C.card + (validInstruments π).card :=
    Finset.card_union_of_disjoint hdisj
  have hle : (C ∪ validInstruments π).card ≤ Fintype.card ι :=
    (C ∪ validInstruments π).card_le_univ
  omega

/-- Centered higher-order interaction instrument `∏ k ∈ C, (Z_k - 𝔼[Z_k])` associated with subset
`C ⊆ {1, ..., p}` (Section 3, line 498). -/
noncomputable def interactionInstrument {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → ι → ℝ) (C : Finset ι) (ω : Ω) : ℝ :=
  ∏ k ∈ C, (Z ω k - ∫ ω', Z ω' k ∂μ)

theorem interactionInstrument_def {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → ι → ℝ) (C : Finset ι) :
    interactionInstrument μ Z C = fun ω ↦ ∏ k ∈ C, (Z ω k - ∫ ω', Z ω' k ∂μ) := by rfl

@[simp, grind =]
theorem interactionInstrument_apply {Ω ι : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → ι → ℝ) (C : Finset ι) (ω : Ω) :
    interactionInstrument μ Z C ω = ∏ k ∈ C, (Z ω k - ∫ ω', Z ω' k ∂μ) := by rfl

private lemma iIndepFun_indepFun_single_compl {Ω ι : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Z : Ω → ι → ℝ} [Finite ι]
    (hZ_indep : iIndepFun (fun k ω ↦ Z ω k) μ) (hZ_meas : ∀ k, Measurable (fun ω ↦ Z ω k))
    (k₀ : ι) :
    (fun ω ↦ Z ω k₀) ⟂ᵢ[μ] (fun ω (j : {j : ι // j ≠ k₀}) ↦ Z ω j.1) := by
  classical
  have := Fintype.ofFinite ι
  have hdisj : Disjoint ({k₀} : Finset ι) (Finset.univ.erase k₀) :=
    Finset.disjoint_singleton_left.mpr (Finset.notMem_erase k₀ _)
  have hfs := hZ_indep.indepFun_finset ({k₀} : Finset ι) (Finset.univ.erase k₀) hdisj hZ_meas
  let φ₁ : (↥({k₀} : Finset ι) → ℝ) → ℝ := fun x ↦ x ⟨k₀, Finset.mem_singleton_self k₀⟩
  let φ₂ : (↥(Finset.univ.erase k₀) → ℝ) → ({j : ι // j ≠ k₀} → ℝ) :=
    fun x j ↦ x ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ j.1⟩⟩
  have hφ₁ : Measurable φ₁ := measurable_pi_apply _
  have hφ₂ : Measurable φ₂ := measurable_pi_iff.mpr fun j ↦ measurable_pi_apply _
  exact hfs.comp hφ₁ hφ₂

/-- **Higher-order interaction orthogonality under general measurable nonlinear invalidity**
(Section 3, lines 489–510): suppose candidate instruments `(Z_k)_{k ∈ ι}` are mutually
independent, `#𝒱(π) ≥ v ≥ 1`, and `Y - β D = g(Z_{𝒱^c}) + ε` where `g` is a measurable function
of the invalid instruments alone and `𝔼[ε | Z] = 0` (covering both linear `Zᵀ π` and arbitrary
nonlinear `π(Z_{𝒱^c})`). Then for every `C ∈ higherOrderInteractionIndex ι v`,
`𝔼[h_C(Z) (Y - β D)] = 0`. -/
theorem integral_interactionInstrument_mul_residual_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [DecidableEq ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ι → ℝ} {D Y ε : Ω → ℝ} {β : ℝ} {π : ι → ℝ} {v : ℕ}
    {g : ({k : ι // ¬ IsValidInstrument π k} → ℝ) → ℝ}
    (hv_pos : 1 ≤ v) (hv : v ≤ (validInstruments π).card)
    (hZ_meas : Measurable Z)
    (hZ_indep : iIndepFun (fun k ω ↦ Z ω k) μ)
    (hZ_int : ∀ k : ι, Integrable (fun ω ↦ Z ω k) μ)
    (hg_meas : Measurable g)
    (h_outcome : ∀ ω : Ω, Y ω - β * D ω =
      g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦ Z ω k.1) + ε ω)
    (hε_int : Integrable ε μ)
    (hε_ce : condExpGiven Z ε μ =ᵐ[μ] 0)
    (hprod_int : ∀ S : Finset ι, Integrable (fun ω ↦
      (∏ k ∈ S, (Z ω k - ∫ ω', Z ω' k ∂μ)) *
        g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦ Z ω k.1)) μ)
    (hprod_ε_int : ∀ S : Finset ι,
      Integrable (fun ω ↦ (∏ k ∈ S, (Z ω k - ∫ ω', Z ω' k ∂μ)) * ε ω) μ)
    {C : Finset ι} (hC : C ∈ higherOrderInteractionIndex ι v) :
    ∫ ω, interactionInstrument μ Z C ω * (Y ω - β * D ω) ∂μ = 0 := by
  classical
  obtain ⟨k₀, hk₀C, hk₀_valid⟩ :=
    exists_valid_mem_of_mem_higherOrderInteractionIndex hv_pos hv hC
  have hZ_comp_meas : ∀ k : ι, Measurable (fun ω ↦ Z ω k) :=
    fun k ↦ (measurable_pi_apply k).comp hZ_meas
  let hC_fun : Ω → ℝ := interactionInstrument μ Z C
  have hhC_comap : AEStronglyMeasurable[MeasurableSpace.comap Z inferInstance] hC_fun μ := by
    let ψ : (ι → ℝ) → ℝ := fun z ↦ ∏ k ∈ C, (z k - ∫ ω', Z ω' k ∂μ)
    have hψ : Measurable ψ :=
      Finset.measurable_prod C fun k _ ↦ (measurable_pi_apply k).sub measurable_const
    have hcomp : hC_fun = ψ ∘ Z := rfl
    rw [hcomp]
    exact (hψ.comp (comap_measurable Z)).stronglyMeasurable.aestronglyMeasurable
  have hε_term : ∫ ω, hC_fun ω * ε ω ∂μ = 0 := by
    have hce : μ[fun ω ↦ hC_fun ω * ε ω | MeasurableSpace.comap Z inferInstance] =ᵐ[μ] 0 := by
      have hpull := MeasureTheory.condExp_mul_of_aestronglyMeasurable_left hhC_comap
        (hprod_ε_int C) hε_int
      have hε_ce' : μ[ε | MeasurableSpace.comap Z inferInstance] =ᵐ[μ] 0 := by
        simpa only [condExpGiven_def] using hε_ce
      filter_upwards [hpull, hε_ce'] with ω h1 h2
      simp only [Pi.mul_apply, Pi.zero_apply] at h1 h2
      change μ[hC_fun * ε | MeasurableSpace.comap Z inferInstance] ω = 0
      rw [h1, h2, mul_zero]
    calc
      ∫ ω, hC_fun ω * ε ω ∂μ
        = ∫ ω, μ[fun ω' ↦ hC_fun ω' * ε ω' | MeasurableSpace.comap Z inferInstance] ω ∂μ :=
          (integral_condExp (μ := μ) hZ_meas.comap_le).symm
      _ = ∫ _, (0 : ℝ) ∂μ := integral_congr_ae hce
      _ = 0 := integral_zero _ _
  have hg_term : ∫ ω, hC_fun ω *
      g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦ Z ω k.1) ∂μ = 0 := by
    let φ₁ : ℝ → ℝ := fun z ↦ z - ∫ ω', Z ω' k₀ ∂μ
    let φ₂ : ({j : ι // j ≠ k₀} → ℝ) → ℝ := fun zRest ↦
      (∏ k ∈ C.erase k₀,
        ((if h : k = k₀ then 0 else zRest ⟨k, h⟩) - ∫ ω', Z ω' k ∂μ)) *
        g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦
          if h : k.1 = k₀ then absurd (h ▸ hk₀_valid) k.2 else zRest ⟨k.1, h⟩)
    have hφ₁ : Measurable φ₁ := measurable_id.sub measurable_const
    have hφ₂ : Measurable φ₂ := by
      refine (Finset.measurable_prod (C.erase k₀) fun k _ ↦ ?_).mul ?_
      · by_cases hk : k = k₀
        · subst hk; simp only [↓reduceDIte]; exact measurable_const.sub measurable_const
        · simp only [hk, ↓reduceDIte]; exact (measurable_pi_apply _).sub measurable_const
      · refine hg_meas.comp (measurable_pi_iff.mpr fun k ↦ ?_)
        have hne : k.1 ≠ k₀ := fun h ↦ k.2 (h ▸ hk₀_valid)
        simp only [hne, ↓reduceDIte]
        exact measurable_pi_apply _
    have hindep_split :
        (fun ω ↦ Z ω k₀) ⟂ᵢ[μ] (fun ω (j : {j : ι // j ≠ k₀}) ↦ Z ω j.1) :=
      iIndepFun_indepFun_single_compl hZ_indep hZ_comp_meas k₀
    have hindep_prod := hindep_split.comp hφ₁ hφ₂
    have hY_eq : ∀ ω, φ₂ (fun j ↦ Z ω j.1) =
        (∏ k ∈ C.erase k₀, (Z ω k - ∫ ω', Z ω' k ∂μ)) *
          g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦ Z ω k.1) := by
      intro ω
      simp only [φ₂]
      congr 1
      · refine Finset.prod_congr rfl fun k hk ↦ ?_
        have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
        simp [hne]
      · refine congrArg g (funext fun k ↦ ?_)
        have hne : k.1 ≠ k₀ := fun h ↦ k.2 (h ▸ hk₀_valid)
        simp [hne]
    have hprod_eq : (fun ω ↦ hC_fun ω *
        g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦ Z ω k.1)) =
        fun ω ↦ (φ₁ ∘ fun ω' ↦ Z ω' k₀) ω *
          (φ₂ ∘ fun ω' (j : {j : ι // j ≠ k₀}) ↦ Z ω' j.1) ω := by
      ext ω
      simp only [Function.comp_apply, hY_eq ω]
      change (∏ k ∈ C, (Z ω k - ∫ ω', Z ω' k ∂μ)) *
          g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦ Z ω k.1) =
        (Z ω k₀ - ∫ ω', Z ω' k₀ ∂μ) *
          ((∏ k ∈ C.erase k₀, (Z ω k - ∫ ω', Z ω' k ∂μ)) *
            g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦ Z ω k.1))
      rw [← Finset.mul_prod_erase C (fun k ↦ Z ω k - ∫ ω', Z ω' k ∂μ) hk₀C, mul_assoc]
    have hm₁ : AEStronglyMeasurable (φ₁ ∘ fun ω ↦ Z ω k₀) μ :=
      (hφ₁.comp (hZ_comp_meas k₀)).stronglyMeasurable.aestronglyMeasurable
    have hm₂ : AEStronglyMeasurable (φ₂ ∘ fun ω (j : {j : ι // j ≠ k₀}) ↦ Z ω j.1) μ := by
      have hm_vec : Measurable (fun ω (j : {j : ι // j ≠ k₀}) ↦ Z ω j.1) :=
        measurable_pi_iff.mpr fun j ↦ hZ_comp_meas j.1
      exact (hφ₂.comp hm_vec).stronglyMeasurable.aestronglyMeasurable
    have hmean0 : ∫ ω, (φ₁ ∘ fun ω' ↦ Z ω' k₀) ω ∂μ = 0 := by
      dsimp only [Function.comp_def, φ₁]
      rw [integral_sub (hZ_int k₀) (integrable_const _), integral_const]
      simp [sub_self]
    rw [hprod_eq, hindep_prod.integral_fun_mul_eq_mul_integral hm₁ hm₂]
    change (∫ ω, (φ₁ ∘ fun ω' ↦ Z ω' k₀) ω ∂μ) *
      (∫ ω, (φ₂ ∘ fun ω' (j : {j : ι // j ≠ k₀}) ↦ Z ω' j.1) ω ∂μ) = 0
    rw [hmean0, zero_mul]
  have hsep : (fun ω ↦ interactionInstrument μ Z C ω * (Y ω - β * D ω)) =
      fun ω ↦ hC_fun ω * g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦ Z ω k.1) +
        hC_fun ω * ε ω := by
    ext ω
    rw [h_outcome ω, mul_add]
  have hsep_int : ∫ ω, interactionInstrument μ Z C ω * (Y ω - β * D ω) ∂μ =
      ∫ ω, hC_fun ω * g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦ Z ω k.1) +
        hC_fun ω * ε ω ∂μ :=
    congrArg (integral μ) hsep
  have hadd : ∫ ω, hC_fun ω * g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦ Z ω k.1) +
        hC_fun ω * ε ω ∂μ =
      (∫ ω, hC_fun ω * g (fun k : {k : ι // ¬ IsValidInstrument π k} ↦ Z ω k.1) ∂μ) +
        ∫ ω, hC_fun ω * ε ω ∂μ :=
    integral_add (hprod_int C) (hprod_ε_int C)
  rw [hsep_int, hadd, hg_term, hε_term, add_zero]

/-- **Unique identification via higher-order G-estimation** (Equation `\ref{eq:sun_esteq}`):
assuming the orthogonality equations `𝔼[h_C(Z) (Y - β D)] = 0` hold at the true `β` and at least
one interaction instrument `h_{C₀}(Z)` is correlated with `D` (`𝔼[h_{C₀}(Z) D] ≠ 0`), `β` is the
unique solution to `∀ C ∈ higherOrderInteractionIndex ι v, 𝔼[h_C(Z) (Y - b D)] = 0`. -/
theorem gEstimation_unique_identification {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [DecidableEq ι] {μ : Measure Ω} {Z : Ω → ι → ℝ} {D Y : Ω → ℝ} {v : ℕ} {β : ℝ}
    (h_int_Y : ∀ C ∈ higherOrderInteractionIndex ι v,
      Integrable (fun ω ↦ interactionInstrument μ Z C ω * Y ω) μ)
    (h_int_D : ∀ C ∈ higherOrderInteractionIndex ι v,
      Integrable (fun ω ↦ interactionInstrument μ Z C ω * D ω) μ)
    (h_moment : ∀ C ∈ higherOrderInteractionIndex ι v,
      ∫ ω, interactionInstrument μ Z C ω * (Y ω - β * D ω) ∂μ = 0)
    (h_rel : ∃ C ∈ higherOrderInteractionIndex ι v,
      ∫ ω, interactionInstrument μ Z C ω * D ω ∂μ ≠ 0) :
    ∀ b : ℝ,
      (∀ C ∈ higherOrderInteractionIndex ι v,
        ∫ ω, interactionInstrument μ Z C ω * (Y ω - b * D ω) ∂μ = 0) ↔ b = β := by
  intro b
  constructor
  · intro hb
    obtain ⟨C, hC, hC_rel⟩ := h_rel
    have hsplit : ∀ c : ℝ,
        ∫ ω, interactionInstrument μ Z C ω * (Y ω - c * D ω) ∂μ =
          (∫ ω, interactionInstrument μ Z C ω * Y ω ∂μ) -
            c * (∫ ω, interactionInstrument μ Z C ω * D ω ∂μ) := by
      intro c
      have hpt : (fun ω ↦ interactionInstrument μ Z C ω * (Y ω - c * D ω)) =
          fun ω ↦ interactionInstrument μ Z C ω * Y ω -
            c * (interactionInstrument μ Z C ω * D ω) := by
        ext ω
        ring
      rw [hpt, integral_sub (h_int_Y C hC) ((h_int_D C hC).const_mul c), integral_const_mul]
    have hb_eq := (hsplit b).symm.trans (hb C hC)
    have hβ_eq := (hsplit β).symm.trans (h_moment C hC)
    have hdiff : (b - β) * (∫ ω, interactionInstrument μ Z C ω * D ω ∂μ) = 0 := by linarith
    rcases mul_eq_zero.mp hdiff with hsub | h0
    · exact sub_eq_zero.mp hsub
    · exact absurd h0 hC_rel
  · rintro rfl
    exact h_moment

section TwoInstrumentExample

/-- For `p = 2` instruments (`Fin 2`) and `v = 1`, `higherOrderInteractionIndex (Fin 2) 1` is the
singleton `{Finset.univ}` of cardinality `1` (Section 3, lines 505–506). -/
theorem higherOrderInteractionIndex_finTwo_one :
    higherOrderInteractionIndex (Fin 2) 1 = {Finset.univ} ∧
      (higherOrderInteractionIndex (Fin 2) 1).card = 1 := by
  have hset : higherOrderInteractionIndex (Fin 2) 1 = {Finset.univ} := by
    ext C
    simp only [mem_higherOrderInteractionIndex_iff, Nat.lt_one_iff, exists_eq_left,
      Fintype.card_fin, Nat.sub_zero, Finset.mem_singleton]
    constructor
    · intro hcard
      exact Finset.eq_univ_of_card C (by simpa using hcard)
    · rintro rfl
      simp
  refine ⟨hset, ?_⟩
  rw [hset, Finset.card_singleton]

/-- Specialization of `interactionInstrument` to `p = 2, v = 1`:
`h^{[1]}(Z) = (Z_0 - 𝔼[Z_0]) * (Z_1 - 𝔼[Z_1])`. -/
theorem interactionInstrument_finTwo_univ {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (Z : Ω → Fin 2 → ℝ) (ω : Ω) :
    interactionInstrument μ Z Finset.univ ω =
      (Z ω 0 - ∫ ω', Z ω' 0 ∂μ) * (Z ω 1 - ∫ ω', Z ω' 1 ∂μ) := by
  simp [interactionInstrument_apply, Fin.prod_univ_two]

/-- Sample G-estimation interaction estimator `\hat{\beta}_{\rm g}^{[1]}` for two instruments and
`v = 1` (Section 3, line 514):
`∑ i, (Z_i - \bar{Z}) (Z'_i - \bar{Z}') Y_i / ∑ i, (Z_i - \bar{Z}) (Z'_i - \bar{Z}') D_i`. -/
noncomputable def gInteractionEstimatorTwo {n : Type*} [Fintype n]
    (Z₁ Z₂ D Y : n → ℝ) : ℝ :=
  let Zbar₁ := (∑ i : n, Z₁ i) / (Fintype.card n : ℝ)
  let Zbar₂ := (∑ i : n, Z₂ i) / (Fintype.card n : ℝ)
  (∑ i : n, (Z₁ i - Zbar₁) * (Z₂ i - Zbar₂) * Y i) /
    (∑ i : n, (Z₁ i - Zbar₁) * (Z₂ i - Zbar₂) * D i)

theorem gInteractionEstimatorTwo_def {n : Type*} [Fintype n]
    (Z₁ Z₂ D Y : n → ℝ) :
    gInteractionEstimatorTwo Z₁ Z₂ D Y =
      (∑ i : n, (Z₁ i - (∑ j : n, Z₁ j) / (Fintype.card n : ℝ)) *
          (Z₂ i - (∑ j : n, Z₂ j) / (Fintype.card n : ℝ)) * Y i) /
        (∑ i : n, (Z₁ i - (∑ j : n, Z₁ j) / (Fintype.card n : ℝ)) *
          (Z₂ i - (∑ j : n, Z₂ j) / (Fintype.card n : ℝ)) * D i) := by rfl

end TwoInstrumentExample

end HigherOrderInteraction

end Papers.arxiv_2407_19558

end
