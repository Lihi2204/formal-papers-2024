module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "On the role of
   parametrization in models with a misspecified nuisance component", arXiv:2402.05708,
   https://arxiv.org/abs/2402.05708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.FisherInfo
public import Papers.arxiv_2402_05708.InformationOrthog

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.WithDensity
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Bartlett Second Identity, Sandwich Covariance, and Orthogonal Variance Collapse

This module formalizes the inferential discussion of Battey and Reid (`arXiv:2402.05708`, §3.1,
`eqSandwich`) under standard Lean axioms: Bartlett's first and second identities under the assumed
model (`-ǐ(ψ₀, lam₀) + q̌(ψ₀, lam₀) = 0`), differentiability of the expected score vector with
derivative `-fisherInfoMatrix`, general sandwich asymptotic normality
`r i • (ψ_hat i ω - ψStar) →_d N(0, (i⁻¹ q i⁻¹)_{ψψ})`, and block-diagonal collapse under
`IsMOrthogonalAt` together with recovery of `i^{ψψ}` when `q_{ψψ} i^{ψψ} = I`.

## Main declarations

- `assumedModel_bartlett_identities`: Bartlett's first identity
  `expectedScorePsi = 0`, `expectedScoreLambda = 0`, `expectedScoreVec = 0`, and second identity
  `-assumedFisherInfoMatrix + assumedOuterScoreMatrix = 0` under a `C²` exponential-density model.
- `hasFDerivAt_expectedScoreVec`: Fréchet differentiability of `expectedScoreVec μ ℓ` at
  `(ψ₀, lam₀)` with Jacobian `Matrix.toEuclideanCLM (-(fisherInfoMatrix μ ℓ ψ₀ lam₀))`.
- `sandwich_asymptotic_normality`: marginal sandwich asymptotic normality
  `TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l W_psi P P''` with covariance
  `(i_mat⁻¹ * q_mat * i_mat⁻¹).toBlocks₁₁`.
- `sandwich_asymptotic_normality_of_orthogonal`: derives `i_pl = 0`, `i_lp = 0`, invertibility of
  `fisherInfoMatrix`, and orthogonal sandwich collapse `(i_pp⁻¹ * q_{ψψ} * i_pp⁻¹)` from
  `IsMOrthogonalAt`.
- `sandwich_asymptotic_normality_of_orthogonal_recovery`: recovery of asymptotic covariance
  `i_mat⁻¹.toBlocks₁₁` under `IsMOrthogonalAt` and `q_{ψψ} i^{ψψ} = 1`.

## Source correspondence

- `main.tex:589-596`: `assumedModel_bartlett_identities`.
- `main.tex:601-605`: `hasFDerivAt_expectedScoreVec`,
  `sandwich_asymptotic_normality`.
- `main.tex:607-611`: `sandwich_asymptotic_normality_of_orthogonal`,
  `sandwich_asymptotic_normality_of_orthogonal_recovery`.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Matrix ENNReal

public section

private lemma clm_endo_eq_of_apply_single {ι : Type*} [Finite ι] [DecidableEq ι]
    {T₁ T₂ : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι}
    (h : ∀ a b : ι, T₁ (EuclideanSpace.single b 1) a = T₂ (EuclideanSpace.single b 1) a) :
    T₁ = T₂ := by
  have := Fintype.ofFinite ι
  apply ContinuousLinearMap.coe_inj.mp
  apply (EuclideanSpace.basisFun ι ℝ).toBasis.ext
  intro b
  ext a
  simpa [EuclideanSpace.basisFun_apply] using h a b

private noncomputable def sumInlCLM {p q : Type*} [Fintype p] [Fintype q] :
    EuclideanSpace ℝ p →L[ℝ] EuclideanSpace ℝ (p ⊕ q) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ p) (EuclideanSpace ℝ q))

private noncomputable def sumInrCLM {p q : Type*} [Fintype p] [Fintype q] :
    EuclideanSpace ℝ q →L[ℝ] EuclideanSpace ℝ (p ⊕ q) :=
  (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ p) (EuclideanSpace ℝ q))

private lemma sumEquivProd_symm_eq_add {p q : Type*} [Fintype p] [Fintype q]
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)).symm (ψ, lam) =
      sumInlCLM ψ + sumInrCLM lam := by
  simp only [sumInlCLM, sumInrCLM, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearMap.inl_apply,
    ContinuousLinearMap.inr_apply, ← map_add, Prod.mk_add_mk, add_zero, zero_add]

private lemma sumPair_eval {p q : Type*} [Fintype p] [Fintype q] {α : Type*}
    (f : EuclideanSpace ℝ p → EuclideanSpace ℝ q → α)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    f (EuclideanSpace.sumEquivProd (sumInlCLM ψ + sumInrCLM lam)).1
      (EuclideanSpace.sumEquivProd (sumInlCLM ψ + sumInrCLM lam)).2 = f ψ lam := by
  rw [← sumEquivProd_symm_eq_add, ContinuousLinearEquiv.apply_symm_apply]

private lemma sumInlCLM_single {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (j : p) :
    (sumInlCLM (p := p) (q := q)) (EuclideanSpace.single j 1) =
      EuclideanSpace.single (Sum.inl j) 1 := by
  ext a
  rcases a with j' | k' <;>
    simp [sumInlCLM, EuclideanSpace.sumEquivProd, EuclideanSpace.single, PiLp.single_apply]

private lemma sumInrCLM_single {p q : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] (k : q) :
    (sumInrCLM (p := p) (q := q)) (EuclideanSpace.single k 1) =
      EuclideanSpace.single (Sum.inr k) 1 := by
  ext a
  rcases a with j' | k' <;>
    simp [sumInrCLM, EuclideanSpace.sumEquivProd, EuclideanSpace.single, PiLp.single_apply]

private noncomputable def evalSingleCLM {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (EuclideanSpace ℝ ι →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ ι :=
  ((EuclideanSpace.equiv ι ℝ).symm.toContinuousLinearMap).comp
    (ContinuousLinearMap.pi fun a ↦
      ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single a (1 : ℝ)))

private lemma evalSingleCLM_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : EuclideanSpace ℝ ι →L[ℝ] ℝ) (a : ι) :
    evalSingleCLM T a = T (EuclideanSpace.single a 1) := by
  change ((EuclideanSpace.equiv ι ℝ).symm fun i ↦ T (EuclideanSpace.single i 1)) a = _
  rfl

private lemma neg_inv_eq_inv_neg {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : IsUnit A) : (-A)⁻¹ = -A⁻¹ := by
  cases hA.nonempty_invertible
  refine Matrix.inv_eq_left_inv ?_
  rw [Matrix.neg_mul, Matrix.mul_neg, neg_neg, ← Matrix.invOf_eq_nonsing_inv, invOf_mul_self]

private lemma isUnit_fisherInfoMatrix_of_orthogonal {p q 𝒴 : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴] {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ : EuclideanSpace ℝ p} {lam : EuclideanSpace ℝ q}
    (hC2 : ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψ, lam)))
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) lam) μ)
    (horth : IsMOrthogonalAt μ ℓ ψ lam)
    (hpp : IsUnit (fisherInfoPsiPsi μ ℓ ψ lam))
    (hll : IsUnit (fisherInfoLamLam μ ℓ ψ lam)) :
    fisherInfoPsiLam μ ℓ ψ lam = 0 ∧
    fisherInfoLamPsi μ ℓ ψ lam = 0 ∧
    fisherInfoMatrix μ ℓ ψ lam =
      blockInfo (fisherInfoPsiPsi μ ℓ ψ lam) 0 0 (fisherInfoLamLam μ ℓ ψ lam) ∧
    IsUnit (fisherInfoMatrix μ ℓ ψ lam) := by
  have hpl : fisherInfoPsiLam μ ℓ ψ lam = 0 := fisherInfoPsiLam_eq_zero_of_isMOrthogonalAt horth
  have hlp : fisherInfoLamPsi μ ℓ ψ lam = 0 :=
    fisherInfoLamPsi_eq_zero_of_isMOrthogonalAt horth hC2 hy_pl
  have hmat : fisherInfoMatrix μ ℓ ψ lam =
      blockInfo (fisherInfoPsiPsi μ ℓ ψ lam) 0 0 (fisherInfoLamLam μ ℓ ψ lam) := by
    rw [fisherInfoMatrix_def, hpl, hlp]
  have hunit : IsUnit (fisherInfoMatrix μ ℓ ψ lam) := by
    rw [hmat, blockInfo_def]
    exact Matrix.isUnit_fromBlocks_zero₂₁.mpr ⟨hpp, hll⟩
  exact ⟨hpl, hlp, hmat, hunit⟩

section BartlettIdentities

private lemma bartlett_first_order {E 𝒴 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace 𝒴] {μ₀ : Measure 𝒴} {L : E → 𝒴 → ℝ} {θ₀ : E} {δ : ℝ}
    (hprob : ∀ θ ∈ Metric.ball θ₀ δ,
      IsProbabilityMeasure (μ₀.withDensity fun y ↦ ENNReal.ofReal (Real.exp (L θ y))))
    (hC2 : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball θ₀ δ, ContDiffAt ℝ 2 (fun θ' ↦ L θ' y) θ)
    (hL_meas : ∀ θ ∈ Metric.ball θ₀ δ, AEStronglyMeasurable (fun y ↦ L θ y) μ₀)
    (hfd_meas : ∀ θ ∈ Metric.ball θ₀ δ,
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun θ' ↦ L θ' y) θ) μ₀)
    {b₁ : 𝒴 → ℝ} (hb₁_int : Integrable b₁ μ₀)
    (hb₁ : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball θ₀ δ,
      Real.exp (L θ y) * ‖fderiv ℝ (fun θ' ↦ L θ' y) θ‖ ≤ b₁ y) :
    ∀ θ ∈ Metric.ball θ₀ δ,
      ∫ y, Real.exp (L θ y) • fderiv ℝ (fun θ' ↦ L θ' y) θ ∂μ₀ = 0 := by
  intro θ hθ
  have hdens : ∀ θ' ∈ Metric.ball θ₀ δ,
      AEMeasurable (fun y ↦ ENNReal.ofReal (Real.exp (L θ' y))) μ₀ := fun θ' hθ' ↦
    (ENNReal.continuous_ofReal.comp Real.continuous_exp).measurable.comp_aemeasurable
      (hL_meas θ' hθ').aemeasurable
  have hexp_int : Integrable (fun y ↦ Real.exp (L θ y)) μ₀ := by
    have : IsProbabilityMeasure (μ₀.withDensity fun y ↦ ENNReal.ofReal (Real.exp (L θ y))) :=
      hprob θ hθ
    have h1 : Integrable (fun _ : 𝒴 ↦ (1 : ℝ))
        (μ₀.withDensity fun y ↦ ENNReal.ofReal (Real.exp (L θ y))) := integrable_const 1
    rw [integrable_withDensity_iff_integrable_smul₀' (hdens θ hθ)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)] at h1
    refine h1.congr (Eventually.of_forall fun y ↦ ?_)
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hexp_one : ∀ θ' ∈ Metric.ball θ₀ δ, ∫ y, Real.exp (L θ' y) ∂μ₀ = 1 := by
    intro θ' hθ'
    have : IsProbabilityMeasure (μ₀.withDensity fun y ↦ ENNReal.ofReal (Real.exp (L θ' y))) :=
      hprob θ' hθ'
    have hint_eq := integral_withDensity_eq_integral_toReal_smul₀ (hdens θ' hθ')
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (fun _ : 𝒴 ↦ (1 : ℝ))
    have h1 : ∫ y : 𝒴, (1 : ℝ) ∂(μ₀.withDensity fun y ↦ ENNReal.ofReal (Real.exp (L θ' y))) =
        1 := by
      rw [integral_const, smul_eq_mul, mul_one, probReal_univ]
    rw [h1] at hint_eq
    calc ∫ y, Real.exp (L θ' y) ∂μ₀
        = ∫ y, (ENNReal.ofReal (Real.exp (L θ' y))).toReal • (1 : ℝ) ∂μ₀ := by
          congr 1; funext y; simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
      _ = 1 := hint_eq.symm
  have hball_nhds : Metric.ball θ₀ δ ∈ 𝓝 θ := Metric.isOpen_ball.mem_nhds hθ
  have hF_meas : ∀ᶠ θ' in 𝓝 θ, AEStronglyMeasurable (fun y ↦ Real.exp (L θ' y)) μ₀ :=
    Filter.Eventually.mono hball_nhds fun θ' hθ' ↦
      Real.continuous_exp.comp_aestronglyMeasurable (hL_meas θ' hθ')
  have hD1_meas : AEStronglyMeasurable
      (fun y ↦ Real.exp (L θ y) • fderiv ℝ (fun θ' ↦ L θ' y) θ) μ₀ :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hL_meas θ hθ)).smul (hfd_meas θ hθ)
  have h_bound : ∀ᵐ y ∂μ₀, ∀ θ' ∈ Metric.ball θ₀ δ,
      ‖Real.exp (L θ' y) • fderiv ℝ (fun θ'' ↦ L θ'' y) θ'‖ ≤ b₁ y := by
    filter_upwards [hb₁] with y hy θ' hθ'
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hy θ' hθ'
  have h_diff : ∀ᵐ y ∂μ₀, ∀ θ' ∈ Metric.ball θ₀ δ,
      HasFDerivAt (fun θ'' ↦ Real.exp (L θ'' y))
        (Real.exp (L θ' y) • fderiv ℝ (fun θ'' ↦ L θ'' y) θ') θ' := by
    filter_upwards [hC2] with y hy θ' hθ'
    have hLd := (hy θ' hθ').differentiableAt (by norm_num)
    have hc := (Real.hasDerivAt_exp (L θ' y)).hasFDerivAt.comp θ' hLd.hasFDerivAt
    have heq : (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (L θ' y))).comp
        (fderiv ℝ (fun θ'' ↦ L θ'' y) θ') =
        Real.exp (L θ' y) • fderiv ℝ (fun θ'' ↦ L θ'' y) θ' := by
      ext v
      change (fderiv ℝ (fun θ'' ↦ L θ'' y) θ') v * Real.exp (L θ' y) =
        Real.exp (L θ' y) * (fderiv ℝ (fun θ'' ↦ L θ'' y) θ') v
      exact mul_comm _ _
    exact heq ▸ hc
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le hball_nhds hF_meas hexp_int hD1_meas
    h_bound hb₁_int h_diff
  have hconst : (fun θ' ↦ ∫ y, Real.exp (L θ' y) ∂μ₀) =ᶠ[𝓝 θ] fun _ ↦ (1 : ℝ) :=
    Filter.Eventually.mono hball_nhds fun θ' hθ' ↦ hexp_one θ' hθ'
  exact (hder.congr_of_eventuallyEq hconst.symm).unique (hasFDerivAt_const (1 : ℝ) θ)

private lemma bartlett_second_order {E 𝒴 : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace 𝒴] {μ₀ : Measure 𝒴} {L : E → 𝒴 → ℝ} {θ₀ : E} {δ : ℝ} (hδ : 0 < δ)
    (hC2 : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball θ₀ δ, ContDiffAt ℝ 2 (fun θ' ↦ L θ' y) θ)
    (hL_meas : ∀ θ ∈ Metric.ball θ₀ δ, AEStronglyMeasurable (fun y ↦ L θ y) μ₀)
    (hfd_meas : ∀ θ ∈ Metric.ball θ₀ δ,
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun θ' ↦ L θ' y) θ) μ₀)
    (hfd2_meas : AEStronglyMeasurable
      (fun y ↦ fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀) μ₀)
    {b₁ bHess bSq : 𝒴 → ℝ}
    (hb₁_int : Integrable b₁ μ₀) (hbHess_int : Integrable bHess μ₀) (hbSq_int : Integrable bSq μ₀)
    (hb₁ : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball θ₀ δ,
      Real.exp (L θ y) * ‖fderiv ℝ (fun θ' ↦ L θ' y) θ‖ ≤ b₁ y)
    (hbHess : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball θ₀ δ,
      Real.exp (L θ y) * ‖fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ‖ ≤ bHess y)
    (hbSq : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball θ₀ δ,
      Real.exp (L θ y) * ‖fderiv ℝ (fun θ' ↦ L θ' y) θ‖ ^ 2 ≤ bSq y)
    (hD1_zero : ∀ θ ∈ Metric.ball θ₀ δ,
      ∫ y, Real.exp (L θ y) • fderiv ℝ (fun θ' ↦ L θ' y) θ ∂μ₀ = 0) :
    let ν₀ := μ₀.withDensity fun y ↦ ENNReal.ofReal (Real.exp (L θ₀ y))
    Integrable (fun y ↦ fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀) ν₀ ∧
    Integrable (fun y ↦
      (fderiv ℝ (fun θ' ↦ L θ' y) θ₀).smulRight (fderiv ℝ (fun θ' ↦ L θ' y) θ₀)) ν₀ ∧
    ∫ y, (fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀ +
      (fderiv ℝ (fun θ' ↦ L θ' y) θ₀).smulRight (fderiv ℝ (fun θ' ↦ L θ' y) θ₀)) ∂ν₀ = 0 := by
  intro ν₀
  have hθ₀_ball : θ₀ ∈ Metric.ball θ₀ δ := Metric.mem_ball_self hδ
  have hdens₀ : AEMeasurable (fun y ↦ ENNReal.ofReal (Real.exp (L θ₀ y))) μ₀ :=
    (ENNReal.continuous_ofReal.comp Real.continuous_exp).measurable.comp_aemeasurable
      (hL_meas θ₀ hθ₀_ball).aemeasurable
  let D₁ : E → 𝒴 → E →L[ℝ] ℝ := fun θ y ↦ Real.exp (L θ y) • fderiv ℝ (fun θ' ↦ L θ' y) θ
  let D₂ : E → 𝒴 → E →L[ℝ] (E →L[ℝ] ℝ) := fun θ y ↦
    Real.exp (L θ y) • fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ +
      (Real.exp (L θ y) • fderiv ℝ (fun θ' ↦ L θ' y) θ).smulRight
        (fderiv ℝ (fun θ' ↦ L θ' y) θ)
  have hD1_meas : ∀ θ ∈ Metric.ball θ₀ δ, AEStronglyMeasurable (fun y ↦ D₁ θ y) μ₀ :=
    fun θ hθ ↦ (Real.continuous_exp.comp_aestronglyMeasurable (hL_meas θ hθ)).smul
      (hfd_meas θ hθ)
  have hD1_int₀ : Integrable (fun y ↦ D₁ θ₀ y) μ₀ := by
    refine hb₁_int.mono' (hD1_meas θ₀ hθ₀_ball) ?_
    filter_upwards [hb₁] with y hy
    rw [show ‖D₁ θ₀ y‖ = Real.exp (L θ₀ y) * ‖fderiv ℝ (fun θ'' ↦ L θ'' y) θ₀‖ by
      rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]]
    exact hy θ₀ hθ₀_ball
  have hBsmul_cont : Continuous (fun pr : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ) ↦
      ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ) pr.1 pr.2) :=
    (ContinuousLinearMap.smulRightL ℝ E (E →L[ℝ] ℝ)).continuous₂
  have hS_meas_μ₀ : AEStronglyMeasurable (fun y ↦
      (Real.exp (L θ₀ y) • fderiv ℝ (fun θ' ↦ L θ' y) θ₀).smulRight
        (fderiv ℝ (fun θ' ↦ L θ' y) θ₀)) μ₀ :=
    hBsmul_cont.comp_aestronglyMeasurable ((hD1_meas θ₀ hθ₀_ball).prodMk (hfd_meas θ₀ hθ₀_ball))
  have hD2_meas : AEStronglyMeasurable (fun y ↦ D₂ θ₀ y) μ₀ :=
    ((Real.continuous_exp.comp_aestronglyMeasurable (hL_meas θ₀ hθ₀_ball)).smul hfd2_meas).add
      hS_meas_μ₀
  have hball_nhds₀ : Metric.ball θ₀ δ ∈ 𝓝 θ₀ := Metric.isOpen_ball.mem_nhds hθ₀_ball
  have hD1_meas_ev : ∀ᶠ θ in 𝓝 θ₀, AEStronglyMeasurable (fun y ↦ D₁ θ y) μ₀ :=
    Filter.Eventually.mono hball_nhds₀ fun θ hθ ↦ hD1_meas θ hθ
  have h_bound₂ : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball θ₀ δ, ‖D₂ θ y‖ ≤ bHess y + bSq y := by
    filter_upwards [hbHess, hbSq] with y hyH hyS θ hθ
    have hexp_nn : 0 ≤ Real.exp (L θ y) := (Real.exp_pos _).le
    have h1 : ‖Real.exp (L θ y) • fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ‖ ≤ bHess y := by
      rw [norm_smul, Real.norm_of_nonneg hexp_nn]; exact hyH θ hθ
    have h2 : ‖(Real.exp (L θ y) • fderiv ℝ (fun θ' ↦ L θ' y) θ).smulRight
        (fderiv ℝ (fun θ' ↦ L θ' y) θ)‖ ≤ bSq y := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_of_nonneg hexp_nn,
        mul_assoc, ← sq]
      exact hyS θ hθ
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  have h_diff₂ : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball θ₀ δ,
      HasFDerivAt (fun θ' ↦ D₁ θ' y) (D₂ θ y) θ := by
    filter_upwards [hC2] with y hy θ hθ
    have hc2 := hy θ hθ
    have hLd : DifferentiableAt ℝ (fun θ' ↦ L θ' y) θ := hc2.differentiableAt (by norm_num)
    have hL2d : DifferentiableAt ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ :=
      (hc2.fderiv_right (by norm_num)).differentiableAt one_ne_zero
    have hu : HasFDerivAt (fun θ' ↦ Real.exp (L θ' y)) (D₁ θ y) θ := by
      have hc := (Real.hasDerivAt_exp (L θ y)).hasFDerivAt.comp θ hLd.hasFDerivAt
      have heq : (ContinuousLinearMap.toSpanSingleton ℝ (Real.exp (L θ y))).comp
          (fderiv ℝ (fun θ' ↦ L θ' y) θ) = D₁ θ y := by
        ext v
        change (fderiv ℝ (fun θ' ↦ L θ' y) θ) v * Real.exp (L θ y) =
          Real.exp (L θ y) * (fderiv ℝ (fun θ' ↦ L θ' y) θ) v
        exact mul_comm _ _
      exact heq ▸ hc
    exact hu.smul hL2d.hasFDerivAt
  have hder₂ := hasFDerivAt_integral_of_dominated_of_fderiv_le hball_nhds₀ hD1_meas_ev
    hD1_int₀ hD2_meas h_bound₂ (hbHess_int.add hbSq_int) h_diff₂
  have hD1_const : (fun θ ↦ ∫ y, D₁ θ y ∂μ₀) =ᶠ[𝓝 θ₀] fun _ ↦ 0 :=
    Filter.Eventually.mono hball_nhds₀ fun θ hθ ↦ hD1_zero θ hθ
  have hD2_zero : ∫ y, D₂ θ₀ y ∂μ₀ = 0 :=
    (hder₂.congr_of_eventuallyEq hD1_const.symm).unique (hasFDerivAt_const (0 : _) θ₀)
  have hH_int : Integrable (fun y ↦ fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀) ν₀ := by
    rw [integrable_withDensity_iff_integrable_smul₀' hdens₀
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hHm : AEStronglyMeasurable (fun y ↦ (ENNReal.ofReal (Real.exp (L θ₀ y))).toReal •
        fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀) μ₀ :=
      ((Real.continuous_exp.comp_aestronglyMeasurable
        (hL_meas θ₀ hθ₀_ball)).smul hfd2_meas).congr
        (Eventually.of_forall fun y ↦ by
          change Real.exp (L θ₀ y) • fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀ =
            (ENNReal.ofReal (Real.exp (L θ₀ y))).toReal •
              fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀
          rw [ENNReal.toReal_ofReal (Real.exp_pos _).le])
    refine hbHess_int.mono' hHm ?_
    filter_upwards [hbHess] with y hy
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hy θ₀ hθ₀_ball
  have hS_int : Integrable (fun y ↦
      (fderiv ℝ (fun θ' ↦ L θ' y) θ₀).smulRight (fderiv ℝ (fun θ' ↦ L θ' y) θ₀)) ν₀ := by
    rw [integrable_withDensity_iff_integrable_smul₀' hdens₀
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hSm : AEStronglyMeasurable (fun y ↦ (ENNReal.ofReal (Real.exp (L θ₀ y))).toReal •
        (fderiv ℝ (fun θ' ↦ L θ' y) θ₀).smulRight (fderiv ℝ (fun θ' ↦ L θ' y) θ₀)) μ₀ := by
      refine hS_meas_μ₀.congr (Eventually.of_forall fun y ↦ ?_)
      ext w₁ w₂
      simp [ENNReal.toReal_ofReal (Real.exp_pos _).le, ContinuousLinearMap.smulRight_apply,
        smul_eq_mul]
      ring
    refine hbSq_int.mono' hSm ?_
    filter_upwards [hbSq] with y hy
    simp only [ENNReal.toReal_ofReal (Real.exp_pos _).le, norm_smul,
      Real.norm_of_nonneg (Real.exp_pos _).le, ContinuousLinearMap.norm_smulRight_apply, ← sq]
    exact hy θ₀ hθ₀_ball
  refine ⟨hH_int, hS_int, ?_⟩
  rw [integral_withDensity_eq_integral_toReal_smul₀ hdens₀
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  have hcongr : (fun y ↦ (ENNReal.ofReal (Real.exp (L θ₀ y))).toReal •
      (fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀ +
        (fderiv ℝ (fun θ' ↦ L θ' y) θ₀).smulRight (fderiv ℝ (fun θ' ↦ L θ' y) θ₀))) =
      fun y ↦ D₂ θ₀ y := by
    funext y
    ext w₁ w₂
    simp [D₂, ENNReal.toReal_ofReal (Real.exp_pos _).le, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul]
    ring
  rw [hcongr, hD2_zero]

/-- **Bartlett's first and second identities under the assumed model (`main.tex:589-596`)**:
if `ν_fam ψ lam = μ₀.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (ℓ ψ lam y)))` is a
probability measure on a ball `Metric.ball θ₀ δ` around `θ₀ = (ψ₀, lam₀)` with `C²`
log-density and dominated first- and second-order moments, differentiating `∫ exp ℓ dμ₀ = 1`
twice gives `expectedScorePsi = 0`, `expectedScoreLambda = 0`, `expectedScoreVec = 0`, and
`-assumedFisherInfoMatrix ν_fam ℓ ψ₀ lam₀ + assumedOuterScoreMatrix ν_fam ℓ ψ₀ lam₀ = 0`. -/
theorem assumedModel_bartlett_identities {p q 𝒴 : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴] {μ₀ : Measure 𝒴}
    {ν_fam : EuclideanSpace ℝ p → EuclideanSpace ℝ q → Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ₀ : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q} {δ : ℝ} (hδ : 0 < δ)
    (hν : ∀ θ ∈ Metric.ball (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) δ,
      ν_fam (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 =
        μ₀.withDensity (fun y ↦ ENNReal.ofReal (Real.exp
          (ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y))))
    (hprob : ∀ θ ∈ Metric.ball (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) δ,
      IsProbabilityMeasure
        (ν_fam (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2))
    (hC2 : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) δ,
      ContDiffAt ℝ 2 (fun θ' ↦
        ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y) θ)
    (hL_meas : ∀ θ ∈ Metric.ball (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) δ,
      AEStronglyMeasurable (fun y ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y) μ₀)
    (hfd_meas : ∀ θ ∈ Metric.ball (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) δ,
      AEStronglyMeasurable (fun y ↦
        fderiv ℝ (fun θ' ↦
          ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y) θ) μ₀)
    (hfd2_meas : AEStronglyMeasurable (fun y ↦
      fderiv ℝ (fderiv ℝ (fun θ' ↦
        ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y))
        (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀))) μ₀)
    {b₁ bHess bSq : 𝒴 → ℝ}
    (hb₁_int : Integrable b₁ μ₀) (hbHess_int : Integrable bHess μ₀) (hbSq_int : Integrable bSq μ₀)
    (hb₁ : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) δ,
      Real.exp (ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y) *
        ‖fderiv ℝ (fun θ' ↦
          ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y) θ‖ ≤ b₁ y)
    (hbHess : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) δ,
      Real.exp (ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y) *
        ‖fderiv ℝ (fderiv ℝ (fun θ' ↦
          ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y)) θ‖ ≤
        bHess y)
    (hbSq : ∀ᵐ y ∂μ₀, ∀ θ ∈ Metric.ball (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) δ,
      Real.exp (ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y) *
        ‖fderiv ℝ (fun θ' ↦
          ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y) θ‖ ^ 2 ≤
        bSq y) :
    expectedScorePsi (ν_fam ψ₀ lam₀) ℓ ψ₀ lam₀ = 0 ∧
    expectedScoreLambda (ν_fam ψ₀ lam₀) ℓ ψ₀ lam₀ = 0 ∧
    expectedScoreVec (ν_fam ψ₀ lam₀) ℓ (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) = 0 ∧
    -assumedFisherInfoMatrix ν_fam ℓ ψ₀ lam₀ + assumedOuterScoreMatrix ν_fam ℓ ψ₀ lam₀ = 0 ∧
    assumedFisherInfoMatrix ν_fam ℓ ψ₀ lam₀ = assumedOuterScoreMatrix ν_fam ℓ ψ₀ lam₀ := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)
  let θ₀ : EuclideanSpace ℝ (p ⊕ q) := e.symm (ψ₀, lam₀)
  let L : EuclideanSpace ℝ (p ⊕ q) → 𝒴 → ℝ := fun θ y ↦ ℓ (e θ).1 (e θ).2 y
  have hθ₀_ball : θ₀ ∈ Metric.ball θ₀ δ := Metric.mem_ball_self hδ
  have hν₀_eq : ν_fam ψ₀ lam₀ = μ₀.withDensity (fun y ↦ ENNReal.ofReal (Real.exp (L θ₀ y))) := by
    have h := hν θ₀ hθ₀_ball
    simpa [θ₀, e, L] using h
  have hprob_wd : ∀ θ ∈ Metric.ball θ₀ δ,
      IsProbabilityMeasure (μ₀.withDensity fun y ↦ ENNReal.ofReal (Real.exp (L θ y))) :=
    fun θ hθ ↦ by rw [← hν θ hθ]; exact hprob θ hθ
  have hD1_zero : ∀ θ ∈ Metric.ball θ₀ δ,
      ∫ y, Real.exp (L θ y) • fderiv ℝ (fun θ' ↦ L θ' y) θ ∂μ₀ = 0 :=
    bartlett_first_order hprob_wd hC2 hL_meas hfd_meas hb₁_int hb₁
  have hdens₀ : AEMeasurable (fun y ↦ ENNReal.ofReal (Real.exp (L θ₀ y))) μ₀ :=
    (ENNReal.continuous_ofReal.comp Real.continuous_exp).measurable.comp_aemeasurable
      (hL_meas θ₀ hθ₀_ball).aemeasurable
  have hD1_meas₀ : AEStronglyMeasurable
      (fun y ↦ Real.exp (L θ₀ y) • fderiv ℝ (fun θ' ↦ L θ' y) θ₀) μ₀ :=
    (Real.continuous_exp.comp_aestronglyMeasurable (hL_meas θ₀ hθ₀_ball)).smul
      (hfd_meas θ₀ hθ₀_ball)
  have hD1_int₀ : Integrable
      (fun y ↦ Real.exp (L θ₀ y) • fderiv ℝ (fun θ' ↦ L θ' y) θ₀) μ₀ := by
    refine hb₁_int.mono' hD1_meas₀ ?_
    filter_upwards [hb₁] with y hy
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hy θ₀ hθ₀_ball
  have hfd_int_ν₀ : Integrable (fun y ↦ fderiv ℝ (fun θ' ↦ L θ' y) θ₀) (ν_fam ψ₀ lam₀) := by
    rw [hν₀_eq, integrable_withDensity_iff_integrable_smul₀' hdens₀
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine hD1_int₀.congr (Eventually.of_forall fun y ↦ ?_)
    simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
  have hfd_integral_ν₀ : ∫ y, fderiv ℝ (fun θ' ↦ L θ' y) θ₀ ∂(ν_fam ψ₀ lam₀) = 0 := by
    rw [hν₀_eq, integral_withDensity_eq_integral_toReal_smul₀ hdens₀
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    have hcongr : (fun y ↦ (ENNReal.ofReal (Real.exp (L θ₀ y))).toReal •
        fderiv ℝ (fun θ' ↦ L θ' y) θ₀) =
        fun y ↦ Real.exp (L θ₀ y) • fderiv ℝ (fun θ' ↦ L θ' y) θ₀ :=
      funext fun y ↦ by simp [ENNReal.toReal_ofReal (Real.exp_pos _).le]
    rw [hcongr]
    exact hD1_zero θ₀ hθ₀_ball
  have hC2_ν₀ : ∀ᵐ y ∂(ν_fam ψ₀ lam₀), ContDiffAt ℝ 2 (fun θ' ↦ L θ' y) θ₀ := by
    have hsub := hν₀_eq ▸ withDensity_absolutelyContinuous μ₀
      (fun y ↦ ENNReal.ofReal (Real.exp (L θ₀ y)))
    exact hsub (hC2.mono fun y hy ↦ hy θ₀ hθ₀_ball)
  let preInl : (EuclideanSpace ℝ (p ⊕ q) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ p) (EuclideanSpace ℝ (p ⊕ q)) ℝ).flip
      sumInlCLM
  let preInr : (EuclideanSpace ℝ (p ⊕ q) →L[ℝ] ℝ) →L[ℝ] (EuclideanSpace ℝ q →L[ℝ] ℝ) :=
    (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ q) (EuclideanSpace ℝ (p ⊕ q)) ℝ).flip
      sumInrCLM
  have hscore_psi0 : expectedScorePsi (ν_fam ψ₀ lam₀) ℓ ψ₀ lam₀ = 0 := by
    rw [expectedScorePsi_def]
    have hae : (fun y ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam₀ y) ψ₀) =ᵐ[ν_fam ψ₀ lam₀]
        fun y ↦ preInl (fderiv ℝ (fun θ' ↦ L θ' y) θ₀) := by
      filter_upwards [hC2_ν₀] with y hy
      have hpre : (fun ψ' ↦ ℓ ψ' lam₀ y) = fun ψ' ↦ L (sumInrCLM lam₀ + sumInlCLM ψ') y :=
        funext fun ψ' ↦ by
          rw [add_comm]; exact (sumPair_eval (fun a b ↦ ℓ a b y) ψ' lam₀).symm
      have haff : HasFDerivAt (fun ψ' ↦ sumInrCLM (p := p) (q := q) lam₀ + sumInlCLM ψ')
          sumInlCLM ψ₀ :=
        (sumInlCLM (p := p) (q := q)).hasFDerivAt.const_add (sumInrCLM lam₀)
      have hLd : DifferentiableAt ℝ (fun θ' ↦ L θ' y) (sumInrCLM lam₀ + sumInlCLM ψ₀) := by
        rw [add_comm, ← sumEquivProd_symm_eq_add]; exact hy.differentiableAt (by norm_num)
      have hcomp : HasFDerivAt (fun ψ' ↦ L (sumInrCLM lam₀ + sumInlCLM ψ') y)
          ((fderiv ℝ (fun θ' ↦ L θ' y) (sumInrCLM lam₀ + sumInlCLM ψ₀)).comp sumInlCLM) ψ₀ := by
        simpa only [Function.comp_def] using hLd.hasFDerivAt.comp ψ₀ haff
      rw [hpre, hcomp.fderiv,
        show sumInrCLM lam₀ + sumInlCLM ψ₀ = θ₀ by rw [add_comm, ← sumEquivProd_symm_eq_add]]
      rfl
    rw [integral_congr_ae hae, preInl.integral_comp_comm hfd_int_ν₀, hfd_integral_ν₀, map_zero]
  have hscore_lam0 : expectedScoreLambda (ν_fam ψ₀ lam₀) ℓ ψ₀ lam₀ = 0 := by
    rw [expectedScoreLambda_def]
    have hae : (fun y ↦ fderiv ℝ (fun lam' ↦ ℓ ψ₀ lam' y) lam₀) =ᵐ[ν_fam ψ₀ lam₀]
        fun y ↦ preInr (fderiv ℝ (fun θ' ↦ L θ' y) θ₀) := by
      filter_upwards [hC2_ν₀] with y hy
      have hpre : (fun lam' ↦ ℓ ψ₀ lam' y) = fun lam' ↦ L (sumInlCLM ψ₀ + sumInrCLM lam') y :=
        funext fun lam' ↦ (sumPair_eval (fun a b ↦ ℓ a b y) ψ₀ lam').symm
      have haff : HasFDerivAt (fun lam' ↦ sumInlCLM (p := p) (q := q) ψ₀ + sumInrCLM lam')
          sumInrCLM lam₀ :=
        (sumInrCLM (p := p) (q := q)).hasFDerivAt.const_add (sumInlCLM ψ₀)
      have hLd : DifferentiableAt ℝ (fun θ' ↦ L θ' y) (sumInlCLM ψ₀ + sumInrCLM lam₀) := by
        rw [← sumEquivProd_symm_eq_add]; exact hy.differentiableAt (by norm_num)
      have hcomp : HasFDerivAt (fun lam' ↦ L (sumInlCLM ψ₀ + sumInrCLM lam') y)
          ((fderiv ℝ (fun θ' ↦ L θ' y) (sumInlCLM ψ₀ + sumInrCLM lam₀)).comp sumInrCLM)
            lam₀ := by
        simpa only [Function.comp_def] using hLd.hasFDerivAt.comp lam₀ haff
      rw [hpre, hcomp.fderiv, ← sumEquivProd_symm_eq_add]
      rfl
    rw [integral_congr_ae hae, preInr.integral_comp_comm hfd_int_ν₀, hfd_integral_ν₀, map_zero]
  have hscore_vec0 : expectedScoreVec (ν_fam ψ₀ lam₀) ℓ θ₀ = 0 :=
    (expectedScoreVec_eq_zero_iff (ν_fam ψ₀ lam₀) ℓ ψ₀ lam₀).mpr ⟨hscore_psi0, hscore_lam0⟩
  obtain ⟨hH_int_ν₀, hS_int_ν₀, hHS_integral_zero⟩ := by
    have h2 := bartlett_second_order hδ hC2 hL_meas hfd_meas hfd2_meas hb₁_int hbHess_int
      hbSq_int hb₁ hbHess hbSq hD1_zero
    rwa [← hν₀_eq] at h2
  have hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ₀) lam₀)
      (ν_fam ψ₀ lam₀) := by
    refine integrable_crossDeriv_of_contDiffAt hC2_ν₀ fun k j ↦ ?_
    exact ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single (Sum.inl j) (1 : ℝ) : EuclideanSpace ℝ (p ⊕ q))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (p ⊕ q) →L[ℝ] ℝ)
        (EuclideanSpace.single (Sum.inr k) (1 : ℝ) :
          EuclideanSpace ℝ (p ⊕ q)))).integrable_comp hH_int_ν₀
  have hscore_entry : ∀ a : p ⊕ q, ∀ᵐ y ∂(ν_fam ψ₀ lam₀),
      fderiv ℝ (fun θ' ↦ L θ' y) θ₀ (EuclideanSpace.single a 1) =
        Sum.elim (scorePsiVec ℓ ψ₀ lam₀ y) (scoreLamVec ℓ ψ₀ lam₀ y) a := by
    intro a
    filter_upwards [hC2_ν₀] with y hy
    rcases a with j | k
    · have hpre : (fun ψ' ↦ ℓ ψ' lam₀ y) = fun ψ' ↦ L (sumInrCLM lam₀ + sumInlCLM ψ') y :=
        funext fun ψ' ↦ by
          rw [add_comm]; exact (sumPair_eval (fun a b ↦ ℓ a b y) ψ' lam₀).symm
      have haff : HasFDerivAt (fun ψ' ↦ sumInrCLM (p := p) (q := q) lam₀ + sumInlCLM ψ')
          sumInlCLM ψ₀ :=
        (sumInlCLM (p := p) (q := q)).hasFDerivAt.const_add (sumInrCLM lam₀)
      have hLd : DifferentiableAt ℝ (fun θ' ↦ L θ' y) (sumInrCLM lam₀ + sumInlCLM ψ₀) := by
        rw [add_comm, ← sumEquivProd_symm_eq_add]; exact hy.differentiableAt (by norm_num)
      have hcomp : HasFDerivAt (fun ψ' ↦ L (sumInrCLM lam₀ + sumInlCLM ψ') y)
          ((fderiv ℝ (fun θ' ↦ L θ' y) (sumInrCLM lam₀ + sumInlCLM ψ₀)).comp sumInlCLM) ψ₀ := by
        simpa only [Function.comp_def] using hLd.hasFDerivAt.comp ψ₀ haff
      rw [Sum.elim_inl, scorePsiVec_apply, hpre, hcomp.fderiv, ContinuousLinearMap.comp_apply,
        sumInlCLM_single, show sumInrCLM lam₀ + sumInlCLM ψ₀ = θ₀ by
          rw [add_comm, ← sumEquivProd_symm_eq_add]]
    · have hpre : (fun lam' ↦ ℓ ψ₀ lam' y) = fun lam' ↦ L (sumInlCLM ψ₀ + sumInrCLM lam') y :=
        funext fun lam' ↦ (sumPair_eval (fun a b ↦ ℓ a b y) ψ₀ lam').symm
      have haff : HasFDerivAt (fun lam' ↦ sumInlCLM (p := p) (q := q) ψ₀ + sumInrCLM lam')
          sumInrCLM lam₀ :=
        (sumInrCLM (p := p) (q := q)).hasFDerivAt.const_add (sumInlCLM ψ₀)
      have hLd : DifferentiableAt ℝ (fun θ' ↦ L θ' y) (sumInlCLM ψ₀ + sumInrCLM lam₀) := by
        rw [← sumEquivProd_symm_eq_add]; exact hy.differentiableAt (by norm_num)
      have hcomp : HasFDerivAt (fun lam' ↦ L (sumInlCLM ψ₀ + sumInrCLM lam') y)
          ((fderiv ℝ (fun θ' ↦ L θ' y) (sumInlCLM ψ₀ + sumInrCLM lam₀)).comp sumInrCLM)
            lam₀ := by
        simpa only [Function.comp_def] using hLd.hasFDerivAt.comp lam₀ haff
      rw [Sum.elim_inr, scoreLamVec_apply, hpre, hcomp.fderiv, ContinuousLinearMap.comp_apply,
        sumInrCLM_single, ← sumEquivProd_symm_eq_add]
  have hbartlett_eq :
      -assumedFisherInfoMatrix ν_fam ℓ ψ₀ lam₀ + assumedOuterScoreMatrix ν_fam ℓ ψ₀ lam₀ = 0 := by
    ext a b
    rw [Matrix.add_apply, Matrix.neg_apply, Matrix.zero_apply,
      assumedFisherInfoMatrix_def, fisherInfoMatrix_apply_of_contDiffAt hC2_ν₀ hy_pl a b,
      neg_neg]
    let ev := (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (p ⊕ q))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (p ⊕ q) →L[ℝ] ℝ)
        (EuclideanSpace.single b (1 : ℝ) : EuclideanSpace ℝ (p ⊕ q)))
    have hH_comp : Integrable (fun y ↦ ev (fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀))
        (ν_fam ψ₀ lam₀) := ev.integrable_comp hH_int_ν₀
    have hS_comp : Integrable (fun y ↦ ev ((fderiv ℝ (fun θ' ↦ L θ' y) θ₀).smulRight
        (fderiv ℝ (fun θ' ↦ L θ' y) θ₀))) (ν_fam ψ₀ lam₀) := ev.integrable_comp hS_int_ν₀
    have h0 : ∫ y, (ev (fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀) +
        ev ((fderiv ℝ (fun θ' ↦ L θ' y) θ₀).smulRight (fderiv ℝ (fun θ' ↦ L θ' y) θ₀)))
        ∂(ν_fam ψ₀ lam₀) = 0 := by
      have hcomp := ev.integral_comp_comm (hH_int_ν₀.add hS_int_ν₀)
      simp_rw [Pi.add_apply, map_add] at hcomp
      rw [hcomp, hHS_integral_zero, map_zero]
    have hS_outer : ∫ y, ev ((fderiv ℝ (fun θ' ↦ L θ' y) θ₀).smulRight
        (fderiv ℝ (fun θ' ↦ L θ' y) θ₀)) ∂(ν_fam ψ₀ lam₀) =
        assumedOuterScoreMatrix ν_fam ℓ ψ₀ lam₀ a b := by
      have hae : (fun y ↦ ev ((fderiv ℝ (fun θ' ↦ L θ' y) θ₀).smulRight
          (fderiv ℝ (fun θ' ↦ L θ' y) θ₀))) =ᵐ[ν_fam ψ₀ lam₀] fun y ↦
          Sum.elim (scorePsiVec ℓ ψ₀ lam₀ y) (scoreLamVec ℓ ψ₀ lam₀ y) a *
          Sum.elim (scorePsiVec ℓ ψ₀ lam₀ y) (scoreLamVec ℓ ψ₀ lam₀ y) b := by
        filter_upwards [hscore_entry a, hscore_entry b] with y ha hb
        change (fderiv ℝ (fun θ' ↦ L θ' y) θ₀ (EuclideanSpace.single b 1)) *
          (fderiv ℝ (fun θ' ↦ L θ' y) θ₀ (EuclideanSpace.single a 1)) = _
        rw [ha, hb, mul_comm]
      rw [integral_congr_ae hae, assumedOuterScoreMatrix_def, trueOuterScoreMatrix_def,
        outerScoreMatrix_def]
      rcases a with j | k <;> rcases b with j' | k' <;> simp
    have hev_H : ∫ y, ev (fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀) ∂(ν_fam ψ₀ lam₀) =
        ∫ y, fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀
          (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) ∂(ν_fam ψ₀ lam₀) := rfl
    rw [integral_add hH_comp hS_comp, hev_H, hS_outer] at h0
    exact h0
  exact ⟨hscore_psi0, hscore_lam0, hscore_vec0, hbartlett_eq,
    eq_of_neg_add_eq_zero hbartlett_eq⟩

end BartlettIdentities

section ExpectedScoreDerivAndSandwich

/-- **Jacobian of `expectedScoreVec` (`main.tex:195-211`, `601-603`)**: under `C²` regularity and
dominated second derivatives on a ball around `(ψ₀, lam₀)`, the expected joint score vector
`expectedScoreVec μ ℓ` is Fréchet differentiable at `EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)`
with derivative `Matrix.toEuclideanCLM (-(fisherInfoMatrix μ ℓ ψ₀ lam₀))`. -/
theorem hasFDerivAt_expectedScoreVec {p q 𝒴 : Type*} [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴] {μ : Measure 𝒴}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψ₀ : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q} {δ : ℝ} (hδ : 0 < δ)
    (hC2 : ∀ᵐ y ∂μ, ∀ θ ∈ Metric.ball (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) δ,
      ContDiffAt ℝ 2 (fun θ' ↦
        ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y) θ)
    (hfd_meas : ∀ θ ∈ Metric.ball (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) δ,
      AEStronglyMeasurable (fun y ↦
        fderiv ℝ (fun θ' ↦
          ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y) θ) μ)
    (hfd_int : Integrable (fun y ↦
      fderiv ℝ (fun θ' ↦
        ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y)
        (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀))) μ)
    (hfd2_meas : AEStronglyMeasurable (fun y ↦
      fderiv ℝ (fderiv ℝ (fun θ' ↦
        ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y))
        (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀))) μ)
    {b : 𝒴 → ℝ} (hb_int : Integrable b μ)
    (hb : ∀ᵐ y ∂μ, ∀ θ ∈ Metric.ball (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) δ,
      ‖fderiv ℝ (fderiv ℝ (fun θ' ↦
        ℓ (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y)) θ‖ ≤ b y) :
    HasFDerivAt (expectedScoreVec μ ℓ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-(fisherInfoMatrix μ ℓ ψ₀ lam₀)))
      (EuclideanSpace.sumEquivProd.symm (ψ₀, lam₀)) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)
  let θ₀ : EuclideanSpace ℝ (p ⊕ q) := e.symm (ψ₀, lam₀)
  let L : EuclideanSpace ℝ (p ⊕ q) → 𝒴 → ℝ := fun θ y ↦ ℓ (e θ).1 (e θ).2 y
  have hθ₀_ball : θ₀ ∈ Metric.ball θ₀ δ := Metric.mem_ball_self hδ
  have hball_nhds : Metric.ball θ₀ δ ∈ 𝓝 θ₀ := Metric.isOpen_ball.mem_nhds hθ₀_ball
  have hfd_int_all : ∀ θ ∈ Metric.ball θ₀ δ,
      Integrable (fun y ↦ fderiv ℝ (fun θ' ↦ L θ' y) θ) μ := by
    intro θ hθ
    have hnorm : Integrable (fun y ↦ ‖fderiv ℝ (fun θ' ↦ L θ' y) θ₀‖ + b y * δ) μ :=
      hfd_int.norm.add (hb_int.mul_const δ)
    refine hnorm.mono' (hfd_meas θ hθ) ?_
    filter_upwards [hC2, hb] with y hyC hyB
    have hmvt : ‖fderiv ℝ (fun θ' ↦ L θ' y) θ - fderiv ℝ (fun θ' ↦ L θ' y) θ₀‖ ≤
        b y * ‖θ - θ₀‖ :=
      (convex_ball θ₀ δ).norm_image_sub_le_of_norm_fderiv_le
        (fun θ' hθ' ↦ ((hyC θ' hθ').fderiv_right (by norm_num)).differentiableAt one_ne_zero)
        (fun θ' hθ' ↦ hyB θ' hθ') hθ₀_ball hθ
    have hdist : ‖θ - θ₀‖ ≤ δ := (mem_ball_iff_norm.mp hθ).le
    have hb_nn : 0 ≤ b y := (norm_nonneg _).trans (hyB θ₀ hθ₀_ball)
    calc ‖fderiv ℝ (fun θ' ↦ L θ' y) θ‖
        ≤ ‖fderiv ℝ (fun θ' ↦ L θ' y) θ₀‖ +
            ‖fderiv ℝ (fun θ' ↦ L θ' y) θ - fderiv ℝ (fun θ' ↦ L θ' y) θ₀‖ := by
          simpa [sub_eq_add_neg] using
            norm_add_le (fderiv ℝ (fun θ' ↦ L θ' y) θ₀)
              (fderiv ℝ (fun θ' ↦ L θ' y) θ - fderiv ℝ (fun θ' ↦ L θ' y) θ₀)
      _ ≤ ‖fderiv ℝ (fun θ' ↦ L θ' y) θ₀‖ + b y * δ :=
          add_le_add_right (hmvt.trans (mul_le_mul_of_nonneg_left hdist hb_nn)) _
  have hdiff_all : ∀ᵐ y ∂μ, ∀ θ ∈ Metric.ball θ₀ δ,
      HasFDerivAt (fun θ' ↦ fderiv ℝ (fun θ'' ↦ L θ'' y) θ')
        (fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ) θ := by
    filter_upwards [hC2] with y hy θ hθ
    exact (((hy θ hθ).fderiv_right (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hF_meas : ∀ᶠ θ in 𝓝 θ₀,
      AEStronglyMeasurable (fun y ↦ fderiv ℝ (fun θ' ↦ L θ' y) θ) μ :=
    Filter.Eventually.mono hball_nhds fun θ hθ ↦ hfd_meas θ hθ
  have hder := hasFDerivAt_integral_of_dominated_of_fderiv_le hball_nhds hF_meas hfd_int
    hfd2_meas hb hb_int hdiff_all
  have hder_eval := (evalSingleCLM (ι := p ⊕ q)).hasFDerivAt.comp θ₀ hder
  have heq_ev : expectedScoreVec μ ℓ =ᶠ[𝓝 θ₀]
      fun θ ↦ evalSingleCLM (∫ y, fderiv ℝ (fun θ' ↦ L θ' y) θ ∂μ) := by
    refine Filter.Eventually.mono hball_nhds fun θ hθ ↦ ?_
    ext a
    rw [evalSingleCLM_apply, ContinuousLinearMap.integral_apply (hfd_int_all θ hθ)]
    rcases a with j | k
    · rw [expectedScoreVec_apply_inl, expectedScorePsi_def]
      have hae : (fun y ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' (e θ).2 y) (e θ).1
          (EuclideanSpace.single j 1)) =ᵐ[μ]
          fun y ↦ fderiv ℝ (fun θ' ↦ L θ' y) θ (EuclideanSpace.single (Sum.inl j) 1) := by
        filter_upwards [hC2] with y hy
        have hpre : (fun ψ' ↦ ℓ ψ' (e θ).2 y) =
            fun ψ' ↦ L (sumInrCLM (e θ).2 + sumInlCLM ψ') y :=
          funext fun ψ' ↦ by
            rw [add_comm]; exact (sumPair_eval (fun x z ↦ ℓ x z y) ψ' (e θ).2).symm
        have haff : HasFDerivAt (fun ψ' ↦ sumInrCLM (p := p) (q := q) (e θ).2 + sumInlCLM ψ')
            sumInlCLM (e θ).1 :=
          (sumInlCLM (p := p) (q := q)).hasFDerivAt.const_add (sumInrCLM (e θ).2)
        have hLd : DifferentiableAt ℝ (fun θ' ↦ L θ' y) (sumInrCLM (e θ).2 + sumInlCLM (e θ).1) :=
          by rw [add_comm, ← sumEquivProd_symm_eq_add, e.symm_apply_apply]
             exact (hy θ hθ).differentiableAt (by norm_num)
        have hcomp : HasFDerivAt (fun ψ' ↦ L (sumInrCLM (e θ).2 + sumInlCLM ψ') y)
            ((fderiv ℝ (fun θ' ↦ L θ' y)
              (sumInrCLM (e θ).2 + sumInlCLM (e θ).1)).comp sumInlCLM) (e θ).1 := by
          simpa only [Function.comp_def] using hLd.hasFDerivAt.comp (e θ).1 haff
        rw [hpre, hcomp.fderiv, ContinuousLinearMap.comp_apply, sumInlCLM_single,
          show sumInrCLM (e θ).2 + sumInlCLM (e θ).1 = θ by
            rw [add_comm, ← sumEquivProd_symm_eq_add, e.symm_apply_apply]]
      have hint₁ : Integrable (fun y ↦ fderiv ℝ (fun θ' ↦ L θ' y) θ
          (EuclideanSpace.single (Sum.inl j) 1)) μ :=
        (ContinuousLinearMap.apply ℝ ℝ
          (EuclideanSpace.single (Sum.inl j) (1 : ℝ) : EuclideanSpace ℝ (p ⊕ q))).integrable_comp
          (hfd_int_all θ hθ)
      have hint₂ : Integrable (fun y ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' (e θ).2 y) (e θ).1) μ := by
        let pre := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ p) (EuclideanSpace ℝ (p ⊕ q))
          ℝ).flip (sumInlCLM (p := p) (q := q))
        refine (pre.integrable_comp (hfd_int_all θ hθ)).congr ?_
        filter_upwards [hC2] with y hy
        have hpre : (fun ψ' ↦ ℓ ψ' (e θ).2 y) =
            fun ψ' ↦ L (sumInrCLM (e θ).2 + sumInlCLM ψ') y :=
          funext fun ψ' ↦ by
            rw [add_comm]; exact (sumPair_eval (fun x z ↦ ℓ x z y) ψ' (e θ).2).symm
        have haff : HasFDerivAt (fun ψ' ↦ sumInrCLM (p := p) (q := q) (e θ).2 + sumInlCLM ψ')
            sumInlCLM (e θ).1 :=
          (sumInlCLM (p := p) (q := q)).hasFDerivAt.const_add (sumInrCLM (e θ).2)
        have hLd : DifferentiableAt ℝ (fun θ' ↦ L θ' y) (sumInrCLM (e θ).2 + sumInlCLM (e θ).1) :=
          by rw [add_comm, ← sumEquivProd_symm_eq_add, e.symm_apply_apply]
             exact (hy θ hθ).differentiableAt (by norm_num)
        have hcomp : HasFDerivAt (fun ψ' ↦ L (sumInrCLM (e θ).2 + sumInlCLM ψ') y)
            ((fderiv ℝ (fun θ' ↦ L θ' y)
              (sumInrCLM (e θ).2 + sumInlCLM (e θ).1)).comp sumInlCLM) (e θ).1 := by
          simpa only [Function.comp_def] using hLd.hasFDerivAt.comp (e θ).1 haff
        rw [hpre, hcomp.fderiv,
          show sumInrCLM (e θ).2 + sumInlCLM (e θ).1 = θ by
            rw [add_comm, ← sumEquivProd_symm_eq_add, e.symm_apply_apply]]
        rfl
      rw [ContinuousLinearMap.integral_apply hint₂ (EuclideanSpace.single j (1 : ℝ)),
        integral_congr_ae hae]
    · rw [expectedScoreVec_apply_inr, expectedScoreLambda_def]
      have hae : (fun y ↦ fderiv ℝ (fun lam' ↦ ℓ (e θ).1 lam' y) (e θ).2
          (EuclideanSpace.single k 1)) =ᵐ[μ]
          fun y ↦ fderiv ℝ (fun θ' ↦ L θ' y) θ (EuclideanSpace.single (Sum.inr k) 1) := by
        filter_upwards [hC2] with y hy
        have hpre : (fun lam' ↦ ℓ (e θ).1 lam' y) =
            fun lam' ↦ L (sumInlCLM (e θ).1 + sumInrCLM lam') y :=
          funext fun lam' ↦ (sumPair_eval (fun x z ↦ ℓ x z y) (e θ).1 lam').symm
        have haff : HasFDerivAt (fun lam' ↦ sumInlCLM (p := p) (q := q) (e θ).1 + sumInrCLM lam')
            sumInrCLM (e θ).2 :=
          (sumInrCLM (p := p) (q := q)).hasFDerivAt.const_add (sumInlCLM (e θ).1)
        have hLd : DifferentiableAt ℝ (fun θ' ↦ L θ' y) (sumInlCLM (e θ).1 + sumInrCLM (e θ).2) :=
          by rw [← sumEquivProd_symm_eq_add, e.symm_apply_apply]
             exact (hy θ hθ).differentiableAt (by norm_num)
        have hcomp : HasFDerivAt (fun lam' ↦ L (sumInlCLM (e θ).1 + sumInrCLM lam') y)
            ((fderiv ℝ (fun θ' ↦ L θ' y)
              (sumInlCLM (e θ).1 + sumInrCLM (e θ).2)).comp sumInrCLM) (e θ).2 := by
          simpa only [Function.comp_def] using hLd.hasFDerivAt.comp (e θ).2 haff
        rw [hpre, hcomp.fderiv, ContinuousLinearMap.comp_apply, sumInrCLM_single,
          show sumInlCLM (e θ).1 + sumInrCLM (e θ).2 = θ by
            rw [← sumEquivProd_symm_eq_add, e.symm_apply_apply]]
      have hint₂ : Integrable (fun y ↦ fderiv ℝ (fun lam' ↦ ℓ (e θ).1 lam' y) (e θ).2) μ := by
        let pre := (ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ q) (EuclideanSpace ℝ (p ⊕ q))
          ℝ).flip (sumInrCLM (p := p) (q := q))
        refine (pre.integrable_comp (hfd_int_all θ hθ)).congr ?_
        filter_upwards [hC2] with y hy
        have hpre : (fun lam' ↦ ℓ (e θ).1 lam' y) =
            fun lam' ↦ L (sumInlCLM (e θ).1 + sumInrCLM lam') y :=
          funext fun lam' ↦ (sumPair_eval (fun x z ↦ ℓ x z y) (e θ).1 lam').symm
        have haff : HasFDerivAt (fun lam' ↦ sumInlCLM (p := p) (q := q) (e θ).1 + sumInrCLM lam')
            sumInrCLM (e θ).2 :=
          (sumInrCLM (p := p) (q := q)).hasFDerivAt.const_add (sumInlCLM (e θ).1)
        have hLd : DifferentiableAt ℝ (fun θ' ↦ L θ' y) (sumInlCLM (e θ).1 + sumInrCLM (e θ).2) :=
          by rw [← sumEquivProd_symm_eq_add, e.symm_apply_apply]
             exact (hy θ hθ).differentiableAt (by norm_num)
        have hcomp : HasFDerivAt (fun lam' ↦ L (sumInlCLM (e θ).1 + sumInrCLM lam') y)
            ((fderiv ℝ (fun θ' ↦ L θ' y)
              (sumInlCLM (e θ).1 + sumInrCLM (e θ).2)).comp sumInrCLM) (e θ).2 := by
          simpa only [Function.comp_def] using hLd.hasFDerivAt.comp (e θ).2 haff
        rw [hpre, hcomp.fderiv,
          show sumInlCLM (e θ).1 + sumInrCLM (e θ).2 = θ by
            rw [← sumEquivProd_symm_eq_add, e.symm_apply_apply]]
        rfl
      rw [ContinuousLinearMap.integral_apply hint₂ (EuclideanSpace.single k (1 : ℝ)),
        integral_congr_ae hae]
  have hfd2_int : Integrable (fun y ↦ fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀) μ := by
    refine hb_int.mono' hfd2_meas ?_
    filter_upwards [hb] with y hy
    exact hy θ₀ hθ₀_ball
  have hC2₀ : ∀ᵐ y ∂μ, ContDiffAt ℝ 2 (fun θ' ↦ L θ' y) θ₀ :=
    hC2.mono fun y hy ↦ hy θ₀ hθ₀_ball
  have hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ₀) lam₀) μ := by
    refine integrable_crossDeriv_of_contDiffAt hC2₀ fun k j ↦ ?_
    exact ((ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single (Sum.inl j) (1 : ℝ) : EuclideanSpace ℝ (p ⊕ q))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (p ⊕ q) →L[ℝ] ℝ)
        (EuclideanSpace.single (Sum.inr k) (1 : ℝ) :
          EuclideanSpace ℝ (p ⊕ q)))).integrable_comp hfd2_int
  have hlin_eq : (evalSingleCLM (ι := p ⊕ q)).comp
      (∫ y, fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀ ∂μ) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (-(fisherInfoMatrix μ ℓ ψ₀ lam₀)) := by
    refine clm_endo_eq_of_apply_single fun a b ↦ ?_
    rw [ContinuousLinearMap.comp_apply, evalSingleCLM_apply]
    let ev := (ContinuousLinearMap.apply ℝ ℝ
        (EuclideanSpace.single a (1 : ℝ) : EuclideanSpace ℝ (p ⊕ q))).comp
      (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (p ⊕ q) →L[ℝ] ℝ)
        (EuclideanSpace.single b (1 : ℝ)))
    have hcomp := ev.integral_comp_comm hfd2_int
    have hev_eq : (∫ y, fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀ ∂μ)
        (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) =
        ∫ y, fderiv ℝ (fderiv ℝ (fun θ' ↦ L θ' y)) θ₀
          (EuclideanSpace.single b 1) (EuclideanSpace.single a 1) ∂μ := by
      simpa [ev] using hcomp.symm
    rw [hev_eq, Matrix.toEuclideanCLM_apply_apply]
    have hsingle_sum : ∑ j : p ⊕ q, (-fisherInfoMatrix μ ℓ ψ₀ lam₀) a j *
        (EuclideanSpace.single b (1 : ℝ)) j = -(fisherInfoMatrix μ ℓ ψ₀ lam₀ a b) := by
      simp [Matrix.neg_apply, EuclideanSpace.single, Finset.sum_ite_eq']
    rw [hsingle_sum, fisherInfoMatrix_apply_of_contDiffAt hC2₀ hy_pl a b, neg_neg]
  exact hlin_eq ▸ hder_eval.congr_of_eventuallyEq heq_ev

section AsymptoticNormalityHelpers

private lemma exists_eventually_measureReal_norm_ge_lt
    {J F Ω' : Type*} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {l : Filter J} {X : (i : J) → Ω i → F} {Z : Ω' → F}
    (hXZ : TendstoInDistribution X l Z P P') {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ i in l, (P i).real {ω | K ≤ ‖X i ω‖} < η := by
  have hnorm : TendstoInDistribution (fun i ω ↦ ‖X i ω‖) l (fun ω' ↦ ‖Z ω'‖) P P' :=
    hXZ.continuous_comp continuous_norm
  let μN : ProbabilityMeasure ℝ := ⟨P'.map (fun ω' ↦ ‖Z ω'‖), inferInstance⟩
  let C : ℕ → Set ℝ := fun M ↦ Set.Ici ((M : ℝ) + 1)
  have hC_anti : Antitone C := fun a b hab x (hx : ((b : ℝ) + 1) ≤ x) ↦
    le_trans (by exact_mod_cast Nat.succ_le_succ hab) hx
  have hC_inter : (⋂ M : ℕ, C M) = ∅ := Set.eq_empty_of_forall_notMem fun x hx ↦ by
    obtain ⟨M, hM⟩ := exists_nat_gt x
    linarith [show (M : ℝ) + 1 ≤ x from Set.mem_iInter.mp hx M]
  have htend : Tendsto (fun M : ℕ ↦ (μN : Measure ℝ) (C M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, hC_inter, measure_empty] using
      tendsto_measure_iInter_atTop (s := C) (fun _ ↦ isClosed_Ici.nullMeasurableSet) hC_anti
        ⟨0, measure_ne_top (μN : Measure ℝ) _⟩
  obtain ⟨M, hM⟩ :=
    (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr (half_pos hη)))).exists
  have hlt : (l.limsup fun i ↦ ((P i).map (fun ω ↦ ‖X i ω‖)) (C M)) < ENNReal.ofReal η :=
    (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hnorm.tendsto isClosed_Ici).trans_lt
      (hM.trans ((ENNReal.ofReal_lt_ofReal_iff hη).mpr (half_lt_self hη)))
  refine ⟨(M : ℝ) + 1, le_add_of_nonneg_left (Nat.cast_nonneg M), ?_⟩
  filter_upwards [eventually_lt_of_limsup_lt hlt] with i hi
  rw [Measure.map_apply_of_aemeasurable (hnorm.forall_aemeasurable i) measurableSet_Ici] at hi
  exact ENNReal.toReal_lt_of_lt_ofReal hi

/-- **Consistency in probability from scaled distributional convergence**: if `r i → +∞` along `l`
and `r i • (Y i - θ)` converges in distribution along `l`, then `(P i).real {ω | ε ≤ ‖Y i ω - θ‖}`
tends to `0` along `l` for every `ε > 0`. -/
theorem tendsto_measureReal_norm_sub_ge_of_tendstoInDistribution_smul
    {J E Ω' : Type*} {Ω : J → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : J) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter J} {r : J → ℝ} {Y : (i : J) → Ω i → E} {θ : E} {Z : Ω' → E}
    (hr : Tendsto r l atTop)
    (hXZ : TendstoInDistribution (fun i ω ↦ r i • (Y i ω - θ)) l Z P P')
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖Y i ω - θ‖}) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η hη
  obtain ⟨R, hR1, hev⟩ := exists_eventually_measureReal_norm_ge_lt hXZ hη
  filter_upwards [hev, hr.eventually (eventually_gt_atTop (R / ε))] with i hi hri
  have hri_pos : 0 < r i := (div_pos (zero_lt_one.trans_le hR1) hε).trans hri
  have hsub : {ω : Ω i | ε ≤ ‖Y i ω - θ‖} ⊆ {ω : Ω i | R ≤ ‖r i • (Y i ω - θ)‖} := by
    intro ω (hω : ε ≤ ‖Y i ω - θ‖)
    change R ≤ ‖r i • (Y i ω - θ)‖
    rw [norm_smul, Real.norm_of_nonneg hri_pos.le]
    exact ((div_lt_iff₀ hε).mp hri).le.trans (mul_le_mul_of_nonneg_left hω hri_pos.le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact (measureReal_mono hsub).trans_lt hi

private lemma tendstoInDistribution_of_tendsto_measure_dist_ge
    {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [PseudoMetricSpace E] [SecondCountableTopology E] [MeasurableSpace E]
    [OpensMeasurableSpace E] {X Y : (i : ι) → Ω i → E} {Z : Ω' → E} {l : Filter ι}
    [l.IsCountablyGenerated] (hXZ : TendstoInDistribution X l Z P P')
    (hY : ∀ i, AEMeasurable (Y i) (P i))
    (hdist : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ dist (Y i ω) (X i ω)}) l (𝓝 0)) :
    TendstoInDistribution Y l Z P P' := by
  by_cases hE : IsEmpty E
  · exact tendstoInDistribution_of_isEmpty
  obtain ⟨x₀⟩ := not_isEmpty_iff.mp hE
  refine ⟨hY, hXZ.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  have hF_cont : Continuous F := hF_lip.continuous
  rcases eq_zero_or_pos L with rfl | hL
  · obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ x, F x = c :=
      ⟨F x₀, fun x ↦ dist_le_zero.mp (by simpa using hF_lip.dist_le_mul x x₀)⟩
    simp_rw [ProbabilityMeasure.coe_mk, funext hc, integral_const, probReal_univ, one_smul]
    exact tendsto_const_nhds
  have hL_pos : 0 < (L : ℝ) := NNReal.coe_pos.mpr hL
  have hXZ_int : Tendsto (fun i ↦ ∫ x, F x ∂((P i).map (X i))) l
      (𝓝 (∫ x, F x ∂(P'.map Z))) := by
    simpa only [ProbabilityMeasure.coe_mk] using
      (tendsto_iff_forall_lipschitz_integral_tendsto.mp hXZ.tendsto) F ⟨M, hF_bdd⟩ ⟨L, hF_lip⟩
  rw [Metric.tendsto_nhds]; intro ε hε
  let δ : ℝ := ε / (2 * (L : ℝ))
  have h_le (i : ι) : |∫ x, F x ∂((P i).map (Y i)) - ∫ x, F x ∂(P'.map Z)| ≤
      ε / 2 + M * (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)} +
        |∫ x, F x ∂((P i).map (X i)) - ∫ x, F x ∂(P'.map Z)| := by
    refine (abs_sub_le (∫ x, F x ∂((P i).map (Y i))) (∫ x, F x ∂((P i).map (X i)))
      (∫ x, F x ∂(P'.map Z))).trans (add_le_add ?_ le_rfl)
    have h_int {W : Ω i → E} (hW : AEMeasurable W (P i)) :
        Integrable (fun ω ↦ F (W ω)) (P i) :=
      Integrable.of_bound (hF_cont.measurable.comp_aemeasurable hW).aestronglyMeasurable
        (‖F x₀‖ + M) (ae_of_all _ fun ω ↦ by
          simp only [Real.norm_eq_abs]
          linarith [Real.dist_eq (F (W ω)) (F x₀) ▸ hF_bdd (W ω) x₀,
            abs_sub_abs_le_abs_sub (F (W ω)) (F x₀)])
    have h_diff : Integrable (fun ω ↦ |F (Y i ω) - F (X i ω)|) (P i) :=
      ((h_int (hY i)).sub (h_int (hXZ.forall_aemeasurable i))).norm
    have hS : NullMeasurableSet {ω | dist (Y i ω) (X i ω) < δ} (P i) :=
      nullMeasurableSet_lt (continuous_dist.measurable.comp_aemeasurable
        ((hY i).prodMk (hXZ.forall_aemeasurable i))) aemeasurable_const
    rw [integral_map (hY i) hF_cont.aestronglyMeasurable,
      integral_map (hXZ.forall_aemeasurable i) hF_cont.aestronglyMeasurable,
      ← integral_sub (h_int (hY i)) (h_int (hXZ.forall_aemeasurable i)), ← Real.norm_eq_abs]
    calc ‖∫ ω, F (Y i ω) - F (X i ω) ∂(P i)‖
        ≤ ∫ ω, |F (Y i ω) - F (X i ω)| ∂(P i) := by
          simpa only [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun ω ↦ F (Y i ω) - F (X i ω))
      _ = (∫ ω in {ω | dist (Y i ω) (X i ω) < δ}, |F (Y i ω) - F (X i ω)| ∂(P i)) +
            ∫ ω in {ω | δ ≤ dist (Y i ω) (X i ω)}, |F (Y i ω) - F (X i ω)| ∂(P i) := by
          rw [show {ω | δ ≤ dist (Y i ω) (X i ω)} = {ω | dist (Y i ω) (X i ω) < δ}ᶜ by
            ext ω; simp [not_lt]]; exact (integral_add_compl₀ hS h_diff).symm
      _ ≤ (∫ _ in {ω | dist (Y i ω) (X i ω) < δ}, (ε / 2) ∂(P i)) +
            ∫ _ in {ω | δ ≤ dist (Y i ω) (X i ω)}, M ∂(P i) := add_le_add
          (setIntegral_mono_on₀ h_diff.integrableOn integrableOn_const hS fun ω hω ↦
            (Real.dist_eq (F (Y i ω)) (F (X i ω)) ▸ hF_lip.dist_le_mul (Y i ω) (X i ω)).trans
              ((mul_le_mul_of_nonneg_left (le_of_lt hω) hL_pos.le).trans_eq
                (by dsimp [δ]; field_simp [hL_pos.ne'])))
          (setIntegral_mono h_diff.integrableOn integrableOn_const fun ω ↦ by
            simpa only [Real.dist_eq] using hF_bdd (Y i ω) (X i ω))
      _ ≤ ε / 2 + M * (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)} := by
          simp only [integral_const, MeasurableSet.univ, measureReal_restrict_apply,
            Set.univ_inter, smul_eq_mul]
          nlinarith [measureReal_le_one (μ := P i) (s := {ω | dist (Y i ω) (X i ω) < δ})]
  have h_rem : Tendsto (fun i ↦ M * (P i).real {ω | δ ≤ dist (Y i ω) (X i ω)} +
      |∫ x, F x ∂((P i).map (X i)) - ∫ x, F x ∂(P'.map Z)|) l (𝓝 0) := by
    simpa using ((hdist δ (by positivity)).const_mul M).add
      (tendsto_iff_norm_sub_tendsto_zero.mp hXZ_int)
  filter_upwards [h_rem.eventually (gt_mem_nhds (half_pos hε))] with i hi
  simp only [ProbabilityMeasure.coe_mk, Real.dist_eq]; linarith [h_le i]

private lemma measureReal_quad_union_lt {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsFiniteMeasure μ] {S A₁ A₂ A₃ A₄ : Set α} {η : ℝ} (hsub : S ⊆ (A₁ ∪ A₂) ∪ (A₃ ∪ A₄))
    (h₁ : μ.real A₁ < η / 4) (h₂ : μ.real A₂ < η / 4)
    (h₃ : μ.real A₃ < η / 4) (h₄ : μ.real A₄ < η / 4) : μ.real S < η :=
  calc μ.real S ≤ μ.real ((A₁ ∪ A₂) ∪ (A₃ ∪ A₄)) := measureReal_mono hsub
    _ ≤ (μ.real A₁ + μ.real A₂) + (μ.real A₃ + μ.real A₄) :=
        (measureReal_union_le _ _).trans
          (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _))
    _ < η := by linarith

private lemma tendsto_bahadur_representation_of_zEstimator
    {ι E Ω' : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    {l : Filter ι} {r : ι → ℝ} {Ψ : E → E} {V : E ≃L[ℝ] E} {θ₀ : E}
    {Ψ_est : (i : ι) → Ω i → E → E} {θ_hat : (i : ι) → Ω i → E} {Z : Ω' → E}
    (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀ = 0) (hΨ_deriv : HasFDerivAt Ψ (V : E →L[ℝ] E) θ₀)
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
        ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P')
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀)‖}) l (𝓝 0) := by
  by_cases hE : Subsingleton E
  · have h0 (i : ι) (ω : Ω i) : r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀) = 0 :=
      Subsingleton.elim _ _
    have hemp (i : ι) : {ω : Ω i | ε ≤ 0} = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ hle ↦ not_lt_of_ge hle hε
    simp_rw [h0, norm_zero, hemp, measureReal_empty]; exact tendsto_const_nhds
  have := not_subsingleton_iff_nontrivial.mp hE
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : E)
  have hV_inv_le (x : E) : ‖x‖ ≤ ‖(V.symm : E →L[ℝ] E)‖ * ‖V x‖ := by
    simpa only [ContinuousLinearEquiv.coe_coe, V.symm_apply_apply] using
      (V.symm : E →L[ℝ] E).le_opNorm (V x)
  have hVsymm_pos : 0 < ‖(V.symm : E →L[ℝ] E)‖ := by
    by_contra! hnonpos
    linarith [norm_pos_iff.mpr hv₀, hV_inv_le v₀,
      mul_nonpos_of_nonpos_of_nonneg hnonpos (norm_nonneg (V v₀))]
  let c : ℝ := ‖(V.symm : E →L[ℝ] E)‖⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hVsymm_pos
  have hV_lower (h : E) : c * ‖h‖ ≤ ‖V h‖ :=
    (mul_le_mul_of_nonneg_left (hV_inv_le h) hc_pos.le).trans_eq (by
      dsimp [c]; field_simp [hVsymm_pos.ne'])
  let R : E → E := fun θ ↦ Ψ θ - V (θ - θ₀)
  let ΔΨ : (i : ι) → Ω i → E := fun i ω ↦
    (Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)
  have hV_eq (i : ι) (ω : Ω i) : V (θ_hat i ω - θ₀) =
      Ψ_est i ω (θ_hat i ω) - Ψ_est i ω θ₀ - ΔΨ i ω - R (θ_hat i ω) := by
    dsimp [ΔΨ, R]; rw [hΨ0, sub_zero]; abel
  rw [Metric.tendsto_nhds]; intro η hη
  have hη4 : 0 < η / 4 := by positivity
  have hη16 : 0 < (η / 4) / 4 := by positivity
  obtain ⟨K, _, hev_K⟩ := exists_eventually_measureReal_norm_ge_lt hCLT hη16
  have hc4_pos : 0 < c / 4 := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp (hΨ_deriv.isLittleO.bound hc4_pos)
  let M : ℝ := max 1 ((2 / c) * (K + 1 + c / 4))
  have hev_M : ∀ᶠ i in l, (P i).real {ω | M < r i * ‖θ_hat i ω - θ₀‖} < η / 4 := by
    filter_upwards [hev_K, (hθ_cons δ hδ_pos).eventually (gt_mem_nhds hη16),
      (hZ_approx 1 zero_lt_one).eventually (gt_mem_nhds hη16),
      (hequicont (c / 4) hc4_pos).eventually (gt_mem_nhds hη16),
      hr.eventually (eventually_gt_atTop 0)] with i hiK hiθ hiZ hieq hri_pos
    refine measureReal_quad_union_lt (fun ω hω ↦ ?_) hiK hiθ hiZ hieq
    simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
    by_contra! hgood; obtain ⟨⟨hK_lt, hδ_lt⟩, ⟨hZ_lt, heq_lt⟩⟩ := hgood
    have hR_le : ‖R (θ_hat i ω)‖ ≤ (c / 4) * ‖θ_hat i ω - θ₀‖ := by
      simpa only [R, hΨ0, sub_zero, ContinuousLinearEquiv.coe_coe] using
        hδ (by rwa [dist_eq_norm] : dist (θ_hat i ω) θ₀ < δ)
    have hV_ub : ‖V (θ_hat i ω - θ₀)‖ ≤
        ‖Ψ_est i ω θ₀‖ + ‖Ψ_est i ω (θ_hat i ω)‖ + ‖ΔΨ i ω‖ + ‖R (θ_hat i ω)‖ := by
      rw [hV_eq i ω]; linarith [norm_sub_le (Ψ_est i ω (θ_hat i ω) - Ψ_est i ω θ₀ - ΔΨ i ω)
        (R (θ_hat i ω)), norm_sub_le (Ψ_est i ω (θ_hat i ω) - Ψ_est i ω θ₀) (ΔΨ i ω),
        norm_sub_le (Ψ_est i ω (θ_hat i ω)) (Ψ_est i ω θ₀)]
    have half_c : (c / 2) * ‖θ_hat i ω - θ₀‖ ≤
        ‖Ψ_est i ω θ₀‖ + ‖Ψ_est i ω (θ_hat i ω)‖ + (c / 4) * (r i)⁻¹ := by
      linarith [(hV_lower (θ_hat i ω - θ₀)).trans hV_ub, heq_lt, hR_le]
    have hr_Psi0 : r i * ‖Ψ_est i ω θ₀‖ < K := by
      rwa [norm_smul, Real.norm_of_nonneg hri_pos.le] at hK_lt
    have hr_Psi_hat : r i * ‖Ψ_est i ω (θ_hat i ω)‖ < 1 := by
      rwa [norm_smul, Real.norm_of_nonneg hri_pos.le] at hZ_lt
    have hr_inv : r i * ((c / 4) * (r i)⁻¹) = c / 4 := by field_simp [hri_pos.ne']
    have h_prod : (c / 2) * (r i * ‖θ_hat i ω - θ₀‖) ≤ K + 1 + c / 4 := by
      linarith [mul_le_mul_of_nonneg_left half_c hri_pos.le,
        show (c / 2) * (r i * ‖θ_hat i ω - θ₀‖) = r i * ((c / 2) * ‖θ_hat i ω - θ₀‖) by ring]
    have h1 := mul_le_mul_of_nonneg_left h_prod (by positivity : 0 ≤ 2 / c)
    rw [show (2 / c) * ((c / 2) * (r i * ‖θ_hat i ω - θ₀‖)) = r i * ‖θ_hat i ω - θ₀‖ by
      field_simp [hc_pos.ne']] at h1
    exact not_le_of_gt hω (h1.trans (le_max_right _ _))
  have hM_ge : 1 ≤ M := le_max_left _ _
  let α : ℝ := ε / (4 * ‖(V.symm : E →L[ℝ] E)‖ * (M + 1))
  have hα_pos : 0 < α := by positivity
  let β : ℝ := ε / (4 * ‖(V.symm : E →L[ℝ] E)‖)
  obtain ⟨δ', hδ'_pos, hδ'⟩ := Metric.eventually_nhds_iff.mp (hΨ_deriv.isLittleO.bound hα_pos)
  filter_upwards [hev_M, (hθ_cons δ' hδ'_pos).eventually (gt_mem_nhds hη4),
    (hZ_approx β (by positivity)).eventually (gt_mem_nhds hη4),
    (hequicont α hα_pos).eventually (gt_mem_nhds hη4),
    hr.eventually (eventually_gt_atTop 0)] with i hiM hiθ hiZ hieq hri_pos
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  refine measureReal_quad_union_lt (fun ω hω ↦ ?_) hiM hiθ hiZ hieq
  simp only [Set.mem_ofPred_eq, Set.mem_union] at hω ⊢
  by_contra! hgood; obtain ⟨⟨hM_le, hδ'_lt⟩, ⟨hZ_lt, heq_lt⟩⟩ := hgood
  have hR_le : ‖R (θ_hat i ω)‖ ≤ α * ‖θ_hat i ω - θ₀‖ := by
    simpa only [R, hΨ0, sub_zero, ContinuousLinearEquiv.coe_coe] using
      hδ' (by rwa [dist_eq_norm] : dist (θ_hat i ω) θ₀ < δ')
  have hid : r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀) =
      V.symm (r i • Ψ_est i ω (θ_hat i ω) - r i • ΔΨ i ω - r i • R (θ_hat i ω)) := by
    have hmaster : V (θ_hat i ω - θ₀) + Ψ_est i ω θ₀ =
        Ψ_est i ω (θ_hat i ω) - ΔΨ i ω - R (θ_hat i ω) := by rw [hV_eq i ω]; abel
    rw [← V.symm_apply_apply (r i • (θ_hat i ω - θ₀)), ← map_add, map_smul, ← smul_add,
      hmaster, smul_sub, smul_sub]
  have hnorm_le : ‖r i • (θ_hat i ω - θ₀) + V.symm (r i • Ψ_est i ω θ₀)‖ ≤
      ‖(V.symm : E →L[ℝ] E)‖ *
        (‖r i • Ψ_est i ω (θ_hat i ω)‖ + r i * ‖ΔΨ i ω‖ + r i * ‖R (θ_hat i ω)‖) := by
    rw [hid]
    have hop := (V.symm : E →L[ℝ] E).le_opNorm
      (r i • Ψ_est i ω (θ_hat i ω) - r i • ΔΨ i ω - r i • R (θ_hat i ω))
    rw [ContinuousLinearEquiv.coe_coe] at hop
    refine hop.trans (mul_le_mul_of_nonneg_left ?_ hVsymm_pos.le)
    have htri : ‖r i • Ψ_est i ω (θ_hat i ω) - r i • ΔΨ i ω - r i • R (θ_hat i ω)‖ ≤
        ‖r i • Ψ_est i ω (θ_hat i ω)‖ + ‖r i • ΔΨ i ω‖ + ‖r i • R (θ_hat i ω)‖ := by
      linarith [norm_sub_le (r i • Ψ_est i ω (θ_hat i ω) - r i • ΔΨ i ω)
        (r i • R (θ_hat i ω)), norm_sub_le (r i • Ψ_est i ω (θ_hat i ω)) (r i • ΔΨ i ω)]
    simpa only [norm_smul (r i) (ΔΨ i ω), norm_smul (r i) (R (θ_hat i ω)),
      Real.norm_of_nonneg hri_pos.le] using htri
  have hr_Δ : r i * ‖ΔΨ i ω‖ ≤ α * (1 + M) :=
    calc r i * ‖ΔΨ i ω‖ ≤ r i * (α * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖)) :=
          mul_le_mul_of_nonneg_left heq_lt.le hri_pos.le
      _ = α * (r i * (r i)⁻¹ + r i * ‖θ_hat i ω - θ₀‖) := by ring
      _ = α * (1 + r i * ‖θ_hat i ω - θ₀‖) := by rw [mul_inv_cancel₀ hri_pos.ne']
      _ ≤ α * (1 + M) := mul_le_mul_of_nonneg_left (by linarith) hα_pos.le
  have hr_R : r i * ‖R (θ_hat i ω)‖ ≤ α * M :=
    (by linarith [mul_le_mul_of_nonneg_left hR_le hri_pos.le] :
      r i * ‖R (θ_hat i ω)‖ ≤ α * (r i * ‖θ_hat i ω - θ₀‖)).trans
      (mul_le_mul_of_nonneg_left hM_le hα_pos.le)
  have h1 : ‖(V.symm : E →L[ℝ] E)‖ * ‖r i • Ψ_est i ω (θ_hat i ω)‖ < ε / 4 :=
    (show ‖(V.symm : E →L[ℝ] E)‖ * β = ε / 4 by dsimp [β]; field_simp [hVsymm_pos.ne']) ▸
      mul_lt_mul_of_pos_left hZ_lt hVsymm_pos
  have h2 : ‖(V.symm : E →L[ℝ] E)‖ * (α * (1 + M)) = ε / 4 := by
    dsimp [α]; field_simp [hVsymm_pos.ne', (by positivity : (0 : ℝ) < M + 1).ne']; ring
  have h3 : ‖(V.symm : E →L[ℝ] E)‖ * (α * M) ≤ ε / 4 := by
    linarith [mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (by linarith : M ≤ 1 + M) hα_pos.le) hVsymm_pos.le]
  exact not_le_of_gt (by
    linarith [hnorm_le, mul_le_mul_of_nonneg_left hr_Δ hVsymm_pos.le,
      mul_le_mul_of_nonneg_left hr_R hVsymm_pos.le]) hω

private lemma tendstoInDistribution_huber_sandwich_multivariateGaussian
    {ι I₀ Ω' Ω'' : Type*} {Ω : ι → Type*} [Fintype I₀] [DecidableEq I₀]
    [∀ i, MeasurableSpace (Ω i)] {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    [MeasurableSpace Ω''] {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {Ψ : EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀} {V S : Matrix I₀ I₀ ℝ}
    {θ₀ : EuclideanSpace ℝ I₀}
    {Ψ_est : (i : ι) → Ω i → EuclideanSpace ℝ I₀ → EuclideanSpace ℝ I₀}
    {θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ I₀}
    {Z : Ω' → EuclideanSpace ℝ I₀} {W : Ω'' → EuclideanSpace ℝ I₀}
    (hV : IsUnit V.det) (hS : S.PosSemidef) (hr : Tendsto r l atTop) (hΨ0 : Ψ θ₀ = 0)
    (hΨ_deriv : HasFDerivAt Ψ (Matrix.toEuclideanCLM (𝕜 := ℝ) V) θ₀)
    (hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i))
    (hθ_cons : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖θ_hat i ω - θ₀‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun i ↦ (P i).real {ω | ε ≤ ‖r i • Ψ_est i ω (θ_hat i ω)‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖θ_hat i ω - θ₀‖) ≤
        ‖(Ψ_est i ω (θ_hat i ω) - Ψ (θ_hat i ω)) - (Ψ_est i ω θ₀ - Ψ θ₀)‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω θ₀) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 S) P')
    (hW : HasLaw W (multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose)) P'') :
    TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - θ₀)) l W P P'' := by
  have hV_ne : V.det ≠ 0 := isUnit_iff_ne_zero.mp hV
  have hΨ_deriv' : HasFDerivAt Ψ (V.toEuclideanCLE hV_ne :
      EuclideanSpace ℝ I₀ →L[ℝ] EuclideanSpace ℝ I₀) θ₀ := by rwa [Matrix.coe_toEuclideanCLE]
  have hbah : TendstoInDistribution (fun i ω ↦ r i • (θ_hat i ω - θ₀)) l
      (fun ω' ↦ -(V.toEuclideanCLE hV_ne).symm (Z ω')) P P' := by
    refine tendstoInDistribution_of_tendsto_measure_dist_ge
      (hCLT.continuous_comp (g := fun y ↦ -(V.toEuclideanCLE hV_ne).symm y)
        (V.toEuclideanCLE hV_ne).symm.continuous.neg)
      (fun i ↦ (measurable_const_smul (r i)).comp_aemeasurable ((hθ_meas i).sub_const θ₀))
      fun ε hε ↦ (tendsto_bahadur_representation_of_zEstimator hr hΨ0 hΨ_deriv' hθ_cons
        hZ_approx hequicont hCLT hε).congr fun i ↦ ?_
    congr 1; ext ω; simp only [Function.comp_apply, dist_eq_norm, sub_neg_eq_add]
  let L : Matrix I₀ I₀ ℝ := -V⁻¹
  have hfun : (fun ω' ↦ -(V.toEuclideanCLE hV_ne).symm (Z ω')) =
      (fun x ↦ L.toEuclideanLin x + 0) ∘ Z := by ext ω' k; simp [L]
  have hmap : P'.map (fun ω' ↦ -(V.toEuclideanCLE hV_ne).symm (Z ω')) =
      multivariateGaussian 0 (V⁻¹ * S * V⁻¹.transpose) := by
    rw [hfun, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hZ.aemeasurable,
      hZ.map_eq, TauCeti.Probability.map_affine_multivariateGaussian 0 hS L 0, map_zero, add_zero]
    have hcov : L * S * L.transpose = V⁻¹ * S * V⁻¹.transpose := by
      change (-V⁻¹) * S * (-V⁻¹).transpose = V⁻¹ * S * V⁻¹.transpose
      rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
    rw [hcov]
  have hpm : (⟨P'.map (fun ω' ↦ -(V.toEuclideanCLE hV_ne).symm (Z ω')), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ I₀)) = ⟨P''.map W, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap.trans hW.map_eq.symm)
  exact ⟨hbah.forall_aemeasurable, hW.aemeasurable, hpm ▸ hbah.tendsto⟩

end AsymptoticNormalityHelpers

/-- **General sandwich asymptotic normality (`main.tex:601-605`)**:
under score-limit consistency `IsScoreLimit μ ℓ Set.univ Set.univ ψStar lam₀`, symmetry and
invertibility of `i_mat = fisherInfoMatrix μ ℓ ψStar lam₀`, score-product integrability giving
`q_mat = trueOuterScoreMatrix μ ℓ ψStar lam₀`, Jacobian `HasFDerivAt (expectedScoreVec μ ℓ)
(Matrix.toEuclideanCLM (-i_mat))`, empirical score-equation convergence, and multivariate
Gaussian CLT for `r i • Ψ_est i · θ₀ →_d N(0, q_mat)`, the rescaled interest estimator
satisfies `r i • (ψ_hat i ω - ψStar) →_d N(0, (i_mat⁻¹ * q_mat * i_mat⁻¹)_{ψψ})`. -/
theorem sandwich_asymptotic_normality {ι p q 𝒴 Ω' Ω'' : Type*} {Ω : ι → Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴]
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure 𝒴} {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψStar : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q}
    (hlim : IsScoreLimit μ ℓ Set.univ Set.univ ψStar lam₀)
    (hC2 : ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)))
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψStar) lam₀) μ)
    (hi : IsUnit (fisherInfoMatrix μ ℓ ψStar lam₀))
    (hs_int : ∀ a b : p ⊕ q, Integrable
      (fun y ↦ Sum.elim (scorePsiVec ℓ ψStar lam₀ y) (scoreLamVec ℓ ψStar lam₀ y) a *
        Sum.elim (scorePsiVec ℓ ψStar lam₀ y) (scoreLamVec ℓ ψStar lam₀ y) b) μ)
    (hr : Tendsto r l atTop)
    (hΨ_deriv : HasFDerivAt (expectedScoreVec μ ℓ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-(fisherInfoMatrix μ ℓ ψStar lam₀)))
      (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)))
    {Ψ_est : (i : ι) → Ω i → EuclideanSpace ℝ (p ⊕ q) → EuclideanSpace ℝ (p ⊕ q)}
    {ψ_hat : (i : ι) → Ω i → EuclideanSpace ℝ p}
    {lam_hat : (i : ι) → Ω i → EuclideanSpace ℝ q}
    {Z : Ω' → EuclideanSpace ℝ (p ⊕ q)} {W_psi : Ω'' → EuclideanSpace ℝ p}
    (hψ_meas : ∀ i, AEMeasurable (ψ_hat i) (P i))
    (hlam_meas : ∀ i, AEMeasurable (lam_hat i) (P i))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω) -
        EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • Ψ_est i ω
        (EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω))‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω) -
        EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)‖) ≤
        ‖(Ψ_est i ω (EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω)) -
            expectedScoreVec μ ℓ (EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω))) -
          (Ψ_est i ω (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)) -
            expectedScoreVec μ ℓ (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)))‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω
      (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀))) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (trueOuterScoreMatrix μ ℓ ψStar lam₀)) P')
    (hW_psi : HasLaw W_psi (multivariateGaussian 0
      (((fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹ * trueOuterScoreMatrix μ ℓ ψStar lam₀ *
        (fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹).toBlocks₁₁)) P'') :
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l W_psi P P'' := by
  let i_mat := fisherInfoMatrix μ ℓ ψStar lam₀
  let q_mat := trueOuterScoreMatrix μ ℓ ψStar lam₀
  let θ₀ := (EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)).symm (ψStar, lam₀)
  let θ_hat : (i : ι) → Ω i → EuclideanSpace ℝ (p ⊕ q) := fun i ω ↦
    EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω)
  have hlim' := (isScoreLimit_iff _ _ _ _ _ _).mp hlim
  have hΨ0 : expectedScoreVec μ ℓ θ₀ = 0 :=
    (expectedScoreVec_eq_zero_iff μ ℓ ψStar lam₀).mpr ⟨hlim'.2.2.1, hlim'.2.2.2⟩
  have hsym_i : i_mat.IsSymm := fisherInfoMatrix_isSymm_of_contDiffAt hC2 hy_pl
  have hq_psd : q_mat.PosSemidef := trueOuterScoreMatrix_posSemidef hs_int
  have hV_unit : IsUnit (-i_mat).det := (Matrix.isUnit_iff_isUnit_det (-i_mat)).mp hi.neg
  have hθ_meas : ∀ i, AEMeasurable (θ_hat i) (P i) := fun i ↦
    EuclideanSpace.sumEquivProd.symm.continuous.measurable.comp_aemeasurable
      ((hψ_meas i).prodMk (hlam_meas i))
  have hcov_eq : (-i_mat)⁻¹ * q_mat * (-i_mat)⁻¹.transpose = i_mat⁻¹ * q_mat * i_mat⁻¹ := by
    rw [neg_inv_eq_inv_neg hi, Matrix.transpose_neg, Matrix.transpose_nonsing_inv, hsym_i.eq,
      Matrix.neg_mul, Matrix.mul_neg, Matrix.neg_mul, neg_neg]
  have hcov_psd : (i_mat⁻¹ * q_mat * i_mat⁻¹).PosSemidef := by
    have h := hq_psd.mul_mul_conjTranspose_same (i_mat⁻¹)
    have hct : (i_mat⁻¹).conjTranspose = i_mat⁻¹ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_nonsing_inv, hsym_i.eq]
    rwa [hct] at h
  let P''' : Measure (EuclideanSpace ℝ (p ⊕ q)) :=
    multivariateGaussian 0 (i_mat⁻¹ * q_mat * i_mat⁻¹)
  have hfull := tendstoInDistribution_huber_sandwich_multivariateGaussian
    (V := -i_mat) (S := q_mat) (Ψ := expectedScoreVec μ ℓ) (θ₀ := θ₀) (θ_hat := θ_hat)
    hV_unit hq_psd hr hΨ0 hΨ_deriv hθ_meas hθ_cons hZ_approx hequicont hCLT hZ
    (by
      have hlaw : HasLaw id (multivariateGaussian 0 (i_mat⁻¹ * q_mat * i_mat⁻¹)) P''' :=
        ⟨aemeasurable_id, Measure.map_id⟩
      rwa [hcov_eq])
  let projPsi : EuclideanSpace ℝ (p ⊕ q) → EuclideanSpace ℝ p := fun x ↦
    WithLp.toLp 2 fun j ↦ x (Sum.inl j)
  have hproj_cont : Continuous projPsi :=
    (EuclideanSpace.equiv p ℝ).symm.continuous.comp
      (continuous_pi fun j ↦ PiLp.continuous_apply 2 _ (Sum.inl j))
  have hproj := hfull.continuous_comp hproj_cont
  have hfun_eq : (fun i ↦ projPsi ∘ fun ω ↦ r i • (θ_hat i ω - θ₀)) =
      fun i ω ↦ r i • (ψ_hat i ω - ψStar) := by
    funext i ω
    ext j
    simp [projPsi, θ_hat, θ₀, EuclideanSpace.sumEquivProd]
  have hmap_eq : P'''.map (projPsi ∘ id) =
      multivariateGaussian 0 ((i_mat⁻¹ * q_mat * i_mat⁻¹).toBlocks₁₁) := by
    change (multivariateGaussian 0 (i_mat⁻¹ * q_mat * i_mat⁻¹)).map projPsi = _
    rw [TauCeti.Probability.map_comp_multivariateGaussian 0 hcov_psd Sum.inl]
    have hm : (WithLp.toLp 2 fun k : p ↦ (0 : EuclideanSpace ℝ (p ⊕ q)) (Sum.inl k)) = 0 := by
      ext j; simp
    have hsub : (i_mat⁻¹ * q_mat * i_mat⁻¹).submatrix Sum.inl Sum.inl =
        (i_mat⁻¹ * q_mat * i_mat⁻¹).toBlocks₁₁ := rfl
    rw [hm, hsub]
  rw [hfun_eq] at hproj
  have hpm : (⟨P'''.map (projPsi ∘ id), inferInstance⟩ :
      ProbabilityMeasure (EuclideanSpace ℝ p)) = ⟨P''.map W_psi, inferInstance⟩ :=
    ProbabilityMeasure.toMeasure_injective (hmap_eq.trans hW_psi.map_eq.symm)
  exact ⟨hproj.forall_aemeasurable, hW_psi.aemeasurable, hpm ▸ hproj.tendsto⟩

/-- **Orthogonal sandwich variance collapse (`main.tex:607-611`)**: under `IsMOrthogonalAt μ ℓ
ψStar lam₀`, `C²` regularity, and invertibility of the diagonal blocks `i_pp` and `i_ll`, the
off-diagonal Fisher blocks `i_pl` and `i_lp` vanish, `fisherInfoMatrix` is invertible, the
sandwich covariance block collapses to `i_pp⁻¹ * q_mat.toBlocks₁₁ * i_pp⁻¹`, and
`r i • (ψ_hat i ω - ψStar)` converges in distribution to `N(0, i_pp⁻¹ * q_{ψψ} * i_pp⁻¹)`. -/
theorem sandwich_asymptotic_normality_of_orthogonal {ι p q 𝒴 Ω' Ω'' : Type*} {Ω : ι → Type*}
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴]
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure 𝒴} {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψStar : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q}
    (hlim : IsScoreLimit μ ℓ Set.univ Set.univ ψStar lam₀)
    (horth : IsMOrthogonalAt μ ℓ ψStar lam₀)
    (hC2 : ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)))
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψStar) lam₀) μ)
    (hpp : IsUnit (fisherInfoPsiPsi μ ℓ ψStar lam₀))
    (hll : IsUnit (fisherInfoLamLam μ ℓ ψStar lam₀))
    (hs_int : ∀ a b : p ⊕ q, Integrable
      (fun y ↦ Sum.elim (scorePsiVec ℓ ψStar lam₀ y) (scoreLamVec ℓ ψStar lam₀ y) a *
        Sum.elim (scorePsiVec ℓ ψStar lam₀ y) (scoreLamVec ℓ ψStar lam₀ y) b) μ)
    (hr : Tendsto r l atTop)
    (hΨ_deriv : HasFDerivAt (expectedScoreVec μ ℓ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-(fisherInfoMatrix μ ℓ ψStar lam₀)))
      (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)))
    {Ψ_est : (i : ι) → Ω i → EuclideanSpace ℝ (p ⊕ q) → EuclideanSpace ℝ (p ⊕ q)}
    {ψ_hat : (i : ι) → Ω i → EuclideanSpace ℝ p}
    {lam_hat : (i : ι) → Ω i → EuclideanSpace ℝ q}
    {Z : Ω' → EuclideanSpace ℝ (p ⊕ q)} {W_psi : Ω'' → EuclideanSpace ℝ p}
    (hψ_meas : ∀ i, AEMeasurable (ψ_hat i) (P i))
    (hlam_meas : ∀ i, AEMeasurable (lam_hat i) (P i))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω) -
        EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • Ψ_est i ω
        (EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω))‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω) -
        EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)‖) ≤
        ‖(Ψ_est i ω (EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω)) -
            expectedScoreVec μ ℓ (EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω))) -
          (Ψ_est i ω (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)) -
            expectedScoreVec μ ℓ (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)))‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω
      (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀))) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (trueOuterScoreMatrix μ ℓ ψStar lam₀)) P')
    (hW_psi : HasLaw W_psi (multivariateGaussian 0
      ((fisherInfoPsiPsi μ ℓ ψStar lam₀)⁻¹ *
        (trueOuterScoreMatrix μ ℓ ψStar lam₀).toBlocks₁₁ *
        (fisherInfoPsiPsi μ ℓ ψStar lam₀)⁻¹)) P'') :
    let i_pp := fisherInfoPsiPsi μ ℓ ψStar lam₀
    let i_mat := fisherInfoMatrix μ ℓ ψStar lam₀
    let q_mat := trueOuterScoreMatrix μ ℓ ψStar lam₀
    fisherInfoPsiLam μ ℓ ψStar lam₀ = 0 ∧
    fisherInfoLamPsi μ ℓ ψStar lam₀ = 0 ∧
    IsUnit i_mat ∧
    i_mat⁻¹.toBlocks₁₁ = i_pp⁻¹ ∧
    (i_mat⁻¹ * q_mat * i_mat⁻¹).toBlocks₁₁ = i_pp⁻¹ * q_mat.toBlocks₁₁ * i_pp⁻¹ ∧
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l W_psi P P'' := by
  intro i_pp i_mat q_mat
  obtain ⟨hpl, hlp, hmat, hunit⟩ :=
    isUnit_fisherInfoMatrix_of_orthogonal hC2 hy_pl horth hpp hll
  have hinv11 : i_mat⁻¹.toBlocks₁₁ = i_pp⁻¹ := by
    change (fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹.toBlocks₁₁ = _
    rw [hmat]
    exact inv_blockInfo_diag_toBlocks₁₁ _ _ hpp hll
  have hsand : (i_mat⁻¹ * q_mat * i_mat⁻¹).toBlocks₁₁ = i_pp⁻¹ * q_mat.toBlocks₁₁ * i_pp⁻¹ := by
    change ((fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹ * q_mat *
      (fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹).toBlocks₁₁ = _
    rw [hmat]
    exact sandwich_toBlocks₁₁_of_orthogonal _ _ q_mat hpp hll
  have hdist : TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l W_psi P P'' := by
    refine sandwich_asymptotic_normality hlim hC2 hy_pl hunit hs_int hr hΨ_deriv hψ_meas
      hlam_meas hθ_cons hZ_approx hequicont hCLT hZ ?_
    rwa [show ((fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹ * trueOuterScoreMatrix μ ℓ ψStar lam₀ *
      (fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹).toBlocks₁₁ =
      i_pp⁻¹ * q_mat.toBlocks₁₁ * i_pp⁻¹ from hsand]
  exact ⟨hpl, hlp, hunit, hinv11, hsand, hdist⟩

/-- **Orthogonal information recovery (`main.tex:610-611`)**: when `ψStar ⊥_m lam₀` and the
interest outer-score block satisfies `q_{ψψ} * i^{ψψ} = 1` (a weaker requirement than `q = i`),
the asymptotic variance of `r i • (ψ_hat i ω - ψStar)` recovers `i^{ψψ} = i_mat⁻¹.toBlocks₁₁`. -/
theorem sandwich_asymptotic_normality_of_orthogonal_recovery {ι p q 𝒴 Ω' Ω'' : Type*}
    {Ω : ι → Type*} [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] [MeasurableSpace 𝒴]
    [∀ i, MeasurableSpace (Ω i)] [MeasurableSpace Ω'] [MeasurableSpace Ω'']
    {μ : Measure 𝒴} {P : (i : ι) → Measure (Ω i)} [∀ i, IsProbabilityMeasure (P i)]
    {P' : Measure Ω'} [IsProbabilityMeasure P']
    {P'' : Measure Ω''} [IsProbabilityMeasure P'']
    {l : Filter ι} [l.IsCountablyGenerated] {r : ι → ℝ}
    {ℓ : EuclideanSpace ℝ p → EuclideanSpace ℝ q → 𝒴 → ℝ}
    {ψStar : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q}
    (hlim : IsScoreLimit μ ℓ Set.univ Set.univ ψStar lam₀)
    (horth : IsMOrthogonalAt μ ℓ ψStar lam₀)
    (hC2 : ∀ᵐ y ∂μ, ContDiffAt ℝ 2
      (fun θ : EuclideanSpace ℝ (p ⊕ q) ↦
        ℓ (EuclideanSpace.sumEquivProd θ).1 (EuclideanSpace.sumEquivProd θ).2 y)
      (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)))
    (hy_pl : Integrable
      (fun y ↦ fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψStar) lam₀) μ)
    (hpp : IsUnit (fisherInfoPsiPsi μ ℓ ψStar lam₀))
    (hll : IsUnit (fisherInfoLamLam μ ℓ ψStar lam₀))
    (hs_int : ∀ a b : p ⊕ q, Integrable
      (fun y ↦ Sum.elim (scorePsiVec ℓ ψStar lam₀ y) (scoreLamVec ℓ ψStar lam₀ y) a *
        Sum.elim (scorePsiVec ℓ ψStar lam₀ y) (scoreLamVec ℓ ψStar lam₀ y) b) μ)
    (hq_orth : (trueOuterScoreMatrix μ ℓ ψStar lam₀).toBlocks₁₁ *
      (fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹.toBlocks₁₁ = 1)
    (hr : Tendsto r l atTop)
    (hΨ_deriv : HasFDerivAt (expectedScoreVec μ ℓ)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (-(fisherInfoMatrix μ ℓ ψStar lam₀)))
      (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)))
    {Ψ_est : (i : ι) → Ω i → EuclideanSpace ℝ (p ⊕ q) → EuclideanSpace ℝ (p ⊕ q)}
    {ψ_hat : (i : ι) → Ω i → EuclideanSpace ℝ p}
    {lam_hat : (i : ι) → Ω i → EuclideanSpace ℝ q}
    {Z : Ω' → EuclideanSpace ℝ (p ⊕ q)} {W_psi : Ω'' → EuclideanSpace ℝ p}
    (hψ_meas : ∀ i, AEMeasurable (ψ_hat i) (P i))
    (hlam_meas : ∀ i, AEMeasurable (lam_hat i) (P i))
    (hθ_cons : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω) -
        EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)‖}) l (𝓝 0))
    (hZ_approx : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε ≤ ‖r i • Ψ_est i ω
        (EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω))‖}) l (𝓝 0))
    (hequicont : ∀ ε : ℝ, 0 < ε → Tendsto (fun i ↦ (P i).real
      {ω | ε * ((r i)⁻¹ + ‖EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω) -
        EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)‖) ≤
        ‖(Ψ_est i ω (EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω)) -
            expectedScoreVec μ ℓ (EuclideanSpace.sumEquivProd.symm (ψ_hat i ω, lam_hat i ω))) -
          (Ψ_est i ω (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)) -
            expectedScoreVec μ ℓ (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)))‖}) l (𝓝 0))
    (hCLT : TendstoInDistribution (fun i ω ↦ r i • Ψ_est i ω
      (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀))) l Z P P')
    (hZ : HasLaw Z (multivariateGaussian 0 (trueOuterScoreMatrix μ ℓ ψStar lam₀)) P')
    (hW_psi : HasLaw W_psi (multivariateGaussian 0
      ((fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹.toBlocks₁₁)) P'') :
    let i_mat := fisherInfoMatrix μ ℓ ψStar lam₀
    let q_mat := trueOuterScoreMatrix μ ℓ ψStar lam₀
    (i_mat⁻¹ * q_mat * i_mat⁻¹).toBlocks₁₁ = i_mat⁻¹.toBlocks₁₁ ∧
    TendstoInDistribution (fun i ω ↦ r i • (ψ_hat i ω - ψStar)) l W_psi P P'' := by
  intro i_mat q_mat
  obtain ⟨_, _, hmat, hunit⟩ :=
    isUnit_fisherInfoMatrix_of_orthogonal hC2 hy_pl horth hpp hll
  have hinv11 : i_mat⁻¹.toBlocks₁₁ = (fisherInfoPsiPsi μ ℓ ψStar lam₀)⁻¹ := by
    change (fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹.toBlocks₁₁ = _
    rw [hmat]
    exact inv_blockInfo_diag_toBlocks₁₁ _ _ hpp hll
  have hsand : (i_mat⁻¹ * q_mat * i_mat⁻¹).toBlocks₁₁ = i_mat⁻¹.toBlocks₁₁ := by
    change ((fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹ * q_mat *
      (fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹).toBlocks₁₁ = _
    rw [hmat, sandwich_toBlocks₁₁_of_orthogonal _ _ q_mat hpp hll, ← hinv11,
      Matrix.mul_assoc, show q_mat.toBlocks₁₁ * i_mat⁻¹.toBlocks₁₁ = 1 from hq_orth,
      Matrix.mul_one]
  refine ⟨hsand, ?_⟩
  refine sandwich_asymptotic_normality hlim hC2 hy_pl hunit hs_int hr hΨ_deriv hψ_meas
    hlam_meas hθ_cons hZ_approx hequicont hCLT hZ ?_
  rwa [show ((fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹ * trueOuterScoreMatrix μ ℓ ψStar lam₀ *
    (fisherInfoMatrix μ ℓ ψStar lam₀)⁻¹).toBlocks₁₁ = i_mat⁻¹.toBlocks₁₁ from hsand]

end ExpectedScoreDerivAndSandwich

end

end Papers.arxiv_2402_05708
