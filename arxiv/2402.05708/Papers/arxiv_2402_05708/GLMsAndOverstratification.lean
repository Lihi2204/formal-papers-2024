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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.GeneralConsistency
public import Papers.arxiv_2402_05708.InformationOrthog

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Generalized Linear Models, Marginal Structural Models, and Overstratification

This module formalizes §2.3 (generalized linear models with misspecified dispersion and omitted
covariates), §2.4 (frugal parametrizations of marginal structural models), and §3.3 / Appendix A.7
(overstratification in canonical exponential-family regression) from Battey and Reid
(`arXiv:2402.05708`). All declarations are proved under standard Lean axioms.

## Main declarations

- `glmDispersionLogLik`, `glmDispersion_fderiv_psi`, `glmDispersion_crossDeriv`,
  `glmDispersion_isLocalMOrthogonalPsi_and_consistent`, `glmDispersion_assumedCrossDeriv_eq_zero`,
  `glmDispersion_not_parameterCut_counterexample`: canonical GLM with misspecified dispersion,
  exact score and cross-derivative, local `m`-orthogonality `ψ^* ⊥_m Λ` and consistency, and
  counterexample showing misspecified dispersion is not a parameter cut.
- `glmFullLogLik`, `glmOmittedLogLik`, `eqOrthoGLM`, `glmOmitted_expectedScore_mvt`,
  `glmOmitted_normalLinear_consistent_of_orthog`, `glmOmitted_noncollapsible_counterexample`:
  omitted covariates in GLMs, parameter orthogonality characterization, Mean Value Theorem score
  representation, consistency in normal-theory linear regression with orthogonal columns, and
  non-collapsibility counterexample for exponential/Poisson regression.
- `frugalMSMLogLik`, `frugalMSM_hasParameterCut`, `frugalMSM_isGlobalMOrthogonal`,
  `frugalMSM_consistent`: parameter cut, global `m`-orthogonality, and consistency of frugal
  marginal structural model factorizations.
- `overstratLogLik`, `overstratResidual`, `overstrat_expectedScore_eq`, `overstratWeightDiag`,
  `overstratInfoBlocks`, `overstrat_expectedCrossDeriv_eq`, `overstrat_linear_coxWong_holds`,
  `overstrat_general_violates_consistency_and_coxWong`, `overstrat_consistent_at_zero_nuisance`:
  Proposition 3.1 (`propOverstrat`) on overstratified exponential-family regression.

## Source correspondence

- `main.tex:188`, `538-547`:
  `glmDispersionLogLik`, `glmDispersion_fderiv_psi`, `glmDispersion_crossDeriv`,
  `glmDispersion_isLocalMOrthogonalPsi_and_consistent`,
  `glmDispersion_not_parameterCut_counterexample`.
- `main.tex:548-566`: `glmFullLogLik`, `glmOmittedLogLik`, `eqOrthoGLM`,
  `glmOmitted_expectedScore_mvt`, `glmOmitted_normalLinear_consistent_of_orthog`,
  `glmOmitted_noncollapsible_counterexample`.
- `main.tex:568-571`: `frugalMSMLogLik`, `frugalMSM_hasParameterCut`,
  `frugalMSM_isGlobalMOrthogonal`, `frugalMSM_consistent`.
- `main.tex:626-639`, `891-916`:
  `overstratLogLik`, `overstrat_expectedScore_eq`, `overstratInfoBlocks`,
  `overstrat_linear_coxWong_holds`, `overstrat_general_violates_consistency_and_coxWong`,
  `overstrat_consistent_at_zero_nuisance`.

## Source notes

- `main.tex:188` vs `main.tex:540`: `main.tex:188` cites misspecified dispersion in a generalized
  linear model as an example of a parameter cut (`∇²_{ψλ} ℓ(ψ, λ; y) = 0` identically in `y`),
  whereas `main.tex:540` notes `ψ^* ⊥_m φ_i` (`𝔼_m[∇²_{ψλ} ℓ(ψ^*, λ)] = 0`). Theorem
  `glmDispersion_not_parameterCut_counterexample` exhibits a 1-observation Gaussian dispersion
  model where `HasParameterCut` fails (`∂²ℓ/∂ψ∂λ = -2 ≠ 0` at `y = 2, ψ = 0, λ = 1`) while local
  `m`-orthogonality `ψ^* ⊥_m Λ` holds.
- `main.tex:911` and `main.tex:914`: in the proof of Proposition 3.1 (`propOverstrat`, Appendix
  A.7), the second equality on line 911 omits the minus sign in
  `i^{ψλ} = -i^{ψψ} i_{ψλ} i_{λλ}⁻¹`, and line 914 writes `d = D^* W λ` instead of
  `d = -D^* W λ` (since `d_i = K'(η_i) - K'(ξ_i^*)` with `ξ^* = η + W λ`). With both signs
  repaired, `i^{ψψ} g_ψ = -i^{ψψ} Xᵀ D^* W λ` and `i^{ψλ} g_λ = +i^{ψψ} Xᵀ D^* W λ` still cancel
  identically (`overstrat_linear_coxWong_holds`).
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory Set
open scoped Matrix

public section

section ExpFamilyHelpers

private noncomputable def rowProjCLM {p : Type*} [Fintype p] (c : p → ℝ) :
    EuclideanSpace ℝ p →L[ℝ] ℝ :=
  ∑ j : p, c j • EuclideanSpace.proj (𝕜 := ℝ) j

private lemma rowProjCLM_apply {p : Type*} [Fintype p] (c : p → ℝ) (ψ : EuclideanSpace ℝ p) :
    rowProjCLM c ψ = ∑ j : p, c j * ψ j := by
  simp [rowProjCLM, sum_apply, smul_apply, smul_eq_mul]

private lemma rowProjCLM_single {p : Type*} [Fintype p] [DecidableEq p] (c : p → ℝ) (j : p) :
    rowProjCLM c (EuclideanSpace.single j 1) = c j := by
  rw [rowProjCLM_apply]; simp [PiLp.single_apply]

private lemma sum_proj_single {p : Type*} [Fintype p] [DecidableEq p] (c : p → ℝ) (j : p) :
    (∑ j' : p, c j' • EuclideanSpace.proj (𝕜 := ℝ) j') (EuclideanSpace.single j 1) = c j :=
  rowProjCLM_single c j

private lemma rowProjCLM_matrix {n p : Type*} [Fintype p] (X : Matrix n p ℝ) (i : n)
    (ψ : EuclideanSpace ℝ p) :
    rowProjCLM (X i) ψ = (X *ᵥ ⇑ψ) i := by
  rw [rowProjCLM_apply]; simp [Matrix.mulVec, dotProduct]

private lemma clm_eq_zero_of_single {p : Type*} [Finite p] [DecidableEq p]
    {g : EuclideanSpace ℝ p →L[ℝ] ℝ} (hg : ∀ j : p, g (EuclideanSpace.single j 1) = 0) :
    g = 0 := by
  have := Fintype.ofFinite p
  apply ContinuousLinearMap.coe_inj.mp
  apply (EuclideanSpace.basisFun p ℝ).toBasis.ext
  intro j; simp [EuclideanSpace.basisFun_apply, hg j]

private lemma clm2_eq_zero_of_single {p q : Type*} [Finite p] [DecidableEq p]
    [Finite q] [DecidableEq q]
    {C : EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ)}
    (hC : ∀ (k : q) (j : p), C (EuclideanSpace.single k 1) (EuclideanSpace.single j 1) = 0) :
    C = 0 := by
  have := Fintype.ofFinite q
  apply ContinuousLinearMap.coe_inj.mp
  apply (EuclideanSpace.basisFun q ℝ).toBasis.ext
  intro k
  simpa [EuclideanSpace.basisFun_apply] using congrArg DFunLike.coe (clm_eq_zero_of_single (hC k))

private lemma hasFDerivAt_expFamilySum {G n : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [Fintype n] (wt : n → ℝ) (L : n → G →L[ℝ] ℝ) (c : n → ℝ) (K : ℝ → ℝ) (θ : G) (y : n → ℝ)
    (r : ℝ) (hK : ∀ i : n, DifferentiableAt ℝ K (L i θ + c i)) :
    HasFDerivAt (fun θ' : G ↦ (∑ i : n, wt i * (y i * (L i θ' + c i) - K (L i θ' + c i))) + r)
      (∑ i : n, (wt i * (y i - deriv K (L i θ + c i))) • L i) θ := by
  have hterm : ∀ i ∈ (Finset.univ : Finset n),
      HasFDerivAt (fun θ' : G ↦ wt i * (y i * (L i θ' + c i) - K (L i θ' + c i)))
        ((wt i * (y i - deriv K (L i θ + c i))) • L i) θ := by
    intro i _
    have hlin : HasFDerivAt (fun θ' : G ↦ L i θ' + c i) (L i) θ :=
      (L i).hasFDerivAt.add_const (c i)
    have hKi := (hK i).hasDerivAt.comp_hasFDerivAt θ hlin
    refine (((hlin.const_mul (y i)).fun_sub hKi).const_mul (wt i)).congr_fderiv ?_
    ext v; simp [smul_eq_mul]; ring
  exact (HasFDerivAt.fun_sum hterm).add_const r

private lemma integral_expFamilyScore {G n : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [Fintype n] [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (wt : n → ℝ) (L : n → G →L[ℝ] ℝ) (c : n → ℝ) (K : ℝ → ℝ) (θ : G)
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ) :
    (∫ y : n → ℝ, (∑ i : n, (wt i * (y i - deriv K (L i θ + c i))) • L i) ∂μ) =
      ∑ i : n, (wt i * ((∫ y, y i ∂μ) - deriv K (L i θ + c i))) • L i := by
  have hterm : ∀ i : n,
      Integrable (fun y : n → ℝ ↦ (wt i * (y i - deriv K (L i θ + c i))) • L i) μ := fun i ↦
    (((hy i).sub (integrable_const _)).const_mul (wt i)).smul_const (L i)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_const, integral_const_mul, integral_sub (hy i) (integrable_const _),
    integral_const]
  simp

private lemma integral_expFamilyObj {G n : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [Fintype n] [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (wt : n → ℝ) (L : n → G →L[ℝ] ℝ) (c : n → ℝ) (K : ℝ → ℝ) (r : (n → ℝ) → ℝ) (θ : G)
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ) (hr : Integrable r μ) :
    (∫ y : n → ℝ, ((∑ i : n, wt i * (y i * (L i θ + c i) - K (L i θ + c i))) + r y) ∂μ) =
      (∑ i : n, wt i * ((∫ y, y i ∂μ) * (L i θ + c i) - K (L i θ + c i))) + ∫ y, r y ∂μ := by
  have hterm : ∀ i : n,
      Integrable (fun y : n → ℝ ↦ wt i * (y i * (L i θ + c i) - K (L i θ + c i))) μ := fun i ↦
    (((hy i).mul_const (L i θ + c i)).sub (integrable_const _)).const_mul (wt i)
  rw [integral_add (integrable_finsetSum Finset.univ fun i _ ↦ hterm i) hr,
    integral_finsetSum Finset.univ fun i _ ↦ hterm i]
  refine congrArg (· + ∫ y, r y ∂μ) (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [integral_const_mul, integral_sub ((hy i).mul_const _) (integrable_const _),
    integral_mul_const, integral_const]
  simp

private lemma deriv_half_sq : deriv (fun ζ : ℝ ↦ ζ ^ 2 / 2) = id := by
  ext ζ; simp only [id_eq]
  exact ((((hasDerivAt_id' ζ).fun_pow 2).div_const (2 : ℝ)).congr_deriv (by ring)).deriv

private lemma deriv_deriv_half_sq : deriv (deriv (fun ζ : ℝ ↦ ζ ^ 2 / 2)) = fun _ ↦ 1 := by
  rw [deriv_half_sq]; ext ζ; exact deriv_id ζ

end ExpFamilyHelpers

/-! ### §2.3 Generalized linear models: misspecified dispersion and omitted covariates -/

section GeneralizedLinearModels

variable {n p q : Type*}

/-- Assumed canonical exponential-family regression log-likelihood with observation-specific
dispersion functions `φ i lam` modelled in terms of a nuisance parameter `lam`. -/
noncomputable def glmDispersionLogLik [Fintype n] [Fintype p]
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ) : ℝ :=
  ∑ i : n, (φ i lam)⁻¹ * (y i * (∑ j : p, x i j * ψ j) - K (∑ j : p, x i j * ψ j)) +
    ∑ i : n, h (y i) (φ i lam)

/-- Unapplied definition lemma for `glmDispersionLogLik`. -/
theorem glmDispersionLogLik_def [Fintype n] [Fintype p]
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ) :
    glmDispersionLogLik x K h φ = fun ψ lam y ↦
      ∑ i : n, (φ i lam)⁻¹ * (y i * (∑ j : p, x i j * ψ j) - K (∑ j : p, x i j * ψ j)) +
        ∑ i : n, h (y i) (φ i lam) := by rfl

@[simp]
theorem glmDispersionLogLik_apply [Fintype n] [Fintype p]
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ) :
    glmDispersionLogLik x K h φ ψ lam y =
      ∑ i : n, (φ i lam)⁻¹ * (y i * (∑ j : p, x i j * ψ j) - K (∑ j : p, x i j * ψ j)) +
        ∑ i : n, h (y i) (φ i lam) := by rfl

private lemma glmDispersion_hasFDerivAt_psi [Fintype n] [Fintype p]
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ)
    (hK : ∀ i : n, DifferentiableAt ℝ K (∑ j : p, x i j * ψ j)) :
    HasFDerivAt (fun ψ' ↦ glmDispersionLogLik x K h φ ψ' lam y)
      (∑ i : n, ((φ i lam)⁻¹ * (y i - deriv K (∑ j : p, x i j * ψ j))) •
        ∑ j : p, x i j • EuclideanSpace.proj (𝕜 := ℝ) j) ψ := by
  have hd := hasFDerivAt_expFamilySum (fun i ↦ (φ i lam)⁻¹) (fun i ↦ rowProjCLM (x i))
    (fun _ ↦ 0) K ψ y (∑ i : n, h (y i) (φ i lam)) (by simpa [rowProjCLM_apply] using hK)
  simpa [glmDispersionLogLik_apply, rowProjCLM, rowProjCLM_apply] using hd

/-- Exact `ψ`-score of `glmDispersionLogLik` as a continuous linear functional. -/
theorem glmDispersion_fderiv_psi [Fintype n] [Fintype p]
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ)
    (hK : ∀ i : n, DifferentiableAt ℝ K (∑ j : p, x i j * ψ j)) :
    fderiv ℝ (fun ψ' ↦ glmDispersionLogLik x K h φ ψ' lam y) ψ =
      ∑ i : n, ((φ i lam)⁻¹ * (y i - deriv K (∑ j : p, x i j * ψ j))) •
        ∑ j : p, x i j • EuclideanSpace.proj (𝕜 := ℝ) j :=
  (glmDispersion_hasFDerivAt_psi x K h φ ψ lam y hK).fderiv

/-- Coordinate evaluation of the `ψ`-score of `glmDispersionLogLik`:
`(∇_ψ ℓ)_j = ∑ i, (φ_i(λ))⁻¹ (y_i - K'(x_iᵀ ψ)) x_{ij}`. -/
theorem glmDispersion_fderiv_psi_single [Fintype n] [Fintype p] [DecidableEq p]
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ)
    (hK : ∀ i : n, DifferentiableAt ℝ K (∑ j : p, x i j * ψ j)) (j : p) :
    fderiv ℝ (fun ψ' ↦ glmDispersionLogLik x K h φ ψ' lam y) ψ (EuclideanSpace.single j 1) =
      ∑ i : n, (φ i lam)⁻¹ * (y i - deriv K (∑ j' : p, x i j' * ψ j')) * x i j := by
  rw [glmDispersion_fderiv_psi x K h φ ψ lam y hK, sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [smul_apply, sum_proj_single, smul_eq_mul]

/-- Exact pointwise cross-partial derivative `∇²_{ψλ} ℓ(ψ, λ; y)` of `glmDispersionLogLik`. -/
theorem glmDispersion_crossDeriv [Fintype n] [Fintype p] [Finite q]
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ)
    (hK : ∀ i : n, DifferentiableAt ℝ K (∑ j : p, x i j * ψ j))
    (hφ_ne : ∀ i : n, φ i lam ≠ 0) (hφ_diff : ∀ i : n, DifferentiableAt ℝ (φ i) lam) :
    fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ glmDispersionLogLik x K h φ ψ' lam' y) ψ) lam =
      ∑ i : n, (-((φ i lam) ^ 2)⁻¹ * (y i - deriv K (∑ j : p, x i j * ψ j))) •
        (fderiv ℝ (φ i) lam).smulRight (∑ j : p, x i j • EuclideanSpace.proj (𝕜 := ℝ) j) := by
  have := Fintype.ofFinite q
  simp_rw [glmDispersion_fderiv_psi x K h φ ψ _ y hK]
  have hterm : ∀ i ∈ (Finset.univ : Finset n),
      HasFDerivAt
        (fun lam' : EuclideanSpace ℝ q ↦
          ((φ i lam')⁻¹ * (y i - deriv K (∑ j : p, x i j * ψ j))) •
            ∑ j : p, x i j • EuclideanSpace.proj (𝕜 := ℝ) j)
        ((-((φ i lam) ^ 2)⁻¹ * (y i - deriv K (∑ j : p, x i j * ψ j))) •
          (fderiv ℝ (φ i) lam).smulRight
            (∑ j : p, x i j • EuclideanSpace.proj (𝕜 := ℝ) j)) lam := by
    intro i _
    let ci : ℝ := y i - deriv K (∑ j : p, x i j * ψ j)
    have hi := (hasDerivAt_inv (hφ_ne i)).comp_hasFDerivAt lam (hφ_diff i).hasFDerivAt
    have hmul : HasFDerivAt (fun lam' ↦ (φ i lam')⁻¹ * ci)
        ((-((φ i lam) ^ 2)⁻¹ * ci) • fderiv ℝ (φ i) lam) lam := by
      have hm := hi.const_mul ci
      simp_rw [mul_comm ci] at hm
      refine hm.congr_fderiv ?_
      ext v; simp [smul_eq_mul]; ring
    refine (hmul.smul_const (∑ j : p, x i j • EuclideanSpace.proj (𝕜 := ℝ) j)).congr_fderiv ?_
    ext v u; simp [ci, smul_eq_mul]; ring
  exact (HasFDerivAt.fun_sum hterm).fderiv

/-- Expected `ψ`-score of `glmDispersionLogLik` under any probability measure `μ` with integrable
observations. -/
theorem glmDispersion_expectedScorePsi [Fintype n] [Fintype p]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hK : ∀ i : n, DifferentiableAt ℝ K (∑ j : p, x i j * ψ j)) :
    expectedScorePsi μ (glmDispersionLogLik x K h φ) ψ lam =
      ∑ i : n, ((φ i lam)⁻¹ * ((∫ y, y i ∂μ) - deriv K (∑ j : p, x i j * ψ j))) •
        ∑ j : p, x i j • EuclideanSpace.proj (𝕜 := ℝ) j := by
  rw [expectedScorePsi_def]
  simp_rw [glmDispersion_fderiv_psi x K h φ ψ lam _ hK]
  simpa [rowProjCLM, rowProjCLM_apply] using
    integral_expFamilyScore (fun i ↦ (φ i lam)⁻¹) (fun i ↦ rowProjCLM (x i)) (fun _ ↦ 0) K ψ hy

private lemma glmDispersion_hasFDerivAt_integral_psi [Fintype n] [Fintype p]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hh : Integrable (fun y : n → ℝ ↦ ∑ i : n, h (y i) (φ i lam)) μ)
    (hK : ∀ i : n, DifferentiableAt ℝ K (∑ j : p, x i j * ψ j)) :
    HasFDerivAt (fun ψ' ↦ ∫ y, glmDispersionLogLik x K h φ ψ' lam y ∂μ)
      (expectedScorePsi μ (glmDispersionLogLik x K h φ) ψ lam) ψ := by
  have hint : (fun ψ' ↦ ∫ y, glmDispersionLogLik x K h φ ψ' lam y ∂μ) =
      fun ψ' ↦ (∑ i : n, (φ i lam)⁻¹ *
        ((∫ y, y i ∂μ) * (rowProjCLM (x i) ψ' + 0) - K (rowProjCLM (x i) ψ' + 0))) +
        ∫ y, (∑ i : n, h (y i) (φ i lam)) ∂μ := by
    ext ψ'
    simpa [glmDispersionLogLik_apply, rowProjCLM_apply] using
      integral_expFamilyObj (fun i ↦ (φ i lam)⁻¹) (fun i ↦ rowProjCLM (x i))
        (fun _ ↦ 0) K (fun y ↦ ∑ i : n, h (y i) (φ i lam)) ψ' hy hh
  rw [hint, glmDispersion_expectedScorePsi x K h φ ψ lam hy hK]
  simpa [rowProjCLM, rowProjCLM_apply] using
    hasFDerivAt_expFamilySum (fun i ↦ (φ i lam)⁻¹) (fun i ↦ rowProjCLM (x i)) (fun _ ↦ 0) K ψ
      (fun i ↦ ∫ y, y i ∂μ) (∫ y, (∑ i : n, h (y i) (φ i lam)) ∂μ)
      (by simpa [rowProjCLM_apply] using hK)

/-- Expected cross-partial derivative of `glmDispersionLogLik` under `μ`. -/
theorem glmDispersion_expectedCrossDeriv [Fintype n] [Fintype p] [Fintype q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hK : ∀ i : n, DifferentiableAt ℝ K (∑ j : p, x i j * ψ j))
    (hφ_ne : ∀ i : n, φ i lam ≠ 0) (hφ_diff : ∀ i : n, DifferentiableAt ℝ (φ i) lam) :
    expectedCrossDeriv μ (glmDispersionLogLik x K h φ) ψ lam =
      ∑ i : n, (-((φ i lam) ^ 2)⁻¹ * ((∫ y, y i ∂μ) - deriv K (∑ j : p, x i j * ψ j))) •
        (fderiv ℝ (φ i) lam).smulRight (∑ j : p, x i j • EuclideanSpace.proj (𝕜 := ℝ) j) := by
  rw [expectedCrossDeriv_def]
  simp_rw [glmDispersion_crossDeriv x K h φ ψ lam _ hK hφ_ne hφ_diff]
  let C : n → EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ) := fun i ↦
    (fderiv ℝ (φ i) lam).smulRight (∑ j : p, x i j • EuclideanSpace.proj (𝕜 := ℝ) j)
  have hterm : ∀ i : n,
      Integrable (fun y : n → ℝ ↦
        (-((φ i lam) ^ 2)⁻¹ * (y i - deriv K (∑ j : p, x i j * ψ j))) • C i) μ := fun i ↦
    (((hy i).sub (integrable_const _)).const_mul _).smul_const (C i)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hterm i]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_smul_const, integral_const_mul, integral_sub (hy i) (integrable_const _),
    integral_const]
  simp [C]

/-- Under any assumed model family `ν ψ lam` whose mean vector is `K'(x_iᵀ ψ)`, the assumed
cross-partial derivative `assumedCrossDeriv` of `glmDispersionLogLik` vanishes globally on
`Ψ × Λ`. -/
theorem glmDispersion_assumedCrossDeriv_eq_zero [Fintype n] [Fintype p] [Fintype q]
    [MeasurableSpace (n → ℝ)]
    {ν : EuclideanSpace ℝ p → EuclideanSpace ℝ q → Measure (n → ℝ)}
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ)
    {Ψ : Set (EuclideanSpace ℝ p)} {Λ : Set (EuclideanSpace ℝ q)}
    (hprob : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, IsProbabilityMeasure (ν ψ lam))
    (hy : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) (ν ψ lam))
    (hmean : ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, ∀ i : n,
      ∫ y, y i ∂(ν ψ lam) = deriv K (∑ j : p, x i j * ψ j))
    (hK : ∀ ψ ∈ Ψ, ∀ i : n, DifferentiableAt ℝ K (∑ j : p, x i j * ψ j))
    (hφ_ne : ∀ lam ∈ Λ, ∀ i : n, φ i lam ≠ 0)
    (hφ_diff : ∀ lam ∈ Λ, ∀ i : n, DifferentiableAt ℝ (φ i) lam) :
    ∀ ψ ∈ Ψ, ∀ lam ∈ Λ, assumedCrossDeriv ν (glmDispersionLogLik x K h φ) ψ lam = 0 := by
  intro ψ hψ lam hlam
  have hP : IsProbabilityMeasure (ν ψ lam) := hprob ψ hψ lam hlam
  rw [assumedCrossDeriv_def, glmDispersion_expectedCrossDeriv x K h φ ψ lam (hy ψ hψ lam hlam)
    (hK ψ hψ) (hφ_ne lam hlam) (hφ_diff lam hlam)]
  simp [hmean ψ hψ lam hlam]

/-- When `𝔼_μ[Y_i] = K'(x_iᵀ ψStar)` and `φ i lam ≠ 0` on `Λ`, misspecified dispersion in a
canonical GLM satisfies local `m`-orthogonality `ψStar ⊥_m Λ`, uniform score unbiasedness
`expectedScorePsi μ ℓ ψStar lam = 0` for all `lam`, and consistency `ψ₀ = ψStar`. -/
theorem glmDispersion_isLocalMOrthogonalPsi_and_consistent [Fintype n] [Fintype p] [Fintype q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (x : n → p → ℝ) (K : ℝ → ℝ) (h : ℝ → ℝ → ℝ) (φ : n → EuclideanSpace ℝ q → ℝ)
    {Ψ : Set (EuclideanSpace ℝ p)} {Λ : Set (EuclideanSpace ℝ q)}
    {ψ₀ ψStar : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q}
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hmean : ∀ i : n, ∫ y, y i ∂μ = deriv K (∑ j : p, x i j * ψStar j))
    (hK : Differentiable ℝ K)
    (hφ_ne : ∀ lam ∈ Λ, ∀ i : n, φ i lam ≠ 0)
    (hφ_diff : ∀ lam ∈ Λ, ∀ i : n, DifferentiableAt ℝ (φ i) lam)
    (hh₀ : Integrable (fun y : n → ℝ ↦ ∑ i : n, h (y i) (φ i lam₀)) μ)
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ)
      (fun p' : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦
        ∫ y, glmDispersionLogLik x K h φ p'.1 p'.2 y ∂μ))
    (hlim : IsScoreLimit μ (glmDispersionLogLik x K h φ) Ψ Λ ψ₀ lam₀)
    (hψStar : ψStar ∈ Ψ) :
    IsLocalMOrthogonalPsi μ (glmDispersionLogLik x K h φ) ψStar Λ ∧
      (∀ lam : EuclideanSpace ℝ q,
        expectedScorePsi μ (glmDispersionLogLik x K h φ) ψStar lam = 0) ∧
      ψ₀ = ψStar := by
  have horth : IsLocalMOrthogonalPsi μ (glmDispersionLogLik x K h φ) ψStar Λ := by
    rw [isLocalMOrthogonalPsi_iff]
    intro lam hlam
    rw [isMOrthogonalAt_iff, glmDispersion_expectedCrossDeriv x K h φ ψStar lam hy
      (fun _ ↦ hK.differentiableAt) (hφ_ne lam hlam) (hφ_diff lam hlam)]
    simp [hmean]
  have hunbiased : ∀ lam : EuclideanSpace ℝ q,
      expectedScorePsi μ (glmDispersionLogLik x K h φ) ψStar lam = 0 := by
    intro lam
    rw [glmDispersion_expectedScorePsi x K h φ ψStar lam hy (fun _ ↦ hK.differentiableAt)]
    simp [hmean]
  refine ⟨horth, hunbiased,
    (propConsistency_part1 hstrict hlim hψStar
      (glmDispersion_hasFDerivAt_integral_psi x K h φ ψ₀ lam₀ hy hh₀
        (fun _ ↦ hK.differentiableAt))
      (glmDispersion_hasFDerivAt_integral_psi x K h φ ψStar lam₀ hy hh₀
        (fun _ ↦ hK.differentiableAt))).mpr (hunbiased lam₀)⟩

/-- Counterexample showing that misspecified dispersion in a canonical Gaussian GLM
`ℓ(ψ, λ; y) = λ⁻¹ (y ψ - ψ² / 2)` is **not** a parameter cut (`∂²ℓ/∂ψ∂λ = -2 ≠ 0` at
`y = 2, ψ = 0, λ = 1`), while local `m`-orthogonality `ψStar ⊥_m Set.univ` at `ψStar = 0` under
`Measure.dirac 0` holds and global `m`-orthogonality on `Set.univ` fails away from `ψStar`. -/
theorem glmDispersion_not_parameterCut_counterexample :
    let ℓ : ℝ → ℝ → ℝ → ℝ := fun ψ lam y ↦ lam⁻¹ * (y * ψ - ψ ^ 2 / 2)
    let μ : Measure ℝ := Measure.dirac 0
    ¬ HasParameterCut ℓ Set.univ (Set.Ioi 0) ∧
      ¬ HasParameterCut ℓ Set.univ Set.univ ∧
      IsLocalMOrthogonalPsi μ ℓ 0 Set.univ ∧
      ¬ IsGlobalMOrthogonal μ ℓ Set.univ (Set.Ioi 0) := by
  intro ℓ μ
  have hpsi_deriv : ∀ ψ lam y : ℝ,
      HasDerivAt (fun ψ' : ℝ ↦ ℓ ψ' lam y) (lam⁻¹ * (y - ψ)) ψ := fun ψ lam y ↦ by
    have h1 := (hasDerivAt_id' ψ).const_mul y
    have h2 := (((hasDerivAt_id' ψ).fun_pow 2).div_const (2 : ℝ)).congr_deriv (by ring)
    exact ((h1.fun_sub h2).const_mul lam⁻¹).congr_deriv (by ring)
  have hpsi_fderiv : ∀ ψ lam y : ℝ,
      fderiv ℝ (fun ψ' : ℝ ↦ ℓ ψ' lam y) ψ = (lam⁻¹ * (y - ψ)) • (1 : ℝ →L[ℝ] ℝ) := by
    intro ψ lam y; rw [(hpsi_deriv ψ lam y).hasFDerivAt.fderiv]; ext; simp [smul_eq_mul, mul_comm]
  have hcross_at_one : ∀ ψ y : ℝ,
      fderiv ℝ (fun lam' : ℝ ↦ fderiv ℝ (fun ψ' : ℝ ↦ ℓ ψ' lam' y) ψ) 1 1 1 = -(y - ψ) := by
    intro ψ y; simp_rw [hpsi_fderiv]
    have hinv : HasDerivAt (fun lam' : ℝ ↦ lam'⁻¹ * (y - ψ)) (-(y - ψ)) 1 :=
      ((hasDerivAt_inv (one_ne_zero : (1 : ℝ) ≠ 0)).mul_const (y - ψ)).congr_deriv (by ring)
    rw [(hinv.smul_const (1 : ℝ →L[ℝ] ℝ)).hasFDerivAt.fderiv]; simp
  have hnot_cut_pos : ¬ HasParameterCut ℓ Set.univ (Set.Ioi 0) := by
    rw [hasParameterCut_iff]; intro hcut
    have hval := hcross_at_one 0 2
    rw [hcut 0 (Set.mem_univ 0) 1 (Set.mem_Ioi.mpr zero_lt_one) 2] at hval
    norm_num at hval
  have hnot_cut_univ : ¬ HasParameterCut ℓ Set.univ Set.univ := fun hcut ↦
    hnot_cut_pos (by
      rw [hasParameterCut_iff] at hcut ⊢
      exact fun ψ hψ lam _ y ↦ hcut ψ hψ lam (Set.mem_univ lam) y)
  have hlocal : IsLocalMOrthogonalPsi μ ℓ 0 Set.univ := by
    rw [isLocalMOrthogonalPsi_iff]; intro lam _
    rw [isMOrthogonalAt_iff, expectedCrossDeriv_def, integral_dirac]
    have hzero : (fun lam' : ℝ ↦ fderiv ℝ (fun ψ' : ℝ ↦ ℓ ψ' lam' 0) 0) = fun _ ↦ 0 := by
      ext lam'; rw [hpsi_fderiv]; simp
    rw [hzero]; exact (hasFDerivAt_const (0 : ℝ →L[ℝ] ℝ) lam).fderiv
  have hnot_global : ¬ IsGlobalMOrthogonal μ ℓ Set.univ (Set.Ioi 0) := by
    rw [isGlobalMOrthogonal_iff]; intro hglob
    have h11 := hglob 1 (Set.mem_univ 1) 1 (Set.mem_Ioi.mpr zero_lt_one)
    rw [isMOrthogonalAt_iff, expectedCrossDeriv_def, integral_dirac] at h11
    have hval := hcross_at_one 1 0; rw [h11] at hval; norm_num at hval
  exact ⟨hnot_cut_pos, hnot_cut_univ, hlocal, hnot_global⟩

/-- Full canonical GLM log-likelihood including both retained covariates `x` and omitted
covariates `w` with constant dispersion `φ`. -/
noncomputable def glmFullLogLik [Fintype n] [Fintype p] [Fintype q]
    (x : n → p → ℝ) (w : n → q → ℝ) (K : ℝ → ℝ) (φ : ℝ) (h : ℝ → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ) : ℝ :=
  φ⁻¹ * ∑ i : n,
    (y i * ((∑ j : p, x i j * ψ j) + ∑ k : q, w i k * lam k) -
      K ((∑ j : p, x i j * ψ j) + ∑ k : q, w i k * lam k)) +
    ∑ i : n, h (y i) φ

/-- Unapplied definition lemma for `glmFullLogLik`. -/
theorem glmFullLogLik_def [Fintype n] [Fintype p] [Fintype q]
    (x : n → p → ℝ) (w : n → q → ℝ) (K : ℝ → ℝ) (φ : ℝ) (h : ℝ → ℝ → ℝ) :
    glmFullLogLik x w K φ h = fun ψ lam y ↦
      φ⁻¹ * ∑ i : n,
        (y i * ((∑ j : p, x i j * ψ j) + ∑ k : q, w i k * lam k) -
          K ((∑ j : p, x i j * ψ j) + ∑ k : q, w i k * lam k)) +
        ∑ i : n, h (y i) φ := by rfl

@[simp]
theorem glmFullLogLik_apply [Fintype n] [Fintype p] [Fintype q]
    (x : n → p → ℝ) (w : n → q → ℝ) (K : ℝ → ℝ) (φ : ℝ) (h : ℝ → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ) :
    glmFullLogLik x w K φ h ψ lam y =
      φ⁻¹ * ∑ i : n,
        (y i * ((∑ j : p, x i j * ψ j) + ∑ k : q, w i k * lam k) -
          K ((∑ j : p, x i j * ψ j) + ∑ k : q, w i k * lam k)) +
        ∑ i : n, h (y i) φ := by rfl

/-- Assumed GLM log-likelihood omitting the covariates `W` (so `lam` does not enter the assumed
log-likelihood). -/
noncomputable def glmOmittedLogLik [Fintype n] [Fintype p]
    (x : n → p → ℝ) (K : ℝ → ℝ) (φ : ℝ) (h : ℝ → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ p) (_lam : EuclideanSpace ℝ q) (y : n → ℝ) : ℝ :=
  φ⁻¹ * ∑ i : n, (y i * (∑ j : p, x i j * ψ j) - K (∑ j : p, x i j * ψ j)) +
    ∑ i : n, h (y i) φ

/-- Unapplied definition lemma for `glmOmittedLogLik`. -/
theorem glmOmittedLogLik_def [Fintype n] [Fintype p]
    (x : n → p → ℝ) (K : ℝ → ℝ) (φ : ℝ) (h : ℝ → ℝ → ℝ) :
    glmOmittedLogLik (q := q) x K φ h = fun ψ _lam y ↦
      φ⁻¹ * ∑ i : n, (y i * (∑ j : p, x i j * ψ j) - K (∑ j : p, x i j * ψ j)) +
        ∑ i : n, h (y i) φ := by rfl

@[simp]
theorem glmOmittedLogLik_apply [Fintype n] [Fintype p]
    (x : n → p → ℝ) (K : ℝ → ℝ) (φ : ℝ) (h : ℝ → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ) :
    glmOmittedLogLik x K φ h ψ lam y =
      φ⁻¹ * ∑ i : n, (y i * (∑ j : p, x i j * ψ j) - K (∑ j : p, x i j * ψ j)) +
        ∑ i : n, h (y i) φ := by rfl

/-- Evaluating `glmFullLogLik` at zero nuisance parameter `lam = 0` recovers the omitted-covariate
log-likelihood `glmOmittedLogLik`. -/
theorem glmFullLogLik_zero_lam [Fintype n] [Fintype p] [Fintype q]
    (x : n → p → ℝ) (w : n → q → ℝ) (K : ℝ → ℝ) (φ : ℝ) (h : ℝ → ℝ → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ) :
    glmFullLogLik x w K φ h ψ 0 y = glmOmittedLogLik x K φ h ψ lam y := by simp

private lemma glmFull_expectedCrossDeriv [Fintype n] [Fintype p] [Fintype q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (x : n → p → ℝ) (w : n → q → ℝ) (K : ℝ → ℝ) (φ : ℝ) (h : ℝ → ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (hK : Differentiable ℝ K) (hK' : Differentiable ℝ (deriv K)) :
    expectedCrossDeriv μ (glmFullLogLik x w K φ h) ψStar lam =
      ∑ i : n, (-φ⁻¹ * deriv (deriv K) ((∑ j' : p, x i j' * ψStar j') +
        ∑ k' : q, w i k' * lam k')) •
        (rowProjCLM (w i)).smulRight (rowProjCLM (x i)) := by
  have hpsi : ∀ (lam' : EuclideanSpace ℝ q) (y : n → ℝ),
      fderiv ℝ (fun ψ' ↦ glmFullLogLik x w K φ h ψ' lam' y) ψStar =
        ∑ i : n, (φ⁻¹ * (y i - deriv K ((∑ j' : p, x i j' * ψStar j') +
          ∑ k' : q, w i k' * lam' k'))) • rowProjCLM (x i) := by
    intro lam' y
    have hd := hasFDerivAt_expFamilySum (fun _ : n ↦ φ⁻¹) (fun i ↦ rowProjCLM (x i))
      (fun i ↦ ∑ k' : q, w i k' * lam' k') K ψStar y (∑ i : n, h (y i) φ)
      (fun _ ↦ hK.differentiableAt)
    have hfun : (fun ψ' ↦ (∑ i : n, φ⁻¹ * (y i * (rowProjCLM (x i) ψ' +
        ∑ k' : q, w i k' * lam' k') - K (rowProjCLM (x i) ψ' + ∑ k' : q, w i k' * lam' k'))) +
        ∑ i : n, h (y i) φ) = fun ψ' ↦ glmFullLogLik x w K φ h ψ' lam' y := by
      ext ψ'; rw [glmFullLogLik_apply, Finset.mul_sum]; simp only [rowProjCLM_apply]
    rw [hfun] at hd
    simpa [rowProjCLM_apply] using hd.fderiv
  have hpt : ∀ y : n → ℝ,
      fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ glmFullLogLik x w K φ h ψ' lam' y) ψStar) lam =
        ∑ i : n, (-φ⁻¹ * deriv (deriv K) ((∑ j' : p, x i j' * ψStar j') +
          ∑ k' : q, w i k' * lam k')) • (rowProjCLM (w i)).smulRight (rowProjCLM (x i)) := by
    intro y; simp_rw [hpsi]
    have hterm : ∀ i ∈ (Finset.univ : Finset n),
        HasFDerivAt
          (fun lam' : EuclideanSpace ℝ q ↦
            (φ⁻¹ * (y i - deriv K ((∑ j' : p, x i j' * ψStar j') +
              ∑ k' : q, w i k' * lam' k'))) • rowProjCLM (x i))
          ((-φ⁻¹ * deriv (deriv K) ((∑ j' : p, x i j' * ψStar j') +
            ∑ k' : q, w i k' * lam k')) • (rowProjCLM (w i)).smulRight (rowProjCLM (x i)))
          lam := by
      intro i _
      have hlin : HasFDerivAt
          (fun lam' : EuclideanSpace ℝ q ↦
            (∑ j' : p, x i j' * ψStar j') + ∑ k' : q, w i k' * lam' k')
          (rowProjCLM (w i)) lam := by
        simpa [rowProjCLM_apply] using
          (rowProjCLM (w i)).hasFDerivAt.const_add (∑ j' : p, x i j' * ψStar j')
      have hdK := hK'.differentiableAt.hasDerivAt.comp_hasFDerivAt lam hlin
      have hsub := (((hasFDerivAt_const (y i) lam).fun_sub hdK).const_mul φ⁻¹).smul_const
        (rowProjCLM (x i))
      refine hsub.congr_fderiv ?_
      ext v u; simp [smul_eq_mul]; ring
    exact (HasFDerivAt.fun_sum hterm).fderiv
  rw [expectedCrossDeriv_def]; simp_rw [hpt]; rw [integral_const]; simp

/-- Parameter `m`-orthogonality characterization for the full `(X, W)` GLM: when `φ ≠ 0`,
`ψStar ⊥_m Λ` holds if and only if
`∑ i, K''(x_iᵀ ψStar + w_iᵀ lam) * x i j * w i k = 0` for all `lam ∈ Λ`, `j : p`, and `k : q`. -/
theorem eqOrthoGLM [Fintype n] [Fintype p] [Fintype q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (x : n → p → ℝ) (w : n → q → ℝ) (K : ℝ → ℝ) {φ : ℝ} (h : ℝ → ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (Λ : Set (EuclideanSpace ℝ q))
    (hφ : φ ≠ 0) (hK : Differentiable ℝ K) (hK' : Differentiable ℝ (deriv K)) :
    IsLocalMOrthogonalPsi μ (glmFullLogLik x w K φ h) ψStar Λ ↔
      ∀ lam ∈ Λ, ∀ (j : p) (k : q),
        ∑ i : n, deriv (deriv K) ((∑ j' : p, x i j' * ψStar j') + ∑ k' : q, w i k' * lam k') *
          x i j * w i k = 0 := by
  classical
  rw [isLocalMOrthogonalPsi_iff]
  refine ⟨fun horth lam hlam j k ↦ ?_, fun hzero lam hlam ↦ ?_⟩
  · have h0 := (isMOrthogonalAt_iff _ _ _ _).mp (horth lam hlam)
    rw [glmFull_expectedCrossDeriv x w K φ h ψStar lam hK hK'] at h0
    have hev := congrArg
      (fun C : EuclideanSpace ℝ q →L[ℝ] (EuclideanSpace ℝ p →L[ℝ] ℝ) ↦
        C (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) h0
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, zero_apply,
      rowProjCLM_single, smul_eq_mul] at hev
    have hmul : -φ⁻¹ * ∑ i : n, deriv (deriv K) ((∑ j' : p, x i j' * ψStar j') +
        ∑ k' : q, w i k' * lam k') * x i j * w i k = 0 := by
      rw [Finset.mul_sum]; exact (Finset.sum_congr rfl fun i _ ↦ by ring).trans hev
    exact (mul_eq_zero.mp hmul).resolve_left (neg_ne_zero.mpr (inv_ne_zero hφ))
  · rw [isMOrthogonalAt_iff, glmFull_expectedCrossDeriv x w K φ h ψStar lam hK hK']
    refine clm2_eq_zero_of_single fun k j ↦ ?_
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, rowProjCLM_single,
      smul_eq_mul]
    have hsum : (∑ i : n, -φ⁻¹ * deriv (deriv K) ((∑ j' : p, x i j' * ψStar j') +
        ∑ k' : q, w i k' * lam k') * (w i k * x i j)) =
        -φ⁻¹ * ∑ i : n, deriv (deriv K) ((∑ j' : p, x i j' * ψStar j') +
          ∑ k' : q, w i k' * lam k') * x i j * w i k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum, hzero lam hlam j k, mul_zero]

/-- Expected `ψ`-score of the omitted-covariate log-likelihood `glmOmittedLogLik` under the true
GLM distribution with mean `K'(x_iᵀ ψStar + w_iᵀ lamStar)`. -/
theorem glmOmitted_expectedScorePsi [Fintype n] [Fintype p] [Fintype q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (x : n → p → ℝ) (w : n → q → ℝ) (K : ℝ → ℝ) (φ : ℝ) (h : ℝ → ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam lamStar : EuclideanSpace ℝ q)
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hmean : ∀ i : n, ∫ y, y i ∂μ =
      deriv K ((∑ j : p, x i j * ψStar j) + ∑ k : q, w i k * lamStar k))
    (hK : ∀ i : n, DifferentiableAt ℝ K (∑ j : p, x i j * ψStar j)) :
    expectedScorePsi μ (glmOmittedLogLik x K φ h) ψStar lam =
      ∑ i : n, (φ⁻¹ * (deriv K ((∑ j : p, x i j * ψStar j) + ∑ k : q, w i k * lamStar k) -
        deriv K (∑ j : p, x i j * ψStar j))) •
        ∑ j : p, x i j • EuclideanSpace.proj (𝕜 := ℝ) j := by
  have heq : glmOmittedLogLik (q := q) x K φ h =
      glmDispersionLogLik x K h (fun _ (_ : EuclideanSpace ℝ q) ↦ φ) := by
    ext ψ' lam' y; rw [glmOmittedLogLik_apply, glmDispersionLogLik_apply, Finset.mul_sum]
  rw [heq, glmDispersion_expectedScorePsi x K h (fun _ _ ↦ φ) ψStar lam hy hK]
  simp_rw [hmean]

/-- Mean Value Theorem identity for the omitted-covariate GLM score difference: there exist
intermediate points `ξ i` in the unordered interval between `0` and `w_iᵀ lamStar` such that
`∑ i, (K'(x_iᵀ ψStar + w_iᵀ lamStar) - K'(x_iᵀ ψStar)) x_{ij} =
 ∑ i, K''(x_iᵀ ψStar + ξ_i) x_{ij} (w_iᵀ lamStar)`. -/
theorem glmOmitted_expectedScore_mvt [Fintype n] [Fintype p] [Fintype q]
    (x : n → p → ℝ) (w : n → q → ℝ) {K : ℝ → ℝ}
    (ψStar : EuclideanSpace ℝ p) (lamStar : EuclideanSpace ℝ q)
    (hK_diff : Differentiable ℝ (deriv K)) :
    ∃ ξ : n → ℝ,
      (∀ i : n, ξ i ∈ uIcc 0 (∑ k : q, w i k * lamStar k)) ∧
      ∀ j : p,
        ∑ i : n, (deriv K ((∑ j' : p, x i j' * ψStar j') + ∑ k : q, w i k * lamStar k) -
          deriv K (∑ j' : p, x i j' * ψStar j')) * x i j =
        ∑ i : n, deriv (deriv K) ((∑ j' : p, x i j' * ψStar j') + ξ i) * x i j *
          (∑ k : q, w i k * lamStar k) := by
  have hex : ∀ i : n, ∃ ξi ∈ uIcc 0 (∑ k : q, w i k * lamStar k),
      deriv K ((∑ j' : p, x i j' * ψStar j') + ∑ k : q, w i k * lamStar k) -
        deriv K (∑ j' : p, x i j' * ψStar j') =
      deriv (deriv K) ((∑ j' : p, x i j' * ψStar j') + ξi) * (∑ k : q, w i k * lamStar k) := by
    intro i
    set η := ∑ j' : p, x i j' * ψStar j'
    set δ := ∑ k : q, w i k * lamStar k
    rcases lt_trichotomy δ 0 with hneg | h0 | hpos
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (deriv K) (by linarith : η + δ < η)
        hK_diff.continuous.continuousOn hK_diff.differentiableOn
      refine ⟨c - η, ?_, ?_⟩
      · rw [uIcc_of_ge hneg.le]; exact ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      · rw [show η + (c - η) = c by ring, hc_eq, show η - (η + δ) = -δ by ring, div_neg]
        field_simp [hneg.ne]; ring
    · exact ⟨0, by simp [h0], by simp [h0]⟩
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope (deriv K) (by linarith : η < η + δ)
        hK_diff.continuous.continuousOn hK_diff.differentiableOn
      refine ⟨c - η, ?_, ?_⟩
      · rw [uIcc_of_le hpos.le]; exact ⟨by linarith [hc_mem.1], by linarith [hc_mem.2]⟩
      · rw [show η + (c - η) = c by ring, hc_eq, show η + δ - η = δ by ring]
        field_simp [hpos.ne']
  choose ξ hξ_mem hξ_eq using hex
  refine ⟨ξ, hξ_mem, fun j ↦ Finset.sum_congr rfl fun i _ ↦ ?_⟩
  rw [hξ_eq i]; ring

/-- In the normal-theory linear regression model `K(ζ) = ζ² / 2` (`K''(ζ) = 1`), orthogonality of
the columns of `X` and `W` (`∑ i, x_{ij} w_{ik} = 0`) implies both the full-model orthogonality
condition `eqOrthoGLM` and uniform score unbiasedness `expectedScorePsi = 0` for the omitted
model, yielding consistency `ψ₀ = ψStar`. -/
theorem glmOmitted_normalLinear_consistent_of_orthog [Fintype n] [Fintype p] [Fintype q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (x : n → p → ℝ) (w : n → q → ℝ) {φ : ℝ} (h : ℝ → ℝ → ℝ)
    {Ψ : Set (EuclideanSpace ℝ p)} {ψ₀ ψStar : EuclideanSpace ℝ p}
    (lam₀ lamStar : EuclideanSpace ℝ q) (hφ : φ ≠ 0)
    (horth_col : ∀ (j : p) (k : q), ∑ i : n, x i j * w i k = 0)
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hmean : ∀ i : n, ∫ y, y i ∂μ =
      (∑ j : p, x i j * ψStar j) + ∑ k : q, w i k * lamStar k)
    (hh : Integrable (fun y : n → ℝ ↦ ∑ i : n, h (y i) φ) μ)
    (hstrict : StrictConcaveOn ℝ Ψ
      (fun ψ' : EuclideanSpace ℝ p ↦
        ∫ y, glmOmittedLogLik x (fun ζ ↦ ζ ^ 2 / 2) φ h ψ' lam₀ y ∂μ))
    (hψ₀ : ψ₀ ∈ Ψ) (hψStar : ψStar ∈ Ψ)
    (hscore₀ : expectedScorePsi μ (glmOmittedLogLik x (fun ζ ↦ ζ ^ 2 / 2) φ h) ψ₀ lam₀ = 0) :
    IsLocalMOrthogonalPsi μ (glmFullLogLik x w (fun ζ ↦ ζ ^ 2 / 2) φ h) ψStar Set.univ ∧
      (∀ lam : EuclideanSpace ℝ q,
        expectedScorePsi μ (glmOmittedLogLik x (fun ζ ↦ ζ ^ 2 / 2) φ h) ψStar lam = 0) ∧
      ψ₀ = ψStar := by
  classical
  let K : ℝ → ℝ := fun ζ ↦ ζ ^ 2 / 2
  have hK_diff : Differentiable ℝ K := by dsimp [K]; fun_prop
  have hK'_diff : Differentiable ℝ (deriv K) := by
    rw [show deriv K = id from deriv_half_sq]; exact differentiable_id
  have heqOrtho : IsLocalMOrthogonalPsi μ (glmFullLogLik x w K φ h) ψStar Set.univ := by
    rw [eqOrthoGLM x w K h ψStar Set.univ hφ hK_diff hK'_diff]
    intro lam _ j k; simp [K, deriv_deriv_half_sq, horth_col j k]
  have hmean' : ∀ i : n, ∫ y, y i ∂μ =
      deriv K ((∑ j : p, x i j * ψStar j) + ∑ k : q, w i k * lamStar k) := by
    intro i; rw [show deriv K = id from deriv_half_sq]; exact hmean i
  have hunbiased : ∀ lam : EuclideanSpace ℝ q,
      expectedScorePsi μ (glmOmittedLogLik x K φ h) ψStar lam = 0 := by
    intro lam
    rw [glmOmitted_expectedScorePsi x w K φ h ψStar lam lamStar hy hmean'
      (fun _ ↦ hK_diff.differentiableAt)]
    refine clm_eq_zero_of_single fun j ↦ ?_
    rw [sum_apply]
    simp only [smul_apply, sum_proj_single, smul_eq_mul]
    rw [show deriv K = id from deriv_half_sq]
    simp only [id_eq, add_sub_cancel_left]
    have hlin : (∑ i : n, φ⁻¹ * (∑ k : q, w i k * lamStar k) * x i j) =
        φ⁻¹ * ∑ k : q, lamStar k * ∑ i : n, x i j * w i k := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hlin]; simp [horth_col j]
  have hstrict_prod : StrictConcaveOn ℝ (Ψ ×ˢ ({lam₀} : Set (EuclideanSpace ℝ q)))
      (fun p' : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦
        ∫ y, glmOmittedLogLik x K φ h p'.1 p'.2 y ∂μ) := by
    refine ⟨hstrict.1.prod (convex_singleton lam₀), fun p₁ hp₁ p₂ hp₂ hp a b ha hb hab ↦ ?_⟩
    have hp₁2 : p₁.2 = lam₀ := Set.mem_singleton_iff.mp hp₁.2
    have hp₂2 : p₂.2 = lam₀ := Set.mem_singleton_iff.mp hp₂.2
    have hne : p₁.1 ≠ p₂.1 := fun h1 ↦ hp (Prod.ext h1 (hp₁2.trans hp₂2.symm))
    simpa [glmOmittedLogLik_apply, smul_eq_mul] using hstrict.2 hp₁.1 hp₂.1 hne ha hb hab
  have hlim : IsScoreLimit μ (glmOmittedLogLik x K φ h) Ψ {lam₀} ψ₀ lam₀ := by
    rw [isScoreLimit_iff]
    refine ⟨hψ₀, Set.mem_singleton lam₀, hscore₀, ?_⟩
    rw [expectedScoreLambda_def]; simp
  have heq_disp : glmOmittedLogLik (q := q) x K φ h =
      glmDispersionLogLik x K h (fun _ (_ : EuclideanSpace ℝ q) ↦ φ) := by
    ext ψ' lam' y; rw [glmOmittedLogLik_apply, glmDispersionLogLik_apply, Finset.mul_sum]
  have hderiv₀ : HasFDerivAt (fun ψ' ↦ ∫ y, glmOmittedLogLik x K φ h ψ' lam₀ y ∂μ)
      (expectedScorePsi μ (glmOmittedLogLik x K φ h) ψ₀ lam₀) ψ₀ := by
    rw [heq_disp]
    exact glmDispersion_hasFDerivAt_integral_psi x K h (fun _ _ ↦ φ) ψ₀ lam₀ hy hh
      (fun _ ↦ hK_diff.differentiableAt)
  have hderivStar : HasFDerivAt (fun ψ' ↦ ∫ y, glmOmittedLogLik x K φ h ψ' lam₀ y ∂μ)
      (expectedScorePsi μ (glmOmittedLogLik x K φ h) ψStar lam₀) ψStar := by
    rw [heq_disp]
    exact glmDispersion_hasFDerivAt_integral_psi x K h (fun _ _ ↦ φ) ψStar lam₀ hy hh
      (fun _ ↦ hK_diff.differentiableAt)
  exact ⟨heqOrtho, hunbiased,
    (propConsistency_part1 hstrict_prod hlim hψStar hderiv₀ hderivStar).mpr (hunbiased lam₀)⟩

/-- Non-collapsibility counterexample for omitted covariates in non-Gaussian GLMs: for the
canonical Poisson cumulant `K = Real.exp` on `n = 2` observations with orthogonal covariate
columns `x = (1, 1)ᵀ` and `w = (1, -1)ᵀ`, `∑ i, x_i w_i = 0` holds, yet the expected score of
`glmOmittedLogLik` at `ψStar = 0` with `lamStar = 1` is strictly positive (`e + e⁻¹ - 2 > 0`). -/
theorem glmOmitted_noncollapsible_counterexample :
    let x : Fin 2 → Fin 1 → ℝ := fun _ _ ↦ 1
    let w : Fin 2 → Fin 1 → ℝ := fun i _ ↦ if i = 0 then 1 else -1
    let ψStar : EuclideanSpace ℝ (Fin 1) := 0
    let lamStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ : Measure (Fin 2 → ℝ) := Measure.dirac fun i ↦ Real.exp (w i 0)
    (∑ i : Fin 2, x i 0 * w i 0 = 0) ∧
      (∑ i : Fin 2,
        (deriv Real.exp ((∑ j : Fin 1, x i j * ψStar j) + ∑ k : Fin 1, w i k * lamStar k) -
          deriv Real.exp (∑ j : Fin 1, x i j * ψStar j)) * x i 0 ≠ 0) ∧
      expectedScorePsi μ (glmOmittedLogLik x Real.exp 1 0) ψStar (0 : EuclideanSpace ℝ (Fin 1)) ≠
        0 := by
  intro x w ψStar lamStar μ
  have horth : ∑ i : Fin 2, x i 0 * w i 0 = 0 := by simp [Fin.sum_univ_two, x, w]
  have hval : ∑ i : Fin 2,
      (deriv Real.exp ((∑ j : Fin 1, x i j * ψStar j) + ∑ k : Fin 1, w i k * lamStar k) -
        deriv Real.exp (∑ j : Fin 1, x i j * ψStar j)) * x i 0 =
      Real.exp 1 + Real.exp (-1) - 2 := by
    simp [Fin.sum_univ_two, x, w, ψStar, lamStar, Real.deriv_exp]
  have hpos : 0 < Real.exp 1 + Real.exp (-1) - 2 := by
    have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hsq : Real.exp 1 + Real.exp (-1) - 2 = (Real.exp 1 - 1) ^ 2 / Real.exp 1 := by
      rw [Real.exp_neg]; field_simp [he_pos.ne']; ring
    rw [hsq]; have hsub : 0 < Real.exp 1 - 1 := sub_pos.mpr he1; positivity
  have hsum_ne : ∑ i : Fin 2,
      (deriv Real.exp ((∑ j : Fin 1, x i j * ψStar j) + ∑ k : Fin 1, w i k * lamStar k) -
        deriv Real.exp (∑ j : Fin 1, x i j * ψStar j)) * x i 0 ≠ 0 := by
    rw [hval]; exact hpos.ne'
  have hscore_ne :
      expectedScorePsi μ (glmOmittedLogLik x Real.exp 1 0) ψStar
        (0 : EuclideanSpace ℝ (Fin 1)) ≠ 0 := by
    intro h0
    have hy : ∀ i : Fin 2, Integrable (fun y : Fin 2 → ℝ ↦ y i) μ := fun _ ↦
      integrable_dirac (by simp)
    have hmean : ∀ i : Fin 2, ∫ y, y i ∂μ =
        deriv Real.exp ((∑ j : Fin 1, x i j * ψStar j) + ∑ k : Fin 1, w i k * lamStar k) := by
      intro i; rw [integral_dirac]; simp [x, w, ψStar, lamStar, Real.deriv_exp]
    rw [glmOmitted_expectedScorePsi x w Real.exp 1 0 ψStar 0 lamStar hy hmean
      (fun _ ↦ Real.differentiable_exp.differentiableAt)] at h0
    have hev := congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ ↦
      L (EuclideanSpace.single 0 1)) h0
    rw [sum_apply, zero_apply] at hev
    simp only [smul_apply, sum_proj_single, inv_one, one_mul, smul_eq_mul] at hev
    exact hsum_ne hev
  exact ⟨horth, hsum_ne, hscore_ne⟩

end GeneralizedLinearModels

/-! ### §2.4 Marginal structural models and frugal parametrization parameter cuts -/

section MarginalStructuralModels

variable {E F 𝒴 : Type*}

/-- Log-likelihood for a frugally parametrized marginal structural model factoring into an
outcome-confounder log-likelihood `ℓ_YZ ψ y` (parametrizing `p_Z p_{Y|ZX}`) and a propensity-score
log-likelihood `ℓ_XZ lam y` (parametrizing `p_{X|Z}`). -/
def frugalMSMLogLik (ℓ_YZ : E → 𝒴 → ℝ) (ℓ_XZ : F → 𝒴 → ℝ)
    (ψ : E) (lam : F) (y : 𝒴) : ℝ :=
  ℓ_YZ ψ y + ℓ_XZ lam y

/-- Unapplied definition lemma for `frugalMSMLogLik`. -/
theorem frugalMSMLogLik_def (ℓ_YZ : E → 𝒴 → ℝ) (ℓ_XZ : F → 𝒴 → ℝ) :
    frugalMSMLogLik ℓ_YZ ℓ_XZ = fun ψ lam y ↦ ℓ_YZ ψ y + ℓ_XZ lam y := by rfl

@[simp]
theorem frugalMSMLogLik_apply (ℓ_YZ : E → 𝒴 → ℝ) (ℓ_XZ : F → 𝒴 → ℝ)
    (ψ : E) (lam : F) (y : 𝒴) :
    frugalMSMLogLik ℓ_YZ ℓ_XZ ψ lam y = ℓ_YZ ψ y + ℓ_XZ lam y := by rfl

/-- Logarithmic factorization connecting product density models `p_YZ ψ y * p_XZ lam y` to
`frugalMSMLogLik`. -/
theorem log_mul_eq_frugalMSMLogLik (p_YZ : E → 𝒴 → ℝ) (p_XZ : F → 𝒴 → ℝ)
    (ψ : E) (lam : F) (y : 𝒴) (hYZ : p_YZ ψ y ≠ 0) (hXZ : p_XZ lam y ≠ 0) :
    Real.log (p_YZ ψ y * p_XZ lam y) =
      frugalMSMLogLik (fun ψ' y' ↦ Real.log (p_YZ ψ' y'))
        (fun lam' y' ↦ Real.log (p_XZ lam' y')) ψ lam y :=
  Real.log_mul hYZ hXZ

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The `ψ`-derivative of `frugalMSMLogLik` depends only on `ℓ_YZ` and is independent of `lam`. -/
theorem fderiv_psi_frugalMSMLogLik (ℓ_YZ : E → 𝒴 → ℝ) (ℓ_XZ : F → 𝒴 → ℝ)
    (ψ : E) (lam : F) (y : 𝒴) :
    fderiv ℝ (fun ψ' ↦ frugalMSMLogLik ℓ_YZ ℓ_XZ ψ' lam y) ψ =
      fderiv ℝ (fun ψ' ↦ ℓ_YZ ψ' y) ψ := by
  simp_rw [frugalMSMLogLik_apply]
  exact fderiv_add_const (ℓ_XZ lam y)

/-- The expected `ψ`-score of `frugalMSMLogLik` depends only on `ℓ_YZ` and is constant in the
nuisance parameter `lam`. -/
theorem expectedScorePsi_frugalMSMLogLik [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    (ℓ_YZ : E → 𝒴 → ℝ) (ℓ_XZ : F → 𝒴 → ℝ) (ψ : E) (lam : F) :
    expectedScorePsi μ (frugalMSMLogLik ℓ_YZ ℓ_XZ) ψ lam =
      ∫ y, fderiv ℝ (fun ψ' ↦ ℓ_YZ ψ' y) ψ ∂μ := by
  rw [expectedScorePsi_def]
  simp_rw [fderiv_psi_frugalMSMLogLik]

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A frugal marginal structural model log-likelihood has a parameter cut on any `Ψ × Λ`. -/
theorem frugalMSM_hasParameterCut
    (ℓ_YZ : E → 𝒴 → ℝ) (ℓ_XZ : F → 𝒴 → ℝ) (Ψ : Set E) (Λ : Set F) :
    HasParameterCut (frugalMSMLogLik ℓ_YZ ℓ_XZ) Ψ Λ := by
  rw [hasParameterCut_iff]; intro ψ _ lam _ y
  simp_rw [fderiv_psi_frugalMSMLogLik]; exact (hasFDerivAt_const _ lam).fderiv

/-- By its parameter cut, a frugal marginal structural model satisfies global `m`-orthogonality
`Ψ ⊥_m Λ` under any true distribution `μ`. -/
theorem frugalMSM_isGlobalMOrthogonal [MeasurableSpace 𝒴] (μ : Measure 𝒴)
    (ℓ_YZ : E → 𝒴 → ℝ) (ℓ_XZ : F → 𝒴 → ℝ) (Ψ : Set E) (Λ : Set F) :
    IsGlobalMOrthogonal μ (frugalMSMLogLik ℓ_YZ ℓ_XZ) Ψ Λ :=
  hasParameterCut_isGlobalMOrthogonal (frugalMSM_hasParameterCut ℓ_YZ ℓ_XZ Ψ Λ)

/-- Consistency of the interest parameter estimator in a frugal marginal structural model under
arbitrary misspecification of the propensity-score component `ℓ_XZ`: `ψ₀ = ψStar` holds if and
only if the `ℓ_YZ`-score has zero expectation at `ψStar`. -/
theorem frugalMSM_consistent [MeasurableSpace 𝒴] {μ : Measure 𝒴}
    {ℓ_YZ : E → 𝒴 → ℝ} {ℓ_XZ : F → 𝒴 → ℝ}
    {Ψ : Set E} {Λ : Set F} {ψ₀ ψStar : E} {lam₀ : F}
    (hstrict : StrictConcaveOn ℝ (Ψ ×ˢ Λ)
      (fun p : E × F ↦ ∫ y, frugalMSMLogLik ℓ_YZ ℓ_XZ p.1 p.2 y ∂μ))
    (hlim : IsScoreLimit μ (frugalMSMLogLik ℓ_YZ ℓ_XZ) Ψ Λ ψ₀ lam₀) (hψStar : ψStar ∈ Ψ)
    (hderiv₀ : HasFDerivAt (fun ψ' ↦ ∫ y, frugalMSMLogLik ℓ_YZ ℓ_XZ ψ' lam₀ y ∂μ)
      (expectedScorePsi μ (frugalMSMLogLik ℓ_YZ ℓ_XZ) ψ₀ lam₀) ψ₀)
    (hderivStar : HasFDerivAt (fun ψ' ↦ ∫ y, frugalMSMLogLik ℓ_YZ ℓ_XZ ψ' lam₀ y ∂μ)
      (expectedScorePsi μ (frugalMSMLogLik ℓ_YZ ℓ_XZ) ψStar lam₀) ψStar) :
    ψ₀ = ψStar ↔ (∫ y, fderiv ℝ (fun ψ' ↦ ℓ_YZ ψ' y) ψStar ∂μ) = 0 := by
  rw [propConsistency_part1 hstrict hlim hψStar hderiv₀ hderivStar,
    expectedScorePsi_frugalMSMLogLik]

end MarginalStructuralModels

/-! ### §3.3 Overstratification and encompassing exponential-family models -/

section Overstratification

variable {n p q : Type*}

/-- Assumed log-likelihood of an overstratified canonical exponential-family regression model
with design matrices `X` (true covariates) and `W` (extraneous stratification indicators or
covariates) and unit dispersion. -/
noncomputable def overstratLogLik [Fintype n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ) : ℝ :=
  ∑ i : n, y i * ((X *ᵥ ⇑ψ) i + (W *ᵥ ⇑lam) i) -
    ∑ i : n, K ((X *ᵥ ⇑ψ) i + (W *ᵥ ⇑lam) i)

/-- Unapplied definition lemma for `overstratLogLik`. -/
theorem overstratLogLik_def [Fintype n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ) :
    overstratLogLik X W K =
      fun (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) y ↦
        ∑ i : n, y i * ((X *ᵥ ⇑ψ) i + (W *ᵥ ⇑lam) i) -
          ∑ i : n, K ((X *ᵥ ⇑ψ) i + (W *ᵥ ⇑lam) i) := by rfl

@[simp]
theorem overstratLogLik_apply [Fintype n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ) :
    overstratLogLik X W K ψ lam y =
      ∑ i : n, y i * ((X *ᵥ ⇑ψ) i + (W *ᵥ ⇑lam) i) -
        ∑ i : n, K ((X *ᵥ ⇑ψ) i + (W *ᵥ ⇑lam) i) := by rfl

/-- Sufficient-statistic representation `sᵀ ψ + tᵀ λ - ∑_i K((Xψ + Wλ)_i)` with `s = Xᵀ y` and
`t = Wᵀ y`. -/
theorem overstratLogLik_eq_dotProduct [Fintype n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : n → ℝ) :
    overstratLogLik X W K ψ lam y =
      (Xᵀ *ᵥ y) ⬝ᵥ ⇑ψ + (Wᵀ *ᵥ y) ⬝ᵥ ⇑lam -
        ∑ i : n, K ((X *ᵥ ⇑ψ) i + (W *ᵥ ⇑lam) i) := by
  rw [overstratLogLik_apply, dotProduct_comm (Xᵀ *ᵥ y), dotProduct_comm (Wᵀ *ᵥ y),
    Matrix.dotProduct_transpose_mulVec, Matrix.dotProduct_transpose_mulVec,
    ← dotProduct_add, dotProduct]
  rfl

/-- Mean-residual vector `d_i = K'((X *ᵥ ψStar)_i) - K'((X *ᵥ ψStar + W *ᵥ lam)_i)` between the
true linear predictor `η = X ψStar` and the overstratified predictor `ξ^* = X ψStar + W lam`. -/
noncomputable def overstratResidual [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : n → ℝ :=
  fun i ↦ deriv K ((X *ᵥ ⇑ψStar) i) - deriv K ((X *ᵥ ⇑ψStar + W *ᵥ ⇑lam) i)

/-- Unapplied definition lemma for `overstratResidual`. -/
theorem overstratResidual_def [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    overstratResidual X W K ψStar lam =
      fun i ↦ deriv K ((X *ᵥ ⇑ψStar) i) - deriv K ((X *ᵥ ⇑ψStar + W *ᵥ ⇑lam) i) := by rfl

@[simp]
theorem overstratResidual_apply [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (i : n) :
    overstratResidual X W K ψStar lam i =
      deriv K ((X *ᵥ ⇑ψStar) i) - deriv K ((X *ᵥ ⇑ψStar + W *ᵥ ⇑lam) i) := by rfl

private lemma overstrat_eq_expFamily [Fintype n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (x : EuclideanSpace ℝ p × EuclideanSpace ℝ q) (y : n → ℝ) :
    overstratLogLik X W K x.1 x.2 y =
      (∑ i : n, (1 : ℝ) * (y i * (((rowProjCLM (X i)).coprod (rowProjCLM (W i))) x + 0) -
        K (((rowProjCLM (X i)).coprod (rowProjCLM (W i))) x + 0))) + 0 := by
  simp only [overstratLogLik_apply, one_mul, add_zero, ContinuousLinearMap.coprod_apply,
    rowProjCLM_matrix, Finset.sum_sub_distrib]

private lemma overstrat_expectedScores_clm [Fintype n] [Fintype p] [Fintype q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hK : ∀ i : n, DifferentiableAt ℝ K ((X *ᵥ ⇑ψ + W *ᵥ ⇑lam) i)) :
    expectedScorePsi μ (overstratLogLik X W K) ψ lam =
        (∑ i : n, ((∫ y, y i ∂μ) - deriv K ((X *ᵥ ⇑ψ + W *ᵥ ⇑lam) i)) • rowProjCLM (X i)) ∧
      expectedScoreLambda μ (overstratLogLik X W K) ψ lam =
        (∑ i : n, ((∫ y, y i ∂μ) - deriv K ((X *ᵥ ⇑ψ + W *ᵥ ⇑lam) i)) • rowProjCLM (W i)) := by
  let L : n → EuclideanSpace ℝ p × EuclideanSpace ℝ q →L[ℝ] ℝ :=
    fun i ↦ (rowProjCLM (X i)).coprod (rowProjCLM (W i))
  have hK' : ∀ i : n, DifferentiableAt ℝ K (L i (ψ, lam) + 0) := by
    intro i
    simpa [L, ContinuousLinearMap.coprod_apply, rowProjCLM_matrix, Pi.add_apply] using hK i
  have hjoint : ∀ y : n → ℝ,
      HasFDerivAt (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦
          overstratLogLik X W K x.1 x.2 y)
        (∑ i : n, (1 * (y i - deriv K (L i (ψ, lam) + 0))) • L i) (ψ, lam) := by
    intro y
    simp_rw [overstrat_eq_expFamily X W K _ y]
    exact hasFDerivAt_expFamilySum (fun _ : n ↦ (1 : ℝ)) L (fun _ ↦ 0) K (ψ, lam) y 0 hK'
  constructor
  · rw [expectedScorePsi_def]
    have hpt : ∀ y : n → ℝ,
        fderiv ℝ (fun ψ' ↦ overstratLogLik X W K ψ' lam y) ψ =
          ∑ i : n, (1 * (y i - deriv K (rowProjCLM (X i) ψ + (W *ᵥ ⇑lam) i))) •
            rowProjCLM (X i) := by
      intro y
      have hc := (hjoint y).comp ψ (hasFDerivAt_prodMk_left (𝕜 := ℝ) ψ lam)
      refine hc.fderiv.trans ?_
      ext u
      simp [L, sum_apply, smul_apply, ContinuousLinearMap.coprod_apply, rowProjCLM_matrix]
    simp_rw [hpt]
    rw [integral_expFamilyScore (fun _ ↦ 1) (fun i ↦ rowProjCLM (X i)) (fun i ↦ (W *ᵥ ⇑lam) i)
      K ψ hy]
    simp_rw [one_mul, rowProjCLM_matrix, Pi.add_apply]
  · rw [expectedScoreLambda_def]
    have hpt : ∀ y : n → ℝ,
        fderiv ℝ (fun lam' ↦ overstratLogLik X W K ψ lam' y) lam =
          ∑ i : n, (1 * (y i - deriv K (rowProjCLM (W i) lam + (X *ᵥ ⇑ψ) i))) •
            rowProjCLM (W i) := by
      intro y
      have hc := (hjoint y).comp lam (hasFDerivAt_prodMk_right (𝕜 := ℝ) ψ lam)
      refine hc.fderiv.trans ?_
      ext v
      simp [L, sum_apply, smul_apply, ContinuousLinearMap.coprod_apply, rowProjCLM_matrix,
        add_comm]
    simp_rw [hpt]
    rw [integral_expFamilyScore (fun _ ↦ 1) (fun i ↦ rowProjCLM (W i)) (fun i ↦ (X *ᵥ ⇑ψ) i)
      K lam hy]
    simp_rw [one_mul, rowProjCLM_matrix, Pi.add_apply, add_comm ((X *ᵥ ⇑ψ) _)]

private lemma overstrat_hasFDerivAt_integral_joint [Fintype n] [Fintype p] [Fintype q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hK : ∀ i : n, DifferentiableAt ℝ K ((X *ᵥ ⇑ψ + W *ᵥ ⇑lam) i)) :
    HasFDerivAt
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦
        ∫ y, overstratLogLik X W K x.1 x.2 y ∂μ)
      ((expectedScorePsi μ (overstratLogLik X W K) ψ lam).coprod
        (expectedScoreLambda μ (overstratLogLik X W K) ψ lam))
      (ψ, lam) := by
  let L : n → EuclideanSpace ℝ p × EuclideanSpace ℝ q →L[ℝ] ℝ :=
    fun i ↦ (rowProjCLM (X i)).coprod (rowProjCLM (W i))
  have hint : (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦
      ∫ y, overstratLogLik X W K x.1 x.2 y ∂μ) =
      fun x ↦ (∑ i : n, (1 : ℝ) * ((∫ y, y i ∂μ) * (L i x + 0) - K (L i x + 0))) + 0 := by
    ext x
    simp_rw [overstrat_eq_expFamily X W K x]
    rw [integral_expFamilyObj (fun _ : n ↦ (1 : ℝ)) L (fun _ ↦ 0) K (fun _ ↦ 0) x
      hy (integrable_zero _ _ _), integral_zero]
  rw [hint]
  obtain ⟨hpsi, hlam⟩ := overstrat_expectedScores_clm X W K ψ lam hy hK
  rw [hpsi, hlam]
  have hK' : ∀ i : n, DifferentiableAt ℝ K (L i (ψ, lam) + 0) := by
    intro i
    simpa [L, ContinuousLinearMap.coprod_apply, rowProjCLM_matrix, Pi.add_apply] using hK i
  have hd := hasFDerivAt_expFamilySum (fun _ : n ↦ (1 : ℝ)) L (fun _ ↦ 0) K (ψ, lam)
    (fun i ↦ ∫ y, y i ∂μ) 0 hK'
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  rintro ⟨u, v⟩
  simp only [L, ContinuousLinearMap.coprod_apply, rowProjCLM_matrix, Pi.add_apply, sum_apply,
    smul_apply, one_mul, add_zero, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_add _ _ _

/-- Expected score equations for the overstratified model at `(ψStar, lam)` under the true
exponential-family mean `𝔼_μ[Y_i] = K'((X *ᵥ ψStar)_i)`:
`g_ψ = Xᵀ *ᵥ d` and `g_λ = Wᵀ *ᵥ d` with `d = overstratResidual X W K ψStar lam`. -/
theorem overstrat_expectedScore_eq [Fintype n] [Fintype p] [DecidableEq p]
    [Fintype q] [DecidableEq q] [MeasurableSpace (n → ℝ)]
    {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hmean : ∀ i : n, ∫ y, y i ∂μ = deriv K ((X *ᵥ ⇑ψStar) i))
    (hK : ∀ i : n, DifferentiableAt ℝ K ((X *ᵥ ⇑ψStar + W *ᵥ ⇑lam) i)) :
    (fun j : p ↦ expectedScorePsi μ (overstratLogLik X W K) ψStar lam
        (EuclideanSpace.single j 1)) =
      Xᵀ *ᵥ overstratResidual X W K ψStar lam ∧
    (fun k : q ↦ expectedScoreLambda μ (overstratLogLik X W K) ψStar lam
        (EuclideanSpace.single k 1)) =
      Wᵀ *ᵥ overstratResidual X W K ψStar lam := by
  obtain ⟨hpsi, hlam⟩ := overstrat_expectedScores_clm X W K ψStar lam hy hK
  constructor
  · ext j; rw [hpsi]
    simp only [sum_apply, smul_apply, rowProjCLM_single, smul_eq_mul, hmean, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, overstratResidual_apply, Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  · ext k; rw [hlam]
    simp only [sum_apply, smul_apply, rowProjCLM_single, smul_eq_mul, hmean, Matrix.mulVec,
      dotProduct, Matrix.transpose_apply, overstratResidual_apply, Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Diagonal second-derivative weight matrix `D* = diag(K''((X *ᵥ ψStar + W *ᵥ lam)_i))` of the
overstratified model. -/
noncomputable def overstratWeightDiag [DecidableEq n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix n n ℝ :=
  Matrix.diagonal fun i ↦ deriv (deriv K) ((X *ᵥ ⇑ψStar + W *ᵥ ⇑lam) i)

/-- Definition lemma for `overstratWeightDiag`. -/
theorem overstratWeightDiag_def [DecidableEq n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    overstratWeightDiag X W K ψStar lam =
      Matrix.diagonal fun i ↦ deriv (deriv K) ((X *ᵥ ⇑ψStar + W *ᵥ ⇑lam) i) := by rfl

/-- Partitioned Fisher information matrix of the overstratified model at `(ψStar, lam)` with
blocks `i_{ψψ} = Xᵀ D* X`, `i_{ψλ} = Xᵀ D* W`, `i_{λψ} = Wᵀ D* X`, and `i_{λλ} = Wᵀ D* W`. -/
noncomputable def overstratInfoBlocks [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) : Matrix (p ⊕ q) (p ⊕ q) ℝ :=
  let D := overstratWeightDiag X W K ψStar lam
  blockInfo (Xᵀ * D * X) (Xᵀ * D * W) (Wᵀ * D * X) (Wᵀ * D * W)

/-- Definition lemma for `overstratInfoBlocks`. -/
theorem overstratInfoBlocks_def [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    overstratInfoBlocks X W K ψStar lam =
      blockInfo
        (Xᵀ * overstratWeightDiag X W K ψStar lam * X)
        (Xᵀ * overstratWeightDiag X W K ψStar lam * W)
        (Wᵀ * overstratWeightDiag X W K ψStar lam * X)
        (Wᵀ * overstratWeightDiag X W K ψStar lam * W) := by rfl

@[simp]
theorem overstratInfoBlocks_toBlocks₁₁ [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    (overstratInfoBlocks X W K ψStar lam).toBlocks₁₁ =
      Xᵀ * overstratWeightDiag X W K ψStar lam * X := by
  rw [overstratInfoBlocks_def, blockInfo_toBlocks₁₁]

@[simp]
theorem overstratInfoBlocks_toBlocks₁₂ [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    (overstratInfoBlocks X W K ψStar lam).toBlocks₁₂ =
      Xᵀ * overstratWeightDiag X W K ψStar lam * W := by
  rw [overstratInfoBlocks_def, blockInfo_toBlocks₁₂]

@[simp]
theorem overstratInfoBlocks_toBlocks₂₁ [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    (overstratInfoBlocks X W K ψStar lam).toBlocks₂₁ =
      Wᵀ * overstratWeightDiag X W K ψStar lam * X := by
  rw [overstratInfoBlocks_def, blockInfo_toBlocks₂₁]

@[simp]
theorem overstratInfoBlocks_toBlocks₂₂ [Fintype n] [DecidableEq n] [Fintype p] [Fintype q]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    (overstratInfoBlocks X W K ψStar lam).toBlocks₂₂ =
      Wᵀ * overstratWeightDiag X W K ψStar lam * W := by
  rw [overstratInfoBlocks_def, blockInfo_toBlocks₂₂]

private lemma transpose_mul_diagonal_mul_apply [Fintype n] [DecidableEq n]
    (A : Matrix n p ℝ) (d : n → ℝ) (B : Matrix n q ℝ) (j : p) (k : q) :
    (Aᵀ * Matrix.diagonal d * B) j k = ∑ i : n, A i j * d i * B i k := by
  simp [Matrix.mul_apply, Matrix.diagonal_apply]

/-- Connection between `overstratInfoBlocks` and `expectedCrossDeriv`: the `(j, k)` entry of
`-𝔼_μ[∇²_{ψλ} ℓ(ψStar, lam)]` equals `(Xᵀ D* W) j k`, so `IsMOrthogonalAt` holds if and only if
`Xᵀ D* W = 0`. -/
theorem overstrat_expectedCrossDeriv_eq [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (hK : Differentiable ℝ K) (hK' : Differentiable ℝ (deriv K)) :
    (∀ (j : p) (k : q),
      -(expectedCrossDeriv μ (overstratLogLik X W K) ψStar lam
          (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) =
        (overstratInfoBlocks X W K ψStar lam).toBlocks₁₂ j k) ∧
    (IsMOrthogonalAt μ (overstratLogLik X W K) ψStar lam ↔
      (overstratInfoBlocks X W K ψStar lam).toBlocks₁₂ = 0) := by
  have heq : overstratLogLik X W K =
      glmFullLogLik (fun i j ↦ X i j) (fun i k ↦ W i k) K 1 0 := by
    ext ψ' lam' y
    rw [overstratLogLik_apply, glmFullLogLik_apply]
    simp [Matrix.mulVec, dotProduct, Finset.sum_sub_distrib]
  have hentry : ∀ (j : p) (k : q),
      -(expectedCrossDeriv μ (overstratLogLik X W K) ψStar lam
          (EuclideanSpace.single k 1) (EuclideanSpace.single j 1)) =
        (overstratInfoBlocks X W K ψStar lam).toBlocks₁₂ j k := by
    intro j k
    rw [heq,
      glmFull_expectedCrossDeriv (fun i j ↦ X i j) (fun i k ↦ W i k) K 1 0 ψStar lam hK hK',
      overstratInfoBlocks_toBlocks₁₂, overstratWeightDiag_def, transpose_mul_diagonal_mul_apply]
    simp only [sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, rowProjCLM_single,
      inv_one, neg_one_mul, smul_eq_mul, Pi.add_apply, Matrix.mulVec, dotProduct]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine ⟨hentry, ?_⟩
  constructor
  · intro horth; rw [isMOrthogonalAt_iff] at horth; ext j k; rw [← hentry j k, horth]; simp
  · intro h0; rw [isMOrthogonalAt_iff]
    refine clm2_eq_zero_of_single fun k j ↦ ?_
    have hj := hentry j k; rw [h0, Matrix.zero_apply, neg_eq_zero] at hj; exact hj

/-- Linear regression overstratification (`K(ζ) = ζ² / 2`) with repaired signs:
`D* = 1`, `d = -(W *ᵥ lam)` (rather than `+D* W lam`),
`i^{ψλ} = -i^{ψψ} i_{ψλ} i_{λλ}⁻¹` (retaining the minus sign), and
`i^{ψψ} g_ψ + i^{ψλ} g_λ = 0` holds identically for every `lam` where the information matrix and
`Wᵀ W` are invertible. -/
theorem overstrat_linear_coxWong_holds [Fintype n] [DecidableEq n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ)
    (ψStar : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hmean : ∀ i : n, ∫ y, y i ∂μ = (X *ᵥ ⇑ψStar) i)
    (hi : IsUnit (overstratInfoBlocks X W (fun ζ ↦ ζ ^ 2 / 2) ψStar lam))
    (hll : IsUnit (Wᵀ * W)) :
    let K : ℝ → ℝ := fun ζ ↦ ζ ^ 2 / 2
    let M := overstratInfoBlocks X W K ψStar lam
    overstratWeightDiag X W K ψStar lam = 1 ∧
      overstratResidual X W K ψStar lam = -(W *ᵥ ⇑lam) ∧
      M⁻¹.toBlocks₁₂ = -(M⁻¹.toBlocks₁₁ * M.toBlocks₁₂ * M.toBlocks₂₂⁻¹) ∧
      M⁻¹.toBlocks₁₁ *ᵥ
          (fun j : p ↦ expectedScorePsi μ (overstratLogLik X W K) ψStar lam
            (EuclideanSpace.single j 1)) +
        M⁻¹.toBlocks₁₂ *ᵥ
          (fun k : q ↦ expectedScoreLambda μ (overstratLogLik X W K) ψStar lam
            (EuclideanSpace.single k 1)) = 0 := by
  intro K M
  have hD : overstratWeightDiag X W K ψStar lam = 1 := by
    rw [overstratWeightDiag_def]; simp [K, deriv_deriv_half_sq]
  have hd : overstratResidual X W K ψStar lam = -(W *ᵥ ⇑lam) := by
    ext i; rw [overstratResidual_apply, show deriv K = id from deriv_half_sq]; simp
  have hM22 : M.toBlocks₂₂ = Wᵀ * W := by simp [M, hD]
  have hll' : IsUnit M.toBlocks₂₂ := hM22 ▸ hll
  have hM_eq : blockInfo M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ = M := by
    rw [blockInfo_def, Matrix.fromBlocks_toBlocks]
  have h11 := inv_blockInfo_toBlocks₁₁_eq_schur_inv M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁
    M.toBlocks₂₂ (hM_eq.symm ▸ hi) hll'
  have h12 := inv_blockInfo_toBlocks₁₂_eq M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁
    M.toBlocks₂₂ (hM_eq.symm ▸ hi) hll'
  rw [hM_eq] at h11 h12
  have hinv12 : M⁻¹.toBlocks₁₂ = -(M⁻¹.toBlocks₁₁ * M.toBlocks₁₂ * M.toBlocks₂₂⁻¹) := by
    rw [h11, h12]
  have hmean' : ∀ i : n, ∫ y, y i ∂μ = deriv K ((X *ᵥ ⇑ψStar) i) := by
    intro i; rw [show deriv K = id from deriv_half_sq]; exact hmean i
  have hK_diff : Differentiable ℝ K := by dsimp [K]; fun_prop
  obtain ⟨hgpsi, hglam⟩ := overstrat_expectedScore_eq X W K ψStar lam hy hmean'
    (fun _ ↦ hK_diff.differentiableAt)
  rw [hd, Matrix.mulVec_neg, Matrix.mulVec_mulVec] at hgpsi hglam
  refine ⟨hD, hd, hinv12, ?_⟩
  rw [hgpsi, hglam, hinv12, Matrix.mulVec_neg, Matrix.neg_mulVec, Matrix.mulVec_neg, neg_neg]
  have hM12 : M.toBlocks₁₂ = Xᵀ * W := by simp [M, hD]
  rw [hM12, hM22]
  cases hll.nonempty_invertible
  rw [← Matrix.invOf_eq_nonsing_inv (Wᵀ * W), Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc (M⁻¹.toBlocks₁₁ * (Xᵀ * W)) (⅟(Wᵀ * W)) (Wᵀ * W),
    invOf_mul_self, Matrix.mul_one, neg_add_cancel]

/-- For non-quadratic canonical cumulants such as the Poisson cumulant `K = Real.exp`,
overstratification violates **both** the `m`-orthogonality condition `ψStar ⊥_m Λ` and the
Cox–Wong condition `i^{ψψ} g_ψ + i^{ψλ} g_λ = 0` away from `lam = 0`, even when `Xᵀ W = 0` and
`overstratInfoBlocks` is invertible. -/
theorem overstrat_general_violates_consistency_and_coxWong :
    let X : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
    let W : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
    let ψStar : EuclideanSpace ℝ (Fin 1) := 0
    let lam : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let μ : Measure (Fin 2 → ℝ) := Measure.dirac fun _ ↦ 1
    let M := overstratInfoBlocks X W Real.exp ψStar lam
    Xᵀ * W = 0 ∧
      IsUnit M ∧
      ¬ IsLocalMOrthogonalPsi μ (overstratLogLik X W Real.exp) ψStar Set.univ ∧
      M⁻¹.toBlocks₁₁ *ᵥ
          (fun j : Fin 1 ↦ expectedScorePsi μ (overstratLogLik X W Real.exp) ψStar lam
            (EuclideanSpace.single j 1)) +
        M⁻¹.toBlocks₁₂ *ᵥ
          (fun k : Fin 1 ↦ expectedScoreLambda μ (overstratLogLik X W Real.exp) ψStar lam
            (EuclideanSpace.single k 1)) ≠ 0 := by
  intro X W ψStar lam μ M
  have hXW : Xᵀ * W = 0 := by
    ext j k; fin_cases j; fin_cases k; simp [X, W, Matrix.mul_apply, Fin.sum_univ_two]
  have hxi0 : (X *ᵥ ⇑ψStar + W *ᵥ ⇑lam) 0 = 1 := by simp [X, W, ψStar, lam]
  have hxi1 : (X *ᵥ ⇑ψStar + W *ᵥ ⇑lam) 1 = -1 := by simp [X, W, ψStar, lam]
  have hdd : deriv (deriv Real.exp) = Real.exp := by rw [Real.deriv_exp, Real.deriv_exp]
  have h11 : M.toBlocks₁₁ 0 0 = Real.exp 1 + Real.exp (-1) := by
    rw [overstratInfoBlocks_toBlocks₁₁, overstratWeightDiag_def, transpose_mul_diagonal_mul_apply]
    simp only [Fin.sum_univ_two, hdd, hxi0, hxi1, X, Matrix.of_apply]; ring
  have h12 : M.toBlocks₁₂ 0 0 = Real.exp 1 - Real.exp (-1) := by
    rw [overstratInfoBlocks_toBlocks₁₂, overstratWeightDiag_def, transpose_mul_diagonal_mul_apply]
    simp only [Fin.sum_univ_two, X, W, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      hdd, hxi0, hxi1]; ring
  have h21 : M.toBlocks₂₁ 0 0 = Real.exp 1 - Real.exp (-1) := by
    rw [overstratInfoBlocks_toBlocks₂₁, overstratWeightDiag_def, transpose_mul_diagonal_mul_apply]
    simp only [Fin.sum_univ_two, X, W, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      hdd, hxi0, hxi1]; ring
  have h22 : M.toBlocks₂₂ 0 0 = Real.exp 1 + Real.exp (-1) := by
    rw [overstratInfoBlocks_toBlocks₂₂, overstratWeightDiag_def, transpose_mul_diagonal_mul_apply]
    simp only [Fin.sum_univ_two, W, Matrix.of_apply, Fin.isValue, ↓reduceIte, one_ne_zero,
      hdd, hxi0, hxi1]; ring
  have he_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have he_gt1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hdet4 : (Real.exp 1 + Real.exp (-1)) ^ 2 - (Real.exp 1 - Real.exp (-1)) ^ 2 = 4 := by
    have hmul : Real.exp 1 * Real.exp (-1) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    nlinarith
  let N : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks
      (Matrix.of fun _ _ ↦ (Real.exp 1 + Real.exp (-1)) / 4)
      (Matrix.of fun _ _ ↦ -(Real.exp 1 - Real.exp (-1)) / 4)
      (Matrix.of fun _ _ ↦ -(Real.exp 1 - Real.exp (-1)) / 4)
      (Matrix.of fun _ _ ↦ (Real.exp 1 + Real.exp (-1)) / 4)
  have hNM : N * M = 1 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    rw [← Matrix.fromBlocks_one]
    simp only [N, Matrix.fromBlocks_multiply]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, h11, h12, h21, h22] <;> linarith
  have hMN : M * N = 1 := by
    conv_lhs => rw [← Matrix.fromBlocks_toBlocks M]
    rw [← Matrix.fromBlocks_one]
    simp only [N, Matrix.fromBlocks_multiply]
    congr 1 <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, h11, h12, h21, h22] <;> linarith
  have hM_unit : IsUnit M := ⟨⟨M, N, hMN, hNM⟩, rfl⟩
  have hM_inv : M⁻¹ = N := Matrix.inv_eq_left_inv hNM
  have hnot_orth : ¬ IsLocalMOrthogonalPsi μ (overstratLogLik X W Real.exp) ψStar Set.univ := by
    intro horth
    have hlam_orth := (isLocalMOrthogonalPsi_iff _ _ _ _).mp horth lam (Set.mem_univ lam)
    have hiff := (overstrat_expectedCrossDeriv_eq (μ := μ) X W Real.exp ψStar lam
      Real.differentiable_exp (by rw [Real.deriv_exp]; exact Real.differentiable_exp)).2
    have h00 : M.toBlocks₁₂ 0 0 = 0 := by rw [hiff.mp hlam_orth]; rfl
    rw [h12] at h00
    linarith [Real.exp_lt_one_iff.mpr (show (-1 : ℝ) < 0 by norm_num)]
  have hy : ∀ i : Fin 2, Integrable (fun y : Fin 2 → ℝ ↦ y i) μ := fun _ ↦
    integrable_dirac (by simp)
  have hmean : ∀ i : Fin 2, ∫ y, y i ∂μ = deriv Real.exp ((X *ᵥ ⇑ψStar) i) := by
    intro i; rw [integral_dirac]; simp [ψStar, Real.deriv_exp]
  obtain ⟨hgpsi, hglam⟩ := overstrat_expectedScore_eq X W Real.exp ψStar lam hy hmean
    (fun _ ↦ Real.differentiable_exp.differentiableAt)
  have hd0 : overstratResidual X W Real.exp ψStar lam 0 = 1 - Real.exp 1 := by
    rw [overstratResidual_apply, hxi0]; simp [ψStar, Real.deriv_exp]
  have hd1 : overstratResidual X W Real.exp ψStar lam 1 = 1 - Real.exp (-1) := by
    rw [overstratResidual_apply, hxi1]; simp [ψStar, Real.deriv_exp]
  have hnot_cw :
      M⁻¹.toBlocks₁₁ *ᵥ
          (fun j : Fin 1 ↦ expectedScorePsi μ (overstratLogLik X W Real.exp) ψStar lam
            (EuclideanSpace.single j 1)) +
        M⁻¹.toBlocks₁₂ *ᵥ
          (fun k : Fin 1 ↦ expectedScoreLambda μ (overstratLogLik X W Real.exp) ψStar lam
            (EuclideanSpace.single k 1)) ≠ 0 := by
    rw [hgpsi, hglam, hM_inv]
    intro hzero
    have h0 := congrFun hzero 0
    simp only [N, Pi.add_apply, Pi.zero_apply, Matrix.toBlocks_fromBlocks₁₁,
      Matrix.toBlocks_fromBlocks₁₂, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.transpose_apply, X, W, Fin.isValue,
      ↓reduceIte, one_ne_zero, hd0, hd1] at h0
    have hval : (Real.exp 1 + Real.exp (-1)) / 4 * (1 * (1 - Real.exp 1) +
          1 * (1 - Real.exp (-1))) +
        -(Real.exp 1 - Real.exp (-1)) / 4 * (1 * (1 - Real.exp 1) +
          -1 * (1 - Real.exp (-1))) =
        (Real.exp 1 + Real.exp (-1) - 2) / 2 := by nlinarith
    rw [hval] at h0
    have hpos : 0 < (Real.exp 1 + Real.exp (-1) - 2) / 2 := by
      have hsq : Real.exp 1 + Real.exp (-1) - 2 = (Real.exp 1 - 1) ^ 2 / Real.exp 1 := by
        rw [Real.exp_neg]; field_simp [he_pos.ne']; ring
      rw [hsq]; have hsub : 0 < Real.exp 1 - 1 := sub_pos.mpr he_gt1; positivity
    exact hpos.ne' h0
  exact ⟨hXW, hM_unit, hnot_orth, hnot_cw⟩

/-- Because the true model `λ* = 0` is nested inside the encompassing overstratified model,
`(ψStar, 0)` solves `IsScoreLimit`, and under strict concavity of the expected log-likelihood on
`Ψ ×ˢ Λ` every score limit `(ψ₀, lam₀)` satisfies `ψ₀ = ψStar` and `lam₀ = 0`. -/
theorem overstrat_consistent_at_zero_nuisance [Fintype n] [Fintype p] [Fintype q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) (K : ℝ → ℝ)
    {Ψ : Set (EuclideanSpace ℝ p)} {Λ : Set (EuclideanSpace ℝ q)}
    {ψ₀ ψStar : EuclideanSpace ℝ p} {lam₀ : EuclideanSpace ℝ q}
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hmean : ∀ i : n, ∫ y, y i ∂μ = deriv K ((X *ᵥ ⇑ψStar) i))
    (hK : Differentiable ℝ K)
    (hψStar : ψStar ∈ Ψ) (h0Λ : (0 : EuclideanSpace ℝ q) ∈ Λ) :
    IsScoreLimit μ (overstratLogLik X W K) Ψ Λ ψStar 0 ∧
      (StrictConcaveOn ℝ (Ψ ×ˢ Λ)
          (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦
            ∫ y, overstratLogLik X W K x.1 x.2 y ∂μ) →
        IsScoreLimit μ (overstratLogLik X W K) Ψ Λ ψ₀ lam₀ →
        ψ₀ = ψStar ∧ lam₀ = 0) := by
  obtain ⟨hpsi0, hlam0⟩ := overstrat_expectedScores_clm X W K ψStar 0 hy
    (fun _ ↦ hK.differentiableAt)
  have hscore_psi : expectedScorePsi μ (overstratLogLik X W K) ψStar 0 = 0 := by
    rw [hpsi0]; simp [hmean]
  have hscore_lam : expectedScoreLambda μ (overstratLogLik X W K) ψStar 0 = 0 := by
    rw [hlam0]; simp [hmean]
  have hlim_star : IsScoreLimit μ (overstratLogLik X W K) Ψ Λ ψStar 0 := by
    rw [isScoreLimit_iff]; exact ⟨hψStar, h0Λ, hscore_psi, hscore_lam⟩
  refine ⟨hlim_star, fun hstrict hlim₀ ↦ ?_⟩
  rw [isScoreLimit_iff] at hlim₀
  rcases hlim₀ with ⟨hψ₀, hlam₀, hp₀, hl₀⟩
  have hcop0 : ((0 : EuclideanSpace ℝ p →L[ℝ] ℝ).coprod
      (0 : EuclideanSpace ℝ q →L[ℝ] ℝ)) = 0 :=
    ContinuousLinearMap.ext fun _ ↦ by simp
  have hd₀ := overstrat_hasFDerivAt_integral_joint X W K ψ₀ lam₀ hy
    (fun _ ↦ hK.differentiableAt)
  rw [hp₀, hl₀, hcop0] at hd₀
  have hdS := overstrat_hasFDerivAt_integral_joint X W K ψStar 0 hy
    (fun _ ↦ hK.differentiableAt)
  rw [hscore_psi, hscore_lam, hcop0] at hdS
  have heq := eq_of_strictConcaveOn_hasFDerivAt_zero hstrict
    (Set.mk_mem_prod hψ₀ hlam₀) (Set.mk_mem_prod hψStar h0Λ) hd₀ hdS
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Strict concavity of the expected overstratified log-likelihood whenever `K` is strictly convex
and the combined design map `(ψ, lam) ↦ X *ᵥ ψ + W *ᵥ lam` is injective. -/
theorem strictConcaveOn_integral_overstratLogLik [Fintype n] [Fintype p] [Fintype q]
    [MeasurableSpace (n → ℝ)] {μ : Measure (n → ℝ)} [IsProbabilityMeasure μ]
    (X : Matrix n p ℝ) (W : Matrix n q ℝ) {K : ℝ → ℝ}
    (hy : ∀ i : n, Integrable (fun y : n → ℝ ↦ y i) μ)
    (hK : StrictConvexOn ℝ Set.univ K)
    (hinj : Function.Injective
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ X *ᵥ ⇑x.1 + W *ᵥ ⇑x.2)) :
    StrictConcaveOn ℝ (Set.univ ×ˢ Set.univ)
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦
        ∫ y, overstratLogLik X W K x.1 x.2 y ∂μ) := by
  let L : n → EuclideanSpace ℝ p × EuclideanSpace ℝ q →L[ℝ] ℝ :=
    fun i ↦ (rowProjCLM (X i)).coprod (rowProjCLM (W i))
  refine ⟨convex_univ.prod convex_univ, fun x₁ _ x₂ _ hx a b ha hb hab ↦ ?_⟩
  have hint : ∀ x : EuclideanSpace ℝ p × EuclideanSpace ℝ q,
      (∫ y, overstratLogLik X W K x.1 x.2 y ∂μ) =
        ∑ i : n, ((∫ y, y i ∂μ) * ((X *ᵥ ⇑x.1) i + (W *ᵥ ⇑x.2) i) -
          K ((X *ᵥ ⇑x.1) i + (W *ᵥ ⇑x.2) i)) := by
    intro x
    simp_rw [overstrat_eq_expFamily X W K x]
    have hobj := integral_expFamilyObj (fun _ : n ↦ (1 : ℝ)) L (fun _ ↦ 0) K (fun _ ↦ 0) x
      hy (integrable_zero _ _ _)
    rw [hobj]
    simp [L, ContinuousLinearMap.coprod_apply, rowProjCLM_matrix]
  simp only [hint, smul_eq_mul]
  have hne_vec : X *ᵥ ⇑x₁.1 + W *ᵥ ⇑x₁.2 ≠ X *ᵥ ⇑x₂.1 + W *ᵥ ⇑x₂.2 := fun h ↦ hx (hinj h)
  obtain ⟨i₀, hi₀⟩ : ∃ i₀ : n,
      (X *ᵥ ⇑x₁.1) i₀ + (W *ᵥ ⇑x₁.2) i₀ ≠ (X *ᵥ ⇑x₂.1) i₀ + (W *ᵥ ⇑x₂.2) i₀ := by
    by_contra! hall; exact hne_vec (funext hall)
  have hlin_comb : ∀ i : n,
      (X *ᵥ ⇑(a • x₁ + b • x₂).1) i + (W *ᵥ ⇑(a • x₁ + b • x₂).2) i =
        a * ((X *ᵥ ⇑x₁.1) i + (W *ᵥ ⇑x₁.2) i) + b * ((X *ᵥ ⇑x₂.1) i + (W *ᵥ ⇑x₂.2) i) := by
    intro i; simp [Matrix.mulVec_add, Matrix.mulVec_smul]; ring
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
  · rw [hlin_comb i]
    have hle := hK.convexOn.2 (Set.mem_univ ((X *ᵥ ⇑x₁.1) i + (W *ᵥ ⇑x₁.2) i))
      (Set.mem_univ ((X *ᵥ ⇑x₂.1) i + (W *ᵥ ⇑x₂.2) i)) ha.le hb.le hab
    simp only [smul_eq_mul] at hle; linarith
  · rw [hlin_comb i₀]
    have hlt := hK.2 (Set.mem_univ ((X *ᵥ ⇑x₁.1) i₀ + (W *ᵥ ⇑x₁.2) i₀))
      (Set.mem_univ ((X *ᵥ ⇑x₂.1) i₀ + (W *ᵥ ⇑x₂.2) i₀)) hi₀ ha hb hab
    simp only [smul_eq_mul] at hlt; linarith

end Overstratification

end

end Papers.arxiv_2402_05708
