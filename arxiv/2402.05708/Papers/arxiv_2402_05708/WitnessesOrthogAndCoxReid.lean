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
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2402_05708.CoxReidOrthog
public import Papers.arxiv_2402_05708.Defs
public import Papers.arxiv_2402_05708.FisherInfo
public import TauCeti.Analysis.Matrix.EuclideanLin

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2402_05708.GeneralConsistency
import Papers.arxiv_2402_05708.InformationOrthog
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# Concrete Non-Degenerate Witnesses for Consistency and Orthogonality

This module provides concrete, non-degenerate, joint non-vacuity witnesses under standard Lean
axioms for four core groups of results in Battey and Reid (`arXiv:2402.05708`):

- `propConsistency_part1_and_part2_witness`: a `Fin 2 × Fin 2` isotropic Gaussian witness
  exhibiting a parameter cut (`HasParameterCut`), global and local `m`-orthogonality, and all
  equivalences of Proposition 1.1 (`propConsistency_part1`,
  `propConsistency_part2_const_iff_orthog`, `propConsistency_part2_of_unbiased`,
  `propConsistency_part2_of_orthog`, and `hasParameterCut_isGlobalMOrthogonal`).
- `propOrthog_and_corollOrthog_witness`: a `Fin 2 × Fin 2` misspecified Gaussian witness with
  nonzero baseline `c₀`, nonzero coefficient `C ()`, non-constant sufficient statistic `S ()`,
  and misspecified family `ν ψ lam ≠ μ` matching `𝔼_μ[S ()] = 𝔼_{ν ψ lam}[S ()]` while
  `assumedCrossDeriv ν ℓ ψ lam = 0`, instantiating `propOrthog`, `corollOrthog_global`,
  `corollOrthog_localPsi`, and `corollOrthog_localLambda`.
- `coxReid_orthogonalization_witness`: a `Unit × Fin 2` witness with nonzero off-diagonal
  `i_pl = Matrix.of fun _ ↦ ![1, 2]`, diagonal `i_ll = Matrix.of !![2, 0; 0, 3]`, and affine
  interest-respecting reparametrization `φ_nuis ψ lam = lam - (ψ () - 1) • ![1 / 2, 2 / 3]`
  instantiating both `coxReid_orthogonalization_iff` and `coxReid_orthogonalization_scalar_psi`.
- `propCoxWong_second_nuisance_witness`: a `Fin 2 × Fin 2 × Fin 2` multivariate Gaussian
  quadratic witness with nonzero `i_pl`, nonzero `(ψ, λ)` scores away from `lam₀`,
  `(ψ, λ)` Cox–Wong identity across `lam`, and `ν`-block orthogonality instantiating
  `propCoxWong_second_nuisance`.
-/

namespace Papers.arxiv_2402_05708

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology Matrix RealInnerProductSpace InnerProductSpace

/-- Local `NormedAddCommGroup` shortcut on `E →L[ℝ] ℝ` for proof elaboration. -/
noncomputable local instance instNormedAddCommGroupCLMReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedAddCommGroup (E →L[ℝ] ℝ) := inferInstance

/-- Local `NormedSpace ℝ` shortcut on `E →L[ℝ] ℝ` for proof elaboration. -/
noncomputable local instance instNormedSpaceCLMReal {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : NormedSpace ℝ (E →L[ℝ] ℝ) := inferInstance

/-- Local `NormedAddCommGroup` shortcut on `E₂ →L[ℝ] (E₁ →L[ℝ] ℝ)` for proof elaboration. -/
noncomputable local instance instNormedAddCommGroupCLMReal₂ {E₁ E₂ : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    NormedAddCommGroup (E₂ →L[ℝ] (E₁ →L[ℝ] ℝ)) := inferInstance

/-- Local `NormedSpace ℝ` shortcut on `E₂ →L[ℝ] (E₁ →L[ℝ] ℝ)` for proof elaboration. -/
noncomputable local instance instNormedSpaceCLMReal₂ {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] :
    NormedSpace ℝ (E₂ →L[ℝ] (E₁ →L[ℝ] ℝ)) := inferInstance

public section

section QuadHelpers

private noncomputable def coordCLM {ι : Type*} (i : ι) : EuclideanSpace ℝ ι →L[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ i

private lemma coordCLM_apply {ι : Type*} (i : ι) (v : EuclideanSpace ℝ ι) : coordCLM i v = v i :=
  rfl

private lemma toEuclideanCLM_one_apply {n : Type*} [Fintype n] [DecidableEq n]
    (v : EuclideanSpace ℝ n) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix n n ℝ) v = v := by
  ext i; simp

private lemma matrix_posDef_one {n : Type*} [Finite n] [DecidableEq n] :
    (1 : Matrix n n ℝ).PosDef := by
  have := Fintype.ofFinite n
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨Matrix.isSymm_one, fun x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  simpa [dotProduct, Matrix.one_mulVec] using
    Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma integrable_clm_of_eq_const {E₁ E₂ 𝒴 : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [MeasurableSpace 𝒴] (μ : Measure 𝒴) [IsFiniteMeasure μ]
    {f : 𝒴 → E₂ →L[ℝ] (E₁ →L[ℝ] ℝ)} (c : E₂ →L[ℝ] (E₁ →L[ℝ] ℝ))
    (hf : ∀ y, f y = c) : Integrable f μ :=
  (integrable_const c).congr (Eventually.of_forall fun y ↦ (hf y).symm)

private noncomputable def quadLogLik {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix (p ⊕ q) (p ⊕ q) ℝ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q)
    (y : EuclideanSpace ℝ (p ⊕ q)) : ℝ :=
  -(1 / 2 : ℝ) * ⟪y - EuclideanSpace.sumEquivProd.symm (ψ, lam),
    Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - EuclideanSpace.sumEquivProd.symm (ψ, lam))⟫_ℝ

private lemma inner_toEuclideanCLM_symm {n : Type*} [Fintype n] [DecidableEq n]
    {A : Matrix n n ℝ} (hA : A.IsSymm) (u v : EuclideanSpace ℝ n) :
    ⟪u, Matrix.toEuclideanCLM (𝕜 := ℝ) A v⟫_ℝ = ⟪Matrix.toEuclideanCLM (𝕜 := ℝ) A u, v⟫_ℝ := by
  rw [Matrix.inner_toEuclideanCLM, real_inner_comm, Matrix.inner_toEuclideanCLM, dotProduct_comm,
    Matrix.dotProduct_mulVec]
  conv_rhs => rw [← hA.eq]; simp [Matrix.vecMul_transpose]

private lemma sumEquivProd_symm_single_inl {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (j : p) :
    EuclideanSpace.sumEquivProd.symm (EuclideanSpace.single j (1 : ℝ), (0 : EuclideanSpace ℝ q)) =
      EuclideanSpace.single (Sum.inl j) 1 := by
  ext x; rcases x with j' | k' <;> simp [EuclideanSpace.single, PiLp.single_apply]

private lemma sumEquivProd_symm_single_inr {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (k : q) :
    EuclideanSpace.sumEquivProd.symm ((0 : EuclideanSpace ℝ p), EuclideanSpace.single k (1 : ℝ)) =
      EuclideanSpace.single (Sum.inr k) 1 := by
  ext x; rcases x with j' | k' <;> simp [EuclideanSpace.single, PiLp.single_apply]

private lemma inner_sumEquivProd_symm_inr_inl {p q : Type*} [Fintype p] [Fintype q]
    (u : EuclideanSpace ℝ p) (v : EuclideanSpace ℝ q) :
    ⟪EuclideanSpace.sumEquivProd.symm ((0 : EuclideanSpace ℝ p), v),
      EuclideanSpace.sumEquivProd.symm (u, (0 : EuclideanSpace ℝ q))⟫_ℝ = 0 := by
  simp [EuclideanSpace.sumEquivProd]

private lemma quadLogLik_contDiffAt {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] (A : Matrix (p ⊕ q) (p ⊕ q) ℝ) (y θ : EuclideanSpace ℝ (p ⊕ q)) :
    ContDiffAt ℝ 2 (fun θ' ↦ quadLogLik A (EuclideanSpace.sumEquivProd θ').1
      (EuclideanSpace.sumEquivProd θ').2 y) θ := by
  have hfn : (fun θ' ↦ quadLogLik A (EuclideanSpace.sumEquivProd θ').1
      (EuclideanSpace.sumEquivProd θ').2 y) =
      fun θ' ↦ -(1 / 2 : ℝ) * ⟪y - θ', Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ')⟫_ℝ := by
    ext θ'; dsimp only [quadLogLik]; rw [ContinuousLinearEquiv.symm_apply_apply]
  have hu : ContDiff ℝ 2 (fun θ' : EuclideanSpace ℝ (p ⊕ q) ↦ y - θ') :=
    contDiff_const.sub contDiff_id
  rw [hfn]; exact (contDiff_const.mul (hu.inner ℝ
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) A).contDiff.comp hu))).contDiffAt

private lemma quadLogLik_hasFDerivAt {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    (y θ : EuclideanSpace ℝ (p ⊕ q)) :
    HasFDerivAt (fun θ' ↦ quadLogLik A (EuclideanSpace.sumEquivProd θ').1
        (EuclideanSpace.sumEquivProd θ').2 y)
      (innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ))) θ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hu : HasFDerivAt (fun θ' : EuclideanSpace ℝ (p ⊕ q) ↦ y - θ')
      (-ContinuousLinearMap.id ℝ _) θ :=
    ((hasFDerivAt_const y θ).fun_sub (hasFDerivAt_id (𝕜 := ℝ) θ)).congr_fderiv (by ext v; simp)
  have hTu : HasFDerivAt (fun θ' ↦ T (y - θ')) (-T) θ :=
    ((T.hasFDerivAt (x := y - θ)).comp θ hu).congr_fderiv (by ext v; simp)
  have hfn : (fun θ' ↦ -(1 / 2 : ℝ) * ⟪y - θ', T (y - θ')⟫_ℝ) = fun θ' ↦
      quadLogLik A (EuclideanSpace.sumEquivProd θ').1 (EuclideanSpace.sumEquivProd θ').2 y := by
    ext θ'; dsimp only [quadLogLik, T]; rw [ContinuousLinearEquiv.symm_apply_apply]
  refine (hfn ▸ (hu.inner ℝ hTu).const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_; ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, neg_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    Pi.smul_apply, smul_eq_mul, innerSL_apply_apply, inner_neg_right, inner_neg_left]
  rw [inner_toEuclideanCLM_symm hA (y - θ) v, real_inner_comm v (T (y - θ))]; ring

private lemma quadLogLik_sndFDeriv {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    (y θ : EuclideanSpace ℝ (p ⊕ q)) :
    fderiv ℝ (fderiv ℝ (fun θ' ↦ quadLogLik A (EuclideanSpace.sumEquivProd θ').1
        (EuclideanSpace.sumEquivProd θ').2 y)) θ =
      -((innerSL ℝ).comp (Matrix.toEuclideanCLM (𝕜 := ℝ) A)) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  rw [show fderiv ℝ (fun θ' ↦ quadLogLik A (EuclideanSpace.sumEquivProd θ').1
      (EuclideanSpace.sumEquivProd θ').2 y) = fun θ' ↦ innerSL ℝ (T (y - θ')) from
    funext fun θ' ↦ (quadLogLik_hasFDerivAt hA y θ').fderiv]
  have hu : HasFDerivAt (fun θ' : EuclideanSpace ℝ (p ⊕ q) ↦ y - θ')
      (-ContinuousLinearMap.id ℝ _) θ :=
    ((hasFDerivAt_const y θ).fun_sub (hasFDerivAt_id (𝕜 := ℝ) θ)).congr_fderiv (by ext v; simp)
  have hlin : HasFDerivAt (fun θ' ↦ T (y - θ')) (-T) θ :=
    ((T.hasFDerivAt (x := y - θ)).comp θ hu).congr_fderiv (by ext v; simp)
  exact (((innerSL ℝ (E := EuclideanSpace ℝ (p ⊕ q))).hasFDerivAt (x := T (y - θ))).comp θ
    hlin).fderiv.trans (by
      ext u v
      change ⟪-T u, v⟫_ℝ = -⟪T u, v⟫_ℝ
      exact inner_neg_left (T u) v)

private lemma quadLogLik_fderiv_psi {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : EuclideanSpace ℝ (p ⊕ q)) :
    fderiv ℝ (fun ψ' ↦ quadLogLik A ψ' lam y) ψ =
      (innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A
        (y - EuclideanSpace.sumEquivProd.symm (ψ, lam)))).comp
        (EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inl ℝ _ _)) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)
  have haff : HasFDerivAt (fun ψ' ↦ e.symm (ψ', lam))
      (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)) ψ :=
    (e.symm.toContinuousLinearMap.hasFDerivAt (x := (ψ, lam))).comp ψ
      ((hasFDerivAt_id ψ).prodMk (hasFDerivAt_const lam ψ))
  rw [show (fun ψ' ↦ quadLogLik A ψ' lam y) =
      (fun θ' ↦ quadLogLik A (e θ').1 (e θ').2 y) ∘ fun ψ' ↦ e.symm (ψ', lam) from
    funext fun ψ' ↦ by simp [e]]
  exact ((quadLogLik_hasFDerivAt hA y _).comp ψ haff).fderiv

private lemma quadLogLik_fderiv_lam {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) (y : EuclideanSpace ℝ (p ⊕ q)) :
    fderiv ℝ (fun lam' ↦ quadLogLik A ψ lam' y) lam =
      (innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A
        (y - EuclideanSpace.sumEquivProd.symm (ψ, lam)))).comp
        (EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap.comp
          (ContinuousLinearMap.inr ℝ _ _)) := by
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)
  have haff : HasFDerivAt (fun lam' ↦ e.symm (ψ, lam'))
      (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)) lam :=
    (e.symm.toContinuousLinearMap.hasFDerivAt (x := (ψ, lam))).comp lam
      ((hasFDerivAt_const ψ lam).prodMk (hasFDerivAt_id lam))
  rw [show (fun lam' ↦ quadLogLik A ψ lam' y) =
      (fun θ' ↦ quadLogLik A (e θ').1 (e θ').2 y) ∘ fun lam' ↦ e.symm (ψ, lam') from
    funext fun lam' ↦ by simp [e]]
  exact ((quadLogLik_hasFDerivAt hA y _).comp lam haff).fderiv

private lemma quadLogLik_scores_and_info {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    {μ_y : EuclideanSpace ℝ (p ⊕ q)} (μ : Measure (EuclideanSpace ℝ (p ⊕ q)))
    (hprob : IsProbabilityMeasure μ) (hy_int : Integrable (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ y) μ)
    (hy_mean : ∫ y, y ∂μ = μ_y) :
    (∀ ψ lam, expectedScorePsi μ (quadLogLik A) ψ lam =
        (innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A
          (μ_y - EuclideanSpace.sumEquivProd.symm (ψ, lam)))).comp
          ((EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap).comp
            (ContinuousLinearMap.inl ℝ _ _))) ∧
      (∀ ψ lam, expectedScoreLambda μ (quadLogLik A) ψ lam =
        (innerSL ℝ (Matrix.toEuclideanCLM (𝕜 := ℝ) A
          (μ_y - EuclideanSpace.sumEquivProd.symm (ψ, lam)))).comp
          ((EuclideanSpace.sumEquivProd.symm.toContinuousLinearMap).comp
            (ContinuousLinearMap.inr ℝ _ _))) ∧
      (∀ ψ lam, fisherInfoMatrix μ (quadLogLik A) ψ lam = A) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)
  let inlCLM := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
  let inrCLM := e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
  have hsub_int (θ : EuclideanSpace ℝ (p ⊕ q)) : Integrable (fun y ↦ y - θ) μ :=
    hy_int.sub (integrable_const θ)
  have hI_mean (θ : EuclideanSpace ℝ (p ⊕ q)) : ∫ y, T (y - θ) ∂μ = T (μ_y - θ) := by
    rw [T.integral_comp_comm (hsub_int θ),
      integral_sub hy_int (integrable_const θ), hy_mean, integral_const]; simp
  have hscore_psi (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
      expectedScorePsi μ (quadLogLik A) ψ lam =
        (innerSL ℝ (T (μ_y - e.symm (ψ, lam)))).comp inlCLM := by
    rw [expectedScorePsi_def]; simp_rw [quadLogLik_fderiv_psi hA]
    let M := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ p) _ ℝ).flip inlCLM).comp (innerSL ℝ)
    change ∫ y, M (T (y - e.symm (ψ, lam))) ∂μ = M (T (μ_y - e.symm (ψ, lam)))
    rw [M.integral_comp_comm (T.integrable_comp (hsub_int _)), hI_mean]
  have hscore_lam (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
      expectedScoreLambda μ (quadLogLik A) ψ lam =
        (innerSL ℝ (T (μ_y - e.symm (ψ, lam)))).comp inrCLM := by
    rw [expectedScoreLambda_def]; simp_rw [quadLogLik_fderiv_lam hA]
    let M := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ q) _ ℝ).flip inrCLM).comp (innerSL ℝ)
    change ∫ y, M (T (y - e.symm (ψ, lam))) ∂μ = M (T (μ_y - e.symm (ψ, lam)))
    rw [M.integral_comp_comm (T.integrable_comp (hsub_int _)), hI_mean]
  refine ⟨hscore_psi, hscore_lam, fun ψ lam ↦ ?_⟩
  have hC2 : ∀ᵐ y ∂μ, ContDiffAt ℝ 2 (fun θ' ↦ quadLogLik A (e θ').1 (e θ').2 y)
      (e.symm (ψ, lam)) := Eventually.of_forall fun y ↦ quadLogLik_contDiffAt A y _
  have hy_pl := integrable_crossDeriv_of_contDiffAt hC2 fun _ _ ↦ by
    simp_rw [quadLogLik_sndFDeriv hA]; exact integrable_const _
  ext a b; rw [fisherInfoMatrix_apply_of_contDiffAt hC2 hy_pl a b]
  simp_rw [quadLogLik_sndFDeriv hA]; rw [integral_const]
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, neg_apply,
    ContinuousLinearMap.comp_apply, innerSL_apply_apply, neg_neg]
  change ⟪T (EuclideanSpace.single b 1), EuclideanSpace.single a 1⟫_ℝ = A a b
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  simp [EuclideanSpace.single, PiLp.single_apply, Matrix.mulVec, dotProduct]

private lemma integrable_quadForm_gaussian {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] (A : Matrix (p ⊕ q) (p ⊕ q) ℝ)
    (μ_y θ : EuclideanSpace ℝ (p ⊕ q)) (S : Matrix (p ⊕ q) (p ⊕ q) ℝ) :
    Integrable (fun y ↦ ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ)⟫_ℝ)
      (multivariateGaussian μ_y S) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  have hsq : Integrable (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ ‖T‖ * ‖y - θ‖ ^ 2)
      (multivariateGaussian μ_y S) :=
    (((IsGaussian.memLp_two_id.sub (memLp_const θ)).integrable_norm_rpow (by norm_num)
      (by norm_num)).congr (Eventually.of_forall fun y ↦ by norm_cast)).const_mul ‖T‖
  refine hsq.mono' ((continuous_id.sub continuous_const).inner
    (T.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
    (Eventually.of_forall fun y ↦ ?_)
  rw [Real.norm_eq_abs]
  exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (T.le_opNorm _)
    (norm_nonneg _)).trans_eq (by ring))

private lemma quadLogLik_expected_eq {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    {μ_y : EuclideanSpace ℝ (p ⊕ q)} (μ : Measure (EuclideanSpace ℝ (p ⊕ q)))
    (hprob : IsProbabilityMeasure μ) (hy_int : Integrable (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ y) μ)
    (hy_mean : ∫ y, y ∂μ = μ_y)
    (hquad_int : ∀ θ : EuclideanSpace ℝ (p ⊕ q),
      Integrable (fun y ↦ ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ)⟫_ℝ) μ)
    (x : EuclideanSpace ℝ p × EuclideanSpace ℝ q) :
    (∫ y, quadLogLik A x.1 x.2 y ∂μ) =
      -(1 / 2 : ℝ) * ⟪μ_y - EuclideanSpace.sumEquivProd.symm x,
        Matrix.toEuclideanCLM (𝕜 := ℝ) A (μ_y - EuclideanSpace.sumEquivProd.symm x)⟫_ℝ +
      -(1 / 2 : ℝ) * ∫ y, ⟪y - μ_y, Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - μ_y)⟫_ℝ ∂μ := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A; let θ := EuclideanSpace.sumEquivProd.symm x
  have hsplit (y : EuclideanSpace ℝ (p ⊕ q)) : ⟪y - θ, T (y - θ)⟫_ℝ = ⟪y - μ_y, T (y - μ_y)⟫_ℝ +
      2 * ⟪y - μ_y, T (μ_y - θ)⟫_ℝ + ⟪μ_y - θ, T (μ_y - θ)⟫_ℝ := by
    rw [show y - θ = (y - μ_y) + (μ_y - θ) by abel, map_add, inner_add_left, inner_add_right,
      inner_add_right, inner_toEuclideanCLM_symm hA (μ_y - θ) (y - μ_y),
      real_inner_comm (T (μ_y - θ)) (y - μ_y)]; ring
  change (∫ y, -(1 / 2 : ℝ) * ⟪y - θ, T (y - θ)⟫_ℝ ∂μ) = _
  rw [show (fun y ↦ -(1 / 2 : ℝ) * ⟪y - θ, T (y - θ)⟫_ℝ) = fun y ↦ -(1 / 2 : ℝ) *
      (⟪y - μ_y, T (y - μ_y)⟫_ℝ + 2 * ⟪y - μ_y, T (μ_y - θ)⟫_ℝ + ⟪μ_y - θ, T (μ_y - θ)⟫_ℝ) from
    funext fun y ↦ congrArg (-(1 / 2 : ℝ) * ·) (hsplit y), integral_const_mul]
  have hsub : Integrable (fun y ↦ y - μ_y) μ := hy_int.sub (integrable_const μ_y)
  have hi2 : Integrable (fun y ↦ 2 * ⟪y - μ_y, T (μ_y - θ)⟫_ℝ) μ :=
    (((innerSL ℝ (T (μ_y - θ))).integrable_comp hsub).congr (Eventually.of_forall fun y ↦ by
      simp only [innerSL_apply_apply]; exact real_inner_comm _ _)).const_mul 2
  have h2zero : ∫ y, 2 * ⟪y - μ_y, T (μ_y - θ)⟫_ℝ ∂μ = 0 := by
    rw [integral_const_mul, show (fun y ↦ ⟪y - μ_y, T (μ_y - θ)⟫_ℝ) =
        fun y ↦ innerSL ℝ (T (μ_y - θ)) (y - μ_y) from funext fun y ↦ by
          simp only [innerSL_apply_apply]; exact real_inner_comm _ _,
      (innerSL ℝ (T (μ_y - θ))).integral_comp_comm hsub,
      show ∫ y, (y - μ_y) ∂μ = 0 from by
        rw [integral_sub hy_int (integrable_const μ_y), hy_mean, integral_const]; simp]; simp
  erw [integral_add ((hquad_int μ_y).add hi2) (integrable_const _),
    integral_add (hquad_int μ_y) hi2, h2zero, integral_const]; simp [T, θ]; ring

private lemma quad_convex_gap {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℝ}
    (hA : A.IsSymm) {a b : ℝ} (hab : a + b = 1) (u₁ u₂ : EuclideanSpace ℝ n) :
    -(1 / 2 : ℝ) * ⟪a • u₁ + b • u₂, Matrix.toEuclideanCLM (𝕜 := ℝ) A (a • u₁ + b • u₂)⟫_ℝ -
        (a * (-(1 / 2 : ℝ) * ⟪u₁, Matrix.toEuclideanCLM (𝕜 := ℝ) A u₁⟫_ℝ) +
          b * (-(1 / 2 : ℝ) * ⟪u₂, Matrix.toEuclideanCLM (𝕜 := ℝ) A u₂⟫_ℝ)) =
      (1 / 2 : ℝ) * a * b * ⟪u₁ - u₂, Matrix.toEuclideanCLM (𝕜 := ℝ) A (u₁ - u₂)⟫_ℝ := by
  simp only [map_add, map_smul, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right, inner_toEuclideanCLM_symm hA]
  have ha' : a = 1 - b := eq_sub_of_add_eq hab; subst ha'; ring

private lemma quadLogLik_strictConcaveOn {p q : Type*} [Fintype p] [Fintype q] [DecidableEq p]
    [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm) (hA_pos : A.PosDef)
    {μ_y : EuclideanSpace ℝ (p ⊕ q)} (μ : Measure (EuclideanSpace ℝ (p ⊕ q)))
    (hprob : IsProbabilityMeasure μ) (hy_int : Integrable (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ y) μ)
    (hy_mean : ∫ y, y ∂μ = μ_y)
    (hquad_int : ∀ θ : EuclideanSpace ℝ (p ⊕ q),
      Integrable (fun y ↦ ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ)⟫_ℝ) μ) :
    StrictConcaveOn ℝ Set.univ
      (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ ∫ y, quadLogLik A x.1 x.2 y ∂μ) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)
  refine ⟨convex_univ, fun x₁ _ x₂ _ hx a b ha hb hab ↦ ?_⟩
  simp_rw [quadLogLik_expected_eq hA μ hprob hy_int hy_mean hquad_int, smul_eq_mul]
  let u₁ := μ_y - e.symm x₁; let u₂ := μ_y - e.symm x₂
  have huc : μ_y - e.symm (a • x₁ + b • x₂) = a • u₁ + b • u₂ := by
    rw [map_add, map_smul, map_smul, show μ_y - (a • e.symm x₁ + b • e.symm x₂) =
      (a + b) • μ_y - (a • e.symm x₁ + b • e.symm x₂) from by rw [hab, one_smul]]; module
  have hdiff : u₁ - u₂ ≠ 0 := fun h0 ↦ hx (e.symm.injective (sub_right_inj.mp (sub_eq_zero.mp h0)))
  have hpos_qf : 0 < ⟪u₁ - u₂, T (u₁ - u₂)⟫_ℝ := by
    rw [Matrix.inner_toEuclideanCLM]
    simpa using (Matrix.posDef_iff_dotProduct_mulVec.mp hA_pos).2 (x := u₁.ofLp - u₂.ofLp)
      fun h0 ↦ hdiff (WithLp.equiv 2 _ |>.injective (funext fun i ↦ congrFun h0 i))
  have hid := quad_convex_gap hA hab u₁ u₂
  have hpos : 0 < (1 / 2 : ℝ) * a * b * ⟪u₁ - u₂, T (u₁ - u₂)⟫_ℝ := by positivity
  set C0 := -(1 / 2 : ℝ) * ∫ y, ⟪y - μ_y, T (y - μ_y)⟫_ℝ ∂μ
  have hC : a * C0 + b * C0 = C0 := by rw [← add_mul, hab, one_mul]
  rw [huc]; change a * (-(1 / 2 : ℝ) * ⟪u₁, T u₁⟫_ℝ + C0) + b * (-(1 / 2 : ℝ) * ⟪u₂, T u₂⟫_ℝ + C0) <
    -(1 / 2 : ℝ) * ⟪a • u₁ + b • u₂, T (a • u₁ + b • u₂)⟫_ℝ + C0; linarith

private lemma quadLogLik_expected_hasFDerivAt {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {A : Matrix (p ⊕ q) (p ⊕ q) ℝ} (hA : A.IsSymm)
    {μ_y : EuclideanSpace ℝ (p ⊕ q)} (μ : Measure (EuclideanSpace ℝ (p ⊕ q)))
    (hprob : IsProbabilityMeasure μ) (hy_int : Integrable (fun y : EuclideanSpace ℝ (p ⊕ q) ↦ y) μ)
    (hy_mean : ∫ y, y ∂μ = μ_y)
    (hquad_int : ∀ θ : EuclideanSpace ℝ (p ⊕ q),
      Integrable (fun y ↦ ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) A (y - θ)⟫_ℝ) μ)
    (ψ : EuclideanSpace ℝ p) (lam : EuclideanSpace ℝ q) :
    HasFDerivAt (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ ∫ y, quadLogLik A x.1 x.2 y ∂μ)
      ((expectedScorePsi μ (quadLogLik A) ψ lam).coprod
        (expectedScoreLambda μ (quadLogLik A) ψ lam)) (ψ, lam) := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := p) (κ := q)
  let C := -(1 / 2 : ℝ) * ∫ y, ⟪y - μ_y, T (y - μ_y)⟫_ℝ ∂μ
  have hfn : (fun x : EuclideanSpace ℝ p × EuclideanSpace ℝ q ↦ ∫ y, quadLogLik A x.1 x.2 y ∂μ) =
      (fun θ' ↦ -(1 / 2 : ℝ) * ⟪μ_y - θ', T (μ_y - θ')⟫_ℝ + C) ∘ ⇑e.symm.toContinuousLinearMap :=
    funext fun x ↦ quadLogLik_expected_eq hA μ hprob hy_int hy_mean hquad_int x
  have hu : HasFDerivAt (fun θ' ↦ μ_y - θ') (-ContinuousLinearMap.id ℝ _) (e.symm (ψ, lam)) :=
    ((hasFDerivAt_const μ_y _).fun_sub (hasFDerivAt_id (𝕜 := ℝ) _)).congr_fderiv (by ext v; simp)
  have hTu : HasFDerivAt (fun θ' ↦ T (μ_y - θ')) (-T) (e.symm (ψ, lam)) :=
    ((T.hasFDerivAt (x := μ_y - e.symm (ψ, lam))).comp _ hu).congr_fderiv (by ext v; simp)
  rw [hfn]; refine (((hu.inner ℝ hTu).const_mul (-(1 / 2 : ℝ))).add_const C |>.comp (ψ, lam)
    (e.symm.toContinuousLinearMap.hasFDerivAt (x := (ψ, lam)))).congr_fderiv ?_
  obtain ⟨hscore_psi, hscore_lam, _⟩ := quadLogLik_scores_and_info hA μ hprob hy_int hy_mean
  rw [hscore_psi, hscore_lam]; apply ContinuousLinearMap.ext; rintro ⟨u, v⟩
  simp only [ContinuousLinearMap.comp_apply, FunLike.coe_smul, neg_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
    Pi.smul_apply, smul_eq_mul, ContinuousLinearMap.coprod_apply, innerSL_apply_apply,
    ContinuousLinearEquiv.coe_coe, inner_neg_right, inner_neg_left]
  have hsp : e.symm (u, v) = e.symm (u, 0) + e.symm (0, v) := by rw [← map_add]; simp
  dsimp only [T]; rw [hsp, map_add, inner_add_right, inner_add_left,
    inner_toEuclideanCLM_symm hA (μ_y - e.symm (ψ, lam)) (e.symm (u, 0)),
    inner_toEuclideanCLM_symm hA (μ_y - e.symm (ψ, lam)) (e.symm (0, v))]
  simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply, e]
  rw [real_inner_comm (EuclideanSpace.sumEquivProd.symm (u, 0)) _,
    real_inner_comm (EuclideanSpace.sumEquivProd.symm (0, v)) _]; ring

end QuadHelpers

/-! ### 1. General consistency and parameter-cut witness (`propConsistency`) -/

/-- Concrete `Fin 2 × Fin 2` isotropic Gaussian witness instantiating `propConsistency_part1`,
`propConsistency_part2_const_iff_orthog`, `propConsistency_part2_of_unbiased`,
`propConsistency_part2_of_orthog`, and `hasParameterCut_isGlobalMOrthogonal`. -/
theorem propConsistency_part1_and_part2_witness :
    let ψStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let lam₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
    let μ : Measure (EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :=
      multivariateGaussian (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀)) 1
    let ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → ℝ :=
      fun ψ lam y ↦ -(1 / 2 : ℝ) * ‖y - EuclideanSpace.sumEquivProd.symm (ψ, lam)‖ ^ 2
    HasParameterCut ℓ Set.univ Set.univ ∧
      IsGlobalMOrthogonal μ ℓ Set.univ Set.univ ∧
      IsLocalMOrthogonalPsi μ ℓ ψStar Set.univ ∧
      IsScoreLimit μ ℓ Set.univ Set.univ ψStar lam₀ ∧
      (∀ lam : EuclideanSpace ℝ (Fin 2),
        expectedScorePsi μ ℓ ψStar lam = expectedScorePsi μ ℓ ψStar lam₀) ∧
      (∀ lam : EuclideanSpace ℝ (Fin 2), expectedScorePsi μ ℓ ψStar lam = 0) ∧
      (∀ lam₀' : EuclideanSpace ℝ (Fin 2),
        expectedScorePsi μ ℓ ψStar lam₀' = 0 ↔
          ∀ lam : EuclideanSpace ℝ (Fin 2), expectedScorePsi μ ℓ ψStar lam = 0) ∧
      (∀ ψ₀ : EuclideanSpace ℝ (Fin 2),
        IsScoreLimit μ ℓ Set.univ Set.univ ψ₀ lam₀ → ψ₀ = ψStar) := by
  intro ψStar lam₀ μ ℓ
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Fin 2) (κ := Fin 2)
  let θ₀ := e.symm (ψStar, lam₀)
  let I₁ : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := 1
  have hℓ_eq : ℓ = quadLogLik I₁ := by
    ext ψ lam y
    simp only [ℓ, quadLogLik, I₁, toEuclideanCLM_one_apply, real_inner_self_eq_norm_sq]
  have _ : IsProbabilityMeasure μ := inferInstance
  have hy_int : Integrable (fun y : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ y) μ :=
    IsGaussian.integrable_id
  have hy_mean : ∫ y, y ∂μ = θ₀ := integral_id_multivariateGaussian
  obtain ⟨hscore_psi, hscore_lam, _⟩ :=
    quadLogLik_scores_and_info Matrix.isSymm_one μ inferInstance hy_int hy_mean
  have hscore_psi_any (lam : EuclideanSpace ℝ (Fin 2)) : expectedScorePsi μ ℓ ψStar lam = 0 := by
    rw [hℓ_eq, hscore_psi]
    ext u
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
      ContinuousLinearEquiv.coe_coe, innerSL_apply_apply, toEuclideanCLM_one_apply, zero_apply]
    rw [show θ₀ - e.symm (ψStar, lam) = e.symm (0, lam₀ - lam) by
      rw [← map_sub, Prod.mk_sub_mk, sub_self]]
    exact inner_sumEquivProd_symm_inr_inl u (lam₀ - lam)
  have hscore_lam0 : expectedScoreLambda μ ℓ ψStar lam₀ = 0 := by
    rw [hℓ_eq, hscore_lam]; ext v; simp [θ₀, e]
  have hlim_star : IsScoreLimit μ ℓ Set.univ Set.univ ψStar lam₀ :=
    (isScoreLimit_iff _ _ _ _ _ _).mpr ⟨Set.mem_univ _, Set.mem_univ _,
      hscore_psi_any lam₀, hscore_lam0⟩
  have hcut : HasParameterCut ℓ Set.univ Set.univ := by
    rw [hasParameterCut_iff]
    intro ψ _ lam _ y
    have hconst_lam :
        (fun lam' : EuclideanSpace ℝ (Fin 2) ↦ fderiv ℝ (fun ψ' ↦ ℓ ψ' lam' y) ψ) =
        fun _ ↦ (innerSL ℝ (y - e.symm (ψ, 0))).comp
          (e.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)) := by
      funext lam'
      rw [hℓ_eq, quadLogLik_fderiv_psi Matrix.isSymm_one]
      ext u
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
        ContinuousLinearEquiv.coe_coe, innerSL_apply_apply, toEuclideanCLM_one_apply]
      have hsplit : y - e.symm (ψ, lam') = (y - e.symm (ψ, 0)) - e.symm (0, lam') := by
        ext a; rcases a with j | k <;> simp [e]
      rw [hsplit, inner_sub_left, inner_sumEquivProd_symm_inr_inl u lam', sub_zero]
    rw [hconst_lam, fderiv_const_apply]
  have horth_global : IsGlobalMOrthogonal μ ℓ Set.univ Set.univ :=
    hasParameterCut_isGlobalMOrthogonal hcut
  have horth_loc : IsLocalMOrthogonalPsi μ ℓ ψStar Set.univ :=
    (isLocalMOrthogonalPsi_iff _ _ _ _).mpr fun lam hlam ↦
      (isGlobalMOrthogonal_iff _ _ _ _).mp horth_global ψStar (Set.mem_univ _) lam hlam
  have hderiv_cross : ∀ lam ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
      HasFDerivAt (fun lam' ↦ expectedScorePsi μ ℓ ψStar lam')
        (expectedCrossDeriv μ ℓ ψStar lam) lam := by
    intro lam hlam
    have h0 : expectedCrossDeriv μ ℓ ψStar lam = 0 :=
      (isMOrthogonalAt_iff _ _ _ _).mp ((isLocalMOrthogonalPsi_iff _ _ _ _).mp horth_loc lam hlam)
    rw [h0, show (fun lam' ↦ expectedScorePsi μ ℓ ψStar lam') = fun _ ↦ 0 from
      funext hscore_psi_any]
    exact hasFDerivAt_const 0 lam
  have hpart2_const : ∀ lam : EuclideanSpace ℝ (Fin 2),
      expectedScorePsi μ ℓ ψStar lam = expectedScorePsi μ ℓ ψStar lam₀ := fun lam ↦
    (propConsistency_part2_const_iff_orthog isOpen_univ convex_univ (Set.mem_univ lam₀)
      hderiv_cross).mpr horth_loc lam (Set.mem_univ _)
  have hpart2_unbiased : ∀ lam : EuclideanSpace ℝ (Fin 2),
      expectedScorePsi μ ℓ ψStar lam = 0 := fun lam ↦
    (propConsistency_part2_of_unbiased isOpen_univ convex_univ (Set.mem_univ lam₀)
      hderiv_cross (hscore_psi_any lam₀)).mpr horth_loc lam (Set.mem_univ _)
  have hpart2_orthog : ∀ lam₀' : EuclideanSpace ℝ (Fin 2),
      expectedScorePsi μ ℓ ψStar lam₀' = 0 ↔
        ∀ lam : EuclideanSpace ℝ (Fin 2), expectedScorePsi μ ℓ ψStar lam = 0 := fun lam₀' ↦ by
    simpa using propConsistency_part2_of_orthog isOpen_univ convex_univ
      (Set.mem_univ lam₀') hderiv_cross horth_loc
  have hstrict : StrictConcaveOn ℝ
      ((Set.univ : Set (EuclideanSpace ℝ (Fin 2))) ×ˢ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))))
      (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ ∫ y, ℓ p.1 p.2 y ∂μ) := by
    rw [Set.univ_prod_univ, hℓ_eq]
    exact quadLogLik_strictConcaveOn Matrix.isSymm_one matrix_posDef_one μ inferInstance hy_int
      hy_mean (fun θ ↦ integrable_quadForm_gaussian I₁ θ₀ θ 1)
  have hderiv_psi (ψ : EuclideanSpace ℝ (Fin 2)) :
      HasFDerivAt (fun ψ' ↦ ∫ y, ℓ ψ' lam₀ y ∂μ) (expectedScorePsi μ ℓ ψ lam₀) ψ := by
    have hcomp := (quadLogLik_expected_hasFDerivAt Matrix.isSymm_one μ inferInstance hy_int
      hy_mean (fun θ ↦ integrable_quadForm_gaussian I₁ θ₀ θ 1) ψ lam₀).comp ψ
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 2))
        (F := EuclideanSpace ℝ (Fin 2)) ψ lam₀)
    rwa [ContinuousLinearMap.coprod_comp_inl, ← hℓ_eq] at hcomp
  refine ⟨hcut, horth_global, horth_loc, hlim_star, hpart2_const, hpart2_unbiased,
    hpart2_orthog, fun ψ₀ hlim₀ ↦ ?_⟩
  exact (propConsistency_part1 hstrict hlim₀ (Set.mem_univ ψStar)
    (hderiv_psi ψ₀) (hderiv_psi ψStar)).mpr (hscore_psi_any lam₀)

/-! ### 2. Sufficient-statistic orthogonality witness (`propOrthog`, `corollOrthog`) -/

private noncomputable abbrev ex2B :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))

private abbrev ex2S : Unit → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0

private noncomputable abbrev ex2Mu : Measure (EuclideanSpace ℝ (Fin 2)) :=
  multivariateGaussian (WithLp.toLp 2 ![1, 0]) 1

private noncomputable abbrev ex2Nu :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → Measure (EuclideanSpace ℝ (Fin 2)) :=
  fun ψ lam ↦ multivariateGaussian (WithLp.toLp 2 ![1, 1 + ‖ψ‖ ^ 2 + ‖lam‖ ^ 2]) 1

private noncomputable abbrev ex2LogLik :
    EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
  fun ψ lam y ↦ -(1 / 2 : ℝ) * ‖ψ‖ ^ 2 - (1 / 2 : ℝ) * ‖lam‖ ^ 2 + (y 0 - 1) * (ψ 0 * lam 0)

private lemma ex2_haff (ψ lam y : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ ex2LogLik ψ' lam' y) ψ) lam =
      (-ex2B) + ∑ j : Unit, ex2S j y • (fun _ : Unit ↦ ex2B) j := by
  let e0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hfd_psi (lam' : EuclideanSpace ℝ (Fin 2)) :
      fderiv ℝ (fun ψ' ↦ ex2LogLik ψ' lam' y) ψ = -innerSL ℝ ψ + ((y 0 - 1) * lam' 0) • e0 := by
    have h1 : HasFDerivAt (fun ψ' : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * ‖ψ'‖ ^ 2)
        (-innerSL ℝ ψ) ψ := by
      have hid := hasFDerivAt_id (𝕜 := ℝ) ψ
      refine ((by ext ψ'; simp only [real_inner_self_eq_norm_sq] :
          (fun ψ' : EuclideanSpace ℝ (Fin 2) ↦ -(1 / 2 : ℝ) * ⟪ψ', ψ'⟫_ℝ) =
          fun ψ' ↦ -(1 / 2 : ℝ) * ‖ψ'‖ ^ 2) ▸
        (hid.inner ℝ hid).const_mul (-(1 / 2 : ℝ))).congr_fderiv (by
        ext v
        simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, neg_apply, id_eq,
          ContinuousLinearMap.id_apply, fderivInnerCLM_apply, ContinuousLinearMap.prod_apply,
          Pi.smul_apply, smul_eq_mul, innerSL_apply_apply]
        rw [real_inner_comm v ψ]; ring)
    have h2 : HasFDerivAt (fun ψ' : EuclideanSpace ℝ (Fin 2) ↦ (y 0 - 1) * (ψ' 0 * lam' 0))
        (((y 0 - 1) * lam' 0) • e0) ψ :=
      ((e0.hasFDerivAt (x := ψ).const_mul ((y 0 - 1) * lam' 0)).congr_of_eventuallyEq
        (Eventually.of_forall fun ψ' ↦ by
          change (y 0 - 1) * (ψ' 0 * lam' 0) = (y 0 - 1) * lam' 0 * ψ' 0; ring)).congr_fderiv
        (by ext v; rfl)
    exact ((h1.sub_const _).add h2).fderiv
  simp_rw [hfd_psi]
  have heq_fn : (fun lam' : EuclideanSpace ℝ (Fin 2) ↦ -innerSL ℝ ψ + ((y 0 - 1) * lam' 0) • e0) =
      fun lam' ↦ -innerSL ℝ ψ + ((y 0 - 1) • ex2B) lam' := by
    ext lam' v
    change -(innerSL ℝ ψ) v + (y 0 - 1) * lam' 0 * v 0 =
      -(innerSL ℝ ψ) v + (y 0 - 1) * (lam' 0 * v 0)
    ring
  rw [heq_fn, ((((y 0 - 1) • ex2B).hasFDerivAt (x := lam)).const_add (-innerSL ℝ ψ)).fderiv]
  ext v u
  simp only [Finset.univ_unique, Finset.sum_singleton, add_apply, neg_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  change (y 0 - 1) * (v 0 * u 0) = -(v 0 * u 0) + y 0 * (v 0 * u 0)
  ring

private lemma ex2_hEmu : ∫ y, ex2S () y ∂ex2Mu = 1 := by
  change ∫ y : EuclideanSpace ℝ (Fin 2), y 0 ∂ex2Mu = 1
  rw [TauCeti.Probability.integral_eval_multivariateGaussian]; rfl

private lemma ex2_hEnu (ψ lam : EuclideanSpace ℝ (Fin 2)) : ∫ y, ex2S () y ∂(ex2Nu ψ lam) = 1 := by
  change ∫ y : EuclideanSpace ℝ (Fin 2), y 0 ∂(ex2Nu ψ lam) = 1
  rw [TauCeti.Probability.integral_eval_multivariateGaussian]; rfl

private lemma ex2_hassumed (ψ lam : EuclideanSpace ℝ (Fin 2)) :
    assumedCrossDeriv ex2Nu ex2LogLik ψ lam = 0 := by
  have _ : IsProbabilityMeasure (ex2Nu ψ lam) := inferInstance
  have hSν : Integrable (ex2S ()) (ex2Nu ψ lam) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp IsGaussian.integrable_id
  rw [assumedCrossDeriv_def, expectedCrossDeriv_def]; simp_rw [ex2_haff ψ lam]
  simp_rw [Finset.univ_unique, Finset.sum_singleton]
  rw [integral_add (integrable_const (-ex2B)) (hSν.smul_const ex2B), integral_const,
    Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, integral_smul_const]
  change -ex2B + (∫ y, ex2S () y ∂(ex2Nu ψ lam)) • ex2B = 0
  rw [ex2_hEnu ψ lam, one_smul]; exact neg_add_cancel ex2B

/-- Concrete `Fin 2 × Fin 2` misspecified Gaussian witness instantiating `propOrthog`,
`corollOrthog_global`, `corollOrthog_localPsi`, and `corollOrthog_localLambda` with nonzero
`c₀`, nonzero `C ()`, non-constant statistic `S ()`, and `ν ψ lam ≠ μ`. -/
theorem propOrthog_and_corollOrthog_witness :
    let B : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).smulRight
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))
    let c₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) := -B
    let C : Unit → (EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) :=
      fun _ ↦ B
    let S : Unit → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ y ↦ y 0
    let μ : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian (WithLp.toLp 2 ![1, 0]) 1
    let ν : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        Measure (EuclideanSpace ℝ (Fin 2)) :=
      fun ψ lam ↦ multivariateGaussian (WithLp.toLp 2 ![1, 1 + ‖ψ‖ ^ 2 + ‖lam‖ ^ 2]) 1
    let ℓ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun ψ lam y ↦ -(1 / 2 : ℝ) * ‖ψ‖ ^ 2 - (1 / 2 : ℝ) * ‖lam‖ ^ 2 +
        (y 0 - 1) * (ψ 0 * lam 0)
    (∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2), S () y₁ ≠ S () y₂) ∧
      (∀ ψ lam : EuclideanSpace ℝ (Fin 2), ν ψ lam ≠ μ) ∧
      (∀ ψ lam : EuclideanSpace ℝ (Fin 2), ∫ y, S () y ∂μ = ∫ y, S () y ∂(ν ψ lam)) ∧
      (∀ ψ lam : EuclideanSpace ℝ (Fin 2), assumedCrossDeriv ν ℓ ψ lam = 0) ∧
      (∀ ψ lam : EuclideanSpace ℝ (Fin 2),
        expectedCrossDeriv μ ℓ ψ lam = assumedCrossDeriv ν ℓ ψ lam) ∧
      (∀ ψ : EuclideanSpace ℝ (Fin 2), IsLocalMOrthogonalPsi μ ℓ ψ Set.univ) ∧
      (∀ lam : EuclideanSpace ℝ (Fin 2), IsLocalMOrthogonalLambda μ ℓ Set.univ lam) ∧
      IsGlobalMOrthogonal μ ℓ Set.univ Set.univ ∧ c₀ ≠ 0 ∧ C () ≠ 0 := by
  intro B c₀ C S μ ν ℓ
  have hB_ne : ex2B ≠ 0 := fun h0 ↦ by
    have hv := DFunLike.congr_fun (DFunLike.congr_fun h0 (EuclideanSpace.single 0 1))
      (EuclideanSpace.single 0 1)
    change ((EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1) 0) *
      ((EuclideanSpace.single (𝕜 := ℝ) (0 : Fin 2) 1) 0) = 0 at hv
    simp [EuclideanSpace.single] at hv
  have hc₀_ne : c₀ ≠ 0 := fun h ↦ hB_ne (neg_eq_zero.mp h)
  have hS_nonconst : ∃ y₁ y₂ : EuclideanSpace ℝ (Fin 2), S () y₁ ≠ S () y₂ :=
    ⟨0, EuclideanSpace.single 0 1, by simp [S, EuclideanSpace.single]⟩
  have hprob_ν : ∀ ψ lam : EuclideanSpace ℝ (Fin 2), IsProbabilityMeasure (ex2Nu ψ lam) :=
    fun _ _ ↦ inferInstance
  have hSμ : ∀ j : Unit, Integrable (ex2S j) ex2Mu := fun _ ↦
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp IsGaussian.integrable_id
  have hSν : ∀ ψ lam : EuclideanSpace ℝ (Fin 2), ∀ j : Unit, Integrable (ex2S j) (ex2Nu ψ lam) :=
    fun _ _ _ ↦ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).integrable_comp IsGaussian.integrable_id
  have heq : ∀ ψ lam : EuclideanSpace ℝ (Fin 2), ∀ j : Unit,
      ∫ y, ex2S j y ∂ex2Mu = ∫ y, ex2S j y ∂(ex2Nu ψ lam) := fun ψ lam ⟨⟩ ↦
    ex2_hEmu.trans (ex2_hEnu ψ lam).symm
  have hν_ne : ∀ ψ lam : EuclideanSpace ℝ (Fin 2), ν ψ lam ≠ μ := fun ψ lam h ↦ by
    have h1 : ∫ y, y 1 ∂(ν ψ lam) = ∫ y, y 1 ∂μ := by rw [h]
    change ∫ y, y 1 ∂(ex2Nu ψ lam) = ∫ y, y 1 ∂ex2Mu at h1
    rw [TauCeti.Probability.integral_eval_multivariateGaussian,
      TauCeti.Probability.integral_eval_multivariateGaussian] at h1
    change 1 + ‖ψ‖ ^ 2 + ‖lam‖ ^ 2 = 0 at h1
    linarith [sq_nonneg ‖ψ‖, sq_nonneg ‖lam‖]
  have hprop : ∀ ψ lam : EuclideanSpace ℝ (Fin 2),
      expectedCrossDeriv μ ℓ ψ lam = assumedCrossDeriv ν ℓ ψ lam := fun ψ lam ↦
    have _ := hprob_ν ψ lam
    propOrthog ex2LogLik ψ lam (-ex2B) (fun _ ↦ ex2B) ex2S (ex2_haff ψ lam) hSμ (hSν ψ lam)
      (heq ψ lam)
  have hloc_psi : ∀ ψ : EuclideanSpace ℝ (Fin 2), IsLocalMOrthogonalPsi μ ℓ ψ Set.univ := fun ψ ↦
    corollOrthog_localPsi ex2LogLik ψ Set.univ (fun lam _ ↦ hprob_ν ψ lam) (fun _ ↦ -ex2B)
      (fun _ _ ↦ ex2B) (fun _ ↦ ex2S) (fun lam _ y ↦ ex2_haff ψ lam y) (fun _ _ j ↦ hSμ j)
      (fun lam _ j ↦ hSν ψ lam j) (fun lam _ j ↦ heq ψ lam j) (fun lam _ ↦ ex2_hassumed ψ lam)
  have hloc_lam : ∀ lam : EuclideanSpace ℝ (Fin 2), IsLocalMOrthogonalLambda μ ℓ Set.univ lam :=
    fun lam ↦ corollOrthog_localLambda ex2LogLik Set.univ lam (fun ψ _ ↦ hprob_ν ψ lam)
      (fun _ ↦ -ex2B) (fun _ _ ↦ ex2B) (fun _ ↦ ex2S) (fun ψ _ y ↦ ex2_haff ψ lam y)
      (fun _ _ j ↦ hSμ j) (fun ψ _ j ↦ hSν ψ lam j) (fun ψ _ j ↦ heq ψ lam j)
      (fun ψ _ ↦ ex2_hassumed ψ lam)
  have hglob : IsGlobalMOrthogonal μ ℓ Set.univ Set.univ :=
    corollOrthog_global ex2LogLik Set.univ Set.univ (fun ψ _ lam _ ↦ hprob_ν ψ lam)
      (fun _ _ ↦ -ex2B) (fun _ _ _ ↦ ex2B) (fun _ _ ↦ ex2S) (fun ψ _ lam _ y ↦ ex2_haff ψ lam y)
      (fun _ _ _ _ j ↦ hSμ j) (fun ψ _ lam _ j ↦ hSν ψ lam j) (fun ψ _ lam _ j ↦ heq ψ lam j)
      (fun ψ _ lam _ ↦ ex2_hassumed ψ lam)
  exact ⟨hS_nonconst, hν_ne, fun ψ lam ↦ heq ψ lam (), ex2_hassumed, hprop, hloc_psi, hloc_lam,
    hglob, hc₀_ne, hB_ne⟩

/-! ### 3. Cox–Reid interest-respecting orthogonalization PDE witness -/

private noncomputable def crIpp : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 4
private noncomputable def crIpl : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ ↦ ![1, 2]
private noncomputable def crIll : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of !![2, 0; 0, 3]
private noncomputable def crIMat : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ :=
  blockInfo crIpp crIpl crIplᵀ crIll

private lemma crIll_eq : crIll = Matrix.of ![![(2 : ℝ), 0], ![0, 3]] := rfl

private lemma crIMat_isSymm : crIMat.IsSymm := by
  ext a b; rcases a with ⟨⟩ | i <;> rcases b with ⟨⟩ | j
  · simp [crIMat, blockInfo_def]
  · fin_cases j <;> simp [crIMat, blockInfo_def]
  · fin_cases i <;> simp [crIMat, blockInfo_def]
  · fin_cases i <;> fin_cases j <;> simp [crIMat, blockInfo_def, crIll_eq]

private lemma crIll_mul_inv : crIll * (Matrix.of !![1 / 2, 0; 0, 1 / 3]) = 1 := by
  rw [crIll_eq, show (Matrix.of !![1 / 2, 0; 0, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ) =
    Matrix.of ![![1 / 2, 0], ![0, 1 / 3]] from rfl]
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]

private lemma crIll_isUnit : IsUnit crIll :=
  ⟨⟨crIll, Matrix.of !![1 / 2, 0; 0, 1 / 3], crIll_mul_inv, by
    rw [crIll_eq, show (Matrix.of !![1 / 2, 0; 0, 1 / 3] : Matrix (Fin 2) (Fin 2) ℝ) =
      Matrix.of ![![1 / 2, 0], ![0, 1 / 3]] from rfl]
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply]⟩, rfl⟩

/-- Concrete `p = Unit, q = Fin 2` witness with nonzero off-diagonal
`i_pl = Matrix.of fun _ ↦ ![1, 2]`, `i_ll = Matrix.of !![2, 0; 0, 3]`, and nontrivial affine
interest-respecting reparametrization instantiating both `coxReid_orthogonalization_iff` and
`coxReid_orthogonalization_scalar_psi`. -/
theorem coxReid_orthogonalization_witness :
    let ψ₀ : EuclideanSpace ℝ Unit := WithLp.toLp 2 (fun _ ↦ (1 : ℝ))
    let lam₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, -1]
    let i_pp : Matrix Unit Unit ℝ := Matrix.of fun _ _ ↦ 4
    let i_pl : Matrix Unit (Fin 2) ℝ := Matrix.of fun _ ↦ ![1, 2]
    let i_ll : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of !![2, 0; 0, 3]
    let I_phi : Matrix (Unit ⊕ Fin 2) (Unit ⊕ Fin 2) ℝ := blockInfo i_pp i_pl i_plᵀ i_ll
    let φ_nuis : EuclideanSpace ℝ Unit → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun ψ lam ↦ lam - (ψ () - 1) • WithLp.toLp 2 ![1 / 2, 2 / 3]
    let ν : Measure (EuclideanSpace ℝ (Unit ⊕ Fin 2)) :=
      multivariateGaussian (EuclideanSpace.sumEquivProd.symm (ψ₀, φ_nuis ψ₀ lam₀)) 1
    let ℓ_phi : EuclideanSpace ℝ Unit → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Unit ⊕ Fin 2) → ℝ :=
      fun ψ η y ↦
        let θ := EuclideanSpace.sumEquivProd.symm (ψ, η);
        -(1 / 2 : ℝ) * ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) I_phi (y - θ)⟫_ℝ
    IsUnit (reparamNuisJac φ_nuis ψ₀ lam₀) ∧
      IsMOrthogonalAt ν (reparamLogLik ℓ_phi φ_nuis) ψ₀ lam₀ ∧
      reparamNuisDerivPsi φ_nuis ψ₀ lam₀ = -(i_ll⁻¹ * i_plᵀ) ∧
      (fun a ↦ reparamNuisDerivPsi φ_nuis ψ₀ lam₀ a ()) =
        -(i_ll⁻¹ *ᵥ fun b ↦ fisherInfoPsiLam ν ℓ_phi ψ₀ (φ_nuis ψ₀ lam₀) () b) ∧
      fisherInfoPsiLam ν ℓ_phi ψ₀ (φ_nuis ψ₀ lam₀) ≠ 0 := by
  intro ψ₀ lam₀ i_pp i_pl i_ll I_phi φ_nuis ν ℓ_phi
  let e := EuclideanSpace.sumEquivProd (𝕜 := ℝ) (ι := Unit) (κ := Fin 2)
  let η₀ := φ_nuis ψ₀ lam₀
  let θ₀ := e.symm (ψ₀, η₀)
  let v₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 2 / 3]
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) crIMat
  let inlCLM := e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ Unit) (EuclideanSpace ℝ (Fin 2)))
  let inrCLM := e.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ Unit) (EuclideanSpace ℝ (Fin 2)))
  have hℓ_eq : ℓ_phi = quadLogLik crIMat := rfl
  have _ : IsProbabilityMeasure ν := inferInstance
  have hy_int : Integrable (fun y : EuclideanSpace ℝ (Unit ⊕ Fin 2) ↦ y) ν :=
    IsGaussian.integrable_id
  obtain ⟨_, hscore_lam, hinfo⟩ :=
    quadLogLik_scores_and_info crIMat_isSymm ν inferInstance hy_int
      integral_id_multivariateGaussian
  have hscore_eta : expectedScoreLambda ν ℓ_phi ψ₀ (φ_nuis ψ₀ lam₀) = 0 := by
    rw [hℓ_eq, hscore_lam]; ext v; simp
  have hφ_c2 : ContDiffAt ℝ 2 (fun θ : EuclideanSpace ℝ (Unit ⊕ Fin 2) ↦
      φ_nuis (e θ).1 (e θ).2) (e.symm (ψ₀, lam₀)) := by
    have h1 : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Unit ⊕ Fin 2) ↦ (e θ).2) :=
      ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ Unit) (EuclideanSpace ℝ (Fin 2))).comp
        e.toContinuousLinearMap).contDiff
    have h2 : ContDiff ℝ 2 (fun θ : EuclideanSpace ℝ (Unit ⊕ Fin 2) ↦ (e θ).1 () - 1) :=
      ((coordCLM ()).comp ((ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ Unit)
        (EuclideanSpace ℝ (Fin 2))).comp e.toContinuousLinearMap)).contDiff.sub contDiff_const
    exact (h1.sub (h2.smul contDiff_const)).contDiffAt
  have hℓ_c2 : ∀ᵐ y ∂ν, ContDiffAt ℝ 2 (fun θ : EuclideanSpace ℝ (Unit ⊕ Fin 2) ↦
      ℓ_phi (e θ).1 (e θ).2 y) (e.symm (ψ₀, φ_nuis ψ₀ lam₀)) :=
    Eventually.of_forall fun y ↦ quadLogLik_contDiffAt crIMat y _
  have hy_eta : Integrable (fun y ↦ fderiv ℝ (fun η' ↦ ℓ_phi ψ₀ η' y) (φ_nuis ψ₀ lam₀)) ν := by
    rw [hℓ_eq]; simp_rw [quadLogLik_fderiv_lam crIMat_isSymm]
    let M := ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) _ ℝ).flip inrCLM).comp
      ((innerSL ℝ).comp T)
    change Integrable (fun y ↦ M (y - θ₀)) ν
    exact M.integrable_comp (hy_int.sub (integrable_const θ₀))
  have hy_pl := by
    let L_pl : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ Unit →L[ℝ] ℝ) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ Unit) _ ℝ).flip inlCLM).comp
        ((innerSL ℝ).comp (T.comp inrCLM))
    have hfd_y (y : EuclideanSpace ℝ (Unit ⊕ Fin 2)) :
        fderiv ℝ (fun η' ↦ fderiv ℝ (fun ψ' ↦ ℓ_phi ψ' η' y) ψ₀) (φ_nuis ψ₀ lam₀) = -L_pl := by
      have heq_fn : (fun η' ↦ fderiv ℝ (fun ψ' ↦ ℓ_phi ψ' η' y) ψ₀) =
          fun η' ↦ (innerSL ℝ (T (y - e.symm (ψ₀, 0)))).comp inlCLM + (-L_pl) η' := by
        ext η' u
        rw [hℓ_eq, quadLogLik_fderiv_psi crIMat_isSymm]
        simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply,
          ContinuousLinearMap.inr_apply, ContinuousLinearEquiv.coe_coe, innerSL_apply_apply,
          neg_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
          L_pl, inlCLM, inrCLM, T, e]
        rw [show y - EuclideanSpace.sumEquivProd.symm (ψ₀, η') =
            (y - EuclideanSpace.sumEquivProd.symm (ψ₀, 0)) -
              EuclideanSpace.sumEquivProd.symm (0, η') by
          rw [sub_sub]; congr 1; rw [← map_add, Prod.mk_add_mk, add_zero, zero_add],
          map_sub, inner_sub_left]
        ring
      rw [heq_fn]
      exact (((-L_pl).hasFDerivAt (x := φ_nuis ψ₀ lam₀)).const_add _).fderiv
    exact integrable_clm_of_eq_const ν (-L_pl) hfd_y
  have hy_ll := by
    let L_ll : EuclideanSpace ℝ (Fin 2) →L[ℝ] (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) :=
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin 2)) _ ℝ).flip inrCLM).comp
        ((innerSL ℝ).comp (T.comp inrCLM))
    have hfd_y (y : EuclideanSpace ℝ (Unit ⊕ Fin 2)) :
        fderiv ℝ (fun η' ↦ fderiv ℝ (fun η'' ↦ ℓ_phi ψ₀ η'' y) η') (φ_nuis ψ₀ lam₀) = -L_ll := by
      have heq_fn : (fun η' ↦ fderiv ℝ (fun η'' ↦ ℓ_phi ψ₀ η'' y) η') =
          fun η' ↦ (innerSL ℝ (T (y - e.symm (ψ₀, 0)))).comp inrCLM + (-L_ll) η' := by
        ext η' u
        rw [hℓ_eq, quadLogLik_fderiv_lam crIMat_isSymm]
        simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
          ContinuousLinearEquiv.coe_coe, innerSL_apply_apply, neg_apply,
          ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
          L_ll, inrCLM, T, e]
        rw [show y - EuclideanSpace.sumEquivProd.symm (ψ₀, η') =
            (y - EuclideanSpace.sumEquivProd.symm (ψ₀, 0)) -
              EuclideanSpace.sumEquivProd.symm (0, η') by
          rw [sub_sub]; congr 1; rw [← map_add, Prod.mk_add_mk, add_zero, zero_add],
          map_sub, inner_sub_left]
        ring
      rw [heq_fn]
      exact (((-L_ll).hasFDerivAt (x := φ_nuis ψ₀ lam₀)).const_add _).fderiv
    exact integrable_clm_of_eq_const ν (-L_ll) hfd_y
  have hJ : IsUnit (reparamNuisJac φ_nuis ψ₀ lam₀) := by
    have hfd_lam : HasFDerivAt (fun lam' : EuclideanSpace ℝ (Fin 2) ↦ φ_nuis ψ₀ lam')
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) lam₀ :=
      (hasFDerivAt_id (𝕜 := ℝ) lam₀).sub_const _
    have hjac1 : reparamNuisJac φ_nuis ψ₀ lam₀ = 1 := by
      ext a k
      rw [reparamNuisJac_apply, hfd_lam.fderiv, ContinuousLinearMap.id_apply]
      fin_cases a <;> fin_cases k <;> simp [EuclideanSpace.single]
    rw [hjac1]; exact isUnit_one
  have hi_eq : fisherInfoMatrix ν ℓ_phi ψ₀ (φ_nuis ψ₀ lam₀) = crIMat := by
    rw [hℓ_eq]; exact hinfo ψ₀ (φ_nuis ψ₀ lam₀)
  have hi_ll_eq : fisherInfoLamLam ν ℓ_phi ψ₀ (φ_nuis ψ₀ lam₀) = i_ll := by
    simpa [fisherInfoMatrix_def, crIMat, crIll, i_ll] using congrArg Matrix.toBlocks₂₂ hi_eq
  have hi_pl_eq : fisherInfoPsiLam ν ℓ_phi ψ₀ (φ_nuis ψ₀ lam₀) = i_pl := by
    simpa [fisherInfoMatrix_def, crIMat, crIpl, i_pl] using congrArg Matrix.toBlocks₁₂ hi_eq
  have hll : IsUnit (fisherInfoLamLam ν ℓ_phi ψ₀ (φ_nuis ψ₀ lam₀)) := hi_ll_eq ▸ crIll_isUnit
  have hdφ_entry (a : Fin 2) : reparamNuisDerivPsi φ_nuis ψ₀ lam₀ a () = -v₀ a := by
    have hfd_psi : HasFDerivAt (fun ψ' : EuclideanSpace ℝ Unit ↦ φ_nuis ψ' lam₀)
        (-((coordCLM ()).smulRight v₀)) ψ₀ := by
      have hsub := (hasFDerivAt_const lam₀ ψ₀).sub
        (((coordCLM ()).hasFDerivAt.sub_const 1).smul_const v₀)
      exact hsub.congr_fderiv (by ext u; simp [coordCLM_apply])
    rw [reparamNuisDerivPsi_apply, hfd_psi.fderiv]; simp [coordCLM_apply, EuclideanSpace.single]
  have hscalar : (fun a ↦ reparamNuisDerivPsi φ_nuis ψ₀ lam₀ a ()) =
      -(i_ll⁻¹ *ᵥ fun b ↦ fisherInfoPsiLam ν ℓ_phi ψ₀ (φ_nuis ψ₀ lam₀) () b) := by
    have hinv : i_ll⁻¹ = Matrix.of ![![1 / 2, 0], ![0, 1 / 3]] :=
      Matrix.inv_eq_right_inv crIll_mul_inv
    ext a; rw [hdφ_entry, hi_pl_eq]
    simp only [Pi.neg_apply, Matrix.mulVec, dotProduct, hinv, i_pl, v₀, Matrix.of_apply]
    fin_cases a <;> norm_num [Fin.sum_univ_two]
  have hcr_scalar := coxReid_orthogonalization_scalar_psi ℓ_phi φ_nuis ψ₀ lam₀
    hφ_c2 hℓ_c2 hy_eta hy_pl hy_ll hscore_eta hJ hll
  have horth : IsMOrthogonalAt ν (reparamLogLik ℓ_phi φ_nuis) ψ₀ lam₀ := by
    dsimp only at hcr_scalar; rw [hi_ll_eq] at hcr_scalar; exact hcr_scalar.mpr hscalar
  have hcr_iff := coxReid_orthogonalization_iff ℓ_phi φ_nuis ψ₀ lam₀
    hφ_c2 hℓ_c2 hy_eta hy_pl hy_ll hscore_eta hJ hll
  have hdφ_mat : reparamNuisDerivPsi φ_nuis ψ₀ lam₀ = -(i_ll⁻¹ * i_plᵀ) := by
    have h3 := hcr_iff.2.2; rw [hi_ll_eq, hi_pl_eq] at h3; exact h3.mp horth
  have hpl_ne : fisherInfoPsiLam ν ℓ_phi ψ₀ (φ_nuis ψ₀ lam₀) ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun (hi_pl_eq.symm.trans h0) ()) 0; norm_num [i_pl,
      Matrix.of_apply] at h00
  exact ⟨hJ, horth, hdφ_mat, hscalar, hpl_ne⟩

/-! ### 4. Second-nuisance Cox–Wong consistency witness (`propCoxWong_second_nuisance`) -/

private noncomputable def cw3Ipp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 4]]
private noncomputable def cw3Ipl : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
private noncomputable def cw3IplMat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ :=
  blockInfo cw3Ipp cw3Ipl cw3Iplᵀ cw3Ipp
private noncomputable def cw3Inn : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 3]]
private noncomputable def cw3IMat :
    Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ℝ :=
  blockInfo cw3IplMat 0 0 cw3Inn

private lemma cw3IplMat_isSymm : cw3IplMat.IsSymm := by
  ext a b; rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
    simp [cw3IplMat, blockInfo_def, cw3Ipp, cw3Ipl]

private lemma cw3IplMat_posDef : cw3IplMat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨cw3IplMat_isSymm, fun x hx ↦ ?_⟩
  have hq : star x ⬝ᵥ cw3IplMat.mulVec x =
      (x (Sum.inl 0) + x (Sum.inl 1)) ^ 2 + (x (Sum.inl 0) + x (Sum.inr 0)) ^ 2 +
      (x (Sum.inl 0) + x (Sum.inr 1)) ^ 2 + (x (Sum.inr 0) + x (Sum.inr 1)) ^ 2 +
      (x (Sum.inl 1) + x (Sum.inr 1)) ^ 2 + x (Sum.inl 0) ^ 2 + 2 * x (Sum.inl 1) ^ 2 +
      2 * x (Sum.inr 0) ^ 2 + x (Sum.inr 1) ^ 2 := by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Fin.sum_univ_two, cw3IplMat,
      blockInfo_def, cw3Ipp, cw3Ipl]; ring
  rw [hq]
  have hpos : 0 < x (Sum.inl 0) ^ 2 + 2 * x (Sum.inl 1) ^ 2 + 2 * x (Sum.inr 0) ^ 2 +
      x (Sum.inr 1) ^ 2 := by
    by_contra hle; push Not at hle
    have s0 := sq_nonneg (x (Sum.inl 0)); have s1 := sq_nonneg (x (Sum.inl 1))
    have s2 := sq_nonneg (x (Sum.inr 0)); have s3 := sq_nonneg (x (Sum.inr 1))
    exact hx (funext fun a ↦ by
      rcases a with i | i
      · fin_cases i <;> [change x (Sum.inl 0) = 0; change x (Sum.inl 1) = 0] <;>
          exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (by positivity))
      · fin_cases i <;> [change x (Sum.inr 0) = 0; change x (Sum.inr 1) = 0] <;>
          exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (by positivity)))
  linarith [sq_nonneg (x (Sum.inl 0) + x (Sum.inl 1)), sq_nonneg (x (Sum.inl 0) + x (Sum.inr 0)),
    sq_nonneg (x (Sum.inl 0) + x (Sum.inr 1)), sq_nonneg (x (Sum.inr 0) + x (Sum.inr 1)),
    sq_nonneg (x (Sum.inl 1) + x (Sum.inr 1))]

private lemma cw3Inn_isSymm : cw3Inn.IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [cw3Inn, Matrix.of_apply]

private lemma cw3Inn_posDef : cw3Inn.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨cw3Inn_isSymm, fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ cw3Inn.mulVec x = 2 * x 0 ^ 2 + 3 * x 1 ^ 2 by
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, cw3Inn, Matrix.of_apply]; ring]
  by_contra hle; push Not at hle
  have s0 := sq_nonneg (x 0); have s1 := sq_nonneg (x 1)
  exact hx (funext fun i ↦ by
    fin_cases i <;> [change x 0 = 0; change x 1 = 0] <;>
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (by positivity)))

private lemma cw3IMat_isSymm : cw3IMat.IsSymm := by
  rw [cw3IMat, blockInfo_def, Matrix.IsSymm, Matrix.fromBlocks_transpose,
    cw3IplMat_isSymm.eq, cw3Inn_isSymm.eq]
  simp only [Matrix.transpose_zero]

private lemma cw3IMat_posDef : cw3IMat.PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]; refine ⟨cw3IMat_isSymm, fun x hx ↦ ?_⟩
  rw [show star x ⬝ᵥ cw3IMat.mulVec x = star (x ∘ Sum.inl) ⬝ᵥ cw3IplMat.mulVec (x ∘ Sum.inl) +
      star (x ∘ Sum.inr) ⬝ᵥ cw3Inn.mulVec (x ∘ Sum.inr) by
    simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, cw3IMat, blockInfo_def]]
  have h1 := (Matrix.posDef_iff_dotProduct_mulVec.mp cw3IplMat_posDef).2 (x := x ∘ Sum.inl)
  have h2 := (Matrix.posDef_iff_dotProduct_mulVec.mp cw3Inn_posDef).2 (x := x ∘ Sum.inr)
  by_cases hL : x ∘ Sum.inl = 0
  · have hR : x ∘ Sum.inr ≠ 0 := fun hR ↦ hx (funext fun a ↦ by
      rcases a with b | c <;> [exact congrFun hL b; exact congrFun hR c])
    rw [show star (x ∘ Sum.inl) ⬝ᵥ cw3IplMat.mulVec (x ∘ Sum.inl) = 0 by
      simp [hL, Matrix.mulVec_zero], zero_add]; exact h2 hR
  · by_cases hR : x ∘ Sum.inr = 0
    · rw [show star (x ∘ Sum.inr) ⬝ᵥ cw3Inn.mulVec (x ∘ Sum.inr) = 0 by
        simp [hR, Matrix.mulVec_zero], add_zero]; exact h1 hL
    · exact add_pos (h1 hL) (h2 hR)

private lemma quadForm_comp_hasFDerivAt {E₁ E : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (hT : ∀ u v, ⟪u, T v⟫_ℝ = ⟪T u, v⟫_ℝ)
    (y c₀ : E) (A : E₁ →L[ℝ] E) (x₀ : E₁) :
    HasFDerivAt (fun x : E₁ ↦ -(1 / 2 : ℝ) * ⟪y - (c₀ + A x), T (y - (c₀ + A x))⟫_ℝ)
      ((innerSL ℝ (T (y - (c₀ + A x₀)))).comp A) x₀ := by
  have hu : HasFDerivAt (fun x : E₁ ↦ y - (c₀ + A x)) (-A) x₀ :=
    ((hasFDerivAt_const y x₀).fun_sub (A.hasFDerivAt.const_add c₀)).congr_fderiv (by ext v; simp)
  have hTu : HasFDerivAt (fun x : E₁ ↦ T (y - (c₀ + A x))) (-T.comp A) x₀ :=
    ((T.hasFDerivAt (x := y - (c₀ + A x₀))).comp x₀ hu).congr_fderiv (by ext v; simp)
  refine ((hu.inner ℝ hTu).const_mul (-(1 / 2 : ℝ))).congr_fderiv ?_; ext v
  simp only [FunLike.coe_smul, ContinuousLinearMap.comp_apply, neg_apply, fderivInnerCLM_apply,
    ContinuousLinearMap.prod_apply, Pi.smul_apply, smul_eq_mul, innerSL_apply_apply,
    inner_neg_right, inner_neg_left]
  rw [hT (y - (c₀ + A x₀)) (A v), real_inner_comm (A v) (T (y - (c₀ + A x₀)))]; ring

private lemma innerSL_comp_affine_hasFDerivAt {E₁ E₂ E : Type*} [NormedAddCommGroup E₁]
    [NormedSpace ℝ E₁] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (T : E →L[ℝ] E) (y c₀ : E) (A : E₁ →L[ℝ] E) (B : E₂ →L[ℝ] E) (x₀ : E₁) :
    HasFDerivAt (fun x : E₁ ↦ (innerSL ℝ (T (y - (c₀ + A x)))).comp B)
      (-((ContinuousLinearMap.compL ℝ E₂ E ℝ).flip B).comp ((innerSL ℝ).comp (T.comp A))) x₀ := by
  have heq : (fun x : E₁ ↦ (innerSL ℝ (T (y - (c₀ + A x)))).comp B) =
      fun x ↦ (innerSL ℝ (T (y - c₀))).comp B +
        (-(((ContinuousLinearMap.compL ℝ E₂ E ℝ).flip B).comp ((innerSL ℝ).comp (T.comp A))))
          x := by
    ext x v
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      neg_apply, ContinuousLinearMap.compL_apply,
      ContinuousLinearMap.flip_apply, innerSL_apply_apply]
    rw [show y - (c₀ + A x) = (y - c₀) - A x by abel, map_sub, inner_sub_left]; ring
  rw [heq]
  exact (((-(((ContinuousLinearMap.compL ℝ E₂ E ℝ).flip B).comp
    ((innerSL ℝ).comp (T.comp A)))).hasFDerivAt (x := x₀)).const_add _)

private abbrev cw3R2 := EuclideanSpace ℝ (Fin 2)
private abbrev cw3R4 := EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)
private abbrev cw3R6 := EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) ⊕ Fin 2)

private noncomputable def cw3PsiStar : cw3R2 := WithLp.toLp 2 ![1, -1]
private noncomputable def cw3Lam0 : cw3R2 := WithLp.toLp 2 ![1, 2]
private noncomputable def cw3Nu0 : cw3R2 := WithLp.toLp 2 ![-1, 3]
private noncomputable def cw3Theta0 : cw3R6 :=
  EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd.symm (cw3PsiStar, cw3Lam0), cw3Nu0)
private noncomputable abbrev cw3Mu : Measure cw3R6 := multivariateGaussian cw3Theta0 1
private noncomputable def cw3LogLik (ψ lam nu : cw3R2) (y : cw3R6) : ℝ :=
  let θ := EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd.symm (ψ, lam), nu);
  -(1 / 2 : ℝ) * ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) cw3IMat (y - θ)⟫_ℝ

private noncomputable abbrev cw3E₁ : cw3R4 ≃L[ℝ] cw3R2 × cw3R2 := EuclideanSpace.sumEquivProd
private noncomputable abbrev cw3E₂ : cw3R6 ≃L[ℝ] cw3R4 × cw3R2 := EuclideanSpace.sumEquivProd
private noncomputable def cw3Inl₂ : cw3R4 →L[ℝ] cw3R6 :=
  cw3E₂.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _)
private noncomputable def cw3In₁ : cw3R2 →L[ℝ] cw3R6 :=
  cw3Inl₂.comp (cw3E₁.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inl ℝ _ _))
private noncomputable def cw3In₂ : cw3R2 →L[ℝ] cw3R6 :=
  cw3Inl₂.comp (cw3E₁.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _))
private noncomputable def cw3In₃ : cw3R2 →L[ℝ] cw3R6 :=
  cw3E₂.symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ _ _)
private noncomputable abbrev cw3T : cw3R6 →L[ℝ] cw3R6 := Matrix.toEuclideanCLM (𝕜 := ℝ) cw3IMat
private noncomputable abbrev cw3Tpl : cw3R4 →L[ℝ] cw3R4 := Matrix.toEuclideanCLM (𝕜 := ℝ) cw3IplMat

private lemma cw3T_symm (u v : cw3R6) : ⟪u, cw3T v⟫_ℝ = ⟪cw3T u, v⟫_ℝ :=
  inner_toEuclideanCLM_symm cw3IMat_isSymm u v

private lemma cw3_theta_eq (ψ lam nu : cw3R2) :
    cw3E₂.symm (cw3E₁.symm (ψ, lam), nu) = cw3In₁ ψ + cw3In₂ lam + cw3In₃ nu := by
  ext a; rcases a with (j | k) | m <;>
    simp [cw3In₁, cw3In₂, cw3In₃, cw3Inl₂, cw3E₁, cw3E₂, EuclideanSpace.sumEquivProd]

private lemma cw3_theta_pl_eq (pl : cw3R4) (nu : cw3R2) :
    cw3E₂.symm (pl, nu) = cw3Inl₂ pl + cw3In₃ nu := by
  ext a; rcases a with (j | k) | m <;>
    simp [cw3Inl₂, cw3In₃, cw3E₂, EuclideanSpace.sumEquivProd]

private lemma cw3_theta0_eq : cw3Theta0 = cw3In₁ cw3PsiStar + cw3In₂ cw3Lam0 + cw3In₃ cw3Nu0 :=
  cw3_theta_eq cw3PsiStar cw3Lam0 cw3Nu0

private lemma cw3_inner_inr_inl (pl : cw3R4) (nu : cw3R2) :
    ⟪cw3T (cw3In₃ nu), cw3Inl₂ pl⟫_ℝ = 0 := by
  rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, cw3IMat, blockInfo_def, cw3Inl₂,
    cw3In₃, cw3E₂, EuclideanSpace.sumEquivProd]

private lemma cw3_inner_inl_inl (pl₁ pl₂ : cw3R4) :
    ⟪cw3T (cw3Inl₂ pl₁), cw3Inl₂ pl₂⟫_ℝ = ⟪cw3Tpl pl₁, pl₂⟫_ℝ := by
  conv_lhs => rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  conv_rhs => rw [real_inner_comm, Matrix.inner_toEuclideanCLM]
  simp [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, cw3IMat, blockInfo_def, cw3Inl₂,
    cw3E₂, EuclideanSpace.sumEquivProd]

private lemma cw3_inner_in3_in1 (nu u : cw3R2) : ⟪cw3T (cw3In₃ nu), cw3In₁ u⟫_ℝ = 0 :=
  cw3_inner_inr_inl (cw3E₁.symm (u, 0)) nu

private lemma cw3_inner_in3_in2 (nu v : cw3R2) : ⟪cw3T (cw3In₃ nu), cw3In₂ v⟫_ℝ = 0 :=
  cw3_inner_inr_inl (cw3E₁.symm (0, v)) nu

private lemma cw3LogLik_pl_eq :
    (fun pl' nu' y ↦ cw3LogLik (cw3E₁ pl').1 (cw3E₁ pl').2 nu' y) = quadLogLik cw3IMat := by
  ext pl nu y; dsimp only [cw3LogLik, quadLogLik]; rw [cw3E₁.symm_apply_apply]

private lemma cw3_hy_int : Integrable (fun y : cw3R6 ↦ y) cw3Mu := IsGaussian.integrable_id
private lemma cw3_hy_mean : ∫ y, y ∂cw3Mu = cw3Theta0 := integral_id_multivariateGaussian

private lemma cw3_score_int {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (A : E₁ →L[ℝ] cw3R6) (c₀ : cw3R6) :
    ∫ y, (innerSL ℝ (cw3T (y - c₀))).comp A ∂cw3Mu =
      (innerSL ℝ (cw3T (cw3Theta0 - c₀))).comp A := by
  let M := ((ContinuousLinearMap.compL ℝ E₁ _ ℝ).flip A).comp (innerSL ℝ)
  have hsub : Integrable (fun y : cw3R6 ↦ y - c₀) cw3Mu := cw3_hy_int.sub (integrable_const c₀)
  change ∫ y, M (cw3T (y - c₀)) ∂cw3Mu = M (cw3T (cw3Theta0 - c₀))
  rw [M.integral_comp_comm (cw3T.integrable_comp hsub), cw3T.integral_comp_comm hsub,
    integral_sub cw3_hy_int (integrable_const c₀), cw3_hy_mean, integral_const]; simp

private lemma cw3_fd_psi (ψ lam nu : cw3R2) (y : cw3R6) :
    fderiv ℝ (fun ψ' ↦ cw3LogLik ψ' lam nu y) ψ =
      (innerSL ℝ (cw3T (y - (cw3In₁ ψ + cw3In₂ lam)))).comp cw3In₁ := by
  have hfn : (fun ψ' ↦ cw3LogLik ψ' lam nu y) = fun ψ' ↦ -(1 / 2 : ℝ) *
      ⟪y - ((cw3In₂ lam + cw3In₃ nu) + cw3In₁ ψ'),
        cw3T (y - ((cw3In₂ lam + cw3In₃ nu) + cw3In₁ ψ'))⟫_ℝ := by
    ext ψ'; dsimp only [cw3LogLik]
    rw [cw3_theta_eq, show cw3In₁ ψ' + cw3In₂ lam + cw3In₃ nu =
      (cw3In₂ lam + cw3In₃ nu) + cw3In₁ ψ' by abel]
  rw [hfn, (quadForm_comp_hasFDerivAt cw3T cw3T_symm y (cw3In₂ lam + cw3In₃ nu) cw3In₁ ψ).fderiv]
  ext u; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [show (cw3In₂ lam + cw3In₃ nu) + cw3In₁ ψ = (cw3In₁ ψ + cw3In₂ lam) + cw3In₃ nu by abel,
    show y - ((cw3In₁ ψ + cw3In₂ lam) + cw3In₃ nu) =
      (y - (cw3In₁ ψ + cw3In₂ lam)) - cw3In₃ nu by abel,
    map_sub, inner_sub_left, cw3_inner_in3_in1, sub_zero]

private lemma cw3_fd_lam (ψ lam nu : cw3R2) (y : cw3R6) :
    fderiv ℝ (fun lam' ↦ cw3LogLik ψ lam' nu y) lam =
      (innerSL ℝ (cw3T (y - (cw3In₁ ψ + cw3In₂ lam)))).comp cw3In₂ := by
  have hfn : (fun lam' ↦ cw3LogLik ψ lam' nu y) = fun lam' ↦ -(1 / 2 : ℝ) *
      ⟪y - ((cw3In₁ ψ + cw3In₃ nu) + cw3In₂ lam'),
        cw3T (y - ((cw3In₁ ψ + cw3In₃ nu) + cw3In₂ lam'))⟫_ℝ := by
    ext lam'; dsimp only [cw3LogLik]
    rw [cw3_theta_eq, show cw3In₁ ψ + cw3In₂ lam' + cw3In₃ nu =
      (cw3In₁ ψ + cw3In₃ nu) + cw3In₂ lam' by abel]
  rw [hfn, (quadForm_comp_hasFDerivAt cw3T cw3T_symm y (cw3In₁ ψ + cw3In₃ nu) cw3In₂ lam).fderiv]
  ext v; simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
  rw [show (cw3In₁ ψ + cw3In₃ nu) + cw3In₂ lam = (cw3In₁ ψ + cw3In₂ lam) + cw3In₃ nu by abel,
    show y - ((cw3In₁ ψ + cw3In₂ lam) + cw3In₃ nu) =
      (y - (cw3In₁ ψ + cw3In₂ lam)) - cw3In₃ nu by abel,
    map_sub, inner_sub_left, cw3_inner_in3_in2, sub_zero]

private lemma cw3_fd_nu (ψ lam nu : cw3R2) (y : cw3R6) :
    fderiv ℝ (fun nu' ↦ cw3LogLik ψ lam nu' y) nu =
      (innerSL ℝ (cw3T (y - (cw3In₁ ψ + cw3In₂ lam + cw3In₃ nu)))).comp cw3In₃ := by
  rw [show (fun nu' ↦ cw3LogLik ψ lam nu' y) = fun nu' ↦ -(1 / 2 : ℝ) *
      ⟪y - ((cw3In₁ ψ + cw3In₂ lam) + cw3In₃ nu'),
        cw3T (y - ((cw3In₁ ψ + cw3In₂ lam) + cw3In₃ nu'))⟫_ℝ from by
    ext nu'; dsimp only [cw3LogLik]; rw [cw3_theta_eq]]
  exact (quadForm_comp_hasFDerivAt cw3T cw3T_symm y (cw3In₁ ψ + cw3In₂ lam) cw3In₃ nu).fderiv

private lemma cw3_fd_pair (ψ lam nu : cw3R2) (y : cw3R6) :
    fderiv ℝ (fun p' : cw3R2 × cw3R2 ↦ cw3LogLik ψ p'.1 p'.2 y) (lam, nu) =
      (innerSL ℝ (cw3T (y - (cw3In₁ ψ + cw3In₂ lam + cw3In₃ nu)))).comp (cw3In₂.coprod cw3In₃) := by
  rw [show (fun p' : cw3R2 × cw3R2 ↦ cw3LogLik ψ p'.1 p'.2 y) = fun p' ↦ -(1 / 2 : ℝ) *
      ⟪y - (cw3In₁ ψ + (cw3In₂.coprod cw3In₃) p'),
        cw3T (y - (cw3In₁ ψ + (cw3In₂.coprod cw3In₃) p'))⟫_ℝ from by
    ext p'; dsimp only [cw3LogLik]; rw [cw3_theta_eq, add_assoc]; rfl,
    (quadForm_comp_hasFDerivAt cw3T cw3T_symm y (cw3In₁ ψ) (cw3In₂.coprod cw3In₃)
      (lam, nu)).fderiv]
  simp [add_assoc]

private lemma cw3_score_psi_pl (ψ lam nu : cw3R2) :
    expectedScorePsi cw3Mu (fun ψ' lam' y ↦ cw3LogLik ψ' lam' nu y) ψ lam =
      (innerSL ℝ (cw3T (cw3Theta0 - (cw3In₁ ψ + cw3In₂ lam)))).comp cw3In₁ := by
  rw [expectedScorePsi_def]; simp_rw [cw3_fd_psi]; exact cw3_score_int cw3In₁ _

private lemma cw3_score_lam_pl (ψ lam nu : cw3R2) :
    expectedScoreLambda cw3Mu (fun ψ' lam' y ↦ cw3LogLik ψ' lam' nu y) ψ lam =
      (innerSL ℝ (cw3T (cw3Theta0 - (cw3In₁ ψ + cw3In₂ lam)))).comp cw3In₂ := by
  rw [expectedScoreLambda_def]; simp_rw [cw3_fd_lam]; exact cw3_score_int cw3In₂ _

private lemma cw3_score_nu (ψ lam nu : cw3R2) :
    expectedScoreLambda cw3Mu (fun ψ' nu' y ↦ cw3LogLik ψ' lam nu' y) ψ nu =
      (innerSL ℝ (cw3T (cw3Theta0 - (cw3In₁ ψ + cw3In₂ lam + cw3In₃ nu)))).comp cw3In₃ := by
  rw [expectedScoreLambda_def]; simp_rw [cw3_fd_nu]; exact cw3_score_int cw3In₃ _

private lemma cw3_score_pair_psi (ψ lam nu : cw3R2) :
    expectedScorePsi cw3Mu (fun ψ' (p' : cw3R2 × cw3R2) y ↦ cw3LogLik ψ' p'.1 p'.2 y) ψ
        (lam, nu) = (innerSL ℝ (cw3T (cw3Theta0 - (cw3In₁ ψ + cw3In₂ lam)))).comp cw3In₁ := by
  rw [expectedScorePsi_def]; simp_rw [cw3_fd_psi]; exact cw3_score_int cw3In₁ _

private lemma cw3_score_pair_lam (ψ lam nu : cw3R2) :
    expectedScoreLambda cw3Mu (fun ψ' (p' : cw3R2 × cw3R2) y ↦ cw3LogLik ψ' p'.1 p'.2 y) ψ
        (lam, nu) = (innerSL ℝ (cw3T (cw3Theta0 - (cw3In₁ ψ + cw3In₂ lam + cw3In₃ nu)))).comp
      (cw3In₂.coprod cw3In₃) := by
  rw [expectedScoreLambda_def]; simp_rw [cw3_fd_pair]; exact cw3_score_int (cw3In₂.coprod cw3In₃) _

private lemma cw3_lim_star :
    IsScoreLimit cw3Mu (fun ψ (p' : cw3R2 × cw3R2) y ↦ cw3LogLik ψ p'.1 p'.2 y)
      Set.univ (Set.univ ×ˢ Set.univ) cw3PsiStar (cw3Lam0, cw3Nu0) := by
  rw [isScoreLimit_iff]
  refine ⟨Set.mem_univ _, ⟨Set.mem_univ _, Set.mem_univ _⟩, ?_, ?_⟩
  · rw [cw3_score_pair_psi, cw3_theta0_eq]; ext u
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply]
    rw [show (cw3In₁ cw3PsiStar + cw3In₂ cw3Lam0 + cw3In₃ cw3Nu0) -
      (cw3In₁ cw3PsiStar + cw3In₂ cw3Lam0) = cw3In₃ cw3Nu0 by abel]
    exact cw3_inner_in3_in1 cw3Nu0 u
  · rw [cw3_score_pair_lam, cw3_theta0_eq, sub_self, map_zero, map_zero,
      ContinuousLinearMap.zero_comp]

private lemma cw3_score_vec_pl (lam nu : cw3R2) :
    let v : cw3R4 := cw3E₁.symm (cw3PsiStar, cw3Lam0) - cw3E₁.symm (cw3PsiStar, lam)
    (∀ j : Fin 2, expectedScorePsi cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar lam
        (EuclideanSpace.single j 1) = (cw3Tpl v) (Sum.inl j)) ∧
    (∀ k : Fin 2, expectedScoreLambda cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar lam
        (EuclideanSpace.single k 1) = (cw3Tpl v) (Sum.inr k)) := by
  intro v
  have hθ_sub : cw3Theta0 - (cw3In₁ cw3PsiStar + cw3In₂ lam) = cw3Inl₂ v + cw3In₃ cw3Nu0 := by
    rw [cw3_theta0_eq]; ext a; rcases a with (j | k) | m <;>
      simp [v, cw3In₁, cw3In₂, cw3In₃, cw3Inl₂, cw3E₁, cw3E₂, EuclideanSpace.sumEquivProd]
  have heval (w : cw3R4) :
      ⟪cw3T (cw3Theta0 - (cw3In₁ cw3PsiStar + cw3In₂ lam)), cw3Inl₂ w⟫_ℝ = ⟪w, cw3Tpl v⟫_ℝ := by
    rw [hθ_sub, map_add, inner_add_left, cw3_inner_inr_inl, add_zero, cw3_inner_inl_inl,
      real_inner_comm]
  refine ⟨fun j ↦ ?_, fun k ↦ ?_⟩
  · rw [cw3_score_psi_pl]; change ⟪cw3T _, cw3In₁ (EuclideanSpace.single j 1)⟫_ℝ = _
    rw [show cw3In₁ (EuclideanSpace.single j 1) = cw3Inl₂ (EuclideanSpace.single (Sum.inl j) 1) by
      ext a; rcases a with (j' | k') | m' <;> simp [cw3In₁, cw3Inl₂, cw3E₁, cw3E₂,
        EuclideanSpace.sumEquivProd, EuclideanSpace.single, PiLp.single_apply], heval]
    simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]
  · rw [cw3_score_lam_pl]; change ⟪cw3T _, cw3In₂ (EuclideanSpace.single k 1)⟫_ℝ = _
    rw [show cw3In₂ (EuclideanSpace.single k 1) = cw3Inl₂ (EuclideanSpace.single (Sum.inr k) 1) by
      ext a; rcases a with (j' | k') | m' <;> simp [cw3In₂, cw3Inl₂, cw3E₁, cw3E₂,
        EuclideanSpace.sumEquivProd, EuclideanSpace.single, PiLp.single_apply], heval]
    simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.single_apply]

private lemma cw3_fderiv_psi_lam_eq (lam nu : cw3R2) (y : cw3R6) :
    fderiv ℝ (fun lam' ↦ fderiv ℝ (fun ψ' ↦ cw3LogLik ψ' lam' nu y) cw3PsiStar) lam =
      -((ContinuousLinearMap.compL ℝ cw3R2 _ ℝ).flip cw3In₁).comp
        ((innerSL ℝ).comp (cw3T.comp cw3In₂)) := by
  simp_rw [cw3_fd_psi]
  exact (innerSL_comp_affine_hasFDerivAt cw3T y (cw3In₁ cw3PsiStar) cw3In₂ cw3In₁ lam).fderiv

private lemma cw3_info_pl (lam nu : cw3R2) :
    fisherInfoMatrix cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar lam = cw3IplMat := by
  let L₂ : cw3R6 → cw3R4 → ℝ :=
    fun y θ ↦ -(1 / 2 : ℝ) * ⟪y - (cw3In₃ nu + cw3Inl₂ θ), cw3T (y - (cw3In₃ nu + cw3Inl₂ θ))⟫_ℝ
  have hL₂_eq (y : cw3R6) : (fun θ : cw3R4 ↦ cw3LogLik (cw3E₁ θ).1 (cw3E₁ θ).2 nu y) = L₂ y := by
    ext θ; dsimp only [cw3LogLik, L₂]; rw [cw3E₁.symm_apply_apply, cw3_theta_pl_eq, add_comm]
  have hC2_pl : ∀ᵐ y ∂cw3Mu, ContDiffAt ℝ 2 (fun θ : cw3R4 ↦
      cw3LogLik (cw3E₁ θ).1 (cw3E₁ θ).2 nu y) (cw3E₁.symm (cw3PsiStar, lam)) :=
    Eventually.of_forall fun y ↦ by
      rw [hL₂_eq]
      have hu : ContDiff ℝ 2 (fun θ : cw3R4 ↦ y - (cw3In₃ nu + cw3Inl₂ θ)) :=
        contDiff_const.sub (contDiff_const.add cw3Inl₂.contDiff)
      exact (contDiff_const.mul (hu.inner ℝ (cw3T.contDiff.comp hu))).contDiffAt
  have hL₂_snd (y : cw3R6) : fderiv ℝ (fderiv ℝ (L₂ y)) (cw3E₁.symm (cw3PsiStar, lam)) =
      -((ContinuousLinearMap.compL ℝ cw3R4 _ ℝ).flip cw3Inl₂).comp
        ((innerSL ℝ).comp (cw3T.comp cw3Inl₂)) := by
    rw [show fderiv ℝ (L₂ y) = fun θ ↦ (innerSL ℝ (cw3T (y - (cw3In₃ nu + cw3Inl₂ θ)))).comp
        cw3Inl₂ from funext fun θ ↦
      (quadForm_comp_hasFDerivAt cw3T cw3T_symm y (cw3In₃ nu) cw3Inl₂ θ).fderiv]
    exact (innerSL_comp_affine_hasFDerivAt cw3T y (cw3In₃ nu) cw3Inl₂ cw3Inl₂
      (cw3E₁.symm (cw3PsiStar, lam))).fderiv
  ext a b
  rw [fisherInfoMatrix_apply_of_contDiffAt hC2_pl
    (integrable_clm_of_eq_const cw3Mu _ (cw3_fderiv_psi_lam_eq lam nu)) a b]
  simp_rw [hL₂_eq, hL₂_snd]; rw [integral_const]
  simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, one_smul, neg_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    innerSL_apply_apply, neg_neg]
  rw [cw3_inner_inl_inl, real_inner_comm, Matrix.inner_toEuclideanCLM]
  simp [EuclideanSpace.single, PiLp.single_apply, Matrix.mulVec, dotProduct]

private lemma cw3_pl_ne (lam nu : cw3R2) :
    fisherInfoPsiLam cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar lam ≠ 0 := fun h0 ↦ by
  have hhi : fisherInfoPsiLam cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar lam =
      cw3Ipl := by
    simpa [fisherInfoMatrix_def, cw3IplMat] using congrArg Matrix.toBlocks₁₂ (cw3_info_pl lam nu)
  have h00 := congrFun (congrFun (hhi.symm.trans h0) 0) 0; norm_num [cw3Ipl] at h00

private lemma cw3_nonzero_scores (lam : cw3R2) (hne : lam ≠ cw3Lam0) (nu : cw3R2) :
    expectedScorePsi cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar lam ≠ 0 ∧
    expectedScoreLambda cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar lam ≠ 0 := by
  obtain ⟨hgpsi, hglam⟩ := cw3_score_vec_pl lam nu
  let v : cw3R4 := cw3E₁.symm (cw3PsiStar, cw3Lam0) - cw3E₁.symm (cw3PsiStar, lam)
  have hv_inl (j : Fin 2) : v (Sum.inl j) = 0 := by simp [v, cw3E₁, EuclideanSpace.sumEquivProd]
  have hv_inr (k : Fin 2) : v (Sum.inr k) = cw3Lam0 k - lam k := by
    simp [v, cw3E₁, EuclideanSpace.sumEquivProd]
  have hT_simp (a : Fin 2 ⊕ Fin 2) : (cw3Tpl v) a = cw3IplMat a (Sum.inr 0) * (cw3Lam0 0 - lam 0) +
      cw3IplMat a (Sum.inr 1) * (cw3Lam0 1 - lam 1) := by
    simp [cw3Tpl, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two, hv_inl, hv_inr]
  refine ⟨fun h0 ↦ hne ?_, fun h0 ↦ hne ?_⟩
  · have e0 := hgpsi 0; have e1 := hgpsi 1; rw [h0, zero_apply, hT_simp] at e0 e1
    simp [cw3IplMat, blockInfo_def, cw3Ipl] at e0 e1
    ext i; fin_cases i <;> [change lam 0 = cw3Lam0 0; change lam 1 = cw3Lam0 1] <;> linarith
  · have e0 := hglam 0; have e1 := hglam 1; rw [h0, zero_apply, hT_simp] at e0 e1
    simp [cw3IplMat, blockInfo_def, cw3Ipp] at e0 e1
    ext i; fin_cases i <;> [change lam 0 = cw3Lam0 0; change lam 1 = cw3Lam0 1] <;> linarith

private lemma cw3_cox (lam nu : cw3R2) :
    (fisherInfoMatrix cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar lam)⁻¹.toBlocks₁₁ *ᵥ
      (fun j ↦ expectedScorePsi cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar lam
        (EuclideanSpace.single j 1)) +
    (fisherInfoMatrix cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar lam)⁻¹.toBlocks₁₂ *ᵥ
      (fun k ↦ expectedScoreLambda cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar lam
        (EuclideanSpace.single k 1)) = 0 := by
  obtain ⟨hgpsi, hglam⟩ := cw3_score_vec_pl lam nu
  let v : cw3R4 := cw3E₁.symm (cw3PsiStar, cw3Lam0) - cw3E₁.symm (cw3PsiStar, lam)
  rw [cw3_info_pl lam nu, show (fun j ↦ expectedScorePsi cw3Mu (fun ψ lam' y ↦
      cw3LogLik ψ lam' nu y) cw3PsiStar lam (EuclideanSpace.single j 1)) =
      fun j ↦ (cw3Tpl v) (Sum.inl j) from funext hgpsi,
    show (fun k ↦ expectedScoreLambda cw3Mu (fun ψ lam' y ↦ cw3LogLik ψ lam' nu y)
      cw3PsiStar lam (EuclideanSpace.single k 1)) = fun k ↦ (cw3Tpl v) (Sum.inr k) from
    funext hglam]
  have hmul_eq : cw3IplMat⁻¹ *ᵥ ⇑(cw3Tpl v) = v := by
    change cw3IplMat⁻¹ *ᵥ (cw3IplMat *ᵥ v.ofLp) = v.ofLp; rw [Matrix.mulVec_mulVec]
    cases cw3IplMat_posDef.isUnit.nonempty_invertible
    rw [← Matrix.invOf_eq_nonsing_inv, invOf_mul_self, Matrix.one_mulVec]
  have hsplit : (cw3Tpl v).ofLp = Sum.elim (fun j ↦ (cw3Tpl v) (Sum.inl j))
      (fun k ↦ (cw3Tpl v) (Sum.inr k)) := funext fun a ↦ by rcases a with j | k <;> rfl
  ext j; have hj := congrFun hmul_eq (Sum.inl j)
  rw [show v (Sum.inl j) = 0 by simp [v, cw3E₁, EuclideanSpace.sumEquivProd]] at hj
  change _ = (0 : ℝ); rw [← hj]
  conv_rhs => rw [← Matrix.fromBlocks_toBlocks cw3IplMat⁻¹, hsplit, Matrix.fromBlocks_mulVec]
  simp only [Sum.elim_inl]; rfl

private lemma cw3_orth_psi_nu (lam : cw3R2) :
    IsLocalMOrthogonalPsi cw3Mu (fun ψ nu y ↦ cw3LogLik ψ lam nu y) cw3PsiStar Set.univ := by
  rw [isLocalMOrthogonalPsi_iff]; intro nu _; rw [isMOrthogonalAt_iff, expectedCrossDeriv_def]
  simp_rw [fun y ↦ show (fun nu' ↦ fderiv ℝ (fun ψ' ↦ cw3LogLik ψ' lam nu' y) cw3PsiStar) =
      fun _ ↦ (innerSL ℝ (cw3T (y - (cw3In₁ cw3PsiStar + cw3In₂ lam)))).comp cw3In₁ from
    funext fun nu' ↦ cw3_fd_psi cw3PsiStar lam nu' y, fderiv_const_apply, integral_zero]

private lemma cw3_orth_lam_nu (lam : cw3R2) :
    IsLocalMOrthogonalPsi cw3Mu (fun lam' nu y ↦ cw3LogLik cw3PsiStar lam' nu y) lam Set.univ := by
  rw [isLocalMOrthogonalPsi_iff]; intro nu _; rw [isMOrthogonalAt_iff, expectedCrossDeriv_def]
  simp_rw [fun y ↦ show (fun nu' ↦ fderiv ℝ (fun lam' ↦ cw3LogLik cw3PsiStar lam' nu' y) lam) =
      fun _ ↦ (innerSL ℝ (cw3T (y - (cw3In₁ cw3PsiStar + cw3In₂ lam)))).comp cw3In₂ from
    funext fun nu' ↦ cw3_fd_lam cw3PsiStar lam nu' y, fderiv_const_apply, integral_zero]

private lemma cw3_strictConcaveOn :
    StrictConcaveOn ℝ
      ((Set.univ : Set cw3R2) ×ˢ ((Set.univ : Set cw3R2) ×ˢ (Set.univ : Set cw3R2)))
      (fun x : cw3R2 × cw3R2 × cw3R2 ↦ ∫ y, cw3LogLik x.1 x.2.1 x.2.2 y ∂cw3Mu) := by
  have hq_sc := quadLogLik_strictConcaveOn cw3IMat_isSymm cw3IMat_posDef cw3Mu inferInstance
    cw3_hy_int cw3_hy_mean (fun θ ↦ integrable_quadForm_gaussian cw3IMat cw3Theta0 θ 1)
  let φ : cw3R2 × cw3R2 × cw3R2 → cw3R4 × cw3R2 := fun x ↦ (cw3E₁.symm (x.1, x.2.1), x.2.2)
  have hφ_lin (x₁ x₂ : cw3R2 × cw3R2 × cw3R2) (a b : ℝ) : φ (a • x₁ + b • x₂) =
      a • φ x₁ + b • φ x₂ :=
    Prod.ext (by dsimp [φ]; rw [← map_smul, ← map_smul, ← map_add]; rfl) rfl
  have hφ_inj : Function.Injective φ := fun x₁ x₂ h ↦ by
    have h1 := cw3E₁.symm.injective (Prod.ext_iff.mp h).1
    exact Prod.ext (Prod.ext_iff.mp h1).1 (Prod.ext (Prod.ext_iff.mp h1).2 (Prod.ext_iff.mp h).2)
  refine ⟨convex_univ.prod (convex_univ.prod convex_univ), fun x₁ _ x₂ _ hx a b ha hb hab ↦ ?_⟩
  have hlt :=
    hq_sc.2 (Set.mem_univ (φ x₁)) (Set.mem_univ (φ x₂)) (fun h ↦ hx (hφ_inj h)) ha hb hab
  dsimp only at hlt; change _ < ∫ y, quadLogLik cw3IMat (φ (a • x₁ + b • x₂)).1
    (φ (a • x₁ + b • x₂)).2 y ∂cw3Mu; rw [hφ_lin]; exact hlt

private lemma cw3_crit :
    ∃ lam' ∈ (Set.univ : Set cw3R2), ∃ nu' ∈ (Set.univ : Set cw3R2),
      expectedScoreLambda cw3Mu (fun ψ lam y ↦ cw3LogLik ψ lam nu' y) cw3PsiStar lam' = 0 ∧
      expectedScoreLambda cw3Mu (fun ψ nu y ↦ cw3LogLik ψ lam' nu y) cw3PsiStar nu' = 0 := by
  refine ⟨cw3Lam0, Set.mem_univ _, cw3Nu0, Set.mem_univ _, ?_, ?_⟩
  · rw [cw3_score_lam_pl, cw3_theta0_eq]; ext v
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, zero_apply]
    rw [show (cw3In₁ cw3PsiStar + cw3In₂ cw3Lam0 + cw3In₃ cw3Nu0) -
      (cw3In₁ cw3PsiStar + cw3In₂ cw3Lam0) = cw3In₃ cw3Nu0 by abel]
    exact cw3_inner_in3_in2 cw3Nu0 v
  · rw [cw3_score_nu, cw3_theta0_eq, sub_self, map_zero, map_zero, ContinuousLinearMap.zero_comp]

private lemma cw3_deriv_all (ψ' lam' nu' : cw3R2) :
    HasFDerivAt (fun x : cw3R2 × cw3R2 × cw3R2 ↦ ∫ y, cw3LogLik x.1 x.2.1 x.2.2 y ∂cw3Mu)
      ((expectedScorePsi cw3Mu (fun ψ (p' : cw3R2 × cw3R2) y ↦ cw3LogLik ψ p'.1 p'.2 y) ψ'
          (lam', nu')).coprod (expectedScoreLambda cw3Mu
        (fun ψ (p' : cw3R2 × cw3R2) y ↦ cw3LogLik ψ p'.1 p'.2 y) ψ' (lam', nu')))
      (ψ', (lam', nu')) := by
  let A_all : cw3R2 × cw3R2 × cw3R2 →L[ℝ] cw3R6 := cw3In₁.coprod (cw3In₂.coprod cw3In₃)
  let C : ℝ := -(1 / 2 : ℝ) * ∫ y, ⟪y - cw3Theta0, cw3T (y - cw3Theta0)⟫_ℝ ∂cw3Mu
  have hE_eq (x : cw3R2 × cw3R2 × cw3R2) : (∫ y, cw3LogLik x.1 x.2.1 x.2.2 y ∂cw3Mu) =
      -(1 / 2 : ℝ) * ⟪cw3Theta0 - (0 + A_all x), cw3T (cw3Theta0 - (0 + A_all x))⟫_ℝ + C := by
    have hquad := quadLogLik_expected_eq cw3IMat_isSymm cw3Mu inferInstance cw3_hy_int
      cw3_hy_mean (fun θ ↦ integrable_quadForm_gaussian cw3IMat cw3Theta0 θ 1)
      (cw3E₁.symm (x.1, x.2.1), x.2.2)
    exact hquad.trans (by rw [show 0 + A_all x = cw3E₂.symm (cw3E₁.symm (x.1, x.2.1), x.2.2) by
      rw [zero_add, cw3_theta_eq]; simp [A_all, add_assoc]])
  rw [funext hE_eq]
  refine ((quadForm_comp_hasFDerivAt cw3T cw3T_symm cw3Theta0 0 A_all
    (ψ', (lam', nu'))).add_const C).congr_fderiv ?_
  rw [cw3_score_pair_psi, cw3_score_pair_lam]; apply ContinuousLinearMap.ext; rintro ⟨u, ⟨v, w⟩⟩
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    innerSL_apply_apply, zero_add, A_all]
  rw [show cw3In₁ ψ' + (cw3In₂ lam' + cw3In₃ nu') = cw3In₁ ψ' + cw3In₂ lam' + cw3In₃ nu' by abel,
    inner_add_right]
  congr 1; rw [show cw3Theta0 - (cw3In₁ ψ' + cw3In₂ lam' + cw3In₃ nu') =
    (cw3Theta0 - (cw3In₁ ψ' + cw3In₂ lam')) - cw3In₃ nu' by abel, map_sub, inner_sub_left,
    cw3_inner_in3_in1, sub_zero]

private lemma cw3_deriv_lam (lam : cw3R2) (_ : lam ∈ Set.univ) (nu : cw3R2) (_ : nu ∈ Set.univ) :
    HasFDerivAt (fun lam'' ↦ ∫ y, cw3LogLik cw3PsiStar lam'' nu y ∂cw3Mu)
      (expectedScoreLambda cw3Mu (fun ψ lam'' y ↦ cw3LogLik ψ lam'' nu y) cw3PsiStar lam) lam := by
  refine ((cw3_deriv_all cw3PsiStar lam nu).comp lam ((hasFDerivAt_const cw3PsiStar lam).prodMk
    ((hasFDerivAt_id (𝕜 := ℝ) lam).prodMk (hasFDerivAt_const nu lam)))).congr_fderiv ?_
  rw [cw3_score_pair_lam, cw3_score_lam_pl]; ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    map_zero, zero_add, add_zero]
  rw [show cw3Theta0 - (cw3In₁ cw3PsiStar + cw3In₂ lam + cw3In₃ nu) =
      (cw3Theta0 - (cw3In₁ cw3PsiStar + cw3In₂ lam)) - cw3In₃ nu by abel,
    map_sub, inner_sub_left, cw3_inner_in3_in2, sub_zero]

private lemma cw3_deriv_nu (lam : cw3R2) (_ : lam ∈ Set.univ) (nu : cw3R2) (_ : nu ∈ Set.univ) :
    HasFDerivAt (fun nu'' ↦ ∫ y, cw3LogLik cw3PsiStar lam nu'' y ∂cw3Mu)
      (expectedScoreLambda cw3Mu (fun ψ nu'' y ↦ cw3LogLik ψ lam nu'' y) cw3PsiStar nu) nu := by
  refine ((cw3_deriv_all cw3PsiStar lam nu).comp nu ((hasFDerivAt_const cw3PsiStar nu).prodMk
    ((hasFDerivAt_const lam nu).prodMk (hasFDerivAt_id (𝕜 := ℝ) nu)))).congr_fderiv ?_
  rw [cw3_score_pair_lam, cw3_score_nu]; ext w
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coprod_apply,
    ContinuousLinearMap.prod_apply, zero_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
    map_zero, zero_add]

private lemma cw3_C2 (lam : cw3R2) (_ : lam ∈ Set.univ) (nu : cw3R2) (_ : nu ∈ Set.univ) :
    ∀ᵐ y ∂cw3Mu, ContDiffAt ℝ 2 (fun θ : cw3R6 ↦
        cw3LogLik (cw3E₁ (cw3E₂ θ).1).1 (cw3E₁ (cw3E₂ θ).1).2 (cw3E₂ θ).2 y)
      (cw3E₂.symm (cw3E₁.symm (cw3PsiStar, lam), nu)) :=
  Eventually.of_forall fun y ↦ by
    have h := quadLogLik_contDiffAt cw3IMat y (cw3E₂.symm (cw3E₁.symm (cw3PsiStar, lam), nu))
    rwa [← cw3LogLik_pl_eq] at h

private lemma cw3_fderiv_pl_nu_eq (lam nu : cw3R2) (y : cw3R6) :
    fderiv ℝ (fun nu' ↦ fderiv ℝ (fun pl' : cw3R4 ↦
      cw3LogLik (cw3E₁ pl').1 (cw3E₁ pl').2 nu' y) (cw3E₁.symm (cw3PsiStar, lam))) nu = 0 := by
  rw [show (fun nu' ↦ fderiv ℝ (fun pl' : cw3R4 ↦
        cw3LogLik (cw3E₁ pl').1 (cw3E₁ pl').2 nu' y) (cw3E₁.symm (cw3PsiStar, lam))) =
      fun _ ↦ (innerSL ℝ (cw3T (y - cw3Inl₂ (cw3E₁.symm (cw3PsiStar, lam))))).comp cw3Inl₂ from by
    ext nu' w
    have h := quadLogLik_fderiv_psi cw3IMat_isSymm (cw3E₁.symm (cw3PsiStar, lam)) nu' y
    rw [← cw3LogLik_pl_eq] at h; rw [h]
    change ⟪cw3T (y - cw3E₂.symm (cw3E₁.symm (cw3PsiStar, lam), nu')), cw3Inl₂ w⟫_ℝ =
      ⟪cw3T (y - cw3Inl₂ (cw3E₁.symm (cw3PsiStar, lam))), cw3Inl₂ w⟫_ℝ
    rw [cw3_theta_pl_eq, show y - (cw3Inl₂ (cw3E₁.symm (cw3PsiStar, lam)) + cw3In₃ nu') =
      (y - cw3Inl₂ (cw3E₁.symm (cw3PsiStar, lam))) - cw3In₃ nu' by abel,
      map_sub, inner_sub_left, cw3_inner_inr_inl, sub_zero], fderiv_const_apply]

private lemma cw3_nn (lam : cw3R2) (_ : lam ∈ Set.univ) (nu : cw3R2) (_ : nu ∈ Set.univ) :
    IsUnit (fisherInfoLamLam cw3Mu (fun pl' nu' y ↦
      cw3LogLik (cw3E₁ pl').1 (cw3E₁ pl').2 nu' y) (cw3E₁.symm (cw3PsiStar, lam)) nu) := by
  obtain ⟨_, _, hinfo₃⟩ :=
    quadLogLik_scores_and_info cw3IMat_isSymm cw3Mu inferInstance cw3_hy_int cw3_hy_mean
  have hnn_eq : fisherInfoLamLam cw3Mu (fun pl' nu' y ↦ cw3LogLik (cw3E₁ pl').1
      (cw3E₁ pl').2 nu' y) (cw3E₁.symm (cw3PsiStar, lam)) nu = cw3Inn := by
    rw [cw3LogLik_pl_eq]; simpa [fisherInfoMatrix_def, cw3IMat] using
      congrArg Matrix.toBlocks₂₂ (hinfo₃ (cw3E₁.symm (cw3PsiStar, lam)) nu)
  exact hnn_eq.symm ▸ cw3Inn_posDef.isUnit

/-- Concrete `Fin 2 × Fin 2 × Fin 2` multivariate Gaussian quadratic witness instantiating
`propCoxWong_second_nuisance`: `I_pl` has nonzero off-diagonal block `i_pl ≠ 0`,
`expectedScorePsi` and `expectedScoreLambda` in `lam` are nonzero whenever `lam ≠ lam₀`,
the `(ψ, λ)` Cox–Wong identity holds across `lam`, the second nuisance `ν` is orthogonal to
both `ψStar` and `Λ` (`ψStar ⊥_m 𝒩` and `Λ ⊥_m 𝒩`), and `propCoxWong_second_nuisance`
concludes the three-block Fisher decoupling, inverse block decoupling, three-block Cox–Wong
identity, and consistency `ψ₀ = ψStar`. -/
theorem propCoxWong_second_nuisance_witness :
    let i_pp : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![4, 1], ![1, 4]]
    let i_pl : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let I_pl_mat : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := blockInfo i_pp i_pl i_plᵀ i_pp
    let I_nn_mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 0], ![0, 3]]
    let I₃_mat : Matrix ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) ℝ :=
      blockInfo I_pl_mat 0 0 I_nn_mat
    let ψStar : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, -1]
    let lam₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 2]
    let nu₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1, 3]
    let θ₀ : EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) :=
      EuclideanSpace.sumEquivProd.symm (EuclideanSpace.sumEquivProd.symm (ψStar, lam₀), nu₀)
    let μ : Measure (EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) ⊕ Fin 2)) := multivariateGaussian θ₀ 1
    let ℓ₃ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) → ℝ :=
      fun ψ lam nu y ↦
        let θ := EuclideanSpace.sumEquivProd.symm
          (EuclideanSpace.sumEquivProd.symm (ψ, lam), nu);
        -(1 / 2 : ℝ) * ⟪y - θ, Matrix.toEuclideanCLM (𝕜 := ℝ) I₃_mat (y - θ)⟫_ℝ
    IsScoreLimit μ (fun ψ (p' : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) y ↦
        ℓ₃ ψ p'.1 p'.2 y) Set.univ (Set.univ ×ˢ Set.univ) ψStar (lam₀, nu₀) ∧
      (∀ lam nu : EuclideanSpace ℝ (Fin 2),
        fisherInfoPsiLam μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam ≠ 0) ∧
      (∀ lam : EuclideanSpace ℝ (Fin 2), lam ≠ lam₀ → ∀ nu : EuclideanSpace ℝ (Fin 2),
        expectedScorePsi μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam ≠ 0 ∧
        expectedScoreLambda μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam ≠ 0) ∧
      (∀ lam nu : EuclideanSpace ℝ (Fin 2),
        (fisherInfoMatrix μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam)⁻¹.toBlocks₁₁ *ᵥ
          (fun j ↦ expectedScorePsi μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam
            (EuclideanSpace.single j 1)) +
        (fisherInfoMatrix μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam)⁻¹.toBlocks₁₂ *ᵥ
          (fun k ↦ expectedScoreLambda μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam
            (EuclideanSpace.single k 1)) = 0) ∧
      (∀ lam : EuclideanSpace ℝ (Fin 2),
        IsLocalMOrthogonalPsi μ (fun ψ nu y ↦ ℓ₃ ψ lam nu y) ψStar Set.univ) ∧
      (∀ lam : EuclideanSpace ℝ (Fin 2),
        IsLocalMOrthogonalPsi μ (fun lam' nu y ↦ ℓ₃ ψStar lam' nu y) lam Set.univ) ∧
      (∀ lam nu : EuclideanSpace ℝ (Fin 2),
        let ℓ_pl : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) → EuclideanSpace ℝ (Fin 2) →
            EuclideanSpace ℝ ((Fin 2 ⊕ Fin 2) ⊕ Fin 2) → ℝ := fun pl' nu' y ↦
          ℓ₃ (EuclideanSpace.sumEquivProd pl').1 (EuclideanSpace.sumEquivProd pl').2 nu' y
        let I_pl := fisherInfoMatrix μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y) ψStar lam
        let I_nn := fisherInfoLamLam μ ℓ_pl (EuclideanSpace.sumEquivProd.symm (ψStar, lam)) nu
        let I₃ := fisherInfoMatrix μ ℓ_pl (EuclideanSpace.sumEquivProd.symm (ψStar, lam)) nu
        let g_psi : Fin 2 → ℝ := fun j ↦ expectedScorePsi μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y)
          ψStar lam (EuclideanSpace.single j 1)
        let g_lam : Fin 2 → ℝ := fun k ↦ expectedScoreLambda μ (fun ψ lam' y ↦ ℓ₃ ψ lam' nu y)
          ψStar lam (EuclideanSpace.single k 1)
        let g_nu : Fin 2 → ℝ := fun m ↦ expectedScoreLambda μ (fun ψ nu' y ↦ ℓ₃ ψ lam nu' y)
          ψStar nu (EuclideanSpace.single m 1)
        I₃ = blockInfo I_pl 0 0 I_nn ∧ I₃⁻¹ = Matrix.fromBlocks I_pl⁻¹ 0 0 I_nn⁻¹ ∧
        (fun j : Fin 2 ↦
          (I₃⁻¹ *ᵥ Sum.elim (Sum.elim g_psi g_lam) g_nu) (Sum.inl (Sum.inl j))) = 0) ∧
      (∀ (ψ₀ lam₀' nu₀' : EuclideanSpace ℝ (Fin 2)),
        IsScoreLimit μ (fun ψ (p' : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) y ↦
          ℓ₃ ψ p'.1 p'.2 y) Set.univ (Set.univ ×ˢ Set.univ) ψ₀ (lam₀', nu₀') → ψ₀ = ψStar) :=
  let go (ψ₀' lam₀' nu₀' : cw3R2)
      (hlim' : IsScoreLimit cw3Mu (fun ψ (p' : cw3R2 × cw3R2) y ↦ cw3LogLik ψ p'.1 p'.2 y)
        Set.univ (Set.univ ×ˢ Set.univ) ψ₀' (lam₀', nu₀')) :=
    propCoxWong_second_nuisance cw3_strictConcaveOn hlim' (Set.mem_univ _) cw3_crit
      (cw3_deriv_all ψ₀' lam₀' nu₀') (fun lam' _ nu' _ ↦ cw3_deriv_all _ lam' nu')
      cw3_deriv_lam cw3_deriv_nu cw3_C2
      (fun lam' _ nu' _ ↦ integrable_clm_of_eq_const cw3Mu 0 (cw3_fderiv_pl_nu_eq lam' nu'))
      (fun lam' _ nu' _ ↦ integrable_clm_of_eq_const cw3Mu _ (cw3_fderiv_psi_lam_eq lam' nu'))
      (fun lam' _ ↦ cw3_orth_psi_nu lam') (fun lam' _ ↦ cw3_orth_lam_nu lam')
      (fun lam' _ nu' _ ↦ (cw3_info_pl lam' nu').symm ▸ cw3IplMat_posDef.isUnit) cw3_nn
      (fun lam' _ nu' _ ↦ (cw3_info_pl lam' nu').symm ▸
        (cw3IplMat_posDef.inv.submatrix Sum.inl_injective).isUnit)
      (fun lam' _ nu' _ ↦ cw3_cox lam' nu')
  ⟨cw3_lim_star, cw3_pl_ne, cw3_nonzero_scores, cw3_cox, cw3_orth_psi_nu, cw3_orth_lam_nu,
    fun lam nu ↦ (go cw3PsiStar cw3Lam0 cw3Nu0 cw3_lim_star).1 lam (Set.mem_univ _) nu
      (Set.mem_univ _),
    fun ψ₀ lam₀' nu₀' hlim₀ ↦ (go ψ₀ lam₀' nu₀' hlim₀).2⟩

end

end Papers.arxiv_2402_05708
