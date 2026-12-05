module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Fuentes Valenzuela, Robin Brown,
   Marco Pavone, "Decentralized Implicit Differentiation", arXiv:2403.01260 (v1),
   https://arxiv.org/abs/2403.01260. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01260.Sensitivity

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Separable Sum Identities and Primal Inverse-KKT Block Decomposition

Exact separable additive and block-diagonal primal inverse-KKT decompositions of the coupling
system matrices for `arXiv:2403.01260v1` (*Decentralized Implicit Differentiation*):

1. **Coupling residual Jacobian factorizations**: under `HasProblemC2Regularity`,
   `couplingResidualJacX` factors as `diag(I, λ) * couplingGradMatrix`, and
   `couplingResidualJacParam` decomposes additively across subproblems.
2. **Separable sum identities**: `couplingMatrix_eq_sum_localCouplingMatrix` and
   `couplingRhs_eq_sum_localCouplingRhs`, proving exact subproblem-wise additivity of the global
   coupling matrix and right-hand side.
3. **Multiplier sensitivity blocks and primal inverse-KKT decomposition**: explicit formulas for
   `localPrimalJacNu` and `localPrimalJacLam` via `primalInvKKTBlock`, and the corrected global
   decomposition `couplingMatrix_eq_decomp` via `couplingGradMatrix` and `blockDiagPrimalInvKkt`.

## Main declarations

- `SeparableCoupledNLP.couplingResidualJacX_eq_diag_mul_couplingGradMatrix`,
  `SeparableCoupledNLP.couplingResidualJacParam_eq_sum`.
- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.couplingMatrix_eq_sum_localCouplingMatrix`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.couplingRhs_eq_sum_localCouplingRhs`.
- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localKktParamJac_nu_eq`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localKktParamJac_lam_eq`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localPrimalJacNu_eq`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localPrimalJacLam_eq`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.couplingGradMatrix_mul_blockDiag_mul_transpose`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.couplingMatrix_eq_decomp`.

## Source correspondence

- `body/2.ProblemStatement.tex`:
  - Section II-B, Eq. (4) (`\label{eq:coupling_gradients_sum}`):
    `couplingMatrix_eq_sum_localCouplingMatrix`, `couplingRhs_eq_sum_localCouplingRhs`.
- `Appendices/Proof.tex`:
  - Appendix A-B, Eq. (16) (`\label{eq:decomp}`): `localPrimalJacNu_eq`, `localPrimalJacLam_eq`,
    `couplingGradMatrix_mul_blockDiag_mul_transpose`, `couplingMatrix_eq_decomp`.
-/

@[expose] public section

namespace Papers.arxiv_2403_01260

open Filter Set Matrix Optimization
open scoped Topology BigOperators Gradient InnerProductSpace ContDiff

namespace SeparableCoupledNLP

section Decompositions
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}

private lemma globalPrimalProj_single_same [DecidableEq ιSub] [∀ i, DecidableEq (ιVar i)]
    (i : ιSub) (k : ιVar i) :
    globalPrimalProj i (EuclideanSpace.single (⟨i, k⟩ : Sigma ιVar) (1 : ℝ)) =
      EuclideanSpace.single k (1 : ℝ) := by
  ext k'; simp

private lemma globalPrimalProj_single_ne [DecidableEq ιSub] [∀ i, DecidableEq (ιVar i)]
    {i i' : ιSub} (hne : i' ≠ i) (k : ιVar i) :
    globalPrimalProj i' (EuclideanSpace.single (⟨i, k⟩ : Sigma ιVar) (1 : ℝ)) = 0 := by
  ext k'; simp [hne]

/-- Under `HasProblemC2Regularity`, `couplingResidualJacX` factors as
`fromBlocks 1 0 0 (diagonal lam) * couplingGradMatrix`. -/
theorem couplingResidualJacX_eq_diag_mul_couplingGradMatrix [Fintype ιSub] [DecidableEq ιSub]
    [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
    [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]
    [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x θ) (lam : ιCouplIneq → ℝ) :
    P.couplingResidualJacX x lam θ =
      Matrix.fromBlocks (1 : Matrix ιCouplEq ιCouplEq ℝ) 0 0 (Matrix.diagonal lam) *
        P.couplingGradMatrix x θ := by
  ext (jc | rc) ⟨i, k⟩
  · have hd : ∀ i', DifferentiableAt ℝ
        (fun yi ↦ P.couplEqTerm i' jc yi (couplParamProj θ)) (globalPrimalProj i' x) := fun i' ↦
      (((hC2.contDiffAt_couplEqTerm i' jc).comp (globalPrimalProj i' x)
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
    have hsum : HasFDerivAt
        (fun x' ↦ ∑ i', P.couplEqTerm i' jc (globalPrimalProj i' x') (couplParamProj θ))
        (∑ i', (fderiv ℝ (fun yi ↦ P.couplEqTerm i' jc yi (couplParamProj θ))
          (globalPrimalProj i' x)).comp (globalPrimalProj i')) x :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun i' _ ↦
        ((hd i').hasFDerivAt.comp x (globalPrimalProj i').hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
    change fderiv ℝ (fun x' ↦ ∑ i', P.couplEqTerm i' jc (globalPrimalProj i' x')
      (couplParamProj θ)) x (EuclideanSpace.single ⟨i, k⟩ 1) = _
    rw [hsum.fderiv, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single i]
    · simp [globalPrimalProj_single_same, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply]
    · intro i' _ hne; simp [globalPrimalProj_single_ne hne]
    · intro hm; exact absurd (Finset.mem_univ i) hm
  · have hd : ∀ i', DifferentiableAt ℝ
        (fun yi ↦ P.couplIneqTerm i' rc yi (couplParamProj θ)) (globalPrimalProj i' x) := fun i' ↦
      (((hC2.contDiffAt_couplIneqTerm i' rc).comp (globalPrimalProj i' x)
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
    have hsum : HasFDerivAt
        (fun x' ↦ lam rc * ∑ i', P.couplIneqTerm i' rc (globalPrimalProj i' x') (couplParamProj θ))
        (lam rc • ∑ i', (fderiv ℝ (fun yi ↦ P.couplIneqTerm i' rc yi (couplParamProj θ))
          (globalPrimalProj i' x)).comp (globalPrimalProj i')) x :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i' _ ↦
        ((hd i').hasFDerivAt.comp x (globalPrimalProj i').hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).const_mul (lam rc)
    change fderiv ℝ (fun x' ↦ lam rc * ∑ i', P.couplIneqTerm i' rc (globalPrimalProj i' x')
      (couplParamProj θ)) x (EuclideanSpace.single ⟨i, k⟩ 1) = _
    rw [hsum.fderiv, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul, Finset.sum_eq_single i]
    · simp [globalPrimalProj_single_same, Matrix.mul_apply, Fintype.sum_sum_type,
        Matrix.diagonal_apply]
    · intro i' _ hne; simp [globalPrimalProj_single_ne hne]
    · intro hm; exact absurd (Finset.mem_univ i) hm

/-- Under `HasProblemC2Regularity`, `couplingResidualJacParam` decomposes as the sum over
subproblems of `couplEqJacParam` and `diagonal lam * couplIneqJacParam`. -/
theorem couplingResidualJacParam_eq_sum [Fintype ιSub] [DecidableEq ιSub]
    [∀ i, Fintype (ιVar i)] [∀ i, Fintype (ιParam i)] [∀ i, DecidableEq (ιParam i)]
    [Fintype ιCouplParam] [DecidableEq ιCouplParam] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    (hC2 : P.HasProblemC2Regularity x θ) (lam : ιCouplIneq → ℝ) :
    P.couplingResidualJacParam x lam θ =
      ∑ i : ιSub, Matrix.of fun c s ↦ (match c with
        | Sum.inl jc => P.couplEqJacParam i x θ jc s
        | Sum.inr rc => (Matrix.diagonal lam * P.couplIneqJacParam i x θ) rc s) := by
  ext (jc | rc) s
  · have hd : ∀ i, DifferentiableAt ℝ
        (fun θc ↦ P.couplEqTerm i jc (globalPrimalProj i x) θc) (couplParamProj θ) := fun i ↦
      (((hC2.contDiffAt_couplEqTerm i jc).comp (couplParamProj θ)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num))
    have hsum : HasFDerivAt
        (fun θ' ↦ ∑ i, P.couplEqTerm i jc (globalPrimalProj i x) (couplParamProj θ'))
        (∑ i, (fderiv ℝ (fun θc ↦ P.couplEqTerm i jc (globalPrimalProj i x) θc)
          (couplParamProj θ)).comp couplParamProj) θ :=
      HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        ((hd i).hasFDerivAt.comp θ couplParamProj.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)
    change fderiv ℝ (fun θ' ↦ ∑ i, P.couplEqTerm i jc (globalPrimalProj i x)
      (couplParamProj θ')) θ (EuclideanSpace.single s 1) = _
    rw [hsum.fderiv, FunLike.coe_sum, Finset.sum_apply]
    simp only [Matrix.sum_apply, Matrix.of_apply, couplEqJacParam_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ((hd i).hasFDerivAt.comp θ couplParamProj.hasFDerivAt).fderiv]; rfl
  · have hd : ∀ i, DifferentiableAt ℝ
        (fun θc ↦ P.couplIneqTerm i rc (globalPrimalProj i x) θc) (couplParamProj θ) := fun i ↦
      (((hC2.contDiffAt_couplIneqTerm i rc).comp (couplParamProj θ)
        (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by norm_num))
    have hsum : HasFDerivAt
        (fun θ' ↦ lam rc * ∑ i, P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ'))
        (lam rc • ∑ i, (fderiv ℝ (fun θc ↦ P.couplIneqTerm i rc (globalPrimalProj i x) θc)
          (couplParamProj θ)).comp couplParamProj) θ :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
        ((hd i).hasFDerivAt.comp θ couplParamProj.hasFDerivAt).congr_of_eventuallyEq
          (Eventually.of_forall fun _ ↦ rfl)).const_mul (lam rc)
    change fderiv ℝ (fun θ' ↦ lam rc * ∑ i, P.couplIneqTerm i rc (globalPrimalProj i x)
      (couplParamProj θ')) θ (EuclideanSpace.single s 1) = _
    rw [hsum.fderiv, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum,
      Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.diagonal_mul, couplIneqJacParam_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← ((hd i).hasFDerivAt.comp θ couplParamProj.hasFDerivAt).fderiv]; rfl

section MultiplierParamColumns
variable [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
  [∀ i, Fintype (ιParam i)] [∀ i, DecidableEq (ιParam i)]
  [Fintype ιCouplParam] [DecidableEq ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)]
  [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
  {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
  {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}

private lemma localKktParamJac_inr_inr_eq (hC2 : P.HasProblemC2Regularity x θ) (i : ιSub)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)
    (r : ιVar i ⊕ ιLocEq i ⊕ ιLocIneq i) (c : ιCouplEq ⊕ ιCouplIneq) :
    P.localKktParamJac i x θ νLoc lamLoc ν lam r (Sum.inr (Sum.inr c)) =
      match r with
      | Sum.inl k => P.couplingGradMatrix x θ c ⟨i, k⟩
      | Sum.inr _ => 0 := by
  let Q := P.subproblemNLP i; let xi₀ := globalPrimalProj i x; let θb₀ := augLocalParam i θ ν lam
  let s : ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq := Sum.inr (Sum.inr c)
  let es := EuclideanSpace.single s (1 : ℝ)
  have hray : HasDerivAt (fun t : ℝ ↦ θb₀ + t • es) es 0 :=
    (((hasDerivAt_id (0 : ℝ)).smul_const es).const_add θb₀).congr_deriv (one_smul ℝ es)
  have hloc_ray : ∀ t : ℝ, augParamLocProj (θb₀ + t • es) = localParamProj i θ := fun t ↦ by
    ext p; simp [θb₀, es, s]
  have hcoupl_ray : ∀ t : ℝ, augParamCouplProj (θb₀ + t • es) = couplParamProj θ := fun t ↦ by
    ext p; simp [θb₀, es, s]
  have hf_param :=
    Q.hasFDerivAt_kktResidualMap_param (hC2.subproblemNLP i ν lam) (νLoc i) (lamLoc i)
  let e := primalDualVecEquiv (ιVar i) (ιLocEq i) (ιLocIneq i)
  have hcomp : HasDerivAt
      (fun t : ℝ ↦ e (Q.kktResidualMap (xi₀, νLoc i, lamLoc i) (θb₀ + t • es)) r)
      (P.localKktParamJac i x θ νLoc lamLoc ν lam r s) 0 := by
    let projR := (ContinuousLinearMap.proj (R := ℝ) r).comp e.toContinuousLinearMap
    have hf_at : HasFDerivAt
        (projR ∘ fun θ' ↦ Q.kktResidualMap (xi₀, νLoc i, lamLoc i) θ')
        (projR ∘L e.symm.toContinuousLinearMap ∘L
          (Q.kktParamJacobianMatrix xi₀ θb₀ (νLoc i) (lamLoc i)).mulVecLin.toContinuousLinearMap ∘L
          (EuclideanSpace.equiv _ ℝ).toContinuousLinearMap)
        (θb₀ + (0 : ℝ) • es) := by
      rw [zero_smul, add_zero]
      exact projR.hasFDerivAt.comp θb₀ hf_param
    have h1 := hf_at.comp_hasDerivAt (0 : ℝ) hray
    refine h1.congr_deriv ?_
    have hes : (EuclideanSpace.equiv _ ℝ es : _ → ℝ) = Pi.single s (1 : ℝ) := by
      ext t; simp [es, Pi.single_apply]
    simp [projR, hes, localKktParamJac_def, Q, xi₀, θb₀]
  rcases r with k | j | ir
  · let ek := EuclideanSpace.single k (1 : ℝ)
    have hdf : DifferentiableAt ℝ (fun y ↦ P.localObj i y (localParamProj i θ)) xi₀ :=
      (((hC2.contDiffAt_localObj i).comp xi₀
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
    have hdeq : ∀ j, DifferentiableAt ℝ (fun y ↦ P.localEqCon i j y (localParamProj i θ)) xi₀ :=
      fun j ↦ (((hC2.contDiffAt_localEqCon i j).comp xi₀
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
    have hdineq : ∀ r, DifferentiableAt ℝ (fun y ↦ P.localIneqCon i r y (localParamProj i θ)) xi₀ :=
      fun r ↦ (((hC2.contDiffAt_localIneqCon i r).comp xi₀
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
    have hdH : ∀ jc', DifferentiableAt ℝ (fun y ↦ P.couplEqTerm i jc' y (couplParamProj θ)) xi₀ :=
      fun jc' ↦ (((hC2.contDiffAt_couplEqTerm i jc').comp xi₀
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
    have hdF : ∀ rc', DifferentiableAt ℝ (fun y ↦ P.couplIneqTerm i rc' y (couplParamProj θ)) xi₀ :=
      fun rc' ↦ (((hC2.contDiffAt_couplIneqTerm i rc').comp xi₀
        (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt (by norm_num))
    let c0 : ℝ := fderiv ℝ (fun y ↦ P.localObj i y (localParamProj i θ)) xi₀ ek +
      (∑ jc', ν jc' * fderiv ℝ (fun y ↦ P.couplEqTerm i jc' y (couplParamProj θ)) xi₀ ek) +
      (∑ rc', lam rc' * fderiv ℝ (fun y ↦ P.couplIneqTerm i rc' y (couplParamProj θ)) xi₀ ek) +
      (∑ j, νLoc i j * fderiv ℝ (fun y ↦ P.localEqCon i j y (localParamProj i θ)) xi₀ ek) +
      (∑ r, lamLoc i r * fderiv ℝ (fun y ↦ P.localIneqCon i r y (localParamProj i θ)) xi₀ ek)
    have hfun_eq : (fun t : ℝ ↦ e (Q.kktResidualMap (xi₀, νLoc i, lamLoc i) (θb₀ + t • es))
        (Sum.inl k)) = fun t : ℝ ↦ c0 + t * P.couplingGradMatrix x θ c ⟨i, k⟩ := by
      ext t
      have hgrad : e (Q.kktResidualMap (xi₀, νLoc i, lamLoc i) (θb₀ + t • es)) (Sum.inl k) =
          fderiv ℝ (fun y ↦ Q.lagrangian y (θb₀ + t • es) (νLoc i) (lamLoc i)) xi₀ ek := by
        change (∇ (fun y ↦ Q.lagrangian y (θb₀ + t • es) (νLoc i) (lamLoc i)) xi₀).ofLp k = _
        have h1 : (∇ (fun y ↦ Q.lagrangian y (θb₀ + t • es) (νLoc i) (lamLoc i)) xi₀).ofLp k =
            ⟪∇ (fun y ↦ Q.lagrangian y (θb₀ + t • es) (νLoc i) (lamLoc i)) xi₀, ek⟫_ℝ := by
          rw [EuclideanSpace.inner_single_right]; simp
        rw [h1]; exact InnerProductSpace.toDual_symm_apply (x := ek)
      rw [hgrad]
      have hd_tot := ((((hdf.hasFDerivAt.add
          (HasFDerivAt.fun_sum (u := Finset.univ) fun jc' _ ↦
            (hdH jc').hasFDerivAt.const_mul (augParamNuProj (θb₀ + t • es) jc'))).add
          (HasFDerivAt.fun_sum (u := Finset.univ) fun rc' _ ↦
            (hdF rc').hasFDerivAt.const_mul (augParamLamProj (θb₀ + t • es) rc'))).add
          (HasFDerivAt.fun_sum (u := Finset.univ) fun j _ ↦
            (hdeq j).hasFDerivAt.const_mul (νLoc i j))).add
          (HasFDerivAt.fun_sum (u := Finset.univ) fun r _ ↦
            (hdineq r).hasFDerivAt.const_mul (lamLoc i r))).fderiv
      have hL_eq : (fun y ↦ Q.lagrangian y (θb₀ + t • es) (νLoc i) (lamLoc i)) =
          (((((fun y ↦ P.localObj i y (localParamProj i θ)) +
            fun y ↦ ∑ jc', augParamNuProj (θb₀ + t • es) jc' *
              P.couplEqTerm i jc' y (couplParamProj θ)) +
            fun y ↦ ∑ rc', augParamLamProj (θb₀ + t • es) rc' *
              P.couplIneqTerm i rc' y (couplParamProj θ)) +
            fun y ↦ ∑ j, νLoc i j * P.localEqCon i j y (localParamProj i θ)) +
            fun y ↦ ∑ r, lamLoc i r * P.localIneqCon i r y (localParamProj i θ)) := by
        ext y; simp [Q, ParametricNLP.lagrangian_apply, hloc_ray, hcoupl_ray]
      rw [hL_eq, hd_tot]
      rcases c with jc | rc
      · have hnu : ∀ jc', augParamNuProj (θb₀ + t • es) jc' =
            ν jc' + t * if jc' = jc then 1 else 0 := fun jc' ↦ by
          simp [θb₀, es, s, eq_comm]
        have hlam : ∀ rc', augParamLamProj (θb₀ + t • es) rc' = lam rc' := fun rc' ↦ by
          simp [θb₀, es, s]
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_sum,
          Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hnu, hlam,
          add_mul, Finset.sum_add_distrib, c0, couplingGradMatrix_inl, couplEqJacX_apply, xi₀, ek]
        have hite : (∑ x_1 : ιCouplEq, t * (if x_1 = jc then 1 else 0) *
            (fderiv ℝ (fun y ↦ P.couplEqTerm i x_1 y (couplParamProj θ)) (globalPrimalProj i x))
              (EuclideanSpace.single k 1)) =
            t * (fderiv ℝ (fun y ↦ P.couplEqTerm i jc y (couplParamProj θ)) (globalPrimalProj i x))
              (EuclideanSpace.single k 1) := by
          rw [Finset.sum_eq_single jc]; · simp
          · intro jc' _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ jc) hm
        rw [hite]; ring
      · have hnu : ∀ jc', augParamNuProj (θb₀ + t • es) jc' = ν jc' := fun jc' ↦ by
          simp [θb₀, es, s]
        have hlam : ∀ rc', augParamLamProj (θb₀ + t • es) rc' =
            lam rc' + t * if rc' = rc then 1 else 0 := fun rc' ↦ by
          simp [θb₀, es, s, eq_comm]
        simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_sum,
          Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hnu, hlam,
          add_mul, Finset.sum_add_distrib, c0, couplingGradMatrix_inr, couplIneqJacX_apply, xi₀,
          ek]
        have hite : (∑ x_1 : ιCouplIneq, t * (if x_1 = rc then 1 else 0) *
            (fderiv ℝ (fun y ↦ P.couplIneqTerm i x_1 y (couplParamProj θ)) (globalPrimalProj i x))
              (EuclideanSpace.single k 1)) =
            t * (fderiv ℝ (fun y ↦ P.couplIneqTerm i rc y (couplParamProj θ))
              (globalPrimalProj i x)) (EuclideanSpace.single k 1) := by
          rw [Finset.sum_eq_single rc]; · simp
          · intro rc' _ hne; simp [hne]
          · intro hm; exact absurd (Finset.mem_univ rc) hm
        rw [hite]; ring
    have hlin : HasDerivAt (fun t : ℝ ↦ c0 + t * P.couplingGradMatrix x θ c ⟨i, k⟩)
        (P.couplingGradMatrix x θ c ⟨i, k⟩) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (P.couplingGradMatrix x θ c ⟨i, k⟩)).const_add
        c0
    rw [hfun_eq] at hcomp; exact hcomp.unique hlin
  · have hconst : (fun t : ℝ ↦ e (Q.kktResidualMap (xi₀, νLoc i, lamLoc i) (θb₀ + t • es))
        (Sum.inr (Sum.inl j))) = fun _ ↦ P.localEqCon i j xi₀ (localParamProj i θ) := by
      ext t; simp [e, Q, hloc_ray]
    rw [hconst] at hcomp; exact hcomp.unique (hasDerivAt_const 0 _)
  · have hconst : (fun t : ℝ ↦ e (Q.kktResidualMap (xi₀, νLoc i, lamLoc i) (θb₀ + t • es))
        (Sum.inr (Sum.inr ir))) =
        fun _ ↦ lamLoc i ir * P.localIneqCon i ir xi₀ (localParamProj i θ) := by
      ext t; simp [e, Q, hloc_ray]
    rw [hconst] at hcomp; exact hcomp.unique (hasDerivAt_const 0 _)

/-- Explicit equality-multiplier columns of `localKktParamJac`. -/
theorem localKktParamJac_nu_eq (hC2 : P.HasProblemC2Regularity x θ) (i : ιSub)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)
    (r : ιVar i ⊕ ιLocEq i ⊕ ιLocIneq i) (jc : ιCouplEq) :
    P.localKktParamJac i x θ νLoc lamLoc ν lam r (Sum.inr (Sum.inr (Sum.inl jc))) =
      match r with | Sum.inl k => P.couplEqJacX i x θ jc k | Sum.inr _ => 0 :=
  P.localKktParamJac_inr_inr_eq hC2 i νLoc lamLoc ν lam r (Sum.inl jc)

/-- Explicit inequality-multiplier columns of `localKktParamJac`. -/
theorem localKktParamJac_lam_eq (hC2 : P.HasProblemC2Regularity x θ) (i : ιSub)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)
    (r : ιVar i ⊕ ιLocEq i ⊕ ιLocIneq i) (rc : ιCouplIneq) :
    P.localKktParamJac i x θ νLoc lamLoc ν lam r (Sum.inr (Sum.inr (Sum.inr rc))) =
      match r with | Sum.inl k => P.couplIneqJacX i x θ rc k | Sum.inr _ => 0 :=
  P.localKktParamJac_inr_inr_eq hC2 i νLoc lamLoc ν lam r (Sum.inr rc)

end MultiplierParamColumns

/-- Block-sum expansion of `couplingGradMatrix * blockDiagPrimalInvKkt * (couplingGradMatrix)ᵀ`. -/
theorem couplingGradMatrix_mul_blockDiag_mul_transpose [Fintype ιSub] [DecidableEq ιSub]
    [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
    [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
    [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
    [Fintype ιCouplEq] [Fintype ιCouplIneq]
    (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.couplingGradMatrix x θ * P.blockDiagPrimalInvKkt x θ νLoc lamLoc ν lam *
        (P.couplingGradMatrix x θ)ᵀ =
      ∑ i : ιSub,
        let Gi := (P.subproblemNLP i).primalInvKKTBlock (globalPrimalProj i x)
          (augLocalParam i θ ν lam) (νLoc i) (lamLoc i)
        Matrix.fromBlocks
          (P.couplEqJacX i x θ * (Gi * (P.couplEqJacX i x θ)ᵀ))
          (P.couplEqJacX i x θ * (Gi * (P.couplIneqJacX i x θ)ᵀ))
          (P.couplIneqJacX i x θ * (Gi * (P.couplEqJacX i x θ)ᵀ))
          (P.couplIneqJacX i x θ * (Gi * (P.couplIneqJacX i x θ)ᵀ)) := by
  have hprod : ∀ (c₁ c₂ : ιCouplEq ⊕ ιCouplIneq),
      (P.couplingGradMatrix x θ * P.blockDiagPrimalInvKkt x θ νLoc lamLoc ν lam *
        (P.couplingGradMatrix x θ)ᵀ) c₁ c₂ =
      ∑ i : ιSub, ∑ k₁ : ιVar i, ∑ k₂ : ιVar i,
        P.couplingGradMatrix x θ c₁ ⟨i, k₁⟩ *
        (P.subproblemNLP i).primalInvKKTBlock (globalPrimalProj i x)
          (augLocalParam i θ ν lam) (νLoc i) (lamLoc i) k₁ k₂ *
        P.couplingGradMatrix x θ c₂ ⟨i, k₂⟩ := fun c₁ c₂ ↦ by
    simp only [Matrix.mul_apply, Fintype.sum_sigma, blockDiagPrimalInvKkt_apply, transpose_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hstep : ∀ k₂ : ιVar i,
        (∑ i' : ιSub, ∑ k₁ : ιVar i', P.couplingGradMatrix x θ c₁ ⟨i', k₁⟩ *
          if h : i' = i then (P.subproblemNLP i').primalInvKKTBlock (globalPrimalProj i' x)
            (augLocalParam i' θ ν lam) (νLoc i') (lamLoc i') k₁ (h ▸ k₂) else 0) =
        ∑ k₁ : ιVar i, P.couplingGradMatrix x θ c₁ ⟨i, k₁⟩ *
          (P.subproblemNLP i).primalInvKKTBlock (globalPrimalProj i x)
            (augLocalParam i θ ν lam) (νLoc i) (lamLoc i) k₁ k₂ := fun k₂ ↦ by
      rw [Finset.sum_eq_single i]; · simp
      · intro i' _ hne; simp [hne]
      · intro hm; exact absurd (Finset.mem_univ i) hm
    simp_rw [hstep, Finset.sum_mul]; exact Finset.sum_comm
  ext (jc | rc) (jc' | rc') <;>
  · rw [hprod]; simp only [Matrix.sum_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, couplingGradMatrix_inl,
      couplingGradMatrix_inr]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Matrix.mul_apply, Finset.mul_sum, mul_assoc]

section MatrixIdentities
variable [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
  [∀ i, Fintype (ιParam i)] [∀ i, DecidableEq (ιParam i)]
  [Fintype ιCouplParam] [DecidableEq ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
  [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
  [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
  {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
  {x : EuclideanSpace ℝ (Sigma ιVar)} {θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}

/-- Separable additive decomposition of the global coupling matrix `couplingMatrix` across all
subproblems. -/
theorem couplingMatrix_eq_sum_localCouplingMatrix [Fintype ιSub] [DecidableEq ιSub]
    (hC2 : P.HasProblemC2Regularity x θ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.couplingMatrix x θ νLoc lamLoc ν lam =
      ∑ i : ιSub, P.localCouplingMatrix i x θ νLoc lamLoc ν lam := by
  have hJX := P.couplingResidualJacX_eq_diag_mul_couplingGradMatrix hC2 lam
  ext (jc | rc) (jc' | rc')
  · simp [localCouplingMatrix_def, hJX, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_sigma, Matrix.one_apply, Matrix.sum_apply, Finset.sum_neg_distrib]
  · simp [localCouplingMatrix_def, hJX, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_sigma, Matrix.one_apply, Matrix.sum_apply, Finset.sum_neg_distrib]
  · simp [localCouplingMatrix_def, hJX, Matrix.mul_apply, Fintype.sum_sum_type,
      Fintype.sum_sigma, Matrix.diagonal_apply, Matrix.sum_apply, Finset.mul_sum,
      Finset.sum_neg_distrib, mul_assoc]
  · simp only [couplingMatrix_inr, Matrix.add_apply, localCouplingMatrix_def, Matrix.sum_apply,
      Matrix.neg_apply, Matrix.fromBlocks_apply₂₂, couplingResidualJacLam_inr, hJX,
      Matrix.diagonal_apply]
    have hmul : (Matrix.fromBlocks (1 : Matrix ιCouplEq ιCouplEq ℝ) 0 0 (Matrix.diagonal lam) *
        P.couplingGradMatrix x θ * P.globalPrimalJacLam x θ νLoc lamLoc ν lam)
        (Sum.inr rc) rc' =
      ∑ i : ιSub, (Matrix.diagonal lam *
        (P.couplIneqJacX i x θ * P.localPrimalJacLam i x θ νLoc lamLoc ν lam)) rc rc' := by
      simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma, Matrix.diagonal_apply,
        Finset.mul_sum, mul_assoc]
    rw [hmul]
    by_cases hrc : rc = rc'
    · subst hrc; simp [Finset.sum_add_distrib, Finset.sum_neg_distrib]
    · simp [hrc, Finset.sum_neg_distrib]

/-- Separable additive decomposition of the global coupling right-hand side `couplingRhs` across all
subproblems. -/
theorem couplingRhs_eq_sum_localCouplingRhs [Fintype ιSub] [DecidableEq ιSub]
    (hC2 : P.HasProblemC2Regularity x θ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.couplingRhs x θ νLoc lamLoc ν lam =
      ∑ i : ιSub, P.localCouplingRhs i x θ νLoc lamLoc ν lam := by
  rw [couplingRhs_def, P.couplingResidualJacX_eq_diag_mul_couplingGradMatrix hC2 lam,
    P.couplingResidualJacParam_eq_sum hC2 lam]
  ext (jc | rc) s
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma, Matrix.one_apply,
      Matrix.sum_apply, Finset.sum_add_distrib]
  · simp [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sigma, Matrix.diagonal_apply,
      Matrix.sum_apply, Finset.mul_sum, Finset.sum_add_distrib, mul_add, mul_assoc]

/-- Under `HasProblemC2Regularity`, `localPrimalJacNu i` equals
`-primalInvKKTBlock * (couplEqJacX i)ᵀ`. -/
theorem localPrimalJacNu_eq (hC2 : P.HasProblemC2Regularity x θ)
    (i : ιSub) (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.localPrimalJacNu i x θ νLoc lamLoc ν lam =
      -((P.subproblemNLP i).primalInvKKTBlock (globalPrimalProj i x)
        (augLocalParam i θ ν lam) (νLoc i) (lamLoc i) * (P.couplEqJacX i x θ)ᵀ) := by
  ext k jc
  simp [localPrimalJacNu_def, localPrimalJac_def, localKktJac_def, Matrix.mul_apply,
    Fintype.sum_sum_type, P.localKktParamJac_nu_eq hC2 i νLoc lamLoc ν lam]

/-- Under `HasProblemC2Regularity`, `localPrimalJacLam i` equals
`-primalInvKKTBlock * (couplIneqJacX i)ᵀ`. -/
theorem localPrimalJacLam_eq (hC2 : P.HasProblemC2Regularity x θ)
    (i : ιSub) (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.localPrimalJacLam i x θ νLoc lamLoc ν lam =
      -((P.subproblemNLP i).primalInvKKTBlock (globalPrimalProj i x)
        (augLocalParam i θ ν lam) (νLoc i) (lamLoc i) * (P.couplIneqJacX i x θ)ᵀ) := by
  ext k rc
  simp [localPrimalJacLam_def, localPrimalJac_def, localKktJac_def, Matrix.mul_apply,
    Fintype.sum_sum_type, P.localKktParamJac_lam_eq hC2 i νLoc lamLoc ν lam]

/-- Corrected global decomposition of `couplingMatrix` via `couplingGradMatrix` and the
block-diagonal primal inverse-KKT matrix `blockDiagPrimalInvKkt`:
`∂C = diag(I, λ) * M_C * GBar * M_Cᵀ - diag(0, F(x, θ_c))`. -/
theorem couplingMatrix_eq_decomp [Fintype ιSub] [DecidableEq ιSub]
    (hC2 : P.HasProblemC2Regularity x θ)
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.couplingMatrix x θ νLoc lamLoc ν lam =
      Matrix.fromBlocks (1 : Matrix ιCouplEq ιCouplEq ℝ) 0 0 (Matrix.diagonal lam) *
        P.couplingGradMatrix x θ *
        P.blockDiagPrimalInvKkt x θ νLoc lamLoc ν lam *
        (P.couplingGradMatrix x θ)ᵀ -
      Matrix.fromBlocks (0 : Matrix ιCouplEq ιCouplEq ℝ) 0 0
        (Matrix.diagonal fun rc ↦
          ∑ i : ιSub, P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ)) := by
  rw [P.couplingMatrix_eq_sum_localCouplingMatrix hC2 νLoc lamLoc ν lam,
    Matrix.mul_assoc (Matrix.fromBlocks (1 : Matrix ιCouplEq ιCouplEq ℝ) 0 0 (Matrix.diagonal lam)),
    Matrix.mul_assoc (Matrix.fromBlocks (1 : Matrix ιCouplEq ιCouplEq ℝ) 0 0 (Matrix.diagonal lam)),
    P.couplingGradMatrix_mul_blockDiag_mul_transpose x θ νLoc lamLoc ν lam, Finset.mul_sum]
  have hdiag_sum : Matrix.fromBlocks (0 : Matrix ιCouplEq ιCouplEq ℝ) 0 0
        (Matrix.diagonal fun rc ↦
          ∑ i : ιSub, P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ)) =
      ∑ i : ιSub, Matrix.fromBlocks (0 : Matrix ιCouplEq ιCouplEq ℝ) 0 0
        (Matrix.diagonal fun rc ↦
          P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ)) := by
    ext (jc | rc) (jc' | rc')
    · simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply]
    · simp [Matrix.sum_apply]
    · by_cases hrc : rc = rc'
      · subst hrc; simp [Matrix.sum_apply]
      · simp [hrc, Matrix.sum_apply]
  rw [hdiag_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [localCouplingMatrix_def, P.localPrimalJacNu_eq hC2 i νLoc lamLoc ν lam,
    P.localPrimalJacLam_eq hC2 i νLoc lamLoc ν lam, Matrix.fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.zero_mul, add_zero, zero_add, Matrix.mul_neg,
    Matrix.fromBlocks_neg, Matrix.fromBlocks_add, neg_neg, neg_zero, neg_add, sub_eq_add_neg]

end MatrixIdentities

end Decompositions

end SeparableCoupledNLP

end Papers.arxiv_2403_01260
