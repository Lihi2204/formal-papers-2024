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

public import Papers.arxiv_2403_01260.Assumptions

/-!
# Local Sensitivity Jacobians and Coupling System Matrix Carriers

Sensitivity matrix carriers for `arXiv:2403.01260v1` (*Decentralized Implicit Differentiation*):

1. **Coupling constraint Jacobians and KKT residual**: primal and parameter Jacobians of subproblem
   coupling terms (`couplEqJacX`, `couplIneqJacX`, `couplEqJacParam`, `couplIneqJacParam`), global
   coupling gradient matrix `couplingGradMatrix`, and coupling KKT residual `couplingResidualMap`
   with its partial Jacobians (`couplingResidualJacX`, `couplingResidualJacLam`,
   `couplingResidualJacParam`).
2. **Subproblem sensitivities and coupling system matrices**: local KKT Jacobians (`localKktJac`,
   `localKktParamJac`), block-diagonal primal inverse-KKT matrix `blockDiagPrimalInvKkt`, local and
   stacked primal sensitivities (`localPrimalJac`, `localPrimalJacTheta`, `localPrimalJacNu`,
   `localPrimalJacLam`, `globalPrimalJacTheta`, `globalPrimalJacNu`, `globalPrimalJacLam`), and
   global/local coupling system matrices and right-hand sides (`couplingMatrix`, `couplingRhs`,
   `localCouplingMatrix`, `localCouplingRhs`).

## Main declarations

- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.couplEqJacX`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.couplIneqJacX`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.couplingGradMatrix`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.couplingResidualMap`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.IsGlobalKKT.couplingResidualMap_eq_zero`.
- `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localKktJac`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localKktParamJac`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.blockDiagPrimalInvKkt`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localPrimalJac`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.couplingMatrix`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.couplingRhs`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localCouplingMatrix`,
  `Papers.«arxiv-2403.01260».SeparableCoupledNLP.localCouplingRhs`.

## Source correspondence

- `body/2.ProblemStatement.tex`:
  - Section II-B (`\label{sec:decentralized_diff}`), Eq. (1) (`\label{eq:local_jac}`), coupling
    residual $C(x^\star, \lambda^\star, \theta_c) = 0$, Eq. (3) (`\label{eq:coupling_gradients}`),
    and Eq. (4) (`\label{eq:coupling_gradients_sum}`): `localPrimalJac`, `localPrimalJacTheta`,
    `localPrimalJacNu`, `localPrimalJacLam`, `couplingResidualMap`, `couplingMatrix`,
    `couplingRhs`, `localCouplingMatrix`, `localCouplingRhs`.
- `Appendices/Proof.tex`:
  - Appendix A-B (`\label{eq:decomp}`): `couplingGradMatrix`, `blockDiagPrimalInvKkt`.
-/

@[expose] public section

namespace Papers.arxiv_2403_01260

open Filter Set Matrix Optimization
open scoped Topology BigOperators InnerProductSpace ContDiff

namespace SeparableCoupledNLP

/-! ### 1. Coupling Constraint Jacobians and KKT Residual -/

section CouplingConstraintJac
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
  (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)

/-- Subproblem `i`'s primal Jacobian `∂_{x_i} H_i(x_i, θ_c)`. -/
noncomputable def couplEqJacX [∀ i, DecidableEq (ιVar i)] (i : ιSub)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    Matrix ιCouplEq (ιVar i) ℝ :=
  Matrix.of fun jc k ↦ fderiv ℝ (fun yi ↦ P.couplEqTerm i jc yi (couplParamProj θ))
    (globalPrimalProj i x) (EuclideanSpace.single k 1)
@[simp, grind =] theorem couplEqJacX_apply [∀ i, DecidableEq (ιVar i)] (i : ιSub)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (jc : ιCouplEq) (k : ιVar i) :
    P.couplEqJacX i x θ jc k = fderiv ℝ (fun yi ↦ P.couplEqTerm i jc yi (couplParamProj θ))
      (globalPrimalProj i x) (EuclideanSpace.single k 1) := rfl

/-- Subproblem `i`'s primal Jacobian `∂_{x_i} F_i(x_i, θ_c)`. -/
noncomputable def couplIneqJacX [∀ i, DecidableEq (ιVar i)] (i : ιSub)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    Matrix ιCouplIneq (ιVar i) ℝ :=
  Matrix.of fun rc k ↦ fderiv ℝ (fun yi ↦ P.couplIneqTerm i rc yi (couplParamProj θ))
    (globalPrimalProj i x) (EuclideanSpace.single k 1)
@[simp, grind =] theorem couplIneqJacX_apply [∀ i, DecidableEq (ιVar i)] (i : ιSub)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (rc : ιCouplIneq) (k : ιVar i) :
    P.couplIneqJacX i x θ rc k = fderiv ℝ (fun yi ↦ P.couplIneqTerm i rc yi (couplParamProj θ))
      (globalPrimalProj i x) (EuclideanSpace.single k 1) := rfl

/-- Subproblem `i`'s direct parameter Jacobian `∂_θ (θ' ↦ H_i(x_i, θ'_c))`. -/
noncomputable def couplEqJacParam [DecidableEq ιSub] [∀ i, DecidableEq (ιParam i)]
    [DecidableEq ιCouplParam] (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    Matrix ιCouplEq (Sigma ιParam ⊕ ιCouplParam) ℝ :=
  Matrix.of fun jc s ↦ fderiv ℝ
    (fun θ' ↦ P.couplEqTerm i jc (globalPrimalProj i x) (couplParamProj θ')) θ
    (EuclideanSpace.single s 1)
@[simp, grind =] theorem couplEqJacParam_apply [DecidableEq ιSub] [∀ i, DecidableEq (ιParam i)]
    [DecidableEq ιCouplParam] (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (jc : ιCouplEq) (s : Sigma ιParam ⊕ ιCouplParam) :
    P.couplEqJacParam i x θ jc s = fderiv ℝ
      (fun θ' ↦ P.couplEqTerm i jc (globalPrimalProj i x) (couplParamProj θ')) θ
      (EuclideanSpace.single s 1) := rfl

/-- Subproblem `i`'s direct parameter Jacobian `∂_θ (θ' ↦ F_i(x_i, θ'_c))`. -/
noncomputable def couplIneqJacParam [DecidableEq ιSub] [∀ i, DecidableEq (ιParam i)]
    [DecidableEq ιCouplParam] (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    Matrix ιCouplIneq (Sigma ιParam ⊕ ιCouplParam) ℝ :=
  Matrix.of fun rc s ↦ fderiv ℝ
    (fun θ' ↦ P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ')) θ
    (EuclideanSpace.single s 1)
@[simp, grind =] theorem couplIneqJacParam_apply [DecidableEq ιSub] [∀ i, DecidableEq (ιParam i)]
    [DecidableEq ιCouplParam] (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (rc : ιCouplIneq) (s : Sigma ιParam ⊕ ιCouplParam) :
    P.couplIneqJacParam i x θ rc s = fderiv ℝ
      (fun θ' ↦ P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ')) θ
      (EuclideanSpace.single s 1) := rfl

/-- Global coupling constraint gradient matrix `M_C = [∂_x H; ∂_x F]` mapping global primal
directions `Sigma ιVar` to coupling constraint variations `ιCouplEq ⊕ ιCouplIneq`. -/
noncomputable def couplingGradMatrix [∀ i, DecidableEq (ιVar i)]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιVar) ℝ :=
  Matrix.of fun c p ↦ (match c with
    | Sum.inl jc => P.couplEqJacX p.1 x θ jc p.2
    | Sum.inr rc => P.couplIneqJacX p.1 x θ rc p.2)
@[simp, grind =] theorem couplingGradMatrix_inl [∀ i, DecidableEq (ιVar i)]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (jc : ιCouplEq) (p : Sigma ιVar) :
    P.couplingGradMatrix x θ (Sum.inl jc) p = P.couplEqJacX p.1 x θ jc p.2 := rfl
@[simp, grind =] theorem couplingGradMatrix_inr [∀ i, DecidableEq (ιVar i)]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (rc : ιCouplIneq) (p : Sigma ιVar) :
    P.couplingGradMatrix x θ (Sum.inr rc) p = P.couplIneqJacX p.1 x θ rc p.2 := rfl

/-- Coupling KKT residual map `C(x, λ, θ) = [∑_i H_i(x_i, θ_c); diag(λ) ∑_i F_i(x_i, θ_c)]` on
`(ιCouplEq ⊕ ιCouplIneq) → ℝ`. -/
def couplingResidualMap [Fintype ιSub] (x : EuclideanSpace ℝ (Sigma ιVar))
    (lam : ιCouplIneq → ℝ) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    (ιCouplEq ⊕ ιCouplIneq) → ℝ :=
  Sum.elim
    (fun jc ↦ ∑ i : ιSub, P.couplEqTerm i jc (globalPrimalProj i x) (couplParamProj θ))
    (fun rc ↦ lam rc * ∑ i : ιSub, P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ))
@[simp, grind =] theorem couplingResidualMap_inl [Fintype ιSub]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (lam : ιCouplIneq → ℝ)
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) (jc : ιCouplEq) :
    P.couplingResidualMap x lam θ (Sum.inl jc) =
      ∑ i : ιSub, P.couplEqTerm i jc (globalPrimalProj i x) (couplParamProj θ) := rfl
@[simp, grind =] theorem couplingResidualMap_inr [Fintype ιSub]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (lam : ιCouplIneq → ℝ)
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) (rc : ιCouplIneq) :
    P.couplingResidualMap x lam θ (Sum.inr rc) =
      lam rc * ∑ i : ιSub, P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ) := rfl

theorem IsGlobalKKT.couplingResidualMap_eq_zero [Fintype ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, Fintype (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)] [Fintype ιCouplEq] [Fintype ιCouplIneq]
    {P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq}
    {x₀ : EuclideanSpace ℝ (Sigma ιVar)} {θ₀ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)}
    {νLoc₀ : ∀ i, ιLocEq i → ℝ} {lamLoc₀ : ∀ i, ιLocIneq i → ℝ}
    {ν₀ : ιCouplEq → ℝ} {lam₀ : ιCouplIneq → ℝ}
    (hkkt : P.IsGlobalKKT x₀ θ₀ νLoc₀ lamLoc₀ ν₀ lam₀) :
    P.couplingResidualMap x₀ lam₀ θ₀ = 0 := by
  ext (jc | rc)
  · exact hkkt.eqCon_eq_zero (Sum.inr jc)
  · exact hkkt.compl_slackness (Sum.inr rc)

/-- Primal Jacobian `∂_x C(x, λ, θ)` of `couplingResidualMap`. -/
noncomputable def couplingResidualJacX [Fintype ιSub] [DecidableEq ιSub]
    [∀ i, DecidableEq (ιVar i)] (x : EuclideanSpace ℝ (Sigma ιVar)) (lam : ιCouplIneq → ℝ)
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιVar) ℝ :=
  Matrix.of fun c p ↦
    fderiv ℝ (fun x' ↦ P.couplingResidualMap x' lam θ c) x (EuclideanSpace.single p 1)
@[simp, grind =] theorem couplingResidualJacX_apply [Fintype ιSub] [DecidableEq ιSub]
    [∀ i, DecidableEq (ιVar i)] (x : EuclideanSpace ℝ (Sigma ιVar)) (lam : ιCouplIneq → ℝ)
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (c : ιCouplEq ⊕ ιCouplIneq) (p : Sigma ιVar) :
    P.couplingResidualJacX x lam θ c p =
      fderiv ℝ (fun x' ↦ P.couplingResidualMap x' lam θ c) x (EuclideanSpace.single p 1) := rfl

/-- Multiplier Jacobian `∂_λ C(x, λ, θ)` of `couplingResidualMap`. -/
def couplingResidualJacLam [Fintype ιSub] [DecidableEq ιCouplIneq]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) ιCouplIneq ℝ :=
  Matrix.of fun c rc ↦ (match c with
    | Sum.inl _ => 0
    | Sum.inr rc' => if rc' = rc then
        ∑ i : ιSub, P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ) else 0)
@[simp, grind =] theorem couplingResidualJacLam_inl [Fintype ιSub] [DecidableEq ιCouplIneq]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (jc : ιCouplEq) (rc : ιCouplIneq) :
    P.couplingResidualJacLam x θ (Sum.inl jc) rc = 0 := rfl
@[simp, grind =] theorem couplingResidualJacLam_inr [Fintype ιSub] [DecidableEq ιCouplIneq]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (rc' rc : ιCouplIneq) :
    P.couplingResidualJacLam x θ (Sum.inr rc') rc = if rc' = rc then
      ∑ i : ιSub, P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ) else 0 := rfl

/-- Direct parameter Jacobian `∂_θ C(x, λ, θ)` of `couplingResidualMap`. -/
noncomputable def couplingResidualJacParam [Fintype ιSub] [DecidableEq ιSub]
    [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (lam : ιCouplIneq → ℝ)
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam)) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ :=
  Matrix.of fun c s ↦
    fderiv ℝ (fun θ' ↦ P.couplingResidualMap x lam θ' c) θ (EuclideanSpace.single s 1)
@[simp, grind =] theorem couplingResidualJacParam_apply [Fintype ιSub] [DecidableEq ιSub]
    [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (lam : ιCouplIneq → ℝ)
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (c : ιCouplEq ⊕ ιCouplIneq) (s : Sigma ιParam ⊕ ιCouplParam) :
    P.couplingResidualJacParam x lam θ c s =
      fderiv ℝ (fun θ' ↦ P.couplingResidualMap x lam θ' c) θ (EuclideanSpace.single s 1) := rfl

end CouplingConstraintJac

/-! ### 2. Subproblem Sensitivities and Global/Local Coupling System Matrices -/

section SubproblemSensitivity
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
  [∀ i, DecidableEq (ιVar i)] [∀ i, Fintype (ιLocEq i)] [∀ i, Fintype (ιLocIneq i)]
  [Fintype ιCouplEq] [Fintype ιCouplIneq]
  (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)

/-- Local KKT Jacobian matrix `∂_{z_i} G_i` of subproblem `i` at `(x, θ, νLoc, lamLoc, ν, lam)`. -/
noncomputable def localKktJac [∀ i, DecidableEq (ιLocIneq i)] (i : ιSub)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    Matrix (ιVar i ⊕ ιLocEq i ⊕ ιLocIneq i) (ιVar i ⊕ ιLocEq i ⊕ ιLocIneq i) ℝ :=
  (P.subproblemNLP i).kktJacobianMatrix (globalPrimalProj i x) (augLocalParam i θ ν lam)
    (νLoc i) (lamLoc i)
theorem localKktJac_def [∀ i, DecidableEq (ιLocIneq i)] (i : ιSub)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.localKktJac i x θ νLoc lamLoc ν lam =
      (P.subproblemNLP i).kktJacobianMatrix (globalPrimalProj i x) (augLocalParam i θ ν lam)
        (νLoc i) (lamLoc i) := rfl

/-- Local parameter KKT Jacobian matrix `∂_{θBar_i} G_i` of subproblem `i`. -/
noncomputable def localKktParamJac [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
    [DecidableEq ιCouplEq] [DecidableEq ιCouplIneq] (i : ιSub)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    Matrix (ιVar i ⊕ ιLocEq i ⊕ ιLocIneq i)
      (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) ℝ :=
  (P.subproblemNLP i).kktParamJacobianMatrix (globalPrimalProj i x) (augLocalParam i θ ν lam)
    (νLoc i) (lamLoc i)
theorem localKktParamJac_def [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
    [DecidableEq ιCouplEq] [DecidableEq ιCouplIneq] (i : ιSub)
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.localKktParamJac i x θ νLoc lamLoc ν lam =
      (P.subproblemNLP i).kktParamJacobianMatrix (globalPrimalProj i x) (augLocalParam i θ ν lam)
        (νLoc i) (lamLoc i) := rfl

/-- Block-diagonal primal inverse-KKT matrix `GBar` whose `i`-th diagonal block is
`(P.subproblemNLP i).primalInvKKTBlock`. -/
noncomputable def blockDiagPrimalInvKkt [DecidableEq ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, DecidableEq (ιLocEq i)] [∀ i, DecidableEq (ιLocIneq i)]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) : Matrix (Sigma ιVar) (Sigma ιVar) ℝ :=
  Matrix.of fun p q ↦ if h : p.1 = q.1 then
    (P.subproblemNLP p.1).primalInvKKTBlock (globalPrimalProj p.1 x)
      (augLocalParam p.1 θ ν lam) (νLoc p.1) (lamLoc p.1) p.2 (h ▸ q.2) else 0
@[simp, grind =] theorem blockDiagPrimalInvKkt_apply [DecidableEq ιSub] [∀ i, Fintype (ιVar i)]
    [∀ i, DecidableEq (ιLocEq i)] [∀ i, DecidableEq (ιLocIneq i)]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (p q : Sigma ιVar) :
    P.blockDiagPrimalInvKkt x θ νLoc lamLoc ν lam p q = if h : p.1 = q.1 then
      (P.subproblemNLP p.1).primalInvKKTBlock (globalPrimalProj p.1 x)
        (augLocalParam p.1 θ ν lam) (νLoc p.1) (lamLoc p.1) p.2 (h ▸ q.2) else 0 := rfl

end SubproblemSensitivity

section CouplingSystemMatrices
variable {ιSub : Type*} {ιVar ιParam : ιSub → Type*} {ιCouplParam : Type*}
  {ιLocEq ιLocIneq : ιSub → Type*} {ιCouplEq ιCouplIneq : Type*}
  [∀ i, Fintype (ιVar i)] [∀ i, DecidableEq (ιVar i)]
  [∀ i, DecidableEq (ιParam i)] [DecidableEq ιCouplParam]
  [∀ i, Fintype (ιLocEq i)] [∀ i, DecidableEq (ιLocEq i)]
  [∀ i, Fintype (ιLocIneq i)] [∀ i, DecidableEq (ιLocIneq i)]
  [Fintype ιCouplEq] [DecidableEq ιCouplEq] [Fintype ιCouplIneq] [DecidableEq ιCouplIneq]
  (P : SeparableCoupledNLP ιSub ιVar ιParam ιCouplParam ιLocEq ιLocIneq ιCouplEq ιCouplIneq)

/-- Local primal sensitivity matrix `∂_{θBar_i} x_i* = -[I_{n_i}, 0] (∂_{z_i} G_i)⁻¹ ∂_{θBar_i} G_i`
of subproblem `i` with respect to its augmented local parameter vector `[θ_i, θ_c, ν, λ]`. -/
noncomputable def localPrimalJac (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    Matrix (ιVar i) (ιParam i ⊕ ιCouplParam ⊕ ιCouplEq ⊕ ιCouplIneq) ℝ :=
  (-(P.localKktJac i x θ νLoc lamLoc ν lam)⁻¹ *
    P.localKktParamJac i x θ νLoc lamLoc ν lam).submatrix Sum.inl id
theorem localPrimalJac_def (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.localPrimalJac i x θ νLoc lamLoc ν lam = (-(P.localKktJac i x θ νLoc lamLoc ν lam)⁻¹ *
      P.localKktParamJac i x θ νLoc lamLoc ν lam).submatrix Sum.inl id := rfl

/-- Direct parameter sensitivity block `∂_θ x_i*` extended by zero outside `(θ_i, θ_c)`. -/
noncomputable def localPrimalJacTheta [DecidableEq ιSub] [∀ i, Fintype (ιParam i)]
    [Fintype ιCouplParam] (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    Matrix (ιVar i) (Sigma ιParam ⊕ ιCouplParam) ℝ :=
  P.localPrimalJac i x θ νLoc lamLoc ν lam * thetaToAugMatrix i
theorem localPrimalJacTheta_def [DecidableEq ιSub] [∀ i, Fintype (ιParam i)] [Fintype ιCouplParam]
    (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.localPrimalJacTheta i x θ νLoc lamLoc ν lam =
      P.localPrimalJac i x θ νLoc lamLoc ν lam * thetaToAugMatrix i := rfl

/-- Coupling equality multiplier sensitivity block `∂_ν x_i*`. -/
noncomputable def localPrimalJacNu (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) : Matrix (ιVar i) ιCouplEq ℝ :=
  (P.localPrimalJac i x θ νLoc lamLoc ν lam).submatrix id (Sum.inr ∘ Sum.inr ∘ Sum.inl)
theorem localPrimalJacNu_def (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.localPrimalJacNu i x θ νLoc lamLoc ν lam =
      (P.localPrimalJac i x θ νLoc lamLoc ν lam).submatrix id (Sum.inr ∘ Sum.inr ∘ Sum.inl) := rfl

/-- Coupling inequality multiplier sensitivity block `∂_λ x_i*`. -/
noncomputable def localPrimalJacLam (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) : Matrix (ιVar i) ιCouplIneq ℝ :=
  (P.localPrimalJac i x θ νLoc lamLoc ν lam).submatrix id (Sum.inr ∘ Sum.inr ∘ Sum.inr)
theorem localPrimalJacLam_def (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.localPrimalJacLam i x θ νLoc lamLoc ν lam =
      (P.localPrimalJac i x θ νLoc lamLoc ν lam).submatrix id (Sum.inr ∘ Sum.inr ∘ Sum.inr) := rfl

/-- Stacked global primal sensitivity block `∂_θ x*` wrt global parameters `θ`. -/
noncomputable def globalPrimalJacTheta [DecidableEq ιSub] [∀ i, Fintype (ιParam i)]
    [Fintype ιCouplParam] (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    Matrix (Sigma ιVar) (Sigma ιParam ⊕ ιCouplParam) ℝ :=
  Matrix.of fun p s ↦ P.localPrimalJacTheta p.1 x θ νLoc lamLoc ν lam p.2 s
@[simp, grind =] theorem globalPrimalJacTheta_apply [DecidableEq ιSub] [∀ i, Fintype (ιParam i)]
    [Fintype ιCouplParam] (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)
    (p : Sigma ιVar) (s : Sigma ιParam ⊕ ιCouplParam) :
    P.globalPrimalJacTheta x θ νLoc lamLoc ν lam p s =
      P.localPrimalJacTheta p.1 x θ νLoc lamLoc ν lam p.2 s := rfl

/-- Stacked global primal sensitivity block `∂_ν x*` wrt equality coupling multipliers `ν`. -/
noncomputable def globalPrimalJacNu (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) : Matrix (Sigma ιVar) ιCouplEq ℝ :=
  Matrix.of fun p jc ↦ P.localPrimalJacNu p.1 x θ νLoc lamLoc ν lam p.2 jc
@[simp, grind =] theorem globalPrimalJacNu_apply (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (p : Sigma ιVar) (jc : ιCouplEq) :
    P.globalPrimalJacNu x θ νLoc lamLoc ν lam p jc =
      P.localPrimalJacNu p.1 x θ νLoc lamLoc ν lam p.2 jc := rfl

/-- Stacked global primal sensitivity block `∂_λ x*` wrt inequality coupling multipliers `λ`. -/
noncomputable def globalPrimalJacLam (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) : Matrix (Sigma ιVar) ιCouplIneq ℝ :=
  Matrix.of fun p rc ↦ P.localPrimalJacLam p.1 x θ νLoc lamLoc ν lam p.2 rc
@[simp, grind =] theorem globalPrimalJacLam_apply (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (p : Sigma ιVar) (rc : ιCouplIneq) :
    P.globalPrimalJacLam x θ νLoc lamLoc ν lam p rc =
      P.localPrimalJacLam p.1 x θ νLoc lamLoc ν lam p.2 rc := rfl

/-- Global coupling system matrix `∂C = -[∂_x C ∂_ν x, ∂_x C ∂_λ x + ∂_λ C]` on
`ιCouplEq ⊕ ιCouplIneq`. -/
noncomputable def couplingMatrix [Fintype ιSub] [DecidableEq ιSub]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) (ιCouplEq ⊕ ιCouplIneq) ℝ :=
  Neg.neg <| Matrix.of fun r c ↦ (match c with
    | Sum.inl jc =>
        (P.couplingResidualJacX x lam θ * P.globalPrimalJacNu x θ νLoc lamLoc ν lam) r jc
    | Sum.inr rc =>
        (P.couplingResidualJacX x lam θ * P.globalPrimalJacLam x θ νLoc lamLoc ν lam +
          P.couplingResidualJacLam x θ) r rc)
@[simp, grind =] theorem couplingMatrix_inl [Fintype ιSub] [DecidableEq ιSub]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (r : ιCouplEq ⊕ ιCouplIneq) (jc : ιCouplEq) :
    P.couplingMatrix x θ νLoc lamLoc ν lam r (Sum.inl jc) =
      -(P.couplingResidualJacX x lam θ * P.globalPrimalJacNu x θ νLoc lamLoc ν lam) r jc := rfl
@[simp, grind =] theorem couplingMatrix_inr [Fintype ιSub] [DecidableEq ιSub]
    (x : EuclideanSpace ℝ (Sigma ιVar)) (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) (r : ιCouplEq ⊕ ιCouplIneq) (rc : ιCouplIneq) :
    P.couplingMatrix x θ νLoc lamLoc ν lam r (Sum.inr rc) =
      -(P.couplingResidualJacX x lam θ * P.globalPrimalJacLam x θ νLoc lamLoc ν lam +
        P.couplingResidualJacLam x θ) r rc := rfl

/-- Global coupling system right-hand side `q = ∂_x C ∂_θ x + ∂_θ C`. -/
noncomputable def couplingRhs [Fintype ιSub] [DecidableEq ιSub] [∀ i, Fintype (ιParam i)]
    [Fintype ιCouplParam] (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ :=
  P.couplingResidualJacX x lam θ * P.globalPrimalJacTheta x θ νLoc lamLoc ν lam +
    P.couplingResidualJacParam x lam θ
theorem couplingRhs_def [Fintype ιSub] [DecidableEq ιSub] [∀ i, Fintype (ιParam i)]
    [Fintype ιCouplParam] (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.couplingRhs x θ νLoc lamLoc ν lam =
      P.couplingResidualJacX x lam θ * P.globalPrimalJacTheta x θ νLoc lamLoc ν lam +
        P.couplingResidualJacParam x lam θ := rfl

/-- Local coupling matrix summand `∂C_i` contributed by subproblem `i`. -/
noncomputable def localCouplingMatrix (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) (ιCouplEq ⊕ ιCouplIneq) ℝ :=
  Neg.neg <| Matrix.fromBlocks
    (P.couplEqJacX i x θ * P.localPrimalJacNu i x θ νLoc lamLoc ν lam)
    (P.couplEqJacX i x θ * P.localPrimalJacLam i x θ νLoc lamLoc ν lam)
    (Matrix.diagonal lam * (P.couplIneqJacX i x θ * P.localPrimalJacNu i x θ νLoc lamLoc ν lam))
    (Matrix.diagonal lam * (P.couplIneqJacX i x θ * P.localPrimalJacLam i x θ νLoc lamLoc ν lam) +
      Matrix.diagonal fun rc ↦ P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ))
theorem localCouplingMatrix_def (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    P.localCouplingMatrix i x θ νLoc lamLoc ν lam =
      -(Matrix.fromBlocks
        (P.couplEqJacX i x θ * P.localPrimalJacNu i x θ νLoc lamLoc ν lam)
        (P.couplEqJacX i x θ * P.localPrimalJacLam i x θ νLoc lamLoc ν lam)
        (Matrix.diagonal lam *
          (P.couplIneqJacX i x θ * P.localPrimalJacNu i x θ νLoc lamLoc ν lam))
        (Matrix.diagonal lam *
          (P.couplIneqJacX i x θ * P.localPrimalJacLam i x θ νLoc lamLoc ν lam) +
          Matrix.diagonal fun rc ↦
            P.couplIneqTerm i rc (globalPrimalProj i x) (couplParamProj θ))) := rfl

/-- Local coupling right-hand side summand `q_i` contributed by subproblem `i`. -/
noncomputable def localCouplingRhs [DecidableEq ιSub] [∀ i, Fintype (ιParam i)]
    [Fintype ιCouplParam] (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ) :
    Matrix (ιCouplEq ⊕ ιCouplIneq) (Sigma ιParam ⊕ ιCouplParam) ℝ :=
  Matrix.of fun r s ↦ (match r with
    | Sum.inl jc =>
        (P.couplEqJacX i x θ * P.localPrimalJacTheta i x θ νLoc lamLoc ν lam +
          P.couplEqJacParam i x θ) jc s
    | Sum.inr rc =>
        (Matrix.diagonal lam *
          (P.couplIneqJacX i x θ * P.localPrimalJacTheta i x θ νLoc lamLoc ν lam +
            P.couplIneqJacParam i x θ)) rc s)
@[simp, grind =] theorem localCouplingRhs_inl [DecidableEq ιSub] [∀ i, Fintype (ιParam i)]
    [Fintype ιCouplParam] (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)
    (jc : ιCouplEq) (s : Sigma ιParam ⊕ ιCouplParam) :
    P.localCouplingRhs i x θ νLoc lamLoc ν lam (Sum.inl jc) s =
      (P.couplEqJacX i x θ * P.localPrimalJacTheta i x θ νLoc lamLoc ν lam +
        P.couplEqJacParam i x θ) jc s := rfl
@[simp, grind =] theorem localCouplingRhs_inr [DecidableEq ιSub] [∀ i, Fintype (ιParam i)]
    [Fintype ιCouplParam] (i : ιSub) (x : EuclideanSpace ℝ (Sigma ιVar))
    (θ : EuclideanSpace ℝ (Sigma ιParam ⊕ ιCouplParam))
    (νLoc : ∀ i, ιLocEq i → ℝ) (lamLoc : ∀ i, ιLocIneq i → ℝ)
    (ν : ιCouplEq → ℝ) (lam : ιCouplIneq → ℝ)
    (rc : ιCouplIneq) (s : Sigma ιParam ⊕ ιCouplParam) :
    P.localCouplingRhs i x θ νLoc lamLoc ν lam (Sum.inr rc) s =
      (Matrix.diagonal lam *
        (P.couplIneqJacX i x θ * P.localPrimalJacTheta i x θ νLoc lamLoc ν lam +
          P.couplIneqJacParam i x θ)) rc s := rfl

end CouplingSystemMatrices

end SeparableCoupledNLP

end Papers.arxiv_2403_01260
