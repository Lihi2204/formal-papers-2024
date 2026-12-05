module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lianghao Cao, Thomas O'Leary-Roseberry,
   Omar Ghattas, "Derivative-informed neural operator acceleration of geometric MCMC for
   infinite-dimensional Bayesian inverse problems", arXiv:2403.08220v2,
   https://arxiv.org/abs/2403.08220. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_08220.ReducedBasis

import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import TauCeti.Analysis.OperatorIdeal.Family.Carrier

/-!
# Surrogate Reduced Geometry and Position-Dependent Woodbury Operators

Formalization of Sections 5.1–5.2 of Cao, O'Leary-Roseberry, and Ghattas (`arXiv:2403.08220v2`):
1. Surrogate reduced data misfit, reduced prior-preconditioned gradient (ppg), and reduced
   prior-preconditioned Gauss–Newton Hessian (ppGNH) (`surrogateReducedMisfit`,
   `surrogateReducedPPG`, `surrogateReducedPPGNH`, `dataMisfit_rbDINO_eq_surrogateReducedMisfit`,
   `ppg_rbDINO_eq_paramDecoder_surrogateReducedPPG`, `ppGNH_rbDINO_eq_surrogateReducedPPGNH`).
2. Diagonal reduced operators, position-dependent encoder/decoder, Woodbury surrogate local
   posterior covariance, and surrogate mMALA drift (`diagOp`, `posDecoder`, `posDecoderM`,
   `posEncoderCM`, `posEncoderM`, `surrogateLocalPostCov`,
   `surrogateLocalPostCov_eq_localPostCov`, `surrogateMmalaDrift`,
   `surrogateMmalaDrift_eq_mmalaDrift_on_cm`).
-/

public section

noncomputable section

open InnerProductSpace
open scoped InnerProduct Real RealInnerProductSpace

namespace Papers.arxiv_2403_08220

private lemma clm_one_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    (1 : F →L[ℝ] F) ∘L T = T := by
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

private lemma clm_comp_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    T ∘L (1 : E →L[ℝ] E) = T := by
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-! ### Section 1: Surrogate Reduced Misfit, ppg, and ppGNH -/

section SurrogateApproximation
variable {d_y r : ℕ}
local notation "R_r" => EuclideanSpace ℝ (Fin r)
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- The surrogate reduced data misfit
`\widetilde{\Phi_r^y}(m_r) = \frac{1}{2} ‖V^* y - f_{NN}(m_r)‖^2` (`sec_05.tex:9`). -/
def surrogateReducedMisfit (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (fNN : R_r → Y_obs) (y : Y_obs) (m_r : R_r) : ℝ :=
  (1 / 2 : ℝ) * ‖obsBasisAdjoint C_n_inv v y - fNN m_r‖ ^ 2

/-- Definitional unfolding of `surrogateReducedMisfit`. -/
theorem surrogateReducedMisfit_def (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (fNN : R_r → Y_obs) (y : Y_obs) :
    surrogateReducedMisfit C_n_inv v fNN y =
      fun m_r ↦ (1 / 2 : ℝ) * ‖obsBasisAdjoint C_n_inv v y - fNN m_r‖ ^ 2 := by rfl

/-- Pointwise evaluation of `surrogateReducedMisfit`. -/
@[simp, grind =] theorem surrogateReducedMisfit_apply (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (fNN : R_r → Y_obs) (y : Y_obs) (m_r : R_r) :
    surrogateReducedMisfit C_n_inv v fNN y m_r =
      (1 / 2 : ℝ) * ‖obsBasisAdjoint C_n_inv v y - fNN m_r‖ ^ 2 := by rfl

/-- Nonnegativity of `surrogateReducedMisfit`. -/
theorem surrogateReducedMisfit_nonneg (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (fNN : R_r → Y_obs) (y : Y_obs) (m_r : R_r) :
    0 ≤ surrogateReducedMisfit C_n_inv v fNN y m_r := by
  rw [surrogateReducedMisfit_apply]; positivity

/-- Exact reduction of the DINO surrogate data misfit to `surrogateReducedMisfit`
(`sec_05.tex:8-9`). -/
theorem dataMisfit_rbDINO_eq_surrogateReducedMisfit {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] {C_n_inv : Y_obs →L[ℝ] Y_obs} {v : Fin d_y → Y_obs}
    (hv : IsObsONB C_n_inv v) (fNN : R_r → Y_obs) (E_r : M →L[ℝ] R_r) (y : Y_obs) (m : M) :
    dataMisfit C_n_inv (rbDINO v fNN E_r) y m =
      surrogateReducedMisfit C_n_inv v fNN y (E_r m) := by
  rw [dataMisfit_apply, rbDINO_apply, obsWeightedNormSq_eq_norm_obsBasisAdjoint hv, map_sub,
    ← ContinuousLinearMap.comp_apply (obsBasisAdjoint C_n_inv v),
    obsBasisAdjoint_comp_obsBasisOp hv, one_apply_eq_self, surrogateReducedMisfit_apply]

/-- The surrogate reduced prior-preconditioned gradient (repaired residual sign consistent with
`eq:ppg` and `sec_05.tex:15`):
`\widetilde{g_r}(m_r) = (J_{f_{NN}}(m_r))† (f_{NN}(m_r) - V^* y)`. -/
def surrogateReducedPPG (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (fNN : R_r → Y_obs) (JfNN : R_r → R_r →L[ℝ] Y_obs) (y : Y_obs) (m_r : R_r) : R_r :=
  ((JfNN m_r)†) (fNN m_r - obsBasisAdjoint C_n_inv v y)

/-- Definitional unfolding of `surrogateReducedPPG`. -/
theorem surrogateReducedPPG_def (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (fNN : R_r → Y_obs) (JfNN : R_r → R_r →L[ℝ] Y_obs) (y : Y_obs) :
    surrogateReducedPPG C_n_inv v fNN JfNN y =
      fun m_r ↦ ((JfNN m_r)†) (fNN m_r - obsBasisAdjoint C_n_inv v y) := by rfl

/-- Pointwise evaluation of `surrogateReducedPPG`. -/
@[simp, grind =] theorem surrogateReducedPPG_apply (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (fNN : R_r → Y_obs) (JfNN : R_r → R_r →L[ℝ] Y_obs) (y : Y_obs)
    (m_r : R_r) :
    surrogateReducedPPG C_n_inv v fNN JfNN y m_r =
      ((JfNN m_r)†) (fNN m_r - obsBasisAdjoint C_n_inv v y) := by rfl

/-- Exact factorization of the DINO surrogate prior-preconditioned gradient through `paramDecoder`
(`sec_05.tex:15`). -/
theorem ppg_rbDINO_eq_paramDecoder_surrogateReducedPPG {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v) (fNN : R_r → Y_obs)
    (JfNN : R_r → R_r →L[ℝ] Y_obs) (ψ : Fin r → CMParamSpace C_pr) (E_r : M →L[ℝ] R_r)
    (y : Y_obs) (m : M) :
    ppg C_pr C_n_inv (rbDINO v fNN E_r) (rbDINOStochDeriv v JfNN ψ E_r) y m =
      paramDecoder ψ (surrogateReducedPPG C_n_inv v fNN JfNN y (E_r m)) := by
  rw [ppg_def, stochasticAdjoint_rbDINOStochDeriv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, rbDINO_apply, map_sub,
    ← ContinuousLinearMap.comp_apply (obsBasisAdjoint C_n_inv v),
    obsBasisAdjoint_comp_obsBasisOp hv, one_apply_eq_self, surrogateReducedPPG_apply]

/-- The surrogate reduced prior-preconditioned Gauss–Newton Hessian
`\widetilde{H_r}(m_r) = (J_{f_{NN}}(m_r))† ∘L J_{f_{NN}}(m_r)` (`eq:surrogate_rppgnh`). -/
def surrogateReducedPPGNH (JfNN : R_r → R_r →L[ℝ] Y_obs) (m_r : R_r) : R_r →L[ℝ] R_r :=
  (JfNN m_r)† ∘L JfNN m_r

/-- Definitional unfolding of `surrogateReducedPPGNH`. -/
theorem surrogateReducedPPGNH_def (JfNN : R_r → R_r →L[ℝ] Y_obs) (m_r : R_r) :
    surrogateReducedPPGNH JfNN m_r = (JfNN m_r)† ∘L JfNN m_r := by rfl

/-- Pointwise evaluation of `surrogateReducedPPGNH`. -/
@[simp, grind =] theorem surrogateReducedPPGNH_apply (JfNN : R_r → R_r →L[ℝ] Y_obs)
    (m_r x : R_r) :
    surrogateReducedPPGNH JfNN m_r x = ((JfNN m_r)†) (JfNN m_r x) := by rfl

/-- Exact factorization of the DINO surrogate ppGNH through `paramDecoder` and `paramEncoderCM`
(`sec_05.tex:22`). -/
theorem ppGNH_rbDINO_eq_surrogateReducedPPGNH {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v) (JfNN : R_r → R_r →L[ℝ] Y_obs)
    (ψ : Fin r → CMParamSpace C_pr) (E_r : M →L[ℝ] R_r) (m : M) :
    ppGNH C_pr C_n_inv (rbDINOStochDeriv v JfNN ψ E_r) m =
      paramDecoder ψ ∘L surrogateReducedPPGNH JfNN (E_r m) ∘L paramEncoderCM ψ := by
  rw [ppGNH_def, stochasticAdjoint_rbDINOStochDeriv, rbDINOStochDeriv_def,
    surrogateReducedPPGNH_def]
  simp only [ContinuousLinearMap.comp_assoc]
  rw [← ContinuousLinearMap.comp_assoc (obsBasisAdjoint C_n_inv v) (obsBasisOp v),
    obsBasisAdjoint_comp_obsBasisOp hv, clm_one_comp]

/-- Positivity of `surrogateReducedPPGNH`. -/
theorem isPositive_surrogateReducedPPGNH (JfNN : R_r → R_r →L[ℝ] Y_obs) (m_r : R_r) :
    (surrogateReducedPPGNH JfNN m_r).IsPositive := by
  have h1 : surrogateReducedPPGNH JfNN m_r =
      (JfNN m_r)† ∘L (1 : Y_obs →L[ℝ] Y_obs) ∘L JfNN m_r := by
    rw [surrogateReducedPPGNH_def, clm_one_comp]
  rw [h1]
  exact ContinuousLinearMap.isPositive_one.adjoint_conj (JfNN m_r)

/-- Self-adjointness of `surrogateReducedPPGNH`. -/
theorem isSelfAdjoint_surrogateReducedPPGNH (JfNN : R_r → R_r →L[ℝ] Y_obs) (m_r : R_r) :
    IsSelfAdjoint (surrogateReducedPPGNH JfNN m_r) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, surrogateReducedPPGNH_def,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint]

end SurrogateApproximation

/-! ### Section 2: Diagonal Operators, Position-Dependent Basis, and Woodbury Covariance -/

section DiagonalOperators
variable {r : ℕ}
local notation "R_r" => EuclideanSpace ℝ (Fin r)

/-- Diagonal continuous linear operator on `ℝ^r` multiplying coordinate `j` by `d j`. -/
def diagOp (d : Fin r → ℝ) : R_r →L[ℝ] R_r :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x ↦ WithLp.toLp 2 (fun j ↦ d j * x.ofLp j)
      map_add' := fun x y ↦ by ext j; simp [mul_add]
      map_smul' := fun c x ↦ by ext j; simp; ring }

/-- Definitional unfolding of `diagOp`. -/
theorem diagOp_def (d : Fin r → ℝ) (x : R_r) :
    diagOp d x = WithLp.toLp 2 (fun j ↦ d j * x.ofLp j) := by rfl

/-- Vector-valued evaluation of `diagOp`. -/
@[simp, grind =] theorem diagOp_apply (d : Fin r → ℝ) (x : R_r) :
    diagOp d x = WithLp.toLp 2 (fun j ↦ d j * x.ofLp j) := by rfl

/-- Coordinatewise evaluation of `diagOp`. -/
@[grind =] theorem diagOp_apply_coord (d : Fin r → ℝ) (x : R_r) (j : Fin r) :
    (diagOp d x).ofLp j = d j * x.ofLp j := by rfl

/-- Composition of diagonal operators multiplies their diagonals pointwise. -/
theorem diagOp_comp_diagOp (d₁ d₂ : Fin r → ℝ) :
    diagOp d₁ ∘L diagOp d₂ = diagOp (fun j ↦ d₁ j * d₂ j) := by
  ext x j; simp [mul_assoc]

/-- Self-adjointness of `diagOp d` in the form `(diagOp d)† = diagOp d`. -/
@[simp, grind =] theorem adjoint_diagOp (d : Fin r → ℝ) :
    (diagOp d)† = diagOp d := by
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [diagOp_apply_coord, RCLike.inner_apply, conj_trivial]; ring

/-- Self-adjointness of `diagOp d`. -/
theorem isSelfAdjoint_diagOp (d : Fin r → ℝ) : IsSelfAdjoint (diagOp d) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, adjoint_diagOp]

/-- The diagonal operator with entries identically `1` is the identity operator. -/
@[simp] theorem diagOp_one : diagOp (fun _ : Fin r ↦ (1 : ℝ)) = 1 := by
  ext x j; simp

/-- The diagonal operator with entries identically `0` is the zero operator. -/
@[simp] theorem diagOp_zero : diagOp (fun _ : Fin r ↦ (0 : ℝ)) = 0 := by
  ext x j; simp

/-- Pointwise addition of diagonals corresponds to operator addition of `diagOp`. -/
theorem diagOp_add (d₁ d₂ : Fin r → ℝ) :
    diagOp (fun j ↦ d₁ j + d₂ j) = diagOp d₁ + diagOp d₂ := by
  ext x j; simp [add_mul]

/-- Pointwise subtraction of diagonals corresponds to operator subtraction of `diagOp`. -/
theorem diagOp_sub (d₁ d₂ : Fin r → ℝ) :
    diagOp (fun j ↦ d₁ j - d₂ j) = diagOp d₁ - diagOp d₂ := by
  ext x j; simp [sub_mul]

/-- Scalar multiplication of diagonals corresponds to scalar multiplication of `diagOp`. -/
theorem diagOp_smul (c : ℝ) (d : Fin r → ℝ) :
    diagOp (fun j ↦ c * d j) = c • diagOp d := by
  ext x j; simp [mul_assoc]

/-- Inner product pairing with a diagonal operator. -/
theorem inner_diagOp (d : Fin r → ℝ) (x y : R_r) :
    ⟪x, diagOp d y⟫_ℝ = ∑ j : Fin r, d j * x.ofLp j * y.ofLp j := by
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [diagOp_apply_coord, RCLike.inner_apply, conj_trivial]; ring

/-- Positivity of `diagOp d` when all diagonal entries are nonnegative. -/
theorem isPositive_diagOp {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) : (diagOp d).IsPositive := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · change ⟪diagOp d x, y⟫_ℝ = ⟪x, diagOp d y⟫_ℝ
    rw [← ContinuousLinearMap.adjoint_inner_right, adjoint_diagOp]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real, real_inner_comm,
      inner_diagOp]
    exact Finset.sum_nonneg fun j _ ↦ by
      have hsq : 0 ≤ x.ofLp j * x.ofLp j := mul_self_nonneg (x.ofLp j)
      simpa [mul_assoc] using mul_nonneg (hd j) hsq

/-- Every diagonal operator on `ℝ^r` is trace-class. -/
theorem diagOp_mem_traceClass (d : Fin r → ℝ) :
    diagOp d ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge R_r R_r).finiteSubmodule := by
  have hsum : diagOp d =
      ∑ j : Fin r,
        d j • rankOne ℝ (EuclideanSpace.single j (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) := by
    ext x k
    rw [diagOp_apply_coord, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    refine Eq.symm <| (Finset.sum_eq_single k (fun j _ hjk ↦ ?_)
      (fun hm ↦ (hm (Finset.mem_univ k)).elim)).trans ?_
    · simp [rankOne_apply, EuclideanSpace.single, hjk.symm]
    · simp [rankOne_apply, EuclideanSpace.inner_single_left, EuclideanSpace.single]
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
    (ContinuousLinearMap.rankOne_mem_traceClass (EuclideanSpace.single j (1 : ℝ))
      (EuclideanSpace.single j (1 : ℝ)))

/-- Right-inverse identity `P_r ∘L P_r† = 1` from `P_r† ∘L P_r = 1` in finite dimension. -/
theorem orthogonal_comp_adjoint {P_r : R_r →L[ℝ] R_r} (hP : P_r† ∘L P_r = 1) :
    P_r ∘L P_r† = 1 := by
  have hlm : (P_r†).toLinearMap * P_r.toLinearMap = 1 := by
    refine LinearMap.ext fun x ↦ ?_
    exact congrArg (fun T : R_r →L[ℝ] R_r ↦ T x) hP
  have hlm' := mul_eq_one_comm.mp hlm
  refine ContinuousLinearMap.ext fun x ↦ ?_
  exact congrArg (fun T : R_r →ₗ[ℝ] R_r ↦ T x) hlm'

/-- Linear isometry equivalence on `ℝ^r` associated with an orthogonal operator `P_r`. -/
def linearIsometryEquivOfOrthogonal (P_r : R_r →L[ℝ] R_r) (hP : P_r† ∘L P_r = 1) :
    R_r ≃ₗᵢ[ℝ] R_r where
  toLinearMap := P_r.toLinearMap
  invFun := P_r†
  left_inv x := congrArg (fun T : R_r →L[ℝ] R_r ↦ T x) hP
  right_inv x := congrArg (fun T : R_r →L[ℝ] R_r ↦ T x) (orthogonal_comp_adjoint hP)
  norm_map' x := by
    change ‖P_r x‖ = ‖x‖
    have hsq : ‖P_r x‖ ^ 2 = ‖x‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
        ← ContinuousLinearMap.comp_apply, hP, one_apply_eq_self, real_inner_self_eq_norm_sq]
    rw [← Real.sqrt_sq (norm_nonneg (P_r x)), ← Real.sqrt_sq (norm_nonneg x), hsq]

/-- Pointwise evaluation of `linearIsometryEquivOfOrthogonal`. -/
@[simp, grind =] theorem linearIsometryEquivOfOrthogonal_apply (P_r : R_r →L[ℝ] R_r)
    (hP : P_r† ∘L P_r = 1) (x : R_r) :
    linearIsometryEquivOfOrthogonal P_r hP x = P_r x := by rfl

/-- Pointwise evaluation of the inverse of `linearIsometryEquivOfOrthogonal`. -/
@[simp, grind =] theorem linearIsometryEquivOfOrthogonal_symm_apply (P_r : R_r →L[ℝ] R_r)
    (hP : P_r† ∘L P_r = 1) (x : R_r) :
    (linearIsometryEquivOfOrthogonal P_r hP).symm x = (P_r†) x := by rfl

end DiagonalOperators

section PositionDependentWoodbury
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
variable {r : ℕ}
local notation "R_r" => EuclideanSpace ℝ (Fin r)

/-- Position-dependent Cameron–Martin decoder `\widetilde{\Psi_r} = \Psi_r P_r`
(`eq:position_dependent_encoder`). -/
def posDecoder {C_pr : M →L[ℝ] M} (ψ : Fin r → CMParamSpace C_pr) (P_r : R_r →L[ℝ] R_r) :
    R_r →L[ℝ] CMParamSpace C_pr :=
  paramDecoder ψ ∘L P_r

/-- Definitional unfolding of `posDecoder`. -/
theorem posDecoder_def {C_pr : M →L[ℝ] M} (ψ : Fin r → CMParamSpace C_pr) (P_r : R_r →L[ℝ] R_r) :
    posDecoder ψ P_r = paramDecoder ψ ∘L P_r := by rfl

/-- Pointwise evaluation of `posDecoder`. -/
@[simp, grind =] theorem posDecoder_apply {C_pr : M →L[ℝ] M} (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) (x : R_r) :
    posDecoder ψ P_r x = paramDecoder ψ (P_r x) := by rfl

/-- Ambient-space position-dependent decoder `\widetilde{\Psi_r} : ℝ^r →L[ℝ] M`. -/
def posDecoderM (C_pr : M →L[ℝ] M) (ψ : Fin r → CMParamSpace C_pr) (P_r : R_r →L[ℝ] R_r) :
    R_r →L[ℝ] M :=
  paramDecoderM C_pr ψ ∘L P_r

/-- Definitional unfolding of `posDecoderM`. -/
theorem posDecoderM_def (C_pr : M →L[ℝ] M) (ψ : Fin r → CMParamSpace C_pr) (P_r : R_r →L[ℝ] R_r) :
    posDecoderM C_pr ψ P_r = paramDecoderM C_pr ψ ∘L P_r := by rfl

/-- Pointwise evaluation of `posDecoderM`. -/
@[simp, grind =] theorem posDecoderM_apply (C_pr : M →L[ℝ] M) (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) (x : R_r) :
    posDecoderM C_pr ψ P_r x = paramDecoderM C_pr ψ (P_r x) := by rfl

/-- Position-dependent Cameron–Martin encoder `\widetilde{\Psi_r}^* = P_r^T \Psi_r^*`
(`eq:position_dependent_decoder`). -/
def posEncoderCM {C_pr : M →L[ℝ] M} (ψ : Fin r → CMParamSpace C_pr) (P_r : R_r →L[ℝ] R_r) :
    CMParamSpace C_pr →L[ℝ] R_r :=
  P_r† ∘L paramEncoderCM ψ

/-- Definitional unfolding of `posEncoderCM`. -/
theorem posEncoderCM_def {C_pr : M →L[ℝ] M} (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) :
    posEncoderCM ψ P_r = P_r† ∘L paramEncoderCM ψ := by rfl

/-- Pointwise evaluation of `posEncoderCM`. -/
@[simp, grind =] theorem posEncoderCM_apply {C_pr : M →L[ℝ] M} (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) (h : CMParamSpace C_pr) :
    posEncoderCM ψ P_r h = (P_r†) (paramEncoderCM ψ h) := by rfl

omit [CompleteSpace M] in
/-- Ambient-space position-dependent encoder `P_r^T E_r : M →L[ℝ] ℝ^r`. -/
def posEncoderM (E_r : M →L[ℝ] R_r) (P_r : R_r →L[ℝ] R_r) : M →L[ℝ] R_r :=
  P_r† ∘L E_r

omit [CompleteSpace M] in
/-- Definitional unfolding of `posEncoderM`. -/
theorem posEncoderM_def (E_r : M →L[ℝ] R_r) (P_r : R_r →L[ℝ] R_r) :
    posEncoderM E_r P_r = P_r† ∘L E_r := by rfl

omit [CompleteSpace M] in
/-- Pointwise evaluation of `posEncoderM`. -/
@[simp, grind =] theorem posEncoderM_apply (E_r : M →L[ℝ] R_r) (P_r : R_r →L[ℝ] R_r) (m : M) :
    posEncoderM E_r P_r m = (P_r†) (E_r m) := by rfl

/-- Hilbert adjoint identity `(posDecoder ψ P_r)† = posEncoderCM ψ P_r`. -/
@[simp, grind =] theorem adjoint_posDecoder {C_pr : M →L[ℝ] M} (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) :
    (posDecoder ψ P_r)† = posEncoderCM ψ P_r := by
  rw [posDecoder_def, ContinuousLinearMap.adjoint_comp, adjoint_paramDecoder, posEncoderCM_def]

/-- Hilbert adjoint identity `(posEncoderCM ψ P_r)† = posDecoder ψ P_r`. -/
@[simp, grind =] theorem adjoint_posEncoderCM {C_pr : M →L[ℝ] M} (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) :
    (posEncoderCM ψ P_r)† = posDecoder ψ P_r := by
  rw [← adjoint_posDecoder ψ P_r, ContinuousLinearMap.adjoint_adjoint]

/-- Orthonormality identity `posEncoderCM ψ P_r ∘L posDecoder ψ P_r = 1`. -/
theorem posEncoderCM_comp_posDecoder {C_pr : M →L[ℝ] M} {ψ : Fin r → CMParamSpace C_pr}
    (hψ : Orthonormal ℝ ψ) {P_r : R_r →L[ℝ] R_r} (hP : P_r† ∘L P_r = 1) :
    posEncoderCM ψ P_r ∘L posDecoder ψ P_r = 1 := by
  rw [posEncoderCM_def, posDecoder_def, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (paramEncoderCM ψ) (paramDecoder ψ),
    paramEncoderCM_comp_paramDecoder hψ, clm_one_comp, hP]

/-- Restriction of `posEncoderM` along `cmEmbedding C_pr` equals `posEncoderCM`. -/
theorem posEncoderM_comp_cmEmbedding {C_pr : M →L[ℝ] M} {ψ : Fin r → CMParamSpace C_pr}
    {E_r : M →L[ℝ] R_r} (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    (P_r : R_r →L[ℝ] R_r) :
    posEncoderM E_r P_r ∘L cmEmbedding C_pr = posEncoderCM ψ P_r := by
  rw [posEncoderM_def, ContinuousLinearMap.comp_assoc, hExt, posEncoderCM_def]

/-- Covariance-adjoint identity `C_pr ∘L (posEncoderM E_r P_r)† = posDecoderM C_pr ψ P_r`. -/
theorem cov_comp_adjoint_posEncoderM {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) (P_r : R_r →L[ℝ] R_r) :
    C_pr ∘L (posEncoderM E_r P_r)† = posDecoderM C_pr ψ P_r := by
  rw [posEncoderM_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_adjoint,
    ← ContinuousLinearMap.comp_assoc, cov_comp_adjoint_encoderM hC hExt, posDecoderM_def]

/-- Ambient adjoint identity `(posDecoderM C_pr ψ P_r)† = posEncoderM E_r P_r ∘L C_pr`. -/
theorem adjoint_posDecoderM {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) (P_r : R_r →L[ℝ] R_r) :
    (posDecoderM C_pr ψ P_r)† = posEncoderM E_r P_r ∘L C_pr := by
  rw [posDecoderM_def, ContinuousLinearMap.adjoint_comp, adjoint_paramDecoderM hC hExt,
    ← ContinuousLinearMap.comp_assoc, posEncoderM_def]

/-- Composition `posEncoderM E_r P_r ∘L posDecoderM C_pr ψ P_r = 1`. -/
theorem posEncoderM_comp_posDecoderM {C_pr : M →L[ℝ] M} {ψ : Fin r → CMParamSpace C_pr}
    {E_r : M →L[ℝ] R_r} (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {P_r : R_r →L[ℝ] R_r} (hP : P_r† ∘L P_r = 1) :
    posEncoderM E_r P_r ∘L posDecoderM C_pr ψ P_r = 1 := by
  rw [posEncoderM_def, posDecoderM_def, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc E_r (paramDecoderM C_pr ψ),
    encoderM_comp_paramDecoderM hψ hExt, clm_one_comp, hP]

/-- Whitening identity `posEncoderM E_r P_r ∘L C_pr ∘L (posEncoderM E_r P_r)† = 1`. -/
theorem posEncoderM_comp_cov_comp_adjoint {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] R_r}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ)
    {P_r : R_r →L[ℝ] R_r} (hP : P_r† ∘L P_r = 1) :
    posEncoderM E_r P_r ∘L C_pr ∘L (posEncoderM E_r P_r)† = 1 := by
  rw [cov_comp_adjoint_posEncoderM hC hExt, posEncoderM_comp_posDecoderM hψ hExt hP]

/-- Rotation invariance of the ambient reduced projection:
`posDecoderM C_pr ψ P_r ∘L posEncoderM E_r P_r = reducedProj C_pr ψ E_r`. -/
theorem posDecoderM_comp_posEncoderM (C_pr : M →L[ℝ] M) (ψ : Fin r → CMParamSpace C_pr)
    (E_r : M →L[ℝ] R_r) {P_r : R_r →L[ℝ] R_r} (hP : P_r† ∘L P_r = 1) :
    posDecoderM C_pr ψ P_r ∘L posEncoderM E_r P_r = reducedProj C_pr ψ E_r := by
  rw [posDecoderM_def, posEncoderM_def, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc P_r (P_r†), orthogonal_comp_adjoint hP, clm_one_comp,
    reducedProj_def]

/-- Rotation invariance of the Cameron–Martin reduced projection:
`posDecoder ψ P_r ∘L posEncoderCM ψ P_r = paramProjCM ψ`. -/
theorem posDecoder_comp_posEncoderCM {C_pr : M →L[ℝ] M} (ψ : Fin r → CMParamSpace C_pr)
    {P_r : R_r →L[ℝ] R_r} (hP : P_r† ∘L P_r = 1) :
    posDecoder ψ P_r ∘L posEncoderCM ψ P_r = paramProjCM ψ := by
  rw [posDecoder_def, posEncoderCM_def, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc P_r (P_r†), orthogonal_comp_adjoint hP, clm_one_comp,
    paramProjCM_def]

/-- Woodbury formula for the surrogate local posterior covariance operator (`eq:surrogate_cpost`):
`\widetilde{C_{post}} = C_pr - \widetilde{\Psi_r} diag(d_j / (d_j + 1))`
`\widetilde{\Psi_r}^* C_pr`. -/
def surrogateLocalPostCov (C_pr : M →L[ℝ] M) (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (E_r : M →L[ℝ] R_r) : M →L[ℝ] M :=
  C_pr - posDecoderM C_pr ψ P_r ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L posEncoderM E_r P_r ∘L C_pr

/-- Definitional unfolding of `surrogateLocalPostCov`. -/
theorem surrogateLocalPostCov_def (C_pr : M →L[ℝ] M) (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (E_r : M →L[ℝ] R_r) :
    surrogateLocalPostCov C_pr ψ P_r d E_r =
      C_pr -
        posDecoderM C_pr ψ P_r ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L
          posEncoderM E_r P_r ∘L C_pr := by rfl

/-- Pointwise evaluation of `surrogateLocalPostCov`. -/
@[simp, grind =] theorem surrogateLocalPostCov_apply (C_pr : M →L[ℝ] M)
    (ψ : Fin r → CMParamSpace C_pr) (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (E_r : M →L[ℝ] R_r)
    (x : M) :
    surrogateLocalPostCov C_pr ψ P_r d E_r x =
      C_pr x - posDecoderM C_pr ψ P_r (diagOp (fun j ↦ d j / (d j + 1))
        (posEncoderM E_r P_r (C_pr x))) := by rfl

/-- Woodbury inverse identity on `CMParamSpace C_pr` for the eigendecomposed DINO ppGNH
(`eq:surrogate_cpost`). -/
theorem one_add_ppGNH_comp_woodburyCM {d_y : ℕ} (C_pr : M →L[ℝ] M)
    {C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y)}
    {v : Fin d_y → EuclideanSpace ℝ (Fin d_y)} (hv : IsObsONB C_n_inv v)
    (JfNN : R_r → R_r →L[ℝ] EuclideanSpace ℝ (Fin d_y)) {ψ : Fin r → CMParamSpace C_pr}
    (hψ : Orthonormal ℝ ψ) (E_r : M →L[ℝ] R_r) {P_r : R_r →L[ℝ] R_r} (hP : P_r† ∘L P_r = 1)
    {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) {m : M}
    (heig : surrogateReducedPPGNH JfNN (E_r m) = P_r ∘L diagOp d ∘L P_r†) :
    (1 + ppGNH C_pr C_n_inv (rbDINOStochDeriv v JfNN ψ E_r) m) ∘L
        (1 - posDecoder ψ P_r ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L posEncoderCM ψ P_r) = 1 := by
  have hH : ppGNH C_pr C_n_inv (rbDINOStochDeriv v JfNN ψ E_r) m =
      posDecoder ψ P_r ∘L diagOp d ∘L posEncoderCM ψ P_r := by
    rw [ppGNH_rbDINO_eq_surrogateReducedPPGNH C_pr hv JfNN ψ E_r m, heig, posDecoder_def,
      posEncoderCM_def]
    simp only [ContinuousLinearMap.comp_assoc]
  set A := posDecoder ψ P_r
  set B := posEncoderCM ψ P_r
  set D := diagOp d
  set W := diagOp (fun j ↦ d j / (d j + 1))
  have hBA : B ∘L A = 1 := posEncoderCM_comp_posDecoder hψ hP
  have hDW : D - W - D ∘L W = 0 := by
    rw [diagOp_comp_diagOp, ← diagOp_sub, ← diagOp_sub]
    have hzero : (fun j : Fin r ↦ d j - d j / (d j + 1) - d j * (d j / (d j + 1))) =
        fun _ ↦ (0 : ℝ) := funext fun j ↦ by
      have hpos : d j + 1 ≠ 0 := by linarith [hd j]
      field_simp [hpos]; ring
    rw [hzero, diagOp_zero]
  rw [hH]
  change (1 + A ∘L D ∘L B) ∘L (1 - A ∘L W ∘L B) = 1
  rw [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub]
  simp only [clm_one_comp, clm_comp_one]
  have hcross : (A ∘L D ∘L B) ∘L (A ∘L W ∘L B) = A ∘L (D ∘L W) ∘L B := by
    simp only [ContinuousLinearMap.comp_assoc]
    rw [← ContinuousLinearMap.comp_assoc B A, hBA, clm_one_comp]
  rw [hcross]
  have hcomb : -(A ∘L W ∘L B) + (A ∘L D ∘L B - A ∘L (D ∘L W) ∘L B) =
      A ∘L (D - W - D ∘L W) ∘L B := by
    rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub,
      ContinuousLinearMap.comp_sub]
    abel
  calc (1 - A ∘L W ∘L B) + (A ∘L D ∘L B - A ∘L (D ∘L W) ∘L B)
      = 1 + (-(A ∘L W ∘L B) + (A ∘L D ∘L B - A ∘L (D ∘L W) ∘L B)) := by abel
    _ = 1 + A ∘L (D - W - D ∘L W) ∘L B := by rw [hcomb]
    _ = 1 := by rw [hDW, ContinuousLinearMap.zero_comp, ContinuousLinearMap.comp_zero, add_zero]

/-- Exact equality between the Woodbury operator `surrogateLocalPostCov` and `localPostCov` for
the reduced-basis DINO surrogate (`eq:surrogate_cpost`). -/
theorem surrogateLocalPostCov_eq_localPostCov {d_y : ℕ} {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr)
    {C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y)}
    (hCn : C_n_inv.IsPositive) {v : Fin d_y → EuclideanSpace ℝ (Fin d_y)}
    (hv : IsObsONB C_n_inv v) (JfNN : R_r → R_r →L[ℝ] EuclideanSpace ℝ (Fin d_y))
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ) {E_r : M →L[ℝ] R_r}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {P_r : R_r →L[ℝ] R_r}
    (hP : P_r† ∘L P_r = 1) {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) {m : M}
    (heig : surrogateReducedPPGNH JfNN (E_r m) = P_r ∘L diagOp d ∘L P_r†) :
    surrogateLocalPostCov C_pr ψ P_r d E_r =
      localPostCov C_pr hCn (rbDINOStochDeriv v JfNN ψ E_r) m := by
  let u := (isUnit_one_add_ppGNH C_pr hCn (rbDINOStochDeriv v JfNN ψ E_r) m).unit
  let A_cm := 1 - posDecoder ψ P_r ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L posEncoderCM ψ P_r
  have hmul : (u : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr) * A_cm = 1 := by
    rw [ContinuousLinearMap.mul_def]
    exact one_add_ppGNH_comp_woodburyCM C_pr hv JfNN hψ E_r hP hd heig
  have hinv : (↑u⁻¹ : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr) = A_cm := by
    calc (↑u⁻¹ : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr)
        = (↑u⁻¹ : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr) * 1 := (mul_one _).symm
      _ = (↑u⁻¹ : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr) *
            ((u : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr) * A_cm) := by rw [hmul]
      _ = ((↑u⁻¹ : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr) *
            (u : CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr)) * A_cm := (mul_assoc _ _ _).symm
      _ = A_cm := by rw [Units.inv_mul, one_mul]
  rw [localPostCov_def, show (isUnit_one_add_ppGNH C_pr hCn
    (rbDINOStochDeriv v JfNN ψ E_r) m).unit⁻¹.val = A_cm from hinv]
  dsimp only [A_cm]
  rw [ContinuousLinearMap.sub_comp, clm_one_comp, ContinuousLinearMap.comp_sub,
    cmEmbedding_comp_adjoint hC, surrogateLocalPostCov_def]
  congr 1
  have hL : cmEmbedding C_pr ∘L posDecoder ψ P_r = posDecoderM C_pr ψ P_r := by
    rw [posDecoder_def, posDecoderM_def, paramDecoderM_def, ContinuousLinearMap.comp_assoc]
  have hR : posEncoderCM ψ P_r ∘L (cmEmbedding C_pr)† = posEncoderM E_r P_r ∘L C_pr := by
    rw [← posEncoderM_comp_cmEmbedding hExt P_r, ContinuousLinearMap.comp_assoc,
      cmEmbedding_comp_adjoint hC]
  symm
  calc cmEmbedding C_pr ∘L
          (posDecoder ψ P_r ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L posEncoderCM ψ P_r) ∘L
          (cmEmbedding C_pr)†
      = (cmEmbedding C_pr ∘L posDecoder ψ P_r) ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L
          (posEncoderCM ψ P_r ∘L (cmEmbedding C_pr)†) := by
          simp only [ContinuousLinearMap.comp_assoc]
    _ = posDecoderM C_pr ψ P_r ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L
          posEncoderM E_r P_r ∘L C_pr := by rw [hL, hR]

/-- Trace-class membership of `surrogateLocalPostCov` whenever `C_pr` is trace-class. -/
theorem surrogateLocalPostCov_mem_traceClass {C_pr : M →L[ℝ] M}
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (ψ : Fin r → CMParamSpace C_pr) (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (E_r : M →L[ℝ] R_r) :
    surrogateLocalPostCov C_pr ψ P_r d E_r ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule := by
  rw [surrogateLocalPostCov_def]
  have hterm : posDecoderM C_pr ψ P_r ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L
      posEncoderM E_r P_r ∘L C_pr =
      (posDecoderM C_pr ψ P_r ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L
        posEncoderM E_r P_r) ∘L C_pr := by
    simp only [ContinuousLinearMap.comp_assoc]
  rw [hterm]
  exact Submodule.sub_mem _ htc
    ((TauCeti.OperatorIdealFamily.traceClass ℝ).comp_left_mem_finiteSubmodule _ htc)

/-- The surrogate mMALA drift map (`sec_05.tex:58`):
`\widetilde{\mathcal{A}}(m) = \widetilde{\Psi_r} diag(d_j / (d_j + 1)) \widetilde{\Psi_r}^* m
- \widetilde{\Psi_r} diag((d_j + 1)⁻¹) P_r^T \widetilde{g_r}`. -/
def surrogateMmalaDrift (C_pr : M →L[ℝ] M) (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (g_r : R_r) (E_r : M →L[ℝ] R_r) (m : M) : M :=
  posDecoderM C_pr ψ P_r (diagOp (fun j ↦ d j / (d j + 1)) (posEncoderM E_r P_r m)) -
    posDecoderM C_pr ψ P_r (diagOp (fun j ↦ (d j + 1)⁻¹) ((P_r†) g_r))

/-- Definitional unfolding of `surrogateMmalaDrift`. -/
theorem surrogateMmalaDrift_def (C_pr : M →L[ℝ] M) (ψ : Fin r → CMParamSpace C_pr)
    (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (g_r : R_r) (E_r : M →L[ℝ] R_r) :
    surrogateMmalaDrift C_pr ψ P_r d g_r E_r =
      fun m ↦
        posDecoderM C_pr ψ P_r (diagOp (fun j ↦ d j / (d j + 1)) (posEncoderM E_r P_r m)) -
          posDecoderM C_pr ψ P_r (diagOp (fun j ↦ (d j + 1)⁻¹) ((P_r†) g_r)) := by rfl

/-- Pointwise evaluation of `surrogateMmalaDrift`. -/
@[simp, grind =] theorem surrogateMmalaDrift_apply (C_pr : M →L[ℝ] M)
    (ψ : Fin r → CMParamSpace C_pr) (P_r : R_r →L[ℝ] R_r) (d : Fin r → ℝ) (g_r : R_r)
    (E_r : M →L[ℝ] R_r) (m : M) :
    surrogateMmalaDrift C_pr ψ P_r d g_r E_r m =
      posDecoderM C_pr ψ P_r (diagOp (fun j ↦ d j / (d j + 1)) (posEncoderM E_r P_r m)) -
        posDecoderM C_pr ψ P_r (diagOp (fun j ↦ (d j + 1)⁻¹) ((P_r†) g_r)) := by rfl

/-- Identification of `surrogateMmalaDrift` on Cameron–Martin elements `cmEmbedding C_pr h` with
the mMALA Langevin drift `m - C_post_tilde C_pr⁻¹ (m + D_{H_μ} Φ_tilde(m))` (`sec_05.tex:58`). -/
theorem surrogateMmalaDrift_eq_mmalaDrift_on_cm (C_pr : M →L[ℝ] M)
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ) {E_r : M →L[ℝ] R_r}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) {P_r : R_r →L[ℝ] R_r}
    (hP : P_r† ∘L P_r = 1) {d : Fin r → ℝ} (hd : ∀ j, 0 ≤ d j) (g_r : R_r)
    (h : CMParamSpace C_pr) :
    surrogateMmalaDrift C_pr ψ P_r d g_r E_r (cmEmbedding C_pr h) =
      cmEmbedding C_pr
        (h - (1 - posDecoder ψ P_r ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L posEncoderCM ψ P_r)
          (h + paramDecoder ψ g_r)) := by
  have hEnc_h : posEncoderM E_r P_r (cmEmbedding C_pr h) = posEncoderCM ψ P_r h := by
    rw [← ContinuousLinearMap.comp_apply, posEncoderM_comp_cmEmbedding hExt P_r]
  have hEnc_g : posEncoderCM ψ P_r (paramDecoder ψ g_r) = (P_r†) g_r := by
    rw [posEncoderCM_apply, ← ContinuousLinearMap.comp_apply (paramEncoderCM ψ),
      paramEncoderCM_comp_paramDecoder hψ, one_apply_eq_self]
  have hDec_g : paramDecoder ψ g_r = posDecoder ψ P_r ((P_r†) g_r) := by
    rw [posDecoder_apply, ← ContinuousLinearMap.comp_apply P_r (P_r†), orthogonal_comp_adjoint hP,
      one_apply_eq_self]
  have h1sub : (1 : R_r →L[ℝ] R_r) - diagOp (fun j ↦ d j / (d j + 1)) =
      diagOp (fun j ↦ (d j + 1)⁻¹) := by
    rw [← diagOp_one, ← diagOp_sub]
    congr 1; funext j
    have hpos : d j + 1 ≠ 0 := by linarith [hd j]
    field_simp [hpos]; ring
  have hcm : h - (1 - posDecoder ψ P_r ∘L diagOp (fun j ↦ d j / (d j + 1)) ∘L posEncoderCM ψ P_r)
      (h + paramDecoder ψ g_r) =
      posDecoder ψ P_r (diagOp (fun j ↦ d j / (d j + 1)) (posEncoderCM ψ P_r h)) -
        posDecoder ψ P_r (diagOp (fun j ↦ (d j + 1)⁻¹) ((P_r†) g_r)) := by
    rw [sub_apply, one_apply_eq_self, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, map_add, hEnc_g, map_add, map_add]
    have hdiff : posDecoder ψ P_r (diagOp (fun j ↦ d j / (d j + 1)) ((P_r†) g_r)) -
        paramDecoder ψ g_r =
        -posDecoder ψ P_r (diagOp (fun j ↦ (d j + 1)⁻¹) ((P_r†) g_r)) := by
      rw [hDec_g, ← h1sub, sub_apply, one_apply_eq_self, map_sub]
      abel
    calc h - (h + paramDecoder ψ g_r -
            (posDecoder ψ P_r (diagOp (fun j ↦ d j / (d j + 1)) (posEncoderCM ψ P_r h)) +
              posDecoder ψ P_r (diagOp (fun j ↦ d j / (d j + 1)) ((P_r†) g_r))))
        = posDecoder ψ P_r (diagOp (fun j ↦ d j / (d j + 1)) (posEncoderCM ψ P_r h)) +
            (posDecoder ψ P_r (diagOp (fun j ↦ d j / (d j + 1)) ((P_r†) g_r)) -
              paramDecoder ψ g_r) := by abel
      _ = posDecoder ψ P_r (diagOp (fun j ↦ d j / (d j + 1)) (posEncoderCM ψ P_r h)) -
            posDecoder ψ P_r (diagOp (fun j ↦ (d j + 1)⁻¹) ((P_r†) g_r)) := by
            rw [hdiff]; abel
  rw [hcm, map_sub, surrogateMmalaDrift_apply, hEnc_h]
  simp only [posDecoderM_apply, paramDecoderM_apply, posDecoder_apply]

end PositionDependentWoodbury

end Papers.arxiv_2403_08220

end
