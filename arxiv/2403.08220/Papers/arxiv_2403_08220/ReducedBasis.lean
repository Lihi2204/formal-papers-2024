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

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2403_08220.BayesianInversion

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import TauCeti.Analysis.OperatorIdeal.Family.Carrier

/-!
# Reduced-Basis DINO Architecture, PDE Sensitivities, and Gaussian Decomposition

Formalization of Sections 4.1–4.4 and Lemma 10 (`lemm:gauss_rv`, Appendix D) of Cao,
O'Leary-Roseberry, and Ghattas (`arXiv:2403.08220v2`):
1. Parameter reduced-basis decoder, encoder, Cameron–Martin orthogonal projector, ambient-space
   extension `reducedProj` / `complProj`, covariance-adjoint identities, and explicit
   Karhunen–Loève (KLE) reduced basis (`paramDecoder`, `paramEncoderCM`, `paramProjCM`,
   `paramDecoderM`, `reducedProj`, `complProj`, `kleCMBasis`, `kleEncoderM`).
2. Observable `C_n_inv`-orthonormal basis `V`, reduced-basis DINO surrogate `rbDINO`, stochastic
   derivative and adjoint factorizations, reduced Jacobian, orthogonal decomposition of the
   derivative discrepancy, and linearized PDE forward/adjoint sensitivity operators
   (`obsBasisOp`, `obsBasisAdjoint`, `IsObsONB`, `exists_isObsONB`, `rbDINO`, `rbDINOStochDeriv`,
   `hasStochasticDeriv_rbDINO`, `reducedJacobian`, `pdeForwardSensitivity`).
3. Gaussian pushforward law, encoded standard normal law (`eq:encoded_white_noise`), subspace
   independence (`lemm:gauss_rv`), and product-measure splitting identities
   (`map_affine_priorMeasure`, `map_encoderM_priorMeasure`, `indepFun_complProj_reducedProj`,
   `map_splitSum_prod_priorMeasure`, `map_splitSum_encoder_priorMeasure`).
-/

public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProduct NNReal Real RealInnerProductSpace Topology

namespace Papers.arxiv_2403_08220

private lemma adjoint_eq_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (h : IsSelfAdjoint T) :
    ContinuousLinearMap.adjoint T = T := ContinuousLinearMap.star_eq_adjoint T ▸ h

private lemma isSelfAdjoint_of_nonneg {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (hT : 0 ≤ T) :
    IsSelfAdjoint T := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  ext x; refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.mp hT).isSymmetric y x

private lemma clm_one_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    (1 : F →L[ℝ] F) ∘L T = T := by
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]

private lemma clm_comp_one {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (T : E →L[ℝ] F) :
    T ∘L (1 : E →L[ℝ] E) = T := by
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.comp_id]

/-! ### Section 1: Parameter Encoder, Decoder, Projection, and KLE Basis -/

section ParameterReducedBasis
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- The parameter reduced-basis decoder `Ψ_r : ℝ^r →L[ℝ] H_μ` mapping `m_r ↦ ∑ j, (m_r)_j ψ_j`
(`eq:projector`). -/
def paramDecoder {C_pr : M →L[ℝ] M} {r : ℕ} (ψ : Fin r → CMParamSpace C_pr) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] CMParamSpace C_pr :=
  ∑ j : Fin r, (EuclideanSpace.proj j).smulRight (ψ j)

/-- Definitional unfolding of `paramDecoder`. -/
theorem paramDecoder_def {C_pr : M →L[ℝ] M} {r : ℕ} (ψ : Fin r → CMParamSpace C_pr) :
    paramDecoder ψ = ∑ j : Fin r, (EuclideanSpace.proj j).smulRight (ψ j) := by rfl

/-- Pointwise evaluation of `paramDecoder`. -/
@[simp, grind =] theorem paramDecoder_apply {C_pr : M →L[ℝ] M} {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) (m_r : EuclideanSpace ℝ (Fin r)) :
    paramDecoder ψ m_r = ∑ j : Fin r, m_r.ofLp j • ψ j := by
  simp [paramDecoder_def]

/-- Action of `paramDecoder` on a standard Euclidean basis vector. -/
theorem paramDecoder_single {C_pr : M →L[ℝ] M} {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) (j : Fin r) (c : ℝ) :
    paramDecoder ψ (EuclideanSpace.single j c) = c • ψ j := by
  simp [EuclideanSpace.single]

/-- The parameter reduced-basis encoder `Ψ_r^* : H_μ →L[ℝ] ℝ^r` mapping
`h ↦ ∑ j, ⟪ψ_j, h⟫_{H_μ} e_j` (`eq:projector`). -/
def paramEncoderCM {C_pr : M →L[ℝ] M} {r : ℕ} (ψ : Fin r → CMParamSpace C_pr) :
    CMParamSpace C_pr →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  ∑ j : Fin r, (innerSL ℝ (ψ j)).smulRight (EuclideanSpace.single j (1 : ℝ))

/-- Definitional unfolding of `paramEncoderCM`. -/
theorem paramEncoderCM_def {C_pr : M →L[ℝ] M} {r : ℕ} (ψ : Fin r → CMParamSpace C_pr) :
    paramEncoderCM ψ =
      ∑ j : Fin r, (innerSL ℝ (ψ j)).smulRight (EuclideanSpace.single j (1 : ℝ)) := by rfl

/-- Coordinatewise evaluation of `paramEncoderCM`. -/
@[simp, grind =] theorem paramEncoderCM_apply_coord {C_pr : M →L[ℝ] M} {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) (h : CMParamSpace C_pr) (j : Fin r) :
    (paramEncoderCM ψ h).ofLp j = ⟪ψ j, h⟫_ℝ := by
  rw [paramEncoderCM_def, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
    (fun hm ↦ (hm (Finset.mem_univ j)).elim)).trans ?_
  · simp [EuclideanSpace.single, hkj.symm]
  · simp [EuclideanSpace.single]

/-- Vector-valued evaluation of `paramEncoderCM`. -/
theorem paramEncoderCM_apply {C_pr : M →L[ℝ] M} {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) (h : CMParamSpace C_pr) :
    paramEncoderCM ψ h = WithLp.toLp 2 (fun j : Fin r ↦ ⟪ψ j, h⟫_ℝ) := by
  ext j; exact paramEncoderCM_apply_coord ψ h j

/-- The Hilbert adjoint of `paramDecoder ψ` is `paramEncoderCM ψ`. -/
@[simp, grind =] theorem adjoint_paramDecoder {C_pr : M →L[ℝ] M} {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) :
    (paramDecoder ψ)† = paramEncoderCM ψ := by
  ext h j
  have h1 : (((paramDecoder ψ)†) h).ofLp j =
      ⟪EuclideanSpace.single j (1 : ℝ), ((paramDecoder ψ)†) h⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [h1, ContinuousLinearMap.adjoint_inner_right, paramDecoder_single, one_smul,
    paramEncoderCM_apply_coord]

/-- The Hilbert adjoint of `paramEncoderCM ψ` is `paramDecoder ψ`. -/
@[simp, grind =] theorem adjoint_paramEncoderCM {C_pr : M →L[ℝ] M} {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) :
    (paramEncoderCM ψ)† = paramDecoder ψ := by
  rw [← adjoint_paramDecoder ψ, ContinuousLinearMap.adjoint_adjoint]

/-- Orthonormality of `ψ` in `CMParamSpace C_pr` yields `Ψ_r^* Ψ_r = I_r`. -/
theorem paramEncoderCM_comp_paramDecoder {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ) :
    paramEncoderCM ψ ∘L paramDecoder ψ = 1 := by
  ext m_r j
  simp only [ContinuousLinearMap.comp_apply, paramEncoderCM_apply_coord, paramDecoder_apply,
    inner_sum, inner_smul_right, one_apply_eq_self]
  refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
    (fun hm ↦ (hm (Finset.mem_univ j)).elim)).trans ?_
  · rw [hψ.2 hkj.symm, mul_zero]
  · rw [real_inner_self_eq_norm_sq, hψ.1 j, one_pow, mul_one]

/-- Action of `paramEncoderCM` on a reduced basis vector when `ψ` is orthonormal. -/
theorem paramEncoderCM_apply_basis {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ) (j : Fin r) :
    paramEncoderCM ψ (ψ j) = EuclideanSpace.single j (1 : ℝ) := by
  have h := congrArg (fun T : EuclideanSpace ℝ (Fin r) →L[ℝ] EuclideanSpace ℝ (Fin r) ↦
    T (EuclideanSpace.single j (1 : ℝ))) (paramEncoderCM_comp_paramDecoder hψ)
  simpa [paramDecoder_single] using h

/-- `paramDecoder ψ` is an isometry when `ψ` is orthonormal in `CMParamSpace C_pr`. -/
theorem norm_paramDecoder {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ) (m_r : EuclideanSpace ℝ (Fin r)) :
    ‖paramDecoder ψ m_r‖ = ‖m_r‖ := by
  have hsq : ‖paramDecoder ψ m_r‖ ^ 2 = ‖m_r‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_left,
      adjoint_paramDecoder, ← ContinuousLinearMap.comp_apply,
      paramEncoderCM_comp_paramDecoder hψ, one_apply_eq_self, real_inner_self_eq_norm_sq]
  rw [← Real.sqrt_sq (norm_nonneg (paramDecoder ψ m_r)), ← Real.sqrt_sq (norm_nonneg m_r), hsq]

/-- The orthogonal projector `Ψ_r Ψ_r^*` on `CMParamSpace C_pr`. -/
def paramProjCM {C_pr : M →L[ℝ] M} {r : ℕ} (ψ : Fin r → CMParamSpace C_pr) :
    CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr :=
  paramDecoder ψ ∘L paramEncoderCM ψ

/-- Definitional unfolding of `paramProjCM`. -/
theorem paramProjCM_def {C_pr : M →L[ℝ] M} {r : ℕ} (ψ : Fin r → CMParamSpace C_pr) :
    paramProjCM ψ = paramDecoder ψ ∘L paramEncoderCM ψ := by rfl

/-- Pointwise expansion of `paramProjCM`. -/
@[simp, grind =] theorem paramProjCM_apply {C_pr : M →L[ℝ] M} {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) (h : CMParamSpace C_pr) :
    paramProjCM ψ h = ∑ j : Fin r, ⟪ψ j, h⟫_ℝ • ψ j := by
  simp [paramProjCM_def]

/-- Idempotence of `paramProjCM ψ` for an orthonormal family `ψ`. -/
theorem paramProjCM_comp_self {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ) :
    paramProjCM ψ ∘L paramProjCM ψ = paramProjCM ψ := by
  rw [paramProjCM_def, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc (paramEncoderCM ψ) (paramDecoder ψ),
    paramEncoderCM_comp_paramDecoder hψ, clm_one_comp]

/-- Self-adjointness of `paramProjCM ψ`. -/
theorem isSelfAdjoint_paramProjCM {C_pr : M →L[ℝ] M} {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) :
    IsSelfAdjoint (paramProjCM ψ) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, paramProjCM_def,
    ContinuousLinearMap.adjoint_comp, adjoint_paramEncoderCM, adjoint_paramDecoder]

/-- Composition `paramProjCM ψ ∘L (1 - paramProjCM ψ) = 0`. -/
theorem paramProjCM_comp_one_sub {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ) :
    paramProjCM ψ ∘L (1 - paramProjCM ψ) = 0 := by
  rw [ContinuousLinearMap.comp_sub, clm_comp_one, paramProjCM_comp_self hψ, sub_self]

/-- Composition `(1 - paramProjCM ψ) ∘L paramProjCM ψ = 0`. -/
theorem one_sub_paramProjCM_comp {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ) :
    (1 - paramProjCM ψ) ∘L paramProjCM ψ = 0 := by
  rw [ContinuousLinearMap.sub_comp, clm_one_comp, paramProjCM_comp_self hψ, sub_self]

/-- Orthogonality between `paramProjCM ψ` and `1 - paramProjCM ψ` on `CMParamSpace C_pr`. -/
theorem inner_paramProjCM_one_sub {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ)
    (h₁ h₂ : CMParamSpace C_pr) :
    ⟪paramProjCM ψ h₁, (1 - paramProjCM ψ) h₂⟫_ℝ = 0 := by
  rw [← ContinuousLinearMap.adjoint_inner_right,
    adjoint_eq_of_isSelfAdjoint (isSelfAdjoint_paramProjCM ψ),
    ← ContinuousLinearMap.comp_apply, paramProjCM_comp_one_sub hψ, zero_apply, inner_zero_right]

/-- `paramProjCM ψ` fixes each reduced basis vector `ψ j`. -/
theorem paramProjCM_apply_basis {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ) (j : Fin r) :
    paramProjCM ψ (ψ j) = ψ j := by
  rw [paramProjCM_def, ContinuousLinearMap.comp_apply, paramEncoderCM_apply_basis hψ j,
    paramDecoder_single, one_smul]

/-- Ambient-space parameter decoder `Ψ_r : ℝ^r →L[ℝ] M` obtained by composing with
`cmEmbedding C_pr` (`sec_04.tex:23-27`). -/
def paramDecoderM (C_pr : M →L[ℝ] M) {r : ℕ} (ψ : Fin r → CMParamSpace C_pr) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] M :=
  cmEmbedding C_pr ∘L paramDecoder ψ

/-- Definitional unfolding of `paramDecoderM`. -/
theorem paramDecoderM_def (C_pr : M →L[ℝ] M) {r : ℕ} (ψ : Fin r → CMParamSpace C_pr) :
    paramDecoderM C_pr ψ = cmEmbedding C_pr ∘L paramDecoder ψ := by rfl

/-- Pointwise evaluation of `paramDecoderM`. -/
@[simp, grind =] theorem paramDecoderM_apply (C_pr : M →L[ℝ] M) {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) (m_r : EuclideanSpace ℝ (Fin r)) :
    paramDecoderM C_pr ψ m_r = cmEmbedding C_pr (paramDecoder ψ m_r) := by rfl

/-- Covariance-adjoint identity `C_pr ∘L E_r† = paramDecoderM C_pr ψ`, formalizing the statement
that the `M`-adjoint of `Ψ_r^*` is `C_pr⁻¹ Ψ_r` (`sec_04.tex:27`). -/
theorem cov_comp_adjoint_encoderM {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    C_pr ∘L E_r† = paramDecoderM C_pr ψ := by
  conv_lhs => rw [← cmEmbedding_comp_adjoint hC]
  rw [ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.adjoint_comp, hExt,
    adjoint_paramEncoderCM, paramDecoderM_def]

/-- Ambient-space adjoint identity `(paramDecoderM C_pr ψ)† = E_r ∘L C_pr`, formalizing the
statement that the `M`-adjoint of `Ψ_r` is `Ψ_r^* C_pr` (`sec_04.tex:27`). -/
theorem adjoint_paramDecoderM {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    (paramDecoderM C_pr ψ)† = E_r ∘L C_pr := by
  rw [← cov_comp_adjoint_encoderM hC hExt, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_adjoint, adjoint_eq_of_isSelfAdjoint (isSelfAdjoint_of_nonneg hC)]

/-- Composition `E_r ∘L paramDecoderM C_pr ψ = 1` for an orthonormal family `ψ`. -/
theorem encoderM_comp_paramDecoderM {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    E_r ∘L paramDecoderM C_pr ψ = 1 := by
  rw [paramDecoderM_def, ← ContinuousLinearMap.comp_assoc, hExt,
    paramEncoderCM_comp_paramDecoder hψ]

/-- Covariance-whitening identity `E_r ∘L C_pr ∘L E_r† = 1` (`sec_04.tex:27`,
`appendix.tex:136`). -/
theorem encoderM_comp_cov_comp_adjoint {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    E_r ∘L C_pr ∘L E_r† = 1 := by
  rw [cov_comp_adjoint_encoderM hC hExt, encoderM_comp_paramDecoderM hψ hExt]

/-- The ambient-space reduced-basis projection `P_r = Ψ_r Ψ_r^* : M →L[ℝ] M` (`sec_04.tex:25`). -/
def reducedProj (C_pr : M →L[ℝ] M) {r : ℕ} (ψ : Fin r → CMParamSpace C_pr)
    (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) : M →L[ℝ] M :=
  paramDecoderM C_pr ψ ∘L E_r

/-- Definitional unfolding of `reducedProj`. -/
theorem reducedProj_def (C_pr : M →L[ℝ] M) {r : ℕ} (ψ : Fin r → CMParamSpace C_pr)
    (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    reducedProj C_pr ψ E_r = paramDecoderM C_pr ψ ∘L E_r := by rfl

/-- Pointwise evaluation of `reducedProj`. -/
@[simp, grind =] theorem reducedProj_apply (C_pr : M →L[ℝ] M) {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) (m : M) :
    reducedProj C_pr ψ E_r m = paramDecoderM C_pr ψ (E_r m) := by rfl

/-- The complementary subspace projection `I_M - P_r : M →L[ℝ] M`. -/
def complProj (C_pr : M →L[ℝ] M) {r : ℕ} (ψ : Fin r → CMParamSpace C_pr)
    (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) : M →L[ℝ] M :=
  1 - reducedProj C_pr ψ E_r

/-- Definitional unfolding of `complProj`. -/
theorem complProj_def (C_pr : M →L[ℝ] M) {r : ℕ} (ψ : Fin r → CMParamSpace C_pr)
    (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    complProj C_pr ψ E_r = 1 - reducedProj C_pr ψ E_r := by rfl

/-- Pointwise evaluation of `complProj`. -/
@[simp, grind =] theorem complProj_apply (C_pr : M →L[ℝ] M) {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) (m : M) :
    complProj C_pr ψ E_r m = m - reducedProj C_pr ψ E_r m := by rfl

/-- Decomposition of the identity `reducedProj + complProj = 1`. -/
theorem reducedProj_add_complProj (C_pr : M →L[ℝ] M) {r : ℕ}
    (ψ : Fin r → CMParamSpace C_pr) (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    reducedProj C_pr ψ E_r + complProj C_pr ψ E_r = 1 := by
  rw [complProj_def, add_sub_cancel]

/-- Idempotence of `reducedProj`. -/
theorem reducedProj_comp_self {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    reducedProj C_pr ψ E_r ∘L reducedProj C_pr ψ E_r = reducedProj C_pr ψ E_r := by
  rw [reducedProj_def, ContinuousLinearMap.comp_assoc,
    ← ContinuousLinearMap.comp_assoc E_r (paramDecoderM C_pr ψ),
    encoderM_comp_paramDecoderM hψ hExt, clm_one_comp]

/-- Idempotence of `complProj`. -/
theorem complProj_comp_self {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    complProj C_pr ψ E_r ∘L complProj C_pr ψ E_r = complProj C_pr ψ E_r := by
  rw [complProj_def, ContinuousLinearMap.sub_comp, clm_one_comp,
    ContinuousLinearMap.comp_sub, clm_comp_one,
    reducedProj_comp_self hψ hExt, sub_self, sub_zero]

/-- Mutual annihilation `reducedProj ∘L complProj = 0`. -/
theorem reducedProj_comp_complProj {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    reducedProj C_pr ψ E_r ∘L complProj C_pr ψ E_r = 0 := by
  rw [complProj_def, ContinuousLinearMap.comp_sub, clm_comp_one,
    reducedProj_comp_self hψ hExt, sub_self]

/-- Mutual annihilation `complProj ∘L reducedProj = 0`. -/
theorem complProj_comp_reducedProj {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    complProj C_pr ψ E_r ∘L reducedProj C_pr ψ E_r = 0 := by
  rw [complProj_def, ContinuousLinearMap.sub_comp, clm_one_comp,
    reducedProj_comp_self hψ hExt, sub_self]

/-- Intertwining of `reducedProj` with `cmEmbedding` and `paramProjCM`. -/
theorem reducedProj_comp_cmEmbedding {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    reducedProj C_pr ψ E_r ∘L cmEmbedding C_pr = cmEmbedding C_pr ∘L paramProjCM ψ := by
  rw [reducedProj_def, paramDecoderM_def, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, hExt, paramProjCM_def]

/-- Intertwining of `complProj` with `cmEmbedding` and `1 - paramProjCM`. -/
theorem complProj_comp_cmEmbedding {C_pr : M →L[ℝ] M} {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    complProj C_pr ψ E_r ∘L cmEmbedding C_pr = cmEmbedding C_pr ∘L (1 - paramProjCM ψ) := by
  rw [complProj_def, ContinuousLinearMap.sub_comp, clm_one_comp,
    ContinuousLinearMap.comp_sub, clm_comp_one, reducedProj_comp_cmEmbedding hExt]

/-- Covariance factorization `reducedProj ∘L C_pr = paramDecoderM ∘L (paramDecoderM)†`. -/
theorem reducedProj_comp_cov {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    reducedProj C_pr ψ E_r ∘L C_pr = paramDecoderM C_pr ψ ∘L (paramDecoderM C_pr ψ)† := by
  rw [reducedProj_def, ContinuousLinearMap.comp_assoc, adjoint_paramDecoderM hC hExt]

/-- Covariance symmetry `C_pr ∘L (reducedProj)† = reducedProj ∘L C_pr`. -/
theorem cov_comp_adjoint_reducedProj {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    C_pr ∘L (reducedProj C_pr ψ E_r)† = reducedProj C_pr ψ E_r ∘L C_pr := by
  rw [reducedProj_def, ContinuousLinearMap.adjoint_comp, ← ContinuousLinearMap.comp_assoc,
    cov_comp_adjoint_encoderM hC hExt, ← reducedProj_comp_cov hC hExt, reducedProj_def]

/-- Cross-covariance vanishing `reducedProj ∘L C_pr ∘L (complProj)† = 0`. -/
theorem reducedProj_comp_cov_comp_adjoint_complProj {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    reducedProj C_pr ψ E_r ∘L C_pr ∘L (complProj C_pr ψ E_r)† = 0 := by
  rw [complProj_def, map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.comp_sub,
    clm_comp_one, cov_comp_adjoint_reducedProj hC hExt,
    ContinuousLinearMap.comp_sub, ← ContinuousLinearMap.comp_assoc,
    reducedProj_comp_self hψ hExt, sub_self]

/-- Cross-covariance vanishing `complProj ∘L C_pr ∘L (reducedProj)† = 0`. -/
theorem complProj_comp_cov_comp_adjoint_reducedProj {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    complProj C_pr ψ E_r ∘L C_pr ∘L (reducedProj C_pr ψ E_r)† = 0 := by
  rw [cov_comp_adjoint_reducedProj hC hExt, ← ContinuousLinearMap.comp_assoc,
    complProj_comp_reducedProj hψ hExt, ContinuousLinearMap.zero_comp]

/-- Projected covariance identity `reducedProj ∘L C_pr ∘L (reducedProj)† = reducedProj ∘L C_pr`. -/
theorem reducedProj_comp_cov_comp_adjoint_self {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    reducedProj C_pr ψ E_r ∘L C_pr ∘L (reducedProj C_pr ψ E_r)† =
      reducedProj C_pr ψ E_r ∘L C_pr := by
  rw [cov_comp_adjoint_reducedProj hC hExt, ← ContinuousLinearMap.comp_assoc,
    reducedProj_comp_self hψ hExt]

/-- Complementary covariance identity
`complProj ∘L C_pr ∘L (complProj)† = complProj ∘L C_pr`. -/
theorem complProj_comp_cov_comp_adjoint_self {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {r : ℕ}
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    complProj C_pr ψ E_r ∘L C_pr ∘L (complProj C_pr ψ E_r)† =
      complProj C_pr ψ E_r ∘L C_pr := by
  have hsub : C_pr - reducedProj C_pr ψ E_r ∘L C_pr = complProj C_pr ψ E_r ∘L C_pr := by
    rw [complProj_def, ContinuousLinearMap.sub_comp, clm_one_comp]
  rw [complProj_def, map_sub, ContinuousLinearMap.adjoint_one, ContinuousLinearMap.comp_sub,
    clm_comp_one, cov_comp_adjoint_reducedProj hC hExt, hsub, ← complProj_def,
    ← ContinuousLinearMap.comp_assoc, complProj_comp_self hψ hExt]

/-- Explicit Karhunen–Loève (KLE) reduced basis elements in `CMParamSpace C_pr`:
`ψ_j^{KLE} = (√λ_j)⁻¹ • C_pr.energyEmbedding (η_j)` (`sec_04.tex:139-146`). -/
def kleCMBasis (C_pr : M →L[ℝ] M) {r : ℕ} (lam : Fin r → ℝ) (η : Fin r → M) (j : Fin r) :
    CMParamSpace C_pr :=
  (√(lam j))⁻¹ • C_pr.energyEmbedding (η j)

/-- Definitional unfolding of `kleCMBasis`. -/
theorem kleCMBasis_def (C_pr : M →L[ℝ] M) {r : ℕ} (lam : Fin r → ℝ) (η : Fin r → M) (j : Fin r) :
    kleCMBasis C_pr lam η j = (√(lam j))⁻¹ • C_pr.energyEmbedding (η j) := by rfl

/-- Ambient embedding of the KLE basis:
`cmEmbedding C_pr (kleCMBasis C_pr lam η j) = √(lam j) • η j` (`sec_04.tex:145`). -/
theorem cmEmbedding_kleCMBasis {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {r : ℕ}
    {lam : Fin r → ℝ} {η : Fin r → M} (hlam : ∀ j, 0 < lam j)
    (heig : ∀ j, C_pr (η j) = lam j • η j) (j : Fin r) :
    cmEmbedding C_pr (kleCMBasis C_pr lam η j) = √(lam j) • η j := by
  rw [kleCMBasis_def, map_smul, cmEmbedding_energyEmbedding hC, heig j, smul_smul]
  congr 1
  have hs : √(lam j) ≠ 0 := (Real.sqrt_pos.mpr (hlam j)).ne'
  calc (√(lam j))⁻¹ * lam j
      = (√(lam j))⁻¹ * (√(lam j) * √(lam j)) := by rw [Real.mul_self_sqrt (hlam j).le]
    _ = ((√(lam j))⁻¹ * √(lam j)) * √(lam j) := by ring
    _ = √(lam j) := by rw [inv_mul_cancel₀ hs, one_mul]

/-- Orthonormality of the KLE basis `kleCMBasis C_pr lam η` in `CMParamSpace C_pr`. -/
theorem orthonormal_kleCMBasis {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr) {r : ℕ}
    {lam : Fin r → ℝ} {η : Fin r → M} (hη : Orthonormal ℝ η)
    (hlam : ∀ j, 0 < lam j) (heig : ∀ j, C_pr (η j) = lam j • η j) :
    Orthonormal ℝ (kleCMBasis C_pr lam η) := by
  rw [orthonormal_iff_ite]; intro i j
  rw [kleCMBasis_def, kleCMBasis_def, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    C_pr.inner_energyEmbedding hC, heig j, inner_smul_right]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl),
      real_inner_self_eq_norm_sq, hη.1 i, one_pow, mul_one]
    have hs : √(lam i) ≠ 0 := (Real.sqrt_pos.mpr (hlam i)).ne'
    calc (√(lam i))⁻¹ * ((√(lam i))⁻¹ * lam i)
        = (√(lam i))⁻¹ * ((√(lam i))⁻¹ * (√(lam i) * √(lam i))) := by
            rw [Real.mul_self_sqrt (hlam i).le]
      _ = ((√(lam i))⁻¹ * √(lam i)) * ((√(lam i))⁻¹ * √(lam i)) := by ring
      _ = 1 := by rw [inv_mul_cancel₀ hs, mul_one]
  · rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hij heq),
      hη.2 hij, mul_zero, mul_zero, mul_zero]

omit [CompleteSpace M] in
/-- Explicit ambient-space KLE encoder `M →L[ℝ] ℝ^r` sending
`m ↦ ((√(lam j))⁻¹ * ⟪η j, m⟫_ℝ)_j`. -/
def kleEncoderM {r : ℕ} (lam : Fin r → ℝ) (η : Fin r → M) :
    M →L[ℝ] EuclideanSpace ℝ (Fin r) :=
  ∑ j : Fin r, ((√(lam j))⁻¹ • innerSL ℝ (η j)).smulRight (EuclideanSpace.single j (1 : ℝ))

omit [CompleteSpace M] in
/-- Definitional unfolding of `kleEncoderM`. -/
theorem kleEncoderM_def {r : ℕ} (lam : Fin r → ℝ) (η : Fin r → M) :
    kleEncoderM lam η =
      ∑ j : Fin r,
        ((√(lam j))⁻¹ • innerSL ℝ (η j)).smulRight (EuclideanSpace.single j (1 : ℝ)) := by rfl

omit [CompleteSpace M] in
/-- Coordinatewise evaluation of `kleEncoderM`. -/
@[simp, grind =] theorem kleEncoderM_apply_coord {r : ℕ} (lam : Fin r → ℝ) (η : Fin r → M)
    (m : M) (j : Fin r) :
    (kleEncoderM lam η m).ofLp j = (√(lam j))⁻¹ * ⟪η j, m⟫_ℝ := by
  rw [kleEncoderM_def, sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
    (fun hm ↦ (hm (Finset.mem_univ j)).elim)).trans ?_
  · simp [EuclideanSpace.single, hkj.symm]
  · simp [EuclideanSpace.single]

omit [CompleteSpace M] in
/-- Vector-valued evaluation of `kleEncoderM`. -/
theorem kleEncoderM_apply {r : ℕ} (lam : Fin r → ℝ) (η : Fin r → M) (m : M) :
    kleEncoderM lam η m = WithLp.toLp 2 (fun j : Fin r ↦ (√(lam j))⁻¹ * ⟪η j, m⟫_ℝ) := by
  ext j; exact kleEncoderM_apply_coord lam η m j

/-- Restriction of `kleEncoderM` along `cmEmbedding C_pr` equals
`paramEncoderCM (kleCMBasis C_pr lam η)`. -/
theorem kleEncoderM_comp_cmEmbedding (C_pr : M →L[ℝ] M) {r : ℕ}
    (lam : Fin r → ℝ) (η : Fin r → M) :
    kleEncoderM lam η ∘L cmEmbedding C_pr = paramEncoderCM (kleCMBasis C_pr lam η) := by
  ext h j
  rw [ContinuousLinearMap.comp_apply, kleEncoderM_apply_coord, paramEncoderCM_apply_coord,
    kleCMBasis_def, inner_smul_left, RCLike.conj_to_real,
    real_inner_comm (cmEmbedding C_pr h) (η j), inner_cmEmbedding_energyEmbedding,
    real_inner_comm (C_pr.energyEmbedding (η j)) h]

end ParameterReducedBasis

/-! ### Section 2: Observable ONB, Reduced-Basis DINO, and PDE Sensitivity -/

section ObservableBasisAndDINO
variable {d_y : ℕ}
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- The observable basis operator `V : ℝ^{d_y} →L[ℝ] Y_obs` with columns `v_j`
(`sec_04.tex:29-36`). -/
def obsBasisOp (v : Fin d_y → Y_obs) : Y_obs →L[ℝ] Y_obs :=
  ∑ j : Fin d_y, (EuclideanSpace.proj j).smulRight (v j)

/-- Definitional unfolding of `obsBasisOp`. -/
theorem obsBasisOp_def (v : Fin d_y → Y_obs) :
    obsBasisOp v = ∑ j : Fin d_y, (EuclideanSpace.proj j).smulRight (v j) := by rfl

/-- Pointwise evaluation of `obsBasisOp`. -/
@[simp, grind =] theorem obsBasisOp_apply (v : Fin d_y → Y_obs) (c : Y_obs) :
    obsBasisOp v c = ∑ j : Fin d_y, c.ofLp j • v j := by
  simp [obsBasisOp_def]

/-- Action of `obsBasisOp` on a standard Euclidean basis vector. -/
theorem obsBasisOp_single (v : Fin d_y → Y_obs) (j : Fin d_y) (a : ℝ) :
    obsBasisOp v (EuclideanSpace.single j a) = a • v j := by
  simp [EuclideanSpace.single]

/-- Coordinatewise evaluation of the Euclidean adjoint `(obsBasisOp v)†`. -/
theorem adjoint_obsBasisOp_apply_coord (v : Fin d_y → Y_obs) (y : Y_obs) (j : Fin d_y) :
    (((obsBasisOp v)†) y).ofLp j = ⟪v j, y⟫_ℝ := by
  have h1 : (((obsBasisOp v)†) y).ofLp j =
      ⟪EuclideanSpace.single j (1 : ℝ), ((obsBasisOp v)†) y⟫_ℝ := by
    rw [EuclideanSpace.inner_single_left]; simp
  rw [h1, ContinuousLinearMap.adjoint_inner_right, obsBasisOp_single, one_smul]

/-- The `Y_obs`-adjoint `V^* = V^T C_n^{-1}` of the observable basis operator
(`sec_04.tex:37`). -/
def obsBasisAdjoint (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs) : Y_obs →L[ℝ] Y_obs :=
  (obsBasisOp v)† ∘L C_n_inv

/-- Definitional unfolding of `obsBasisAdjoint`. -/
theorem obsBasisAdjoint_def (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs) :
    obsBasisAdjoint C_n_inv v = (obsBasisOp v)† ∘L C_n_inv := by rfl

/-- Pointwise evaluation of `obsBasisAdjoint`. -/
@[simp, grind =] theorem obsBasisAdjoint_apply (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (y : Y_obs) :
    obsBasisAdjoint C_n_inv v y = ((obsBasisOp v)†) (C_n_inv y) := by rfl

/-- Coordinatewise evaluation `(obsBasisAdjoint C_n_inv v y)_j = ⟪v_j, y⟫_{C_n^{-1}}`. -/
theorem obsBasisAdjoint_apply_coord (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (y : Y_obs) (j : Fin d_y) :
    (obsBasisAdjoint C_n_inv v y).ofLp j = obsWeightedInner C_n_inv (v j) y := by
  rw [obsBasisAdjoint_apply, adjoint_obsBasisOp_apply_coord, obsWeightedInner_apply]

/-- Predicate asserting that `v : Fin d_y → Y_obs` is an orthonormal basis with respect to
`obsWeightedInner C_n_inv`. -/
def IsObsONB (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs) : Prop :=
  ∀ j k : Fin d_y, obsWeightedInner C_n_inv (v j) (v k) = if j = k then 1 else 0

/-- Unfolding equivalence for `IsObsONB`. -/
theorem isObsONB_iff (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs) :
    IsObsONB C_n_inv v ↔
      ∀ j k : Fin d_y, obsWeightedInner C_n_inv (v j) (v k) = if j = k then 1 else 0 := by rfl

/-- Left-inverse identity `V^* V = I_{d_y}` for an observable ONB `v`. -/
theorem obsBasisAdjoint_comp_obsBasisOp {C_n_inv : Y_obs →L[ℝ] Y_obs} {v : Fin d_y → Y_obs}
    (hv : IsObsONB C_n_inv v) :
    obsBasisAdjoint C_n_inv v ∘L obsBasisOp v = 1 := by
  ext c j
  rw [ContinuousLinearMap.comp_apply, obsBasisAdjoint_apply_coord, obsBasisOp_apply,
    obsWeightedInner_apply, map_sum, inner_sum, one_apply_eq_self]
  refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
    (fun hm ↦ (hm (Finset.mem_univ j)).elim)).trans ?_
  · rw [map_smul, inner_smul_right, ← obsWeightedInner_apply, hv j k,
      ite_eq_right_iff.mpr fun heq ↦ False.elim (hkj heq.symm), mul_zero]
  · rw [map_smul, inner_smul_right, ← obsWeightedInner_apply, hv j j,
      ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl), mul_one]

/-- Right-inverse identity `V V^* = I_{d_y}` for an observable ONB `v` on finite-dimensional
`Y_obs`. -/
theorem obsBasisOp_comp_obsBasisAdjoint {C_n_inv : Y_obs →L[ℝ] Y_obs} {v : Fin d_y → Y_obs}
    (hv : IsObsONB C_n_inv v) :
    obsBasisOp v ∘L obsBasisAdjoint C_n_inv v = 1 := by
  have hlm : (obsBasisAdjoint C_n_inv v).toLinearMap * (obsBasisOp v).toLinearMap = 1 := by
    refine LinearMap.ext fun c ↦ ?_
    exact congrArg (fun T : Y_obs →L[ℝ] Y_obs ↦ T c) (obsBasisAdjoint_comp_obsBasisOp hv)
  have hlm' := mul_eq_one_comm.mp hlm
  refine ContinuousLinearMap.ext fun y ↦ ?_
  exact congrArg (fun T : Y_obs →ₗ[ℝ] Y_obs ↦ T y) hlm'

/-- Isometry of `obsBasisOp v` from Euclidean inner product to `obsWeightedInner C_n_inv`. -/
theorem obsWeightedInner_obsBasisOp {C_n_inv : Y_obs →L[ℝ] Y_obs} {v : Fin d_y → Y_obs}
    (hv : IsObsONB C_n_inv v) (c₁ c₂ : Y_obs) :
    obsWeightedInner C_n_inv (obsBasisOp v c₁) (obsBasisOp v c₂) = ⟪c₁, c₂⟫_ℝ := by
  rw [obsWeightedInner_apply, obsBasisOp_apply, obsBasisOp_apply, map_sum, sum_inner,
    PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, inner_sum]
  have hinner : ∑ k : Fin d_y, ⟪v j, C_n_inv (c₂.ofLp k • v k)⟫_ℝ = c₂.ofLp j := by
    refine (Finset.sum_eq_single j (fun k _ hkj ↦ ?_)
      (fun hm ↦ (hm (Finset.mem_univ j)).elim)).trans ?_
    · rw [map_smul, inner_smul_right, ← obsWeightedInner_apply, hv j k,
        ite_eq_right_iff.mpr fun heq ↦ False.elim (hkj heq.symm), mul_zero]
    · rw [map_smul, inner_smul_right, ← obsWeightedInner_apply, hv j j,
        ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl), mul_one]
  rw [hinner, RCLike.inner_apply, conj_trivial, mul_comm]

/-- Squared-norm isometry `‖V c‖_{C_n^{-1}}^2 = ‖c‖^2` for an observable ONB `v`. -/
theorem obsWeightedNormSq_obsBasisOp {C_n_inv : Y_obs →L[ℝ] Y_obs} {v : Fin d_y → Y_obs}
    (hv : IsObsONB C_n_inv v) (c : Y_obs) :
    obsWeightedNormSq C_n_inv (obsBasisOp v c) = ‖c‖ ^ 2 := by
  rw [obsWeightedNormSq_def, obsWeightedInner_obsBasisOp hv, real_inner_self_eq_norm_sq]

/-- Inner-product preservation `obsWeightedInner C_n_inv y₁ y₂ = ⟪V^* y₁, V^* y₂⟫_ℝ`. -/
theorem obsWeightedInner_eq_inner_obsBasisAdjoint {C_n_inv : Y_obs →L[ℝ] Y_obs}
    {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v) (y₁ y₂ : Y_obs) :
    obsWeightedInner C_n_inv y₁ y₂ =
      ⟪obsBasisAdjoint C_n_inv v y₁, obsBasisAdjoint C_n_inv v y₂⟫_ℝ := by
  have hy (y : Y_obs) : obsBasisOp v (obsBasisAdjoint C_n_inv v y) = y :=
    congrArg (fun T : Y_obs →L[ℝ] Y_obs ↦ T y) (obsBasisOp_comp_obsBasisAdjoint hv)
  conv_lhs => rw [← hy y₁, ← hy y₂]
  exact obsWeightedInner_obsBasisOp hv _ _

/-- Squared-norm preservation `‖y‖_{C_n^{-1}}^2 = ‖V^* y‖^2` for an observable ONB `v`. -/
theorem obsWeightedNormSq_eq_norm_obsBasisAdjoint {C_n_inv : Y_obs →L[ℝ] Y_obs}
    {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v) (y : Y_obs) :
    obsWeightedNormSq C_n_inv y = ‖obsBasisAdjoint C_n_inv v y‖ ^ 2 := by
  rw [obsWeightedNormSq_def, obsWeightedInner_eq_inner_obsBasisAdjoint hv,
    real_inner_self_eq_norm_sq]

/-- Existence of a `C_n_inv`-orthonormal observable basis whenever `C_n_inv` is positive and
invertible, constructed via `(CFC.sqrt C_n_inv)⁻¹`. -/
theorem exists_isObsONB {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (hUnit : IsUnit C_n_inv) :
    ∃ v : Fin d_y → Y_obs, IsObsONB C_n_inv v := by
  have hCn_nn : 0 ≤ C_n_inv := ContinuousLinearMap.nonneg_iff_isPositive.mpr hCn
  let S : Y_obs →L[ℝ] Y_obs := CFC.sqrt C_n_inv
  have hSS : S * S = C_n_inv := CFC.sqrt_mul_sqrt_self C_n_inv hCn_nn
  have hS_pos : S.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp (CFC.sqrt_nonneg _)
  let Sinv : Y_obs →L[ℝ] Y_obs := S * (hUnit.unit⁻¹ : (Y_obs →L[ℝ] Y_obs)ˣ)
  have hS_Sinv : ∀ y : Y_obs, S (Sinv y) = y := fun y ↦ by
    have hmul : S * Sinv = 1 := by
      dsimp only [Sinv]; rw [← mul_assoc, hSS]; exact hUnit.mul_val_inv
    exact congrArg (fun T : Y_obs →L[ℝ] Y_obs ↦ T y) hmul
  refine ⟨fun j ↦ Sinv (EuclideanSpace.single j (1 : ℝ)), fun j k ↦ ?_⟩
  rw [obsWeightedInner_apply, ← hSS, mul_apply_eq_comp,
    ← hS_pos.inner_left_eq_inner_right, hS_Sinv, hS_Sinv]
  by_cases hjk : j = k
  · subst hjk
    rw [ite_eq_left_iff.mpr fun hne ↦ False.elim (hne rfl),
      real_inner_self_eq_norm_sq, EuclideanSpace.orthonormal_single.1 j, one_pow]
  · rw [ite_eq_right_iff.mpr fun heq ↦ False.elim (hjk heq),
      EuclideanSpace.orthonormal_single.2 hjk]

section DINOArchitecture
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M]

/-- The reduced-basis derivative-informed neural operator (DINO) surrogate
`G_tilde(m) = V f_NN(E_r m)` (`eq:rb_dino`, `sec_04.tex:41`). -/
def rbDINO {r : ℕ} (v : Fin d_y → Y_obs)
    (fNN : EuclideanSpace ℝ (Fin r) → Y_obs)
    (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) (m : M) : Y_obs :=
  obsBasisOp v (fNN (E_r m))

/-- Definitional unfolding of `rbDINO`. -/
theorem rbDINO_def {r : ℕ} (v : Fin d_y → Y_obs)
    (fNN : EuclideanSpace ℝ (Fin r) → Y_obs)
    (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) :
    rbDINO v fNN E_r = fun m ↦ obsBasisOp v (fNN (E_r m)) := by rfl

/-- Pointwise evaluation of `rbDINO`. -/
@[simp, grind =] theorem rbDINO_apply {r : ℕ} (v : Fin d_y → Y_obs)
    (fNN : EuclideanSpace ℝ (Fin r) → Y_obs)
    (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) (m : M) :
    rbDINO v fNN E_r m = obsBasisOp v (fNN (E_r m)) := by rfl

variable [CompleteSpace M]

/-- Stochastic derivative `V J_fNN(E_r m) Ψ_r^*` of the reduced-basis DINO surrogate
(`sec_04.tex:52`). -/
def rbDINOStochDeriv {C_pr : M →L[ℝ] M} {r : ℕ} (v : Fin d_y → Y_obs)
    (JfNN : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) →L[ℝ] Y_obs)
    (ψ : Fin r → CMParamSpace C_pr) (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) (m : M) :
    CMParamSpace C_pr →L[ℝ] Y_obs :=
  obsBasisOp v ∘L JfNN (E_r m) ∘L paramEncoderCM ψ

/-- Definitional unfolding of `rbDINOStochDeriv`. -/
theorem rbDINOStochDeriv_def {C_pr : M →L[ℝ] M} {r : ℕ} (v : Fin d_y → Y_obs)
    (JfNN : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) →L[ℝ] Y_obs)
    (ψ : Fin r → CMParamSpace C_pr) (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) (m : M) :
    rbDINOStochDeriv v JfNN ψ E_r m = obsBasisOp v ∘L JfNN (E_r m) ∘L paramEncoderCM ψ := by rfl

/-- Pointwise evaluation of `rbDINOStochDeriv`. -/
@[simp, grind =] theorem rbDINOStochDeriv_apply {C_pr : M →L[ℝ] M} {r : ℕ}
    (v : Fin d_y → Y_obs)
    (JfNN : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) →L[ℝ] Y_obs)
    (ψ : Fin r → CMParamSpace C_pr) (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r))
    (m : M) (δm : CMParamSpace C_pr) :
    rbDINOStochDeriv v JfNN ψ E_r m δm =
      obsBasisOp v (JfNN (E_r m) (paramEncoderCM ψ δm)) := by rfl

omit [CompleteSpace M] in
private lemma hasGateauxDeriv_of_forall_hasFDerivAt [MeasurableSpace M] {μ : Measure M}
    {F : M → Y_obs} {DF : M → M →L[ℝ] Y_obs} (hF : ∀ m, HasFDerivAt F (DF m) m) :
    HasGateauxDeriv μ F DF := by
  intro δm; refine ae_of_all μ fun m ↦ ?_
  have hline : HasDerivAt (fun t : ℝ ↦ m + t • δm) δm 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const δm).const_add m
  have hcomp : HasDerivAt (fun t : ℝ ↦ F (m + t • δm)) (DF m δm) 0 := by
    have hFm : HasFDerivAt F (DF m) (m + (0 : ℝ) • δm) := by
      simpa only [zero_smul, add_zero] using hF m
    exact hFm.comp_hasDerivAt 0 hline
  have hslope := hasDerivAt_iff_tendsto_slope_zero.mp hcomp
  have hsub := (tendsto_sub_nhds_zero_iff.mpr hslope).norm
  simpa only [zero_add, zero_smul, add_zero, norm_zero] using hsub

/-- **Stochastic derivative of reduced-basis DINO (`sec_04.tex:52`)**: if `fNN` is Fréchet
differentiable everywhere with derivative `JfNN`, `0 ≤ C_n_inv`, and `E_r` extends
`paramEncoderCM ψ`, then `rbDINO v fNN E_r` has stochastic derivative
`rbDINOStochDeriv v JfNN ψ E_r`. -/
theorem hasStochasticDeriv_rbDINO [MeasurableSpace M] {μ : Measure M} {C_pr : M →L[ℝ] M}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : 0 ≤ C_n_inv) {r : ℕ}
    {v : Fin d_y → Y_obs} {fNN : EuclideanSpace ℝ (Fin r) → Y_obs}
    {JfNN : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) →L[ℝ] Y_obs}
    (hfNN : ∀ z, HasFDerivAt fNN (JfNN z) z)
    {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    HasStochasticDeriv μ C_pr C_n_inv (rbDINO v fNN E_r) (rbDINOStochDeriv v JfNN ψ E_r) := by
  have hfderiv (m : M) : HasFDerivAt (rbDINO v fNN E_r)
      (obsBasisOp v ∘L JfNN (E_r m) ∘L E_r) m := by
    have h1 : HasFDerivAt (fun x : M ↦ fNN (E_r x)) (JfNN (E_r m) ∘L E_r) m :=
      (hfNN (E_r m)).comp m (E_r.hasFDerivAt)
    exact (obsBasisOp v).hasFDerivAt.comp m h1
  have hstoch := hasStochasticDeriv_of_hasGateauxDeriv (C_pr := C_pr) hCn
    (hasGateauxDeriv_of_forall_hasFDerivAt (μ := μ) hfderiv)
  have hderiv_eq : (fun m ↦ (obsBasisOp v ∘L JfNN (E_r m) ∘L E_r) ∘L cmEmbedding C_pr) =
      rbDINOStochDeriv v JfNN ψ E_r := funext fun m ↦ by
    rw [rbDINOStochDeriv_def, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hExt]
  rwa [hderiv_eq] at hstoch

/-- **Stochastic adjoint of reduced-basis DINO (`sec_04.tex:53`)**:
`stochasticAdjoint C_pr C_n_inv (rbDINOStochDeriv v JfNN ψ E_r m) =
  paramDecoder ψ ∘L (JfNN (E_r m))† ∘L obsBasisAdjoint C_n_inv v`. -/
theorem stochasticAdjoint_rbDINOStochDeriv {C_pr : M →L[ℝ] M} {r : ℕ}
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (JfNN : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) →L[ℝ] Y_obs)
    (ψ : Fin r → CMParamSpace C_pr) (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) (m : M) :
    stochasticAdjoint C_pr C_n_inv (rbDINOStochDeriv v JfNN ψ E_r m) =
      paramDecoder ψ ∘L (JfNN (E_r m))† ∘L obsBasisAdjoint C_n_inv v := by
  rw [stochasticAdjoint_def, rbDINOStochDeriv_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, adjoint_paramEncoderCM, obsBasisAdjoint_def,
    ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc]

/-- The reduced Jacobian operator `J_r(m) = V^* D_{H_μ} G(m) Ψ_r : ℝ^r →L[ℝ] ℝ^{d_y}`
(`sec_04.tex:63`). -/
def reducedJacobian {C_pr : M →L[ℝ] M} {r : ℕ} (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs)
    (ψ : Fin r → CMParamSpace C_pr) (m : M) :
    EuclideanSpace ℝ (Fin r) →L[ℝ] Y_obs :=
  obsBasisAdjoint C_n_inv v ∘L DG m ∘L paramDecoder ψ

/-- Definitional unfolding of `reducedJacobian`. -/
theorem reducedJacobian_def {C_pr : M →L[ℝ] M} {r : ℕ} (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (v : Fin d_y → Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs)
    (ψ : Fin r → CMParamSpace C_pr) (m : M) :
    reducedJacobian C_n_inv v DG ψ m =
      obsBasisAdjoint C_n_inv v ∘L DG m ∘L paramDecoder ψ := by rfl

/-- Pointwise evaluation of `reducedJacobian`. -/
@[simp, grind =] theorem reducedJacobian_apply {C_pr : M →L[ℝ] M} {r : ℕ}
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (ψ : Fin r → CMParamSpace C_pr)
    (m : M) (m_r : EuclideanSpace ℝ (Fin r)) :
    reducedJacobian C_n_inv v DG ψ m m_r =
      obsBasisAdjoint C_n_inv v (DG m (paramDecoder ψ m_r)) := by rfl

/-- The reduced Jacobian of a reduced-basis DINO surrogate recovers `JfNN (E_r m)`. -/
theorem reducedJacobian_rbDINOStochDeriv {C_pr : M →L[ℝ] M} {r : ℕ}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} {v : Fin d_y → Y_obs}
    (hv : IsObsONB C_n_inv v)
    (JfNN : EuclideanSpace ℝ (Fin r) → EuclideanSpace ℝ (Fin r) →L[ℝ] Y_obs)
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ)
    (E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)) (m : M) :
    reducedJacobian C_n_inv v (rbDINOStochDeriv v JfNN ψ E_r) ψ m = JfNN (E_r m) := by
  rw [reducedJacobian_def, rbDINOStochDeriv_def, ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc, paramEncoderCM_comp_paramDecoder hψ, clm_comp_one,
    ← ContinuousLinearMap.comp_assoc, obsBasisAdjoint_comp_obsBasisOp hv, clm_one_comp]

/-- Column evaluation of the reduced Jacobian (`tab:cost_jacobian`, linearized forward
sensitivity): `J_r(m) e_l = V^* D_{H_μ} G(m) ψ_l`. -/
theorem reducedJacobian_single_col {C_pr : M →L[ℝ] M} {r : ℕ}
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (ψ : Fin r → CMParamSpace C_pr)
    (m : M) (l : Fin r) :
    reducedJacobian C_n_inv v DG ψ m (EuclideanSpace.single l (1 : ℝ)) =
      obsBasisAdjoint C_n_inv v (DG m (ψ l)) := by
  rw [reducedJacobian_apply, paramDecoder_single, one_smul]

/-- Row evaluation of the reduced Jacobian (`tab:cost_jacobian`, adjoint sensitivity):
`J_r(m)^T e_k = Ψ_r^* (D_{H_μ} G(m))^* v_k` when `C_n_inv` is self-adjoint. -/
theorem adjoint_reducedJacobian_single_row {C_pr : M →L[ℝ] M} {r : ℕ}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hSa : IsSelfAdjoint C_n_inv) (v : Fin d_y → Y_obs)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (ψ : Fin r → CMParamSpace C_pr)
    (m : M) (k : Fin d_y) :
    ((reducedJacobian C_n_inv v DG ψ m)†) (EuclideanSpace.single k (1 : ℝ)) =
      paramEncoderCM ψ (stochasticAdjoint C_pr C_n_inv (DG m) (v k)) := by
  rw [reducedJacobian_def, obsBasisAdjoint_def, ContinuousLinearMap.adjoint_comp,
    ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
    adjoint_paramDecoder, ContinuousLinearMap.adjoint_adjoint,
    adjoint_eq_of_isSelfAdjoint hSa]
  simp only [ContinuousLinearMap.comp_apply, obsBasisOp_single, one_smul, stochasticAdjoint_apply]

/-- Restriction of the observable-basis derivative discrepancy onto `paramProjCM ψ`
(`sec_04.tex:58-60`). -/
theorem obsBasisAdjoint_comp_derivDiff_comp_paramProjCM {C_pr : M →L[ℝ] M} {r : ℕ}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v)
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) (J : EuclideanSpace ℝ (Fin r) →L[ℝ] Y_obs) :
    (obsBasisAdjoint C_n_inv v ∘L (L - obsBasisOp v ∘L J ∘L paramEncoderCM ψ)) ∘L
        paramProjCM ψ =
      (obsBasisAdjoint C_n_inv v ∘L L ∘L paramDecoder ψ - J) ∘L paramEncoderCM ψ := by
  rw [paramProjCM_def, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp,
    ContinuousLinearMap.sub_comp, ← ContinuousLinearMap.comp_assoc (obsBasisAdjoint C_n_inv v)
      (obsBasisOp v), obsBasisAdjoint_comp_obsBasisOp hv, clm_one_comp,
    ContinuousLinearMap.comp_assoc J (paramEncoderCM ψ),
    ← ContinuousLinearMap.comp_assoc (paramEncoderCM ψ) (paramDecoder ψ),
    paramEncoderCM_comp_paramDecoder hψ, clm_one_comp,
    ContinuousLinearMap.comp_assoc (obsBasisAdjoint C_n_inv v),
    ContinuousLinearMap.comp_assoc (obsBasisAdjoint C_n_inv v),
    ContinuousLinearMap.comp_assoc L]

/-- Restriction of the observable-basis derivative discrepancy onto `1 - paramProjCM ψ`
(`sec_04.tex:58-60`), showing independence from the reduced Jacobian `J`. -/
theorem obsBasisAdjoint_comp_derivDiff_comp_one_sub_paramProjCM {C_pr : M →L[ℝ] M} {r : ℕ}
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (v : Fin d_y → Y_obs)
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) (J : EuclideanSpace ℝ (Fin r) →L[ℝ] Y_obs) :
    (obsBasisAdjoint C_n_inv v ∘L (L - obsBasisOp v ∘L J ∘L paramEncoderCM ψ)) ∘L
        (1 - paramProjCM ψ) =
      obsBasisAdjoint C_n_inv v ∘L L ∘L (1 - paramProjCM ψ) := by
  have hkill : paramEncoderCM ψ ∘L (1 - paramProjCM ψ) = 0 := by
    rw [ContinuousLinearMap.comp_sub, clm_comp_one, paramProjCM_def,
      ← ContinuousLinearMap.comp_assoc, paramEncoderCM_comp_paramDecoder hψ, clm_one_comp,
      sub_self]
  rw [ContinuousLinearMap.comp_sub (obsBasisAdjoint C_n_inv v), ContinuousLinearMap.sub_comp]
  simp only [ContinuousLinearMap.comp_assoc, hkill, ContinuousLinearMap.comp_zero, sub_zero]

/-- Orthogonal splitting of the derivative discrepancy on `paramProjCM ψ` and
`1 - paramProjCM ψ` (`sec_04.tex:58-60`). -/
theorem obsBasisAdjoint_comp_derivDiff_eq_add {C_pr : M →L[ℝ] M} {r : ℕ}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v)
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) (J : EuclideanSpace ℝ (Fin r) →L[ℝ] Y_obs) :
    obsBasisAdjoint C_n_inv v ∘L (L - obsBasisOp v ∘L J ∘L paramEncoderCM ψ) =
      (obsBasisAdjoint C_n_inv v ∘L L ∘L paramDecoder ψ - J) ∘L paramEncoderCM ψ +
        obsBasisAdjoint C_n_inv v ∘L L ∘L (1 - paramProjCM ψ) := by
  rw [← obsBasisAdjoint_comp_derivDiff_comp_paramProjCM hv hψ L J,
    ← obsBasisAdjoint_comp_derivDiff_comp_one_sub_paramProjCM C_n_inv v hψ L J,
    ← ContinuousLinearMap.comp_add, add_sub_cancel, clm_comp_one]

/-- Pythagorean squared-norm decomposition of the adjoint derivative discrepancy for every
observable vector `y`, isolating the reduced Jacobian mismatch `J_r - J` from the
`J`-independent complementary projection term (`sec_04.tex:58-60`). -/
theorem norm_sq_adjoint_obsBasisAdjoint_comp_derivDiff {C_pr : M →L[ℝ] M} {r : ℕ}
    {C_n_inv : Y_obs →L[ℝ] Y_obs} {v : Fin d_y → Y_obs} (hv : IsObsONB C_n_inv v)
    {ψ : Fin r → CMParamSpace C_pr} (hψ : Orthonormal ℝ ψ)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) (J : EuclideanSpace ℝ (Fin r) →L[ℝ] Y_obs) (y : Y_obs) :
    ‖((obsBasisAdjoint C_n_inv v ∘L (L - obsBasisOp v ∘L J ∘L paramEncoderCM ψ))†) y‖ ^ 2 =
      ‖((obsBasisAdjoint C_n_inv v ∘L L ∘L paramDecoder ψ - J)†) y‖ ^ 2 +
        ‖(1 - paramProjCM ψ) (((obsBasisAdjoint C_n_inv v ∘L L)†) y)‖ ^ 2 := by
  have hadj : (obsBasisAdjoint C_n_inv v ∘L L ∘L (1 - paramProjCM ψ))† =
      (1 - paramProjCM ψ) ∘L (obsBasisAdjoint C_n_inv v ∘L L)† := by
    rw [← ContinuousLinearMap.comp_assoc (obsBasisAdjoint C_n_inv v) L,
      ContinuousLinearMap.adjoint_comp, map_sub, ContinuousLinearMap.adjoint_one,
      adjoint_eq_of_isSelfAdjoint (isSelfAdjoint_paramProjCM ψ)]
  rw [obsBasisAdjoint_comp_derivDiff_eq_add hv hψ L J, map_add,
    ContinuousLinearMap.adjoint_comp, adjoint_paramEncoderCM, hadj,
    add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, @norm_add_sq_real]
  have horth : ⟪paramDecoder ψ (((obsBasisAdjoint C_n_inv v ∘L L ∘L paramDecoder ψ - J)†) y),
      (1 - paramProjCM ψ) (((obsBasisAdjoint C_n_inv v ∘L L)†) y)⟫_ℝ = 0 := by
    have hfix : paramProjCM ψ
        (paramDecoder ψ (((obsBasisAdjoint C_n_inv v ∘L L ∘L paramDecoder ψ - J)†) y)) =
        paramDecoder ψ (((obsBasisAdjoint C_n_inv v ∘L L ∘L paramDecoder ψ - J)†) y) := by
      rw [paramProjCM_def, ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply
        (paramEncoderCM ψ), paramEncoderCM_comp_paramDecoder hψ, one_apply_eq_self]
    rw [← hfix]
    exact inner_paramProjCM_one_sub hψ _ _
  rw [horth, mul_zero, add_zero, norm_paramDecoder hψ]

end DINOArchitecture
end ObservableBasisAndDINO

section PDESensitivity
variable {H U V : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup U] [InnerProductSpace ℝ U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Linearized forward PDE sensitivity operator `-(∂_U R)^{-1} ∂_H R : H →L[ℝ] U`
(`sec_04.tex:168`). -/
def pdeForwardSensitivity (dR_u : U ≃L[ℝ] V) (dR_m : H →L[ℝ] V) : H →L[ℝ] U :=
  -(dR_u.symm.toContinuousLinearMap ∘L dR_m)

/-- Definitional unfolding of `pdeForwardSensitivity`. -/
theorem pdeForwardSensitivity_def (dR_u : U ≃L[ℝ] V) (dR_m : H →L[ℝ] V) :
    pdeForwardSensitivity dR_u dR_m = -(dR_u.symm.toContinuousLinearMap ∘L dR_m) := by rfl

/-- Pointwise evaluation of `pdeForwardSensitivity`. -/
@[simp, grind =] theorem pdeForwardSensitivity_apply (dR_u : U ≃L[ℝ] V)
    (dR_m : H →L[ℝ] V) (δm : H) :
    pdeForwardSensitivity dR_u dR_m δm = -dR_u.symm (dR_m δm) := by rfl

/-- The linearized forward sensitivity solves `∂_U R · δu = -∂_H R · δm`. -/
theorem comp_pdeForwardSensitivity (dR_u : U ≃L[ℝ] V) (dR_m : H →L[ℝ] V) :
    dR_u.toContinuousLinearMap ∘L pdeForwardSensitivity dR_u dR_m = -dR_m := by
  ext δm; simp [pdeForwardSensitivity_apply]

/-- Adjoint sensitivity identity `(D_H F)^* = -(∂_H R)^* ((∂_U R)^{-1})^*` (`sec_04.tex:169`). -/
theorem adjoint_pdeForwardSensitivity [CompleteSpace H] [CompleteSpace U] [CompleteSpace V]
    (dR_u : U ≃L[ℝ] V) (dR_m : H →L[ℝ] V) :
    (pdeForwardSensitivity dR_u dR_m)† = -(dR_m† ∘L (dR_u.symm.toContinuousLinearMap)†) := by
  rw [pdeForwardSensitivity_def, map_neg, ContinuousLinearMap.adjoint_comp]

/-- Right-inverse identity `(∂_U R)^* ((∂_U R)^{-1})^* = I_U` justifying
`((∂_U R)^{-1})^* = ((∂_U R)^*)^{-1}` (`sec_04.tex:169`). -/
theorem adjoint_comp_adjoint_symm [CompleteSpace U] [CompleteSpace V] (dR_u : U ≃L[ℝ] V) :
    (dR_u.toContinuousLinearMap)† ∘L (dR_u.symm.toContinuousLinearMap)† = 1 := by
  rw [← ContinuousLinearMap.adjoint_comp]
  have hcomp : dR_u.symm.toContinuousLinearMap ∘L dR_u.toContinuousLinearMap = 1 := by
    ext u; simp
  rw [hcomp, ContinuousLinearMap.adjoint_one]

/-- Left-inverse identity `((∂_U R)^{-1})^* (∂_U R)^* = I_V`. -/
theorem adjoint_symm_comp_adjoint [CompleteSpace U] [CompleteSpace V] (dR_u : U ≃L[ℝ] V) :
    (dR_u.symm.toContinuousLinearMap)† ∘L (dR_u.toContinuousLinearMap)† = 1 := by
  rw [← ContinuousLinearMap.adjoint_comp]
  have hcomp : dR_u.toContinuousLinearMap ∘L dR_u.symm.toContinuousLinearMap = 1 := by
    ext v; simp
  rw [hcomp, ContinuousLinearMap.adjoint_one]

/-- Composition rule for the stochastic adjoint of an observed PDE solution operator
`G = O ∘ F` (`sec_04.tex:164`). -/
theorem stochasticAdjoint_obs_comp [CompleteSpace U] {M : Type*} [NormedAddCommGroup M]
    [InnerProductSpace ℝ M] [CompleteSpace M] {d_y : ℕ} (C_pr : M →L[ℝ] M)
    (C_n_inv : EuclideanSpace ℝ (Fin d_y) →L[ℝ] EuclideanSpace ℝ (Fin d_y))
    (O : U →L[ℝ] EuclideanSpace ℝ (Fin d_y)) (dF : CMParamSpace C_pr →L[ℝ] U) :
    stochasticAdjoint C_pr C_n_inv (O ∘L dF) = dF† ∘L (O† ∘L C_n_inv) := by
  rw [stochasticAdjoint_def, ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_assoc]

end PDESensitivity

/-! ### Section 3: Lemma 10 — Gaussian Transformations and Subspace Independence -/

section GaussianSubspaceDecomposition
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
  [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]

/-- **Lemma 10, part 1 (`lemm:gauss_rv`, `sec_05.tex:62`)**: under `M ~ N(0, C_pr)`, any affine
transformation `m + T M` follows `N(m, T C_pr T^*)`. -/
theorem map_affine_priorMeasure {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    (m : M) (T : M →L[ℝ] M) :
    (priorMeasure C_pr).map (fun ξ ↦ m + T ξ) =
      ProbabilityTheory.hilbertGaussian m (T ∘L C_pr ∘L T†) := by
  have hPos' : (T ∘L C_pr ∘L T†).IsPositive := hPos.conj_adjoint T
  have htc' : T ∘L C_pr ∘L T† ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule :=
    (TauCeti.OperatorIdealFamily.traceClass ℝ).comp_left_mem_finiteSubmodule T
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).comp_right_mem_finiteSubmodule htc (T†))
  have hmeas : Measurable (fun ξ : M ↦ m + T ξ) := by fun_prop
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hpt (ξ : M) :
      Complex.exp (⟪m + T ξ, t⟫_ℝ * Complex.I) =
        Complex.exp (⟪t, m⟫_ℝ * Complex.I) * Complex.exp (⟪ξ, (T†) t⟫_ℝ * Complex.I) := by
    rw [inner_add_left, real_inner_comm m t, ← ContinuousLinearMap.adjoint_inner_right T ξ t,
      Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [hpt]
  rw [integral_const_mul, ← charFun_apply, priorMeasure_def,
    ProbabilityTheory.charFun_hilbertGaussian 0 hPos htc ((T†) t),
    ProbabilityTheory.charFun_hilbertGaussian m hPos' htc' t,
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← ContinuousLinearMap.adjoint_inner_right T (C_pr ((T†) t)) t]
  ring

/-- **Lemma 10, part 2 (`eq:encoded_white_noise`, `sec_05.tex:64`, `appendix.tex:136`)**:
encoding a prior sample `M ~ N(0, C_pr)` by `E_r` yields a standard Gaussian vector in `ℝ^r`. -/
theorem map_encoderM_priorMeasure {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    (priorMeasure C_pr).map E_r = ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r)) := by
  have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  have hmeas : Measurable (E_r : M → EuclideanSpace ℝ (Fin r)) := E_r.continuous.measurable
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hpt (ξ : M) :
      Complex.exp (⟪E_r ξ, t⟫_ℝ * Complex.I) = Complex.exp (⟪ξ, (E_r†) t⟫_ℝ * Complex.I) := by
    rw [← ContinuousLinearMap.adjoint_inner_right E_r ξ t]
  simp_rw [hpt]
  rw [← charFun_apply, priorMeasure_def,
    ProbabilityTheory.charFun_hilbertGaussian 0 hPos htc ((E_r†) t),
    ProbabilityTheory.charFun_stdGaussian, inner_zero_right, Complex.ofReal_zero,
    zero_mul, zero_sub]
  have hnorm : ⟪C_pr ((E_r†) t), (E_r†) t⟫_ℝ = ‖t‖ ^ 2 := by
    rw [ContinuousLinearMap.adjoint_inner_right E_r (C_pr ((E_r†) t)) t,
      ← ContinuousLinearMap.comp_apply C_pr, ← ContinuousLinearMap.comp_apply E_r,
      encoderM_comp_cov_comp_adjoint hC hψ hExt, one_apply_eq_self, real_inner_self_eq_norm_sq]
  rw [hnorm]; congr 1; push_cast; ring

/-- **Lemma 10, part 3 (`lemm:gauss_rv`, `sec_05.tex:64`, `appendix.tex:138-165`)**:
the complementary projection `(I_M - Ψ_r Ψ_r^*) M` and the reduced projection `Ψ_r Ψ_r^* M`
are independent under `priorMeasure C_pr`. -/
theorem indepFun_complProj_reducedProj {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    IndepFun (complProj C_pr ψ E_r) (reducedProj C_pr ψ E_r) (priorMeasure C_pr) := by
  have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  let μ := priorMeasure C_pr
  have hLp : MemLp id 2 μ := IsGaussian.memLp_two_id (μ := μ)
  have hcov : ProbabilityTheory.centeredCovarianceOperator μ = C_pr :=
    ProbabilityTheory.centeredCovarianceOperator_hilbertGaussian 0 hPos htc
  have hPQ_gauss : HasGaussianLaw
      (fun z ↦ (complProj C_pr ψ E_r z, reducedProj C_pr ψ E_r z)) μ :=
    (IsGaussian.hasGaussianLaw_id (μ := μ)).map_fun
      ((complProj C_pr ψ E_r).prod (reducedProj C_pr ψ E_r))
  refine hPQ_gauss.indepFun_of_covariance_inner fun x y ↦ ?_
  have h1 : (fun z : M ↦ ⟪x, complProj C_pr ψ E_r z⟫_ℝ) =
      fun z : M ↦ ⟪((complProj C_pr ψ E_r)†) x, z⟫_ℝ := funext fun z ↦
    (ContinuousLinearMap.adjoint_inner_left (complProj C_pr ψ E_r) z x).symm
  have h2 : (fun z : M ↦ ⟪y, reducedProj C_pr ψ E_r z⟫_ℝ) =
      fun z : M ↦ ⟪((reducedProj C_pr ψ E_r)†) y, z⟫_ℝ := funext fun z ↦
    (ContinuousLinearMap.adjoint_inner_left (reducedProj C_pr ψ E_r) z y).symm
  rw [h1, h2, ← covarianceBilin_apply_eq_cov hLp,
    ← ProbabilityTheory.inner_centeredCovarianceOperator μ, hcov,
    ContinuousLinearMap.adjoint_inner_right (reducedProj C_pr ψ E_r),
    ← ContinuousLinearMap.comp_apply C_pr,
    ← ContinuousLinearMap.comp_apply (reducedProj C_pr ψ E_r),
    reducedProj_comp_cov_comp_adjoint_complProj hC hψ hExt, zero_apply, inner_zero_left]

/-- Independence of the complementary projection `(I_M - Ψ_r Ψ_r^*) M` and the reduced
coordinate vector `E_r M` under `priorMeasure C_pr`. -/
theorem indepFun_complProj_encoderM {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    IndepFun (complProj C_pr ψ E_r) E_r (priorMeasure C_pr) := by
  have hcomp : E_r ∘ reducedProj C_pr ψ E_r = E_r := funext fun m ↦ by
    change (E_r ∘L paramDecoderM C_pr ψ) (E_r m) = E_r m
    rw [encoderM_comp_paramDecoderM hψ hExt, one_apply_eq_self]
  rw [← hcomp]
  exact (indepFun_complProj_reducedProj hPos htc hψ hExt).comp
    measurable_id E_r.continuous.measurable

/-- Product-measure splitting identity for `priorMeasure C_pr`: combining independent draws
through `reducedProj` and `complProj` recovers `priorMeasure C_pr`. -/
theorem map_splitSum_prod_priorMeasure {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    ((priorMeasure C_pr).prod (priorMeasure C_pr)).map
        (fun p : M × M ↦ reducedProj C_pr ψ E_r p.1 + complProj C_pr ψ E_r p.2) =
      priorMeasure C_pr := by
  have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  let P := reducedProj C_pr ψ E_r
  let Q := complProj C_pr ψ E_r
  have hmeas : Measurable (fun p : M × M ↦ P p.1 + Q p.2) := by fun_prop
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hpt (p : M × M) :
      Complex.exp (⟪P p.1 + Q p.2, t⟫_ℝ * Complex.I) =
        Complex.exp (⟪p.1, (P†) t⟫_ℝ * Complex.I) * Complex.exp (⟪p.2, (Q†) t⟫_ℝ * Complex.I) := by
    rw [inner_add_left, ← ContinuousLinearMap.adjoint_inner_right P p.1 t,
      ← ContinuousLinearMap.adjoint_inner_right Q p.2 t, Complex.ofReal_add, add_mul,
      Complex.exp_add]
  simp_rw [hpt]
  rw [integral_prod_mul (f := fun x : M ↦ Complex.exp (⟪x, (P†) t⟫_ℝ * Complex.I))
      (g := fun y : M ↦ Complex.exp (⟪y, (Q†) t⟫_ℝ * Complex.I)),
    ← charFun_apply, ← charFun_apply, priorMeasure_def,
    ProbabilityTheory.charFun_hilbertGaussian 0 hPos htc ((P†) t),
    ProbabilityTheory.charFun_hilbertGaussian 0 hPos htc ((Q†) t),
    ProbabilityTheory.charFun_hilbertGaussian 0 hPos htc t, ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  have hP : ⟪C_pr ((P†) t), (P†) t⟫_ℝ = ⟪P (C_pr t), t⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right P (C_pr ((P†) t)) t,
      ← ContinuousLinearMap.comp_apply C_pr, ← ContinuousLinearMap.comp_apply P,
      reducedProj_comp_cov_comp_adjoint_self hC hψ hExt, ContinuousLinearMap.comp_apply]
  have hQ : ⟪C_pr ((Q†) t), (Q†) t⟫_ℝ = ⟪Q (C_pr t), t⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right Q (C_pr ((Q†) t)) t,
      ← ContinuousLinearMap.comp_apply C_pr, ← ContinuousLinearMap.comp_apply Q,
      complProj_comp_cov_comp_adjoint_self hC hψ hExt, ContinuousLinearMap.comp_apply]
  have hsum : ⟪P (C_pr t), t⟫_ℝ + ⟪Q (C_pr t), t⟫_ℝ = ⟪C_pr t, t⟫_ℝ := by
    rw [← inner_add_left, ← add_apply, reducedProj_add_complProj, one_apply_eq_self]
  rw [hP, hQ, ← hsum]; push_cast; ring

/-- Encoded product-measure splitting identity: combining a complementary prior draw with an
independent standard Gaussian vector in `ℝ^r` via `paramDecoderM` recovers `priorMeasure C_pr`. -/
theorem map_splitSum_encoder_priorMeasure {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {r : ℕ} {ψ : Fin r → CMParamSpace C_pr} {E_r : M →L[ℝ] EuclideanSpace ℝ (Fin r)}
    (hψ : Orthonormal ℝ ψ) (hExt : E_r ∘L cmEmbedding C_pr = paramEncoderCM ψ) :
    ((priorMeasure C_pr).prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin r)))).map
        (fun p : M × EuclideanSpace ℝ (Fin r) ↦
          complProj C_pr ψ E_r p.1 + paramDecoderM C_pr ψ p.2) =
      priorMeasure C_pr := by
  have hC : 0 ≤ C_pr := ContinuousLinearMap.nonneg_iff_isPositive.mpr hPos
  let Q := complProj C_pr ψ E_r
  let Ψ := paramDecoderM C_pr ψ
  have hmeas : Measurable (fun p : M × EuclideanSpace ℝ (Fin r) ↦ Q p.1 + Ψ p.2) := by fun_prop
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [charFun_apply, integral_map hmeas.aemeasurable (by fun_prop)]
  have hpt (p : M × EuclideanSpace ℝ (Fin r)) :
      Complex.exp (⟪Q p.1 + Ψ p.2, t⟫_ℝ * Complex.I) =
        Complex.exp (⟪p.1, (Q†) t⟫_ℝ * Complex.I) * Complex.exp (⟪p.2, (Ψ†) t⟫_ℝ * Complex.I) := by
    rw [inner_add_left, ← ContinuousLinearMap.adjoint_inner_right Q p.1 t,
      ← ContinuousLinearMap.adjoint_inner_right Ψ p.2 t, Complex.ofReal_add, add_mul,
      Complex.exp_add]
  simp_rw [hpt]
  rw [integral_prod_mul (f := fun x : M ↦ Complex.exp (⟪x, (Q†) t⟫_ℝ * Complex.I))
      (g := fun y : EuclideanSpace ℝ (Fin r) ↦ Complex.exp (⟪y, (Ψ†) t⟫_ℝ * Complex.I)),
    ← charFun_apply, ← charFun_apply, priorMeasure_def,
    ProbabilityTheory.charFun_hilbertGaussian 0 hPos htc ((Q†) t),
    ProbabilityTheory.charFun_stdGaussian,
    ProbabilityTheory.charFun_hilbertGaussian 0 hPos htc t, ← Complex.exp_add]
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub]
  congr 1
  have hQ : ⟪C_pr ((Q†) t), (Q†) t⟫_ℝ = ⟪Q (C_pr t), t⟫_ℝ := by
    rw [ContinuousLinearMap.adjoint_inner_right Q (C_pr ((Q†) t)) t,
      ← ContinuousLinearMap.comp_apply C_pr, ← ContinuousLinearMap.comp_apply Q,
      complProj_comp_cov_comp_adjoint_self hC hψ hExt, ContinuousLinearMap.comp_apply]
  have hΨ : ‖(Ψ†) t‖ ^ 2 = ⟪reducedProj C_pr ψ E_r (C_pr t), t⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq, ContinuousLinearMap.adjoint_inner_right Ψ ((Ψ†) t) t,
      ← ContinuousLinearMap.comp_apply Ψ, ← reducedProj_comp_cov hC hExt,
      ContinuousLinearMap.comp_apply]
  have hsum : ⟪Q (C_pr t), t⟫_ℝ + ⟪reducedProj C_pr ψ E_r (C_pr t), t⟫_ℝ = ⟪C_pr t, t⟫_ℝ := by
    rw [add_comm, ← inner_add_left, ← add_apply, reducedProj_add_complProj, one_apply_eq_self]
  rw [hQ, ← hsum, ← hΨ]; push_cast; ring

end GaussianSubspaceDecomposition

end Papers.arxiv_2403_08220

end
