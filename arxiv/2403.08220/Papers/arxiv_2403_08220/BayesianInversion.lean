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

public import PaperLib.Probability.MonteCarlo.DelayedAcceptance
public import PaperLib.Probability.MonteCarlo.PreconditionedCrankNicolson
public import Papers.arxiv_2403_08220.GaussianPrior
public import Papers.arxiv_2403_08220.StochasticDifferentiability

/-!
# Nonlinear Bayesian Inversion, Stochastic Derivatives, and Geometric MCMC

Formalization of Section 2 and Appendices A–B of Cao, O'Leary-Roseberry, and Ghattas
(`arXiv:2403.08220v2`), re-exporting `GaussianPrior` and `StochasticDifferentiability` together
with Sections 2.4–2.5 and Appendix B:
1. Stochastic adjoint, prior-preconditioned gradient, Gauss–Newton Hessian, local posterior
   covariance, & stochastic data-misfit Hessian (`stochasticAdjoint`, `ppg`, `ppGNH`,
   `isUnit_one_add_ppGNH`, `localPostCov`, `stochasticHessianDataMisfit`).
2. Dimension-independent pCN, mMALA, & Delayed-Acceptance kernels (`pcnStepSize`,
   `pcnProposalKernel`, `isReversible_pcnProposal`, `mmalaDrift`, `mmalaProposalMean`,
   `mmalaProposalKernel`, `daStageTwoAcceptProb`, `daTransitionKernel`).
-/

@[expose] public section

noncomputable section

open Filter InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ComplexConjugate ENNReal InnerProduct NNReal Real RealInnerProductSpace Topology lp

namespace Papers.arxiv_2403_08220

private lemma adjoint_eq_of_isSelfAdjoint {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {T : E →L[ℝ] E} (h : IsSelfAdjoint T) :
    ContinuousLinearMap.adjoint T = T := ContinuousLinearMap.star_eq_adjoint T ▸ h

/-! ### Section 5: Stochastic Adjoint, Prior-Preconditioned Gradient, and Gauss–Newton Hessian -/

section AdjointAndHessian
variable {d_y : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]
local notation "Y_obs" => EuclideanSpace ℝ (Fin d_y)

/-- The stochastic adjoint `L† ∘L C_n_inv` mapping observable vectors to `CMParamSpace C_pr`. -/
def stochasticAdjoint (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) : Y_obs →L[ℝ] CMParamSpace C_pr :=
  (ContinuousLinearMap.adjoint L) ∘L C_n_inv

/-- Definitional unfolding of `stochasticAdjoint`. -/
theorem stochasticAdjoint_def (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) :
    stochasticAdjoint C_pr C_n_inv L = (ContinuousLinearMap.adjoint L) ∘L C_n_inv := rfl

/-- Pointwise evaluation of `stochasticAdjoint`. -/
@[simp, grind =] theorem stochasticAdjoint_apply (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (L : CMParamSpace C_pr →L[ℝ] Y_obs) (v : Y_obs) :
    stochasticAdjoint C_pr C_n_inv L v = (ContinuousLinearMap.adjoint L) (C_n_inv v) := rfl

/-- Adjoint pairing identity `⟪stochasticAdjoint C_pr C_n_inv L v, δm⟫_ℝ =
obsWeightedInner C_n_inv (L δm) v` for self-adjoint `C_n_inv`. -/
theorem inner_stochasticAdjoint (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hSa : IsSelfAdjoint C_n_inv) (L : CMParamSpace C_pr →L[ℝ] Y_obs)
    (v : Y_obs) (δm : CMParamSpace C_pr) :
    ⟪stochasticAdjoint C_pr C_n_inv L v, δm⟫_ℝ = obsWeightedInner C_n_inv (L δm) v := by
  rw [stochasticAdjoint_apply, ContinuousLinearMap.adjoint_inner_left,
    ← ContinuousLinearMap.adjoint_inner_right, adjoint_eq_of_isSelfAdjoint hSa,
    obsWeightedInner_comm hSa, obsWeightedInner_apply]

/-- Appendix B adjoint factorization: `cmEmbedding C_pr ∘L stochasticAdjoint C_pr C_n_inv
(DGm ∘L cmEmbedding C_pr) = C_pr ∘L (DGm† ∘L C_n_inv)`. -/
theorem cmEmbedding_stochasticAdjoint_comp {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr)
    (C_n_inv : Y_obs →L[ℝ] Y_obs) (DGm : M →L[ℝ] Y_obs) :
    cmEmbedding C_pr ∘L stochasticAdjoint C_pr C_n_inv (DGm ∘L cmEmbedding C_pr) =
      C_pr ∘L ((ContinuousLinearMap.adjoint DGm) ∘L C_n_inv) := by
  rw [stochasticAdjoint_def, ContinuousLinearMap.adjoint_comp]
  ext x; simp only [ContinuousLinearMap.comp_apply]
  rw [← ContinuousLinearMap.comp_apply (cmEmbedding C_pr) ((cmEmbedding C_pr)†),
    cmEmbedding_comp_adjoint hC]

/-- The prior-preconditioned gradient (ppg) `D_{H_\mu} \Phi^y(m) =
(D_{H_\mu} G(m))^* (G(m) - y)`. -/
def ppg (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (G : M → Y_obs)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (y : Y_obs) (m : M) : CMParamSpace C_pr :=
  stochasticAdjoint C_pr C_n_inv (DG m) (G m - y)

/-- Definitional unfolding of `ppg`. -/
theorem ppg_def (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs) (G : M → Y_obs)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (y : Y_obs) (m : M) :
    ppg C_pr C_n_inv G DG y m = stochasticAdjoint C_pr C_n_inv (DG m) (G m - y) := rfl

/-- Riesz representation identity showing `ppg` represents the directional derivative of the data
misfit in `CMParamSpace C_pr`. -/
theorem inner_ppg_eq (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hSa : IsSelfAdjoint C_n_inv) (G : M → Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs)
    (y : Y_obs) (m : M) (δm : CMParamSpace C_pr) :
    ⟪ppg C_pr C_n_inv G DG y m, δm⟫_ℝ = obsWeightedInner C_n_inv (DG m δm) (G m - y) :=
  inner_stochasticAdjoint C_pr hSa (DG m) (G m - y) δm

/-- The prior-preconditioned Gauss–Newton Hessian (ppGNH)
`H(m) = (D_{H_\mu} G(m))^* D_{H_\mu} G(m)` on `CMParamSpace C_pr`. -/
def ppGNH (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr :=
  stochasticAdjoint C_pr C_n_inv (DG m) ∘L DG m

/-- Definitional unfolding of `ppGNH`. -/
theorem ppGNH_def (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    ppGNH C_pr C_n_inv DG m = stochasticAdjoint C_pr C_n_inv (DG m) ∘L DG m := rfl

/-- Gauss–Newton factorization `ppGNH C_pr C_n_inv DG m = (DG m)† ∘L C_n_inv ∘L DG m`. -/
theorem ppGNH_eq_gaussNewton (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    ppGNH C_pr C_n_inv DG m = (ContinuousLinearMap.adjoint (DG m)) ∘L C_n_inv ∘L DG m := by
  rw [ppGNH_def, stochasticAdjoint_def, ContinuousLinearMap.comp_assoc]

/-- Self-adjointness of `ppGNH` when `C_n_inv` is self-adjoint. -/
theorem isSelfAdjoint_ppGNH (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hSa : IsSelfAdjoint C_n_inv) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    IsSelfAdjoint (ppGNH C_pr C_n_inv DG m) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  refine ContinuousLinearMap.ext fun x ↦ ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, ppGNH_eq_gaussNewton]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
    ContinuousLinearMap.adjoint_inner_right]
  rw [← ContinuousLinearMap.adjoint_inner_left C_n_inv, adjoint_eq_of_isSelfAdjoint hSa]

/-- Positivity of `ppGNH` when `C_n_inv` is positive. -/
theorem isPositive_ppGNH (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hPos : C_n_inv.IsPositive) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    (ppGNH C_pr C_n_inv DG m).IsPositive := by
  rw [ppGNH_eq_gaussNewton]; exact hPos.adjoint_conj (DG m)

/-- Invertibility of `1 + ppGNH C_pr C_n_inv DG m` when `C_n_inv` is positive. -/
theorem isUnit_one_add_ppGNH (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hPos : C_n_inv.IsPositive) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    IsUnit (1 + ppGNH C_pr C_n_inv DG m) := by
  have hH : (ppGNH C_pr C_n_inv DG m).IsPositive := isPositive_ppGNH C_pr hPos DG m
  refine ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map
    (1 + ppGNH C_pr C_n_inv DG m) (c := 1) zero_lt_one fun x ↦ ?_
  rw [NNReal.coe_one, mul_one, add_apply, one_apply_eq_self, inner_add_left,
    real_inner_self_eq_norm_sq]
  exact (le_add_of_nonneg_right (hH.inner_nonneg_left x)).trans (Real.le_norm_self _)

/-- Local Gaussian approximation posterior covariance operator on `M`:
`C_post(m) = cmEmbedding C_pr ∘L (I + H(m))⁻¹ ∘L (cmEmbedding C_pr)†`. -/
def localPostCov (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) : M →L[ℝ] M :=
  (cmEmbedding C_pr) ∘L (isUnit_one_add_ppGNH C_pr hCn DG m).unit⁻¹.val ∘L (cmEmbedding C_pr)†

/-- Definitional unfolding of `localPostCov`. -/
theorem localPostCov_def (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    localPostCov C_pr hCn DG m =
      (cmEmbedding C_pr) ∘L (isUnit_one_add_ppGNH C_pr hCn DG m).unit⁻¹.val ∘L
        (cmEmbedding C_pr)† := rfl

private lemma isPositive_unit_inv_of_isPositive {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {u : (E →L[ℝ] E)ˣ} (hu : (u : E →L[ℝ] E).IsPositive) :
    (↑u⁻¹ : E →L[ℝ] E).IsPositive := by
  have huv : (u : E →L[ℝ] E) ∘L (↑u⁻¹ : E →L[ℝ] E) = 1 := by
    rw [← ContinuousLinearMap.mul_def]; exact u.mul_inv
  have happly (z : E) : (u : E →L[ℝ] E) ((↑u⁻¹ : E →L[ℝ] E) z) = z := DFunLike.congr_fun huv z
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · calc ⟪(↑u⁻¹ : E →L[ℝ] E) x, y⟫_ℝ
        = ⟪(↑u⁻¹ : E →L[ℝ] E) x, (u : E →L[ℝ] E) ((↑u⁻¹ : E →L[ℝ] E) y)⟫_ℝ := by rw [happly y]
      _ = ⟪(u : E →L[ℝ] E) ((↑u⁻¹ : E →L[ℝ] E) x), (↑u⁻¹ : E →L[ℝ] E) y⟫_ℝ :=
          (hu.isSymmetric _ _).symm
      _ = ⟪x, (↑u⁻¹ : E →L[ℝ] E) y⟫_ℝ := by rw [happly x]
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, RCLike.re_to_real]
    nth_rw 2 [← happly x]
    exact hu.inner_nonneg_right ((↑u⁻¹ : E →L[ℝ] E) x)

/-- Positivity of `localPostCov`. -/
theorem isPositive_localPostCov (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    (localPostCov C_pr hCn DG m).IsPositive := by
  rw [localPostCov_def]
  exact (isPositive_unit_inv_of_isPositive
    (ContinuousLinearMap.isPositive_one.add (isPositive_ppGNH C_pr hCn DG m))).conj_adjoint
    (cmEmbedding C_pr)

/-- Self-adjointness of `localPostCov`. -/
theorem isSelfAdjoint_localPostCov (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    IsSelfAdjoint (localPostCov C_pr hCn DG m) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint]
  ext x; refine ext_inner_left ℝ fun y ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right]
  exact (isPositive_localPostCov C_pr hCn DG m).isSymmetric y x

/-- Factorization identity `(cmEmbedding C_pr) ∘L (1 + ppGNH ...) ∘L inv ∘L (cmEmbedding C_pr)† =
C_pr` when `0 ≤ C_pr`. -/
theorem cmEmbedding_comp_one_add_ppGNH_comp_localPostCov {C_pr : M →L[ℝ] M} (hC : 0 ≤ C_pr)
    {C_n_inv : Y_obs →L[ℝ] Y_obs} (hCn : C_n_inv.IsPositive)
    (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    (cmEmbedding C_pr) ∘L (1 + ppGNH C_pr C_n_inv DG m) ∘L
        (isUnit_one_add_ppGNH C_pr hCn DG m).unit⁻¹.val ∘L (cmEmbedding C_pr)† = C_pr := by
  have huv : (1 + ppGNH C_pr C_n_inv DG m) ∘L
      (isUnit_one_add_ppGNH C_pr hCn DG m).unit⁻¹.val = 1 := by
    rw [← ContinuousLinearMap.mul_def]; exact (isUnit_one_add_ppGNH C_pr hCn DG m).mul_val_inv
  rw [← ContinuousLinearMap.comp_assoc (1 + ppGNH C_pr C_n_inv DG m), huv]
  change (cmEmbedding C_pr) ∘L (ContinuousLinearMap.id ℝ _) ∘L (cmEmbedding C_pr)† = C_pr
  rw [ContinuousLinearMap.id_comp, cmEmbedding_comp_adjoint hC]

/-- Right-inverse identity `(cmEmbedding C_pr) ∘L (1 + ppGNH ...) ∘L inv = cmEmbedding C_pr`. -/
theorem cmEmbedding_comp_one_add_ppGNH_comp_inv (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hCn : C_n_inv.IsPositive) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs) (m : M) :
    (cmEmbedding C_pr) ∘L (1 + ppGNH C_pr C_n_inv DG m) ∘L
        (isUnit_one_add_ppGNH C_pr hCn DG m).unit⁻¹.val = cmEmbedding C_pr := by
  have huv : (1 + ppGNH C_pr C_n_inv DG m) ∘L
      (isUnit_one_add_ppGNH C_pr hCn DG m).unit⁻¹.val = 1 := by
    rw [← ContinuousLinearMap.mul_def]; exact (isUnit_one_add_ppGNH C_pr hCn DG m).mul_val_inv
  rw [huv]
  change (cmEmbedding C_pr) ∘L (ContinuousLinearMap.id ℝ _) = cmEmbedding C_pr
  exact ContinuousLinearMap.comp_id _

/-- The stochastic Hessian of the data misfit evaluated along `δm`. -/
def stochasticHessianDataMisfit (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (G : M → Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs)
    (D2G : M → CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr →L[ℝ] Y_obs)
    (y : Y_obs) (m : M) (δm : CMParamSpace C_pr) : CMParamSpace C_pr :=
  stochasticAdjoint C_pr C_n_inv (D2G m δm) (G m - y) + ppGNH C_pr C_n_inv DG m δm

/-- Definitional unfolding of `stochasticHessianDataMisfit`. -/
theorem stochasticHessianDataMisfit_def (C_pr : M →L[ℝ] M) (C_n_inv : Y_obs →L[ℝ] Y_obs)
    (G : M → Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs)
    (D2G : M → CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr →L[ℝ] Y_obs)
    (y : Y_obs) (m : M) (δm : CMParamSpace C_pr) :
    stochasticHessianDataMisfit C_pr C_n_inv G DG D2G y m δm =
      stochasticAdjoint C_pr C_n_inv (D2G m δm) (G m - y) + ppGNH C_pr C_n_inv DG m δm := rfl

/-- Bilinear pairing of `stochasticHessianDataMisfit` in `CMParamSpace C_pr`. -/
theorem inner_stochasticHessianDataMisfit (C_pr : M →L[ℝ] M) {C_n_inv : Y_obs →L[ℝ] Y_obs}
    (hSa : IsSelfAdjoint C_n_inv) (G : M → Y_obs) (DG : M → CMParamSpace C_pr →L[ℝ] Y_obs)
    (D2G : M → CMParamSpace C_pr →L[ℝ] CMParamSpace C_pr →L[ℝ] Y_obs)
    (y : Y_obs) (m : M) (δm₁ δm₂ : CMParamSpace C_pr) :
    ⟪stochasticHessianDataMisfit C_pr C_n_inv G DG D2G y m δm₁, δm₂⟫_ℝ =
      obsWeightedInner C_n_inv (D2G m δm₁ δm₂) (G m - y) +
        obsWeightedInner C_n_inv (DG m δm₁) (DG m δm₂) := by
  rw [stochasticHessianDataMisfit_def, inner_add_left,
    inner_stochasticAdjoint C_pr hSa (D2G m δm₁) (G m - y) δm₂, ppGNH_def,
    ContinuousLinearMap.comp_apply, inner_stochasticAdjoint C_pr hSa (DG m) (DG m δm₁) δm₂,
    obsWeightedInner_comm hSa (DG m δm₁) (DG m δm₂)]

end AdjointAndHessian

/-! ### Section 6: Dimension-Independent pCN, mMALA, and Delayed-Acceptance Kernels -/

section DimensionIndependentMCMC

/-- The Crank–Nicolson persistence parameter `s = (4 - Δt) / (4 + Δt)` for step size `Δt`. -/
def pcnStepSize (dt : ℝ) : ℝ := (4 - dt) / (4 + dt)

/-- Definitional unfolding of `pcnStepSize`. -/
theorem pcnStepSize_def (dt : ℝ) : pcnStepSize dt = (4 - dt) / (4 + dt) := rfl

/-- For every strictly positive step size `0 < dt`, `|pcnStepSize dt| < 1`. -/
theorem abs_pcnStepSize_lt_one {dt : ℝ} (hdt : 0 < dt) : |pcnStepSize dt| < 1 := by
  rw [pcnStepSize_def, abs_lt]; have hden : 0 < 4 + dt := by linarith
  exact ⟨(lt_div_iff₀ hden).mpr (by linarith), (div_lt_one hden).mpr (by linarith)⟩

/-- The mMALA Gaussian proposal mean `s • m + (1 - s) • A m`. -/
def mmalaProposalMean {M : Type*} [AddCommGroup M] [Module ℝ M]
    (s : ℝ) (A : M → M) (m : M) : M := s • m + (1 - s) • A m

/-- Definitional unfolding of `mmalaProposalMean`. -/
theorem mmalaProposalMean_def {M : Type*} [AddCommGroup M] [Module ℝ M]
    (s : ℝ) (A : M → M) (m : M) : mmalaProposalMean s A m = s • m + (1 - s) • A m := rfl

/-- The simplified manifold MALA (mMALA) Langevin drift map `A(m) = m - K(m) (gradMisfitM(m))`. -/
def mmalaDrift {M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    (K : M → M →L[ℝ] M) (gradMisfitM : M → M) (m : M) : M := m - K m (gradMisfitM m)

/-- Definitional unfolding of `mmalaDrift`. -/
theorem mmalaDrift_def {M : Type*} [AddCommGroup M] [Module ℝ M] [TopologicalSpace M]
    (K : M → M →L[ℝ] M) (gradMisfitM : M → M) (m : M) :
    mmalaDrift K gradMisfitM m = m - K m (gradMisfitM m) := rfl

section HilbertMCMC
variable {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℝ M] [CompleteSpace M]

/-- The preconditioned Crank–Nicolson (pCN) proposal kernel
`Q_pCN(m, ·) = N(s m, (1 - s^2) C_pr)`. -/
def pcnProposalKernel [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M) (s : ℝ) : Kernel M M :=
  Kernel.map (Kernel.id ×ₖ Kernel.const M (priorMeasure C_pr))
    (fun p : M × M ↦ s • p.1 + √(1 - s ^ 2) • p.2)

/-- Definitional unfolding of `pcnProposalKernel`. -/
theorem pcnProposalKernel_def [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M) (s : ℝ) :
    pcnProposalKernel C_pr s =
      Kernel.map (Kernel.id ×ₖ Kernel.const M (priorMeasure C_pr))
        (fun p : M × M ↦ s • p.1 + √(1 - s ^ 2) • p.2) := rfl

/-- Pointwise pushforward evaluation of `pcnProposalKernel`. -/
@[simp, grind =] theorem pcnProposalKernel_apply [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] (C_pr : M →L[ℝ] M) (s : ℝ) (m : M) :
    pcnProposalKernel C_pr s m =
      (priorMeasure C_pr).map (fun ξ ↦ s • m + √(1 - s ^ 2) • ξ) := by
  have hm : Measurable (fun p : M × M ↦ s • p.1 + √(1 - s ^ 2) • p.2) := by fun_prop
  rw [pcnProposalKernel_def, Kernel.map_apply _ hm, Kernel.prod_apply, Kernel.id_apply,
    Kernel.const_apply, Measure.dirac_prod, Measure.map_map hm measurable_prodMk_left]
  rfl

/-- `pcnProposalKernel C_pr s` is a Markov kernel. -/
instance instIsMarkovKernelPcnProposalKernel [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] (C_pr : M →L[ℝ] M) (s : ℝ) : IsMarkovKernel (pcnProposalKernel C_pr s) :=
  Kernel.IsMarkovKernel.map _ (by fun_prop)

/-- Gaussian law identification `pcnProposalKernel C_pr s m = hilbertGaussian (s • m)
((1 - s ^ 2) • C_pr)` for `|s| ≤ 1` and positive trace-class `C_pr`. -/
theorem pcnProposalKernel_apply_eq_hilbertGaussian [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {s : ℝ} (hs : |s| ≤ 1) (m : M) :
    pcnProposalKernel C_pr s m =
      ProbabilityTheory.hilbertGaussian (s • m) ((1 - s ^ 2) • C_pr) := by
  have hs_sq : s ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have h1s_nn : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr hs_sq
  have hPos' : ((1 - s ^ 2) • C_pr).IsPositive := hPos.smul_of_nonneg h1s_nn
  have htc' : (1 - s ^ 2) • C_pr ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule :=
    Submodule.smul_mem _ _ htc
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  rw [pcnProposalKernel_apply, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hpt (ξ : M) :
      Complex.exp (⟪s • m + √(1 - s ^ 2) • ξ, t⟫_ℝ * Complex.I) =
        Complex.exp (⟪t, s • m⟫_ℝ * Complex.I) *
          Complex.exp (⟪ξ, √(1 - s ^ 2) • t⟫_ℝ * Complex.I) := by
    have h1 : ⟪m, t⟫_ℝ = ⟪t, m⟫_ℝ := (real_inner_comm m t).symm
    have h2 : ⟪ξ, t⟫_ℝ = ⟪t, ξ⟫_ℝ := (real_inner_comm ξ t).symm
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, h1, h2,
      Complex.ofReal_add, Complex.ofReal_mul, add_mul, Complex.exp_add]
  simp_rw [hpt]
  rw [integral_const_mul, ← charFun_apply, priorMeasure_def,
    ProbabilityTheory.charFun_hilbertGaussian 0 hPos htc, inner_zero_right,
    Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add,
    ProbabilityTheory.charFun_hilbertGaussian (s • m) hPos' htc' t]
  congr 1
  have hmul : √(1 - s ^ 2) * √(1 - s ^ 2) = 1 - s ^ 2 := Real.mul_self_sqrt h1s_nn
  simp only [smul_apply, map_smul, real_inner_smul_left, real_inner_smul_right]
  rw [← mul_assoc, hmul]; push_cast; ring

private lemma priorMeasure_map_neg [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M) :
    (priorMeasure C_pr).map (fun x : M ↦ -x) = priorMeasure C_pr := by
  classical
  by_cases h : C_pr.IsPositive ∧ C_pr.nuclearENorm < ∞
  · have htc : C_pr ∈
        ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule := by
      rw [TauCeti.OperatorGauge.mem_finiteSubmodule,
        TauCeti.OperatorIdealFamily.operatorGauge_apply,
        TauCeti.OperatorIdealFamily.gauge_traceClass]
      exact h.2
    refine Measure.ext_of_charFun (funext fun t ↦ ?_)
    rw [charFun_apply, integral_map continuous_neg.measurable.aemeasurable (by fun_prop)]
    have hpt (x : M) : Complex.exp (⟪-x, t⟫_ℝ * Complex.I) =
        Complex.exp (⟪x, -t⟫_ℝ * Complex.I) := by
      rw [inner_neg_left, ← inner_neg_right]
    simp_rw [hpt]
    rw [← charFun_apply, priorMeasure_def,
      ProbabilityTheory.charFun_hilbertGaussian 0 h.1 htc (-t),
      ProbabilityTheory.charFun_hilbertGaussian 0 h.1 htc t]
    simp only [inner_zero_right, map_neg, inner_neg_left, inner_neg_right, neg_neg]
  · rw [priorMeasure_def, ProbabilityTheory.hilbertGaussian_of_not 0 h]
    ext s hs
    have hiff : (0 : M) ∈ (fun a : M ↦ -a) ⁻¹' s ↔ (0 : M) ∈ s := by simp
    rw [Measure.map_apply continuous_neg.measurable hs,
      Measure.dirac_apply' _ (continuous_neg.measurable hs), Measure.dirac_apply' _ hs]
    simp only [Set.indicator_apply, hiff]

/-- **Prior reversibility of the pCN proposal (`eq:equivalence_pCN`)**: for every `|s| ≤ 1`,
`pcnProposalKernel C_pr s` is reversible with respect to `priorMeasure C_pr`. -/
theorem isReversible_pcnProposal [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M) {s : ℝ} (hs : |s| ≤ 1) :
    (pcnProposalKernel C_pr s).IsReversible (priorMeasure C_pr) := by
  have hnonneg_case : ∀ r : ℝ, 0 ≤ r → |r| ≤ 1 →
      (pcnProposalKernel C_pr r).IsReversible (priorMeasure C_pr) := by
    intro r hr0 hr1
    have hr_sq : r ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg r) hr1 2
    let β : ℝ := √(1 - r ^ 2)
    have hβ_abs : |β| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (1 - r ^ 2)],
        (Real.sqrt_le_one).mpr (sub_le_self 1 (sq_nonneg r))⟩
    have hkern_eq : pcnProposalKernel C_pr r =
        ProbabilityTheory.pcnProposalKernel (priorMeasure C_pr) β 0 := by
      ext m A hA
      rw [pcnProposalKernel_apply,
        ProbabilityTheory.pcnProposalKernel_apply (priorMeasure C_pr) β 0 m]
      congr 1; refine Measure.map_congr (ae_of_all _ fun ξ ↦ ?_)
      have hβ_sq : √(1 - β ^ 2) = r := by
        dsimp only [β]
        rw [Real.sq_sqrt (sub_nonneg.mpr hr_sq), sub_sub_cancel, Real.sqrt_sq hr0]
      rw [ProbabilityTheory.pcnProposalMap_zero_mean, hβ_sq]
    rw [hkern_eq]
    exact ProbabilityTheory.isReversible_pcnProposalKernel_zero
      (ProbabilityTheory.integral_hilbertGaussian 0 C_pr) hβ_abs
  by_cases hs0 : 0 ≤ s
  · exact hnonneg_case s hs0 hs
  · push Not at hs0
    have hrev_neg := hnonneg_case (-s) (by linarith) (by simpa [abs_neg] using hs)
    have hmap_neg := priorMeasure_map_neg C_pr
    intro A B hA hB
    let negA : Set M := (fun x : M ↦ -x) ⁻¹' A
    have hnegA : MeasurableSet negA := continuous_neg.measurable hA
    have hkern_neg (m : M) (S : Set M) :
        pcnProposalKernel C_pr s m S = pcnProposalKernel C_pr (-s) (-m) S := by
      rw [pcnProposalKernel_apply, pcnProposalKernel_apply]
      congr 1
      exact Measure.map_congr (ae_of_all _ fun ξ ↦ by
        simp only [neg_smul, smul_neg, neg_neg, neg_sq])
    have hkern_swap (m : M) :
        pcnProposalKernel C_pr (-s) m negA = pcnProposalKernel C_pr s m A := by
      rw [pcnProposalKernel_apply, pcnProposalKernel_apply,
        Measure.map_apply (by fun_prop) hnegA, Measure.map_apply (by fun_prop) hA]
      have hpre : (fun ξ ↦ (-s) • m + √(1 - (-s) ^ 2) • ξ) ⁻¹' negA =
          (fun x : M ↦ -x) ⁻¹' ((fun ξ ↦ s • m + √(1 - s ^ 2) • ξ) ⁻¹' A) := by
        ext ξ; simp only [negA, Set.mem_preimage, neg_sq]
        rw [show -((-s) • m + √(1 - s ^ 2) • ξ) = s • m + √(1 - s ^ 2) • (-ξ) by
          simp only [neg_smul, smul_neg]; abel]
      rw [hpre, ← Measure.map_apply continuous_neg.measurable
        ((by fun_prop : Measurable (fun ξ ↦ s • m + √(1 - s ^ 2) • ξ)) hA), hmap_neg]
    have hlint_neg :
        ∫⁻ m in A, pcnProposalKernel C_pr s m B ∂(priorMeasure C_pr) =
          ∫⁻ m in negA, pcnProposalKernel C_pr (-s) m B ∂(priorMeasure C_pr) := by
      rw [← lintegral_indicator hA, ← lintegral_indicator hnegA]
      nth_rw 2 [← hmap_neg]
      rw [lintegral_map ((Kernel.measurable_coe _ hB).indicator hnegA) continuous_neg.measurable]
      refine lintegral_congr_ae (ae_of_all _ fun m ↦ ?_)
      have hm_iff : -m ∈ negA ↔ m ∈ A := by simp [negA]
      by_cases hm : m ∈ A
      · simp only [hm, Set.indicator_of_mem, hm_iff.mpr hm]; exact hkern_neg m B
      · simp [hm, hm_iff.not.mpr hm]
    calc ∫⁻ m in A, pcnProposalKernel C_pr s m B ∂(priorMeasure C_pr)
        = ∫⁻ m in negA, pcnProposalKernel C_pr (-s) m B ∂(priorMeasure C_pr) := hlint_neg
      _ = ∫⁻ m in B, pcnProposalKernel C_pr (-s) m negA ∂(priorMeasure C_pr) := hrev_neg hnegA hB
      _ = ∫⁻ m in B, pcnProposalKernel C_pr s m A ∂(priorMeasure C_pr) :=
          setLIntegral_congr_fun hB fun m _hm ↦ hkern_swap m

/-- Reversibility of the pCN Metropolis–Hastings transition kernel with respect to
`posteriorMeasure (priorMeasure C_pr) Φ` for any measurable potential `Φ` and `|s| ≤ 1`. -/
theorem isReversible_pcnKernel [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (C_pr : M →L[ℝ] M) {s : ℝ} (hs : |s| ≤ 1) {Φ : M → ℝ} (hΦ : Measurable Φ) :
    (ProbabilityTheory.acceptRejectKernel (pcnProposalKernel C_pr s)
      (ProbabilityTheory.gibbsAcceptProb Φ)).IsReversible
      (posteriorMeasure (priorMeasure C_pr) Φ) := by
  rw [posteriorMeasure_def]
  exact ProbabilityTheory.isReversible_acceptRejectKernel_gibbsAcceptProb_gibbsPosterior
    (isReversible_pcnProposal C_pr hs) hΦ

/-- Centered Gaussian covariance kernel `(m ↦ N(0, (1 - s^2) K(m)))` for mMALA proposals. -/
def mmalaCenteredKernel [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (s : ℝ) (K : M → M →L[ℝ] M)
    (hK : ∀ B, MeasurableSet B →
      Measurable (fun m ↦ ProbabilityTheory.hilbertGaussian (0 : M) ((1 - s ^ 2) • K m) B)) :
    Kernel M M :=
  { toFun := fun m ↦ ProbabilityTheory.hilbertGaussian (0 : M) ((1 - s ^ 2) • K m)
    measurable' := Measure.measurable_of_measurable_coe _ hK }

/-- `mmalaCenteredKernel` is a Markov kernel. -/
instance instIsMarkovKernelMmalaCenteredKernel [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] (s : ℝ) (K : M → M →L[ℝ] M)
    (hK : ∀ B, MeasurableSet B →
      Measurable (fun m ↦ ProbabilityTheory.hilbertGaussian (0 : M) ((1 - s ^ 2) • K m) B)) :
    IsMarkovKernel (mmalaCenteredKernel s K hK) :=
  ⟨fun _m ↦ by change IsProbabilityMeasure (ProbabilityTheory.hilbertGaussian 0 _); infer_instance⟩

omit [CompleteSpace M] in
/-- Joint measurability of the mMALA Gaussian proposal shift map. -/
theorem measurable_mmalaProposalMap [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] (s : ℝ) (A : M → M) (hA : Measurable A) :
    Measurable (fun p : M × M ↦ mmalaProposalMean s A p.1 + p.2) :=
  ((continuous_const.smul continuous_id).measurable.add
    (hA.const_smul (1 - s))).comp measurable_fst |>.add measurable_snd

/-- The simplified manifold MALA (mMALA) Gaussian proposal transition kernel
`Q_mMALA(m, ·) = N(s m + (1 - s) A(m), (1 - s^2) K(m))`. -/
def mmalaProposalKernel [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (s : ℝ) (A : M → M) (K : M → M →L[ℝ] M) (hA : Measurable A)
    (hK : ∀ B, MeasurableSet B →
      Measurable (fun m ↦ ProbabilityTheory.hilbertGaussian (0 : M) ((1 - s ^ 2) • K m) B)) :
    Kernel M M :=
  Kernel.deterministic (fun p : M × M ↦ mmalaProposalMean s A p.1 + p.2)
    (measurable_mmalaProposalMap s A hA) ∘ₖ
    (Kernel.id ×ₖ mmalaCenteredKernel s K hK)

/-- `mmalaProposalKernel` is a Markov kernel. -/
instance instIsMarkovKernelMmalaProposalKernel [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] (s : ℝ) (A : M → M) (K : M → M →L[ℝ] M) (hA : Measurable A)
    (hK : ∀ B, MeasurableSet B →
      Measurable (fun m ↦ ProbabilityTheory.hilbertGaussian (0 : M) ((1 - s ^ 2) • K m) B)) :
    IsMarkovKernel (mmalaProposalKernel s A K hA hK) := by
  rw [mmalaProposalKernel]; exact Kernel.IsMarkovKernel.comp _ _

/-- Gaussian law identification of `mmalaProposalKernel`:
`mmalaProposalKernel s A K hA hK m = hilbertGaussian (mmalaProposalMean s A m)
((1 - s ^ 2) • K m)` when `|s| ≤ 1`, `(K m).IsPositive`, and `K m` is trace-class. -/
theorem mmalaProposalKernel_apply [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    (s : ℝ) (A : M → M) (K : M → M →L[ℝ] M) (hA : Measurable A)
    (hK : ∀ B, MeasurableSet B →
      Measurable (fun m ↦ ProbabilityTheory.hilbertGaussian (0 : M) ((1 - s ^ 2) • K m) B))
    {m : M} (hs : |s| ≤ 1) (hPos : (K m).IsPositive)
    (htc : K m ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule) :
    mmalaProposalKernel s A K hA hK m =
      ProbabilityTheory.hilbertGaussian (mmalaProposalMean s A m) ((1 - s ^ 2) • K m) := by
  have hs_sq : s ^ 2 ≤ 1 := by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg s) hs 2
  have h1s_nn : 0 ≤ 1 - s ^ 2 := sub_nonneg.mpr hs_sq
  have hPos' : ((1 - s ^ 2) • K m).IsPositive := hPos.smul_of_nonneg h1s_nn
  have htc' : (1 - s ^ 2) • K m ∈
      ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule :=
    Submodule.smul_mem _ _ htc
  refine Measure.ext_of_charFun (funext fun t ↦ ?_)
  have hmap_eq : mmalaProposalKernel s A K hA hK m =
      (ProbabilityTheory.hilbertGaussian (0 : M) ((1 - s ^ 2) • K m)).map
        (fun ξ : M ↦ mmalaProposalMean s A m + ξ) := by
    rw [mmalaProposalKernel, Kernel.deterministic_comp_eq_map,
      Kernel.map_apply _ (measurable_mmalaProposalMap s A hA), Kernel.prod_apply, Kernel.id_apply,
      Measure.dirac_prod,
      Measure.map_map (measurable_mmalaProposalMap s A hA) measurable_prodMk_left]
    rfl
  rw [hmap_eq, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
  have hpt (ξ : M) :
      Complex.exp (⟪mmalaProposalMean s A m + ξ, t⟫_ℝ * Complex.I) =
        Complex.exp (⟪t, mmalaProposalMean s A m⟫_ℝ * Complex.I) *
          Complex.exp (⟪ξ, t⟫_ℝ * Complex.I) := by
    have h1 : ⟪mmalaProposalMean s A m, t⟫_ℝ = ⟪t, mmalaProposalMean s A m⟫_ℝ :=
      (real_inner_comm _ _).symm
    rw [inner_add_left, h1, Complex.ofReal_add, add_mul, Complex.exp_add]
  simp_rw [hpt]
  rw [integral_const_mul, ← charFun_apply,
    ProbabilityTheory.charFun_hilbertGaussian 0 hPos' htc' t,
    ProbabilityTheory.charFun_hilbertGaussian (mmalaProposalMean s A m) hPos' htc' t,
    inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub, ← Complex.exp_add]
  congr 1

/-- Reduction of `mmalaProposalKernel` to `pcnProposalKernel` when `K(m) = C_pr` and `A(m) = 0`. -/
theorem mmalaProposalKernel_eq_pcnProposalKernel [SecondCountableTopology M] [MeasurableSpace M]
    [BorelSpace M] {C_pr : M →L[ℝ] M} (hPos : C_pr.IsPositive)
    (htc : C_pr ∈ ((TauCeti.OperatorIdealFamily.traceClass ℝ).operatorGauge M M).finiteSubmodule)
    {s : ℝ} (hs : |s| ≤ 1) :
    mmalaProposalKernel s (Function.const M (0 : M)) (Function.const M C_pr) measurable_const
      (fun B _ ↦ (measurable_const : Measurable
        (Function.const M
          (ProbabilityTheory.hilbertGaussian (0 : M) ((1 - s ^ 2) • C_pr) B)))) =
      pcnProposalKernel C_pr s := by
  ext m B hB
  have hm0 : Measurable (Function.const M (0 : M)) := measurable_const
  have hK0 : ∀ B, MeasurableSet B → Measurable
      (fun m ↦
        ProbabilityTheory.hilbertGaussian (0 : M) ((1 - s ^ 2) • Function.const M C_pr m) B) :=
    fun B _ ↦ (measurable_const : Measurable
      (Function.const M (ProbabilityTheory.hilbertGaussian (0 : M) ((1 - s ^ 2) • C_pr) B)))
  change mmalaProposalKernel s (Function.const M (0 : M)) (Function.const M C_pr) hm0 hK0 m B = _
  rw [mmalaProposalKernel_apply s _ _ hm0 hK0 hs hPos htc, mmalaProposalMean_def,
    Function.const_apply, smul_zero, add_zero,
    pcnProposalKernel_apply_eq_hilbertGaussian hPos htc hs m]
  rfl

end HilbertMCMC

section DelayedAcceptance
variable {M : Type*}

/-- Stage-2 Delayed-Acceptance probability comparing surrogate potential `Φ_tilde` and high-fidelity
potential `Φ`. -/
def daStageTwoAcceptProb (Φ Φ_tilde : M → ℝ) (m m' : M) : ℝ≥0∞ :=
  ProbabilityTheory.delayedAcceptanceProb
    (fun x ↦ ENNReal.ofReal (Real.exp (-Φ_tilde x)))
    (fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) m m'

/-- Definitional unfolding of `daStageTwoAcceptProb`. -/
theorem daStageTwoAcceptProb_def (Φ Φ_tilde : M → ℝ) (m m' : M) :
    daStageTwoAcceptProb Φ Φ_tilde m m' =
      ProbabilityTheory.delayedAcceptanceProb
        (fun x ↦ ENNReal.ofReal (Real.exp (-Φ_tilde x)))
        (fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) m m' := rfl

/-- Closed-form exponential-difference formula for `daStageTwoAcceptProb` (`eq:da_second`):
`min 1 (exp (-Φ_tilde m - Φ m' - (-Φ_tilde m' - Φ m)))`. -/
theorem daStageTwoAcceptProb_eq (Φ Φ_tilde : M → ℝ) (m m' : M) :
    daStageTwoAcceptProb Φ Φ_tilde m m' =
      ENNReal.ofReal (min 1 (Real.exp (-Φ_tilde m - Φ m' - (-Φ_tilde m' - Φ m)))) := by
  have hpos1 : 0 < Real.exp (-Φ m) := Real.exp_pos _
  have hpos2 : 0 < Real.exp (-Φ_tilde m') := Real.exp_pos _
  have hprod_pos : 0 < Real.exp (-Φ m) * Real.exp (-Φ_tilde m') := mul_pos hpos1 hpos2
  have hne : ENNReal.ofReal (Real.exp (-Φ m)) * ENNReal.ofReal (Real.exp (-Φ_tilde m')) ≠ 0 := by
    rw [← ENNReal.ofReal_mul hpos1.le]
    exact ENNReal.ofReal_ne_zero_iff.mpr hprod_pos
  rw [daStageTwoAcceptProb_def, ProbabilityTheory.delayedAcceptanceProb_of_mul_ne_zero
    (πHat := fun x ↦ ENNReal.ofReal (Real.exp (-Φ_tilde x)))
    (πTilde := fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) hne,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul hpos1.le,
    ← ENNReal.ofReal_div_of_pos hprod_pos, ← ENNReal.ofReal_one, ← ENNReal.ofReal_min]
  congr 2; rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]; congr 1; ring

/-- Two-stage Delayed-Acceptance transition kernel screening Stage-1 kernel `K₁` with
`daStageTwoAcceptProb Φ Φ_tilde`. -/
def daTransitionKernel [MeasurableSpace M] (K₁ : Kernel M M) (Φ Φ_tilde : M → ℝ) : Kernel M M :=
  ProbabilityTheory.delayedAcceptanceKernel K₁
    (fun x ↦ ENNReal.ofReal (Real.exp (-Φ_tilde x)))
    (fun x ↦ ENNReal.ofReal (Real.exp (-Φ x)))

/-- Definitional unfolding of `daTransitionKernel`. -/
theorem daTransitionKernel_def [MeasurableSpace M] (K₁ : Kernel M M) (Φ Φ_tilde : M → ℝ) :
    daTransitionKernel K₁ Φ Φ_tilde =
      ProbabilityTheory.delayedAcceptanceKernel K₁
        (fun x ↦ ENNReal.ofReal (Real.exp (-Φ_tilde x)))
        (fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))) := rfl

/-- Detailed balance of `daTransitionKernel K₁ Φ Φ_tilde` with respect to `posteriorMeasure μ Φ`
whenever `K₁` is reversible with respect to `posteriorMeasure μ Φ_tilde`. -/
theorem isReversible_daTransitionKernel [MeasurableSpace M] (μ : Measure M) [SigmaFinite μ]
    (K₁ : Kernel M M) [IsFiniteKernel K₁] {Φ Φ_tilde : M → ℝ}
    (hΦ : Measurable Φ) (hΦ_tilde : Measurable Φ_tilde)
    (hZ_tilde : 0 < posteriorPartition μ Φ_tilde)
    (hrev : K₁.IsReversible (posteriorMeasure μ Φ_tilde)) :
    (daTransitionKernel K₁ Φ Φ_tilde).IsReversible (posteriorMeasure μ Φ) := by
  let πHat : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-Φ_tilde x))
  let πTilde : M → ℝ≥0∞ := fun x ↦ ENNReal.ofReal (Real.exp (-Φ x))
  have hHat : Measurable πHat :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ_tilde.neg)
  have hTilde : Measurable πTilde :=
    ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hΦ.neg)
  have hrev_wd : K₁.IsReversible (μ.withDensity πHat) := by
    have hinv_pos : 0 < (posteriorPartition μ Φ_tilde)⁻¹ := inv_pos.mpr hZ_tilde
    have hsmul_ne : ENNReal.ofReal (posteriorPartition μ Φ_tilde)⁻¹ ≠ 0 :=
      ENNReal.ofReal_ne_zero_iff.mpr hinv_pos
    have hwd_eq : μ.withDensity πHat =
        (ENNReal.ofReal (posteriorPartition μ Φ_tilde)⁻¹)⁻¹ • posteriorMeasure μ Φ_tilde := by
      rw [posteriorMeasure_eq_smul_withDensity μ hΦ_tilde, smul_smul,
        ENNReal.inv_mul_cancel hsmul_ne ENNReal.ofReal_ne_top, one_smul]
    rw [hwd_eq]; exact ProbabilityTheory.isReversible_smul_measure hrev _
  have hdom : ∀ᵐ x ∂μ, πHat x = 0 → πTilde x = 0 :=
    ae_of_all μ fun x hx ↦ False.elim ((ENNReal.ofReal_ne_zero_iff.mpr (Real.exp_pos _)) hx)
  rw [daTransitionKernel_def, posteriorMeasure_eq_smul_withDensity μ hΦ]
  exact ProbabilityTheory.isReversible_delayedAcceptanceKernel_smul μ K₁ hHat hTilde
    (fun _x ↦ ENNReal.ofReal_ne_top) (fun _x ↦ ENNReal.ofReal_ne_top) hrev_wd hdom _

end DelayedAcceptance
end DimensionIndependentMCMC

end Papers.arxiv_2403_08220

end
