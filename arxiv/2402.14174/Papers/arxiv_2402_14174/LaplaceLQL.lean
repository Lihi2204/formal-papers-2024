module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Lidard, Haimin Hu, Asher Hancock,
   Zixu Zhang, Albert Gimó Contreras, Vikash Modi, Jonathan DeCastro, Deepak Gopinath, Guy
   Rosman, Naomi Ehrich Leonard, María Santos, Jaime Fernández Fisac, "Blending Data-Driven
   Priors in Dynamic Games", arXiv:2402.14174 (v3), https://arxiv.org/abs/2402.14174. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Papers.arxiv_2402_14174.LQGDefs
public import TauCeti.Probability.Distributions.Gaussian.Density

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Linear–Quadratic–Laplace Approximation, Line Search, and Multi-Modal Mixture Policies

Formalization of the Linear–Quadratic–Laplace (*LQL*) approximation, stochastic line-search rollout
stability, and multi-modal finite-mixture reference policies for general nonlinear dynamic games in
Lidard et al., *Blending Data-Driven Priors in Dynamic Games* (`arXiv:2402.14174v3`).

## Main declarations

* `Papers.arxiv_2402_14174.NominalTrajectory`,
  `Papers.arxiv_2402_14174.NominalTrajectory.IsFeasible`: finite-horizon nominal trajectories
  $\eta = (\bar{x}_{0:T+1}, \bar{u}_{0:T})$ and deterministic dynamics feasibility.
* `Papers.arxiv_2402_14174.linearizedA`, `Papers.arxiv_2402_14174.linearizedB`,
  `Papers.arxiv_2402_14174.linearizedA_affine`, `Papers.arxiv_2402_14174.linearizedB_affine`:
  first-order Fréchet Jacobian matrices of transition dynamics and exact affine recovery.
* `Papers.arxiv_2402_14174.IsReferenceMode`, `Papers.arxiv_2402_14174.laplacePrecision`,
  `Papers.arxiv_2402_14174.laplaceCov`, `Papers.arxiv_2402_14174.laplaceGaussian`,
  `Papers.arxiv_2402_14174.isReferenceMode_multivariateGaussianPDFReal`,
  `Papers.arxiv_2402_14174.laplacePrecision_multivariateGaussianPDFReal`,
  `Papers.arxiv_2402_14174.laplaceCov_multivariateGaussianPDFReal`,
  `Papers.arxiv_2402_14174.laplaceGaussian_multivariateGaussianPDFReal`: Laplace Gaussian
  reference policy approximation and exactness on nondegenerate multivariate Gaussian densities.
* `Papers.arxiv_2402_14174.lineSearchKernel`,
  `Papers.arxiv_2402_14174.isAdmissibleLQGPolicy_lineSearchKernel`,
  `Papers.arxiv_2402_14174.forwardPassRollout`,
  `Papers.arxiv_2402_14174.tendsto_forwardPassRollout_zero`,
  `Papers.arxiv_2402_14174.exists_halving_step_close`: scaled stochastic line-search Gaussian
  kernels, forward-pass rollout, zero-step limit, and finite backtracking termination.
* `Papers.arxiv_2402_14174.IsSimplexWeights`, `Papers.arxiv_2402_14174.mixtureKernel`,
  `Papers.arxiv_2402_14174.isMarkovKernel_mixtureKernel`,
  `Papers.arxiv_2402_14174.isAdmissibleLQGPolicy_mixtureKernel`: probability-simplex weights and
  multi-modal convex-combination Markov feedback kernels preserving LQG admissibility.

## Source correspondence

* `subtex/formulation.tex`:
  * Lines 611–626:
    `NominalTrajectory`, `NominalTrajectory.IsFeasible`, `linearizedA`, `linearizedB`,
    `linearizedA_affine`, `linearizedB_affine`.
  * Lines 627–652:
    `IsReferenceMode`, `laplacePrecision`, `laplaceCov`, `laplaceGaussian`, `posDef_laplaceCov`,
    `isReferenceMode_multivariateGaussianPDFReal`, `laplacePrecision_multivariateGaussianPDFReal`,
    `laplaceCov_multivariateGaussianPDFReal`, `laplaceGaussian_multivariateGaussianPDFReal`.
  * Lines 655–675 (Forward Pass and Line Search): `lineSearchKernel`, `lineSearchKernel_one`,
    `posDef_smul_lineSearch`, `isAdmissibleLQGPolicy_lineSearchKernel`, `forwardPassRollout`,
    `forwardPassRollout_zero`, `tendsto_forwardPassRollout_zero`, `exists_halving_step_close`.
  * Lines 704–712: `IsSimplexWeights`,
    `mixtureKernel`, `isMarkovKernel_mixtureKernel`, `isAdmissibleLQGPolicy_mixtureKernel`.

## Formalization Notes

None.
-/

public section

open Filter InformationTheory MeasureTheory Matrix ProbabilityTheory Set TauCeti.Probability
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2402_14174

/-! ### 1. Nominal Trajectories and First-Order Dynamics Linearization -/

/-- A finite-horizon state-control nominal trajectory $\eta = (\bar{x}_{0:T+1}, \bar{u}_{0:T})$ for
an $N$-player discrete-time game on state space `EuclideanSpace ℝ nx` and player control spaces
`EuclideanSpace ℝ (m i)`. -/
@[ext]
structure NominalTrajectory (ι : Type*) (T : ℕ) (nx : Type*) [Fintype nx]
    (m : ι → Type*) [∀ i, Fintype (m i)] where
  /-- Nominal state sequence $\bar{x}_0, \dots, \bar{x}_{T+1}$. -/
  state : Fin (T + 2) → EuclideanSpace ℝ nx
  /-- Nominal control sequence $\bar{u}_0^i, \dots, \bar{u}_T^i$ of player $i$. -/
  ctrl : ∀ i, Fin (T + 1) → EuclideanSpace ℝ (m i)

section Linearization

variable {ι : Type*} {nx : Type*} [Fintype nx] {m : ι → Type*}

/-- Dynamic feasibility of a nominal trajectory `η` under deterministic transition dynamics
$x_{t+1} = f_t(x_t, u_t)$. -/
def NominalTrajectory.IsFeasible {T : ℕ} [∀ i, Fintype (m i)] (η : NominalTrajectory ι T nx m)
    (dyn : Fin (T + 1) → EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) →
      EuclideanSpace ℝ nx) : Prop :=
  ∀ t : Fin (T + 1), η.state t.succ = dyn t (η.state t.castSucc) (fun j ↦ η.ctrl j t)

lemma NominalTrajectory.isFeasible_def {T : ℕ} [∀ i, Fintype (m i)] (η : NominalTrajectory ι T nx m)
    (dyn : Fin (T + 1) → EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) →
      EuclideanSpace ℝ nx) :
    η.IsFeasible dyn =
      ∀ t : Fin (T + 1), η.state t.succ = dyn t (η.state t.castSucc) (fun j ↦ η.ctrl j t) := by rfl

@[simp]
lemma NominalTrajectory.isFeasible_iff {T : ℕ} [∀ i, Fintype (m i)]
    {η : NominalTrajectory ι T nx m}
    {dyn : Fin (T + 1) → EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) →
      EuclideanSpace ℝ nx} :
    η.IsFeasible dyn ↔
      ∀ t : Fin (T + 1), η.state t.succ = dyn t (η.state t.castSucc) (fun j ↦ η.ctrl j t) := by rfl

/-- First-order state Jacobian matrix $A = \partial_x f(\bar{x}, \bar{u})$ of a transition map `f`
with respect to the state vector at `(xBar, uBar)` in the standard Euclidean orthonormal basis. -/
noncomputable def linearizedA [DecidableEq nx]
    (f : EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) → EuclideanSpace ℝ nx)
    (xBar : EuclideanSpace ℝ nx) (uBar : ∀ j, EuclideanSpace ℝ (m j)) : Matrix nx nx ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun nx ℝ).toBasis
    (EuclideanSpace.basisFun nx ℝ).toBasis (fderiv ℝ (fun x ↦ f x uBar) xBar).toLinearMap

lemma linearizedA_def [DecidableEq nx]
    (f : EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) → EuclideanSpace ℝ nx)
    (xBar : EuclideanSpace ℝ nx) (uBar : ∀ j, EuclideanSpace ℝ (m j)) :
    linearizedA f xBar uBar =
      LinearMap.toMatrix (EuclideanSpace.basisFun nx ℝ).toBasis
        (EuclideanSpace.basisFun nx ℝ).toBasis
        (fderiv ℝ (fun x ↦ f x uBar) xBar).toLinearMap := by rfl

/-- The Euclidean linear map associated with `linearizedA f xBar uBar` equals the Fréchet derivative
of `x ↦ f x uBar` at `xBar`. -/
@[simp]
theorem toEuclideanLin_linearizedA [DecidableEq nx]
    (f : EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) → EuclideanSpace ℝ nx)
    (xBar : EuclideanSpace ℝ nx) (uBar : ∀ j, EuclideanSpace ℝ (m j)) :
    (linearizedA f xBar uBar).toEuclideanLin = (fderiv ℝ (fun x ↦ f x uBar) xBar).toLinearMap := by
  rw [linearizedA_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix _ _ _

/-- First-order control Jacobian matrix $B^j = \partial_{u^j} f(\bar{x}, \bar{u})$ of a transition
map `f` with respect to player `j`'s control vector at `(xBar, uBar)` in the standard Euclidean
orthonormal bases. -/
noncomputable def linearizedB [DecidableEq ι] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (f : EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) → EuclideanSpace ℝ nx) (j : ι)
    (xBar : EuclideanSpace ℝ nx) (uBar : ∀ k, EuclideanSpace ℝ (m k)) : Matrix nx (m j) ℝ :=
  LinearMap.toMatrix (EuclideanSpace.basisFun (m j) ℝ).toBasis
    (EuclideanSpace.basisFun nx ℝ).toBasis
    (fderiv ℝ (fun uj ↦ f xBar (Function.update uBar j uj)) (uBar j)).toLinearMap

lemma linearizedB_def [DecidableEq ι] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (f : EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) → EuclideanSpace ℝ nx) (j : ι)
    (xBar : EuclideanSpace ℝ nx) (uBar : ∀ k, EuclideanSpace ℝ (m k)) :
    linearizedB f j xBar uBar =
      LinearMap.toMatrix (EuclideanSpace.basisFun (m j) ℝ).toBasis
        (EuclideanSpace.basisFun nx ℝ).toBasis
        (fderiv ℝ (fun uj ↦ f xBar (Function.update uBar j uj)) (uBar j)).toLinearMap := by rfl

/-- The Euclidean linear map associated with `linearizedB f j xBar uBar` equals the Fréchet
derivative of `uj ↦ f xBar (Function.update uBar j uj)` at `uBar j`. -/
@[simp]
theorem toEuclideanLin_linearizedB [DecidableEq ι] [∀ j, Fintype (m j)] [∀ j, DecidableEq (m j)]
    (f : EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) → EuclideanSpace ℝ nx) (j : ι)
    (xBar : EuclideanSpace ℝ nx) (uBar : ∀ k, EuclideanSpace ℝ (m k)) :
    (linearizedB f j xBar uBar).toEuclideanLin =
      (fderiv ℝ (fun uj ↦ f xBar (Function.update uBar j uj)) (uBar j)).toLinearMap := by
  rw [linearizedB_def, Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact Matrix.toLin_toMatrix _ _ _

/-- On affine dynamics $f(x, u) = A x + \sum_k B^k u^k + c$, `linearizedA` recovers `A` at every
operating point `(xBar, uBar)`. -/
theorem linearizedA_affine [Fintype ι] [DecidableEq nx] [∀ k, Fintype (m k)]
    [∀ k, DecidableEq (m k)] (A : Matrix nx nx ℝ) (B : ∀ k, Matrix nx (m k) ℝ)
    (c xBar : EuclideanSpace ℝ nx) (uBar : ∀ k, EuclideanSpace ℝ (m k)) :
    linearizedA (fun x u ↦ A.toEuclideanLin x + ∑ k, (B k).toEuclideanLin (u k) + c)
      xBar uBar = A := by
  apply Matrix.toEuclideanLin.injective; rw [toEuclideanLin_linearizedA]
  let L := A.toEuclideanLin.toContinuousLinearMap
  have hderiv : HasFDerivAt (fun x ↦ L x + (∑ k, (B k).toEuclideanLin (uBar k) + c)) L xBar := by
    simpa using (L.hasFDerivAt (x := xBar)).add_const (∑ k, (B k).toEuclideanLin (uBar k) + c)
  have hfun : (fun x ↦ A.toEuclideanLin x + ∑ k, (B k).toEuclideanLin (uBar k) + c) =
      fun x ↦ L x + (∑ k, (B k).toEuclideanLin (uBar k) + c) := by funext x; simp [L, add_assoc]
  rw [hfun, hderiv.fderiv]; rfl

/-- On affine dynamics $f(x, u) = A x + \sum_k B^k u^k + c$, `linearizedB` for player `j` recovers
`B j` at every operating point `(xBar, uBar)`. -/
theorem linearizedB_affine [Fintype ι] [DecidableEq ι] [DecidableEq nx] [∀ k, Fintype (m k)]
    [∀ k, DecidableEq (m k)] (A : Matrix nx nx ℝ) (B : ∀ k, Matrix nx (m k) ℝ)
    (c : EuclideanSpace ℝ nx) (j : ι) (xBar : EuclideanSpace ℝ nx)
    (uBar : ∀ k, EuclideanSpace ℝ (m k)) :
    linearizedB (fun x u ↦ A.toEuclideanLin x + ∑ k, (B k).toEuclideanLin (u k) + c)
      j xBar uBar = B j := by
  apply Matrix.toEuclideanLin.injective; rw [toEuclideanLin_linearizedB]
  let Lj := (B j).toEuclideanLin.toContinuousLinearMap
  let rest := A.toEuclideanLin xBar + ∑ k ∈ Finset.univ.erase j, (B k).toEuclideanLin (uBar k) + c
  have hfun : (fun uj ↦ A.toEuclideanLin xBar +
        ∑ k, (B k).toEuclideanLin (Function.update uBar j uj k) + c) = fun uj ↦ Lj uj + rest := by
    funext uj
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), Function.update_self]
    have herase : ∑ k ∈ Finset.univ.erase j,
        (B k).toEuclideanLin (Function.update uBar j uj k) =
        ∑ k ∈ Finset.univ.erase j, (B k).toEuclideanLin (uBar k) :=
      Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [herase]; simp only [Lj, rest, LinearMap.coe_toContinuousLinearMap']; abel_nf
  have hderiv : HasFDerivAt (fun uj ↦ Lj uj + rest) Lj (uBar j) := by
    simpa using (Lj.hasFDerivAt (x := uBar j)).add_const rest
  rw [hfun, hderiv.fderiv]; rfl

end Linearization

/-! ### 2. Laplace Approximation of Reference Policies -/

/-- A control vector `μMode` is a strictly positive global mode of a reference policy density
`p : EuclideanSpace ℝ mi → ℝ` if `0 < p μMode` and `p u ≤ p μMode` for all `u`. -/
def IsReferenceMode {mi : Type*} (p : EuclideanSpace ℝ mi → ℝ)
    (μMode : EuclideanSpace ℝ mi) : Prop :=
  0 < p μMode ∧ ∀ u, p u ≤ p μMode

lemma isReferenceMode_def {mi : Type*} (p : EuclideanSpace ℝ mi → ℝ)
    (μMode : EuclideanSpace ℝ mi) :
    IsReferenceMode p μMode = (0 < p μMode ∧ ∀ u, p u ≤ p μMode) := by rfl

@[simp]
lemma isReferenceMode_iff {mi : Type*} {p : EuclideanSpace ℝ mi → ℝ}
    {μMode : EuclideanSpace ℝ mi} :
    IsReferenceMode p μMode ↔ 0 < p μMode ∧ ∀ u, p u ≤ p μMode := by rfl

/-- First-order stationarity of a reference density `p` at any global mode `μMode`. -/
theorem IsReferenceMode.fderiv_eq_zero {mi : Type*} [Finite mi] {p : EuclideanSpace ℝ mi → ℝ}
    {μMode : EuclideanSpace ℝ mi} (hmode : IsReferenceMode p μMode) :
    fderiv ℝ p μMode = 0 := by
  let _ := Fintype.ofFinite mi
  exact IsLocalMax.fderiv_eq_zero (Filter.Eventually.of_forall hmode.2)

/-- First-order stationarity of the log-density `u ↦ log (p u)` at any differentiable global mode
`μMode` of `p`. -/
theorem IsReferenceMode.fderiv_log_eq_zero {mi : Type*} [Finite mi] {p : EuclideanSpace ℝ mi → ℝ}
    {μMode : EuclideanSpace ℝ mi} (hmode : IsReferenceMode p μMode)
    (hp : DifferentiableAt ℝ p μMode) :
    fderiv ℝ (fun u ↦ Real.log (p u)) μMode = 0 := by
  let _ := Fintype.ofFinite mi
  have hlog : HasFDerivAt (fun u ↦ Real.log (p u)) ((p μMode)⁻¹ • fderiv ℝ p μMode) μMode :=
    (Real.hasStrictDerivAt_log hmode.1.ne').hasDerivAt.comp_hasFDerivAt μMode hp.hasFDerivAt
  rw [hlog.fderiv, hmode.fderiv_eq_zero, smul_zero]

/-- Negative log-density Hessian precision matrix
$-\nabla_u^2 \ln p(u)\big|_{u = \mu_{\mathrm{mode}}}$ of a reference density `p` at `μMode`,
expressed in the standard Euclidean orthonormal basis. -/
noncomputable def laplacePrecision {mi : Type*} [DecidableEq mi]
    (p : EuclideanSpace ℝ mi → ℝ) (μMode : EuclideanSpace ℝ mi) : Matrix mi mi ℝ :=
  Matrix.of fun r s ↦
    -(fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ Real.log (p w)) u (EuclideanSpace.single s 1))
      μMode (EuclideanSpace.single r 1))

lemma laplacePrecision_def {mi : Type*} [DecidableEq mi]
    (p : EuclideanSpace ℝ mi → ℝ) (μMode : EuclideanSpace ℝ mi) :
    laplacePrecision p μMode =
      Matrix.of fun r s ↦
        -(fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ Real.log (p w)) u (EuclideanSpace.single s 1))
          μMode (EuclideanSpace.single r 1)) := by rfl

@[simp]
lemma laplacePrecision_apply {mi : Type*} [DecidableEq mi]
    (p : EuclideanSpace ℝ mi → ℝ) (μMode : EuclideanSpace ℝ mi) (r s : mi) :
    laplacePrecision p μMode r s =
      -(fderiv ℝ (fun u ↦ fderiv ℝ (fun w ↦ Real.log (p w)) u (EuclideanSpace.single s 1))
        μMode (EuclideanSpace.single r 1)) := by rfl

section LaplaceGaussian

variable {mi : Type*} [Fintype mi] [DecidableEq mi]

/-- Laplace covariance matrix $\tilde{\Sigma} = (-\nabla_u^2 \ln p(\mu_{\mathrm{mode}}))^{-1}$
defined as the matrix inverse of `laplacePrecision p μMode`. -/
noncomputable def laplaceCov (p : EuclideanSpace ℝ mi → ℝ)
    (μMode : EuclideanSpace ℝ mi) : Matrix mi mi ℝ :=
  (laplacePrecision p μMode)⁻¹

lemma laplaceCov_def (p : EuclideanSpace ℝ mi → ℝ) (μMode : EuclideanSpace ℝ mi) :
    laplaceCov p μMode = (laplacePrecision p μMode)⁻¹ := by rfl

/-- Laplace Gaussian measure $\mathcal{N}(\mu_{\mathrm{mode}}, \tilde{\Sigma})$ approximating a
reference density `p` around `μMode`. -/
noncomputable def laplaceGaussian (p : EuclideanSpace ℝ mi → ℝ)
    (μMode : EuclideanSpace ℝ mi) : Measure (EuclideanSpace ℝ mi) :=
  multivariateGaussian μMode (laplaceCov p μMode)

lemma laplaceGaussian_def (p : EuclideanSpace ℝ mi → ℝ) (μMode : EuclideanSpace ℝ mi) :
    laplaceGaussian p μMode = multivariateGaussian μMode (laplaceCov p μMode) := by rfl

/-- Whenever the negative log-density Hessian `laplacePrecision p μMode` is positive definite, the
Laplace covariance matrix `laplaceCov p μMode` is positive definite. -/
theorem posDef_laplaceCov {p : EuclideanSpace ℝ mi → ℝ} {μMode : EuclideanSpace ℝ mi}
    (hprec : (laplacePrecision p μMode).PosDef) : (laplaceCov p μMode).PosDef := by
  rw [laplaceCov_def]; exact hprec.inv

private lemma inner_toEuclideanLin_eq_dotProduct_mulVec (M : Matrix mi mi ℝ)
    (u v : EuclideanSpace ℝ mi) : ⟪u, M.toEuclideanLin v⟫ = u.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by
  have hmul : (M.toEuclideanLin v).ofLp = M.mulVec v.ofLp := by
    simpa only [Matrix.toLin'_apply] using Matrix.ofLp_toLpLin (p := 2) (q := 2) M v
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (M.toEuclideanLin v).ofLp i * u.ofLp i = u.ofLp i * (M *ᵥ v.ofLp) i
  rw [hmul, mul_comm]

private lemma posDef_inner_toEuclideanLin_nonneg {M : Matrix mi mi ℝ} (hM : M.PosDef)
    (v : EuclideanSpace ℝ mi) : 0 ≤ ⟪v, M.toEuclideanLin v⟫ := by
  rw [inner_toEuclideanLin_eq_dotProduct_mulVec]
  by_cases hv : v.ofLp = 0
  · simp [hv]
  · exact le_of_lt (by simpa using hM.dotProduct_mulVec_pos hv)

private lemma posDef_inner_toEuclideanLin_eq_zero_iff {M : Matrix mi mi ℝ} (hM : M.PosDef)
    (v : EuclideanSpace ℝ mi) : ⟪v, M.toEuclideanLin v⟫ = 0 ↔ v = 0 := by
  refine ⟨fun h0 ↦ ?_, by rintro rfl; simp⟩
  by_contra hv
  have hlp : v.ofLp ≠ 0 := fun h ↦ hv ((WithLp.ofLp_eq_zero 2).mp h)
  have hpos : 0 < v.ofLp ⬝ᵥ (M *ᵥ v.ofLp) := by simpa using hM.dotProduct_mulVec_pos hlp
  rw [← inner_toEuclideanLin_eq_dotProduct_mulVec] at hpos; linarith

/-- For any positive-definite covariance matrix `S₀`, the mean `μ₀` is a strictly positive global
mode of `multivariateGaussianPDFReal μ₀ S₀`. -/
theorem isReferenceMode_multivariateGaussianPDFReal (μ₀ : EuclideanSpace ℝ mi)
    {S₀ : Matrix mi mi ℝ} (hS₀ : S₀.PosDef) :
    IsReferenceMode (multivariateGaussianPDFReal μ₀ S₀) μ₀ := by
  refine ⟨multivariateGaussianPDFReal_pos hS₀.det_pos μ₀ μ₀, fun u ↦ ?_⟩
  rw [multivariateGaussianPDFReal_def]; dsimp only
  have hdet := hS₀.det_pos
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [sub_self, map_zero, inner_zero_left, neg_zero, zero_div]
  exact Real.exp_le_exp.mpr (by linarith [posDef_inner_toEuclideanLin_nonneg hS₀.inv (u - μ₀)])

/-- For a positive-definite covariance matrix `S₀`, `μ₀` is the unique global maximizer of
`multivariateGaussianPDFReal μ₀ S₀`. -/
theorem multivariateGaussianPDFReal_eq_self_iff (μ₀ : EuclideanSpace ℝ mi)
    {S₀ : Matrix mi mi ℝ} (hS₀ : S₀.PosDef) (u : EuclideanSpace ℝ mi) :
    multivariateGaussianPDFReal μ₀ S₀ u = multivariateGaussianPDFReal μ₀ S₀ μ₀ ↔ u = μ₀ := by
  refine ⟨fun heq ↦ ?_, by rintro rfl; rfl⟩
  rw [multivariateGaussianPDFReal_def] at heq; dsimp only at heq
  have hdet := hS₀.det_pos
  have hC : (2 * Real.pi) ^ (-(Fintype.card mi : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2) ≠ 0 := by
    positivity
  have hexp := mul_left_cancel₀ hC heq
  rw [sub_self, map_zero, inner_zero_left, neg_zero, zero_div] at hexp
  have hquad : ⟪u - μ₀, S₀⁻¹.toEuclideanLin (u - μ₀)⟫ = 0 := by linarith [Real.exp_injective hexp]
  exact sub_eq_zero.mp ((posDef_inner_toEuclideanLin_eq_zero_iff hS₀.inv (u - μ₀)).mp hquad)

/-- Exactness of `laplacePrecision` on a nondegenerate multivariate Gaussian density: the negative
log-density Hessian at `μ₀` recovers the exact precision matrix `S₀⁻¹`. -/
theorem laplacePrecision_multivariateGaussianPDFReal (μ₀ : EuclideanSpace ℝ mi)
    {S₀ : Matrix mi mi ℝ} (hS₀ : S₀.PosDef) :
    laplacePrecision (multivariateGaussianPDFReal μ₀ S₀) μ₀ = S₀⁻¹ := by
  have hdet := hS₀.det_pos
  set C : ℝ := (2 * Real.pi) ^ (-(Fintype.card mi : ℝ) / 2) * S₀.det ^ (-(1 : ℝ) / 2)
  have hC : 0 < C := by positivity
  let L := S₀⁻¹.toEuclideanLin.toContinuousLinearMap
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hS₀.inv.isHermitian
  have hlog : (fun w ↦ Real.log (multivariateGaussianPDFReal μ₀ S₀ w)) =
      fun w ↦ Real.log C - 2⁻¹ * ⟪w - μ₀, L (w - μ₀)⟫ := by
    funext w; rw [multivariateGaussianPDFReal_def]; dsimp only
    rw [Real.log_mul hC.ne' (Real.exp_pos _).ne', Real.log_exp]
    simp only [L, LinearMap.coe_toContinuousLinearMap']; ring
  have hfderiv₁ : ∀ u d : EuclideanSpace ℝ mi,
      fderiv ℝ (fun w ↦ Real.log (multivariateGaussianPDFReal μ₀ S₀ w)) u d = -⟪u - μ₀, L d⟫ := by
    intro u d; rw [hlog]
    have hsub : HasFDerivAt (fun w : EuclideanSpace ℝ mi ↦ w - μ₀)
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ mi)) u := (hasFDerivAt_id u).sub_const μ₀
    have hLsub : HasFDerivAt (fun w : EuclideanSpace ℝ mi ↦ L (w - μ₀)) L u :=
      L.hasFDerivAt.comp u hsub
    have hquad : HasFDerivAt (fun w ↦ Real.log C - 2⁻¹ * ⟪w - μ₀, L (w - μ₀)⟫)
        (0 - (2 : ℝ)⁻¹ • ((fderivInnerCLM ℝ (u - μ₀, L (u - μ₀))).comp
          ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ mi)).prod L))) u :=
      (hasFDerivAt_const (Real.log C) u).sub ((hsub.inner ℝ hLsub).const_mul (2⁻¹ : ℝ))
    rw [hquad.fderiv]
    simp only [zero_sub, neg_apply, smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
      smul_eq_mul]
    have hsym_ud : ⟪d, L (u - μ₀)⟫ = ⟪u - μ₀, L d⟫ :=
      (real_inner_comm _ _).trans (hsym (u - μ₀) d)
    rw [hsym_ud]; ring
  ext r s; rw [laplacePrecision_apply]
  have hfun_s : (fun u ↦ fderiv ℝ (fun w ↦ Real.log (multivariateGaussianPDFReal μ₀ S₀ w)) u
      (EuclideanSpace.single s 1)) = fun u ↦ -⟪u - μ₀, L (EuclideanSpace.single s 1)⟫ :=
    funext fun u ↦ hfderiv₁ u (EuclideanSpace.single s 1)
  rw [hfun_s]
  have hsub₀ : HasFDerivAt (fun u : EuclideanSpace ℝ mi ↦ u - μ₀)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ mi)) μ₀ := (hasFDerivAt_id μ₀).sub_const μ₀
  have hc₀ : HasFDerivAt (fun _ : EuclideanSpace ℝ mi ↦ L (EuclideanSpace.single s 1))
      (0 : EuclideanSpace ℝ mi →L[ℝ] EuclideanSpace ℝ mi) μ₀ := hasFDerivAt_const _ μ₀
  have hderiv₂ : HasFDerivAt (fun u ↦ -⟪u - μ₀, L (EuclideanSpace.single s 1)⟫)
      (-((fderivInnerCLM ℝ (μ₀ - μ₀, L (EuclideanSpace.single s 1))).comp
        ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ mi)).prod
          (0 : EuclideanSpace ℝ mi →L[ℝ] EuclideanSpace ℝ mi)))) μ₀ := (hsub₀.inner ℝ hc₀).neg
  rw [hderiv₂.fderiv]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, zero_apply, fderivInnerCLM_apply, inner_zero_right, zero_add,
    neg_neg, L, LinearMap.coe_toContinuousLinearMap', inner_toEuclideanLin_eq_dotProduct_mulVec]
  simp [EuclideanSpace.single, dotProduct, Matrix.mulVec]

/-- Exactness of `laplaceCov` on a nondegenerate multivariate Gaussian density: the Laplace
covariance matrix at `μ₀` equals `S₀`. -/
theorem laplaceCov_multivariateGaussianPDFReal (μ₀ : EuclideanSpace ℝ mi)
    {S₀ : Matrix mi mi ℝ} (hS₀ : S₀.PosDef) :
    laplaceCov (multivariateGaussianPDFReal μ₀ S₀) μ₀ = S₀ := by
  rw [laplaceCov_def, laplacePrecision_multivariateGaussianPDFReal μ₀ hS₀]
  exact Matrix.nonsing_inv_nonsing_inv S₀ (isUnit_iff_ne_zero.mpr hS₀.det_pos.ne')

/-- Exactness of `laplaceGaussian` on a nondegenerate multivariate Gaussian density: the Laplace
Gaussian approximation around `μ₀` recovers `multivariateGaussian μ₀ S₀`. -/
theorem laplaceGaussian_multivariateGaussianPDFReal (μ₀ : EuclideanSpace ℝ mi)
    {S₀ : Matrix mi mi ℝ} (hS₀ : S₀.PosDef) :
    laplaceGaussian (multivariateGaussianPDFReal μ₀ S₀) μ₀ = multivariateGaussian μ₀ S₀ := by
  rw [laplaceGaussian_def, laplaceCov_multivariateGaussianPDFReal μ₀ hS₀]

end LaplaceGaussian

/-! ### 3. Stochastic Line Search and Forward-Pass Rollout Stability -/

/-- For positive step size `0 < ε` and positive-definite covariance `covMat`, the scaled covariance
`ε • covMat` remains positive definite. -/
theorem posDef_smul_lineSearch {mi : Type*} {ε : ℝ} (hε : 0 < ε) {covMat : Matrix mi mi ℝ}
    (hcov : covMat.PosDef) : (ε • covMat).PosDef := hcov.smul hε

section LineSearch

variable {nx mi : Type*} [Fintype nx] [DecidableEq nx] [Fintype mi] [DecidableEq mi]

/-- Scaled stochastic line-search Gaussian feedback kernel
$\mathcal{N}(-\varepsilon K x - \varepsilon \kappa, \varepsilon \Sigma)$ for step size
$\varepsilon \in \mathbb{R}$. -/
noncomputable def lineSearchKernel (ε : ℝ) (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi)
    (covMat : Matrix mi mi ℝ) : Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ mi) :=
  affineGaussianKernel (ε • K) (ε • κ) (ε • covMat)

lemma lineSearchKernel_def (ε : ℝ) (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi)
    (covMat : Matrix mi mi ℝ) :
    lineSearchKernel ε K κ covMat = affineGaussianKernel (ε • K) (ε • κ) (ε • covMat) := by rfl

@[simp]
lemma lineSearchKernel_apply (ε : ℝ) (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi)
    (covMat : Matrix mi mi ℝ) (x : EuclideanSpace ℝ nx) :
    lineSearchKernel ε K κ covMat x =
      multivariateGaussian (-(ε • K).toEuclideanLin x - ε • κ) (ε • covMat) := by
  rw [lineSearchKernel_def, affineGaussianKernel_apply]

/-- Every `lineSearchKernel` is a Markov kernel. -/
instance instIsMarkovKernelLineSearchKernel (ε : ℝ) (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi)
    (covMat : Matrix mi mi ℝ) : IsMarkovKernel (lineSearchKernel ε K κ covMat) := by
  rw [lineSearchKernel_def]; infer_instance

/-- At unit step size `ε = 1`, `lineSearchKernel` equals the unscaled `affineGaussianKernel`. -/
@[simp]
theorem lineSearchKernel_one (K : Matrix mi nx ℝ) (κ : EuclideanSpace ℝ mi)
    (covMat : Matrix mi mi ℝ) :
    lineSearchKernel 1 K κ covMat = affineGaussianKernel K κ covMat := by
  rw [lineSearchKernel_def, one_smul, one_smul, one_smul]

/-- For any nonnegative step size `0 ≤ ε` and stagewise positive-semidefinite covariances
`covMat t`, the time-varying `lineSearchKernel` policy satisfies `IsAdmissibleLQGPolicy`. -/
theorem isAdmissibleLQGPolicy_lineSearchKernel {T : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (K : Fin (T + 1) → Matrix mi nx ℝ) (κ : Fin (T + 1) → EuclideanSpace ℝ mi)
    (covMat : Fin (T + 1) → Matrix mi mi ℝ) (hcov : ∀ t, (covMat t).PosSemidef) :
    IsAdmissibleLQGPolicy (fun t ↦ lineSearchKernel ε (K t) (κ t) (covMat t)) := by
  simp only [lineSearchKernel_def]
  exact isAdmissibleLQGPolicy_affineGaussianKernel (fun t ↦ ε • K t) (fun t ↦ ε • κ t)
    (fun t ↦ ε • covMat t) fun t ↦ (hcov t).smul hε

end LineSearch

section Rollout

variable {ι : Type*} {T : ℕ} {nx : Type*} [Fintype nx] [DecidableEq nx]
  {m : ι → Type*} [∀ i, Fintype (m i)]

/-- Forward-pass trajectory update rolling out deterministic dynamics `dyn` from `η.state 0` under
the line-search control law
$u_t^{i,+} = \bar{u}_t^i - \varepsilon K_t^i (x_t^+ - \bar{x}_t) - \varepsilon \kappa_t^i$. -/
noncomputable def forwardPassRollout
    (dyn : Fin (T + 1) → EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) →
      EuclideanSpace ℝ nx)
    (η : NominalTrajectory ι T nx m) (K : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
    (κ : ∀ i, Fin (T + 1) → EuclideanSpace ℝ (m i)) (ε : ℝ) : NominalTrajectory ι T nx m :=
  let xPlus : Fin (T + 2) → EuclideanSpace ℝ nx :=
    Fin.induction (η.state 0) fun t xt ↦
      dyn t xt (fun j ↦ η.ctrl j t + (-(ε • K j t).toEuclideanLin (xt - η.state t.castSucc) -
        ε • κ j t))
  { state := xPlus
    ctrl := fun i t ↦ η.ctrl i t + (-(ε • K i t).toEuclideanLin (xPlus t.castSucc -
      η.state t.castSucc) - ε • κ i t) }

section RolloutBasic

variable (dyn : Fin (T + 1) → EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) →
    EuclideanSpace ℝ nx)
  (η : NominalTrajectory ι T nx m) (K : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ)
  (κ : ∀ i, Fin (T + 1) → EuclideanSpace ℝ (m i)) (ε : ℝ)

@[simp]
lemma forwardPassRollout_state_zero : (forwardPassRollout dyn η K κ ε).state 0 = η.state 0 := by
  simp [forwardPassRollout]

@[simp]
lemma forwardPassRollout_ctrl (i : ι) (t : Fin (T + 1)) :
    (forwardPassRollout dyn η K κ ε).ctrl i t =
      η.ctrl i t + (-(ε • K i t).toEuclideanLin
        ((forwardPassRollout dyn η K κ ε).state t.castSucc - η.state t.castSucc) -
        ε • κ i t) := by rfl

@[simp]
lemma forwardPassRollout_state_succ (t : Fin (T + 1)) :
    (forwardPassRollout dyn η K κ ε).state t.succ =
      dyn t ((forwardPassRollout dyn η K κ ε).state t.castSucc)
        (fun j ↦ (forwardPassRollout dyn η K κ ε).ctrl j t) := by
  simp [forwardPassRollout]

/-- Every forward-pass trajectory produced by `forwardPassRollout` is dynamically feasible under
`dyn`. -/
theorem isFeasible_forwardPassRollout : (forwardPassRollout dyn η K κ ε).IsFeasible dyn :=
  fun t ↦ forwardPassRollout_state_succ dyn η K κ ε t

end RolloutBasic

section RolloutLimit

variable {dyn : Fin (T + 1) → EuclideanSpace ℝ nx → (∀ j, EuclideanSpace ℝ (m j)) →
    EuclideanSpace ℝ nx} {η : NominalTrajectory ι T nx m}
  (K : ∀ i, Fin (T + 1) → Matrix (m i) nx ℝ) (κ : ∀ i, Fin (T + 1) → EuclideanSpace ℝ (m i))

/-- At step size `ε = 0`, rolling out from a dynamically feasible nominal trajectory `η` recovers
`η` identically at every state and control stage. -/
theorem forwardPassRollout_zero (hfeas : η.IsFeasible dyn) :
    forwardPassRollout dyn η K κ 0 = η := by
  have hstate : ∀ s : Fin (T + 2), (forwardPassRollout dyn η K κ 0).state s = η.state s := by
    intro s; induction s using Fin.induction with
    | zero => simp
    | succ t ih =>
      rw [forwardPassRollout_state_succ, ih]
      have hctrl : (fun j ↦ (forwardPassRollout dyn η K κ 0).ctrl j t) = fun j ↦ η.ctrl j t := by
        funext j; simp [ih]
      rw [hctrl, ← hfeas t]
  refine NominalTrajectory.ext (funext hstate) (funext fun i ↦ funext fun t ↦ ?_)
  simp [hstate t.castSucc]

private lemma continuous_ctrl_of_continuous_state (η : NominalTrajectory ι T nx m) (i : ι)
    (t : Fin (T + 1))
    (hs : Continuous (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).state t.castSucc)) :
    Continuous (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).ctrl i t) := by
  let Ki := (K i t).toEuclideanLin.toContinuousLinearMap
  have hfun : (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).ctrl i t) =
      fun ε ↦ η.ctrl i t + (-(ε • Ki ((forwardPassRollout dyn η K κ ε).state t.castSucc -
        η.state t.castSucc)) - ε • κ i t) := by funext ε; simp [Ki]
  rw [hfun]
  exact continuous_const.add
    ((continuous_id.smul (Ki.continuous.comp (hs.sub continuous_const))).neg.sub
      (continuous_id.smul continuous_const))

private lemma continuous_forwardPassRollout_state_aux (η : NominalTrajectory ι T nx m)
    (hdyn : ∀ t, Continuous (fun p : EuclideanSpace ℝ nx × (∀ j, EuclideanSpace ℝ (m j)) ↦
      dyn t p.1 p.2)) (s : Fin (T + 2)) :
    Continuous (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).state s) := by
  induction s using Fin.induction with
  | zero => simpa only [forwardPassRollout_state_zero] using continuous_const
  | succ t ih =>
    have hsucc : (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).state t.succ) =
        fun ε ↦ dyn t ((forwardPassRollout dyn η K κ ε).state t.castSucc)
          (fun j ↦ (forwardPassRollout dyn η K κ ε).ctrl j t) :=
      funext fun ε ↦ forwardPassRollout_state_succ dyn η K κ ε t
    rw [hsucc]
    exact (hdyn t).comp (ih.prodMk
      (continuous_pi fun j ↦ continuous_ctrl_of_continuous_state K κ η j t ih))

/-- Under continuous transition dynamics `dyn` and a feasible nominal trajectory `η`, every stage
state and player control of `forwardPassRollout dyn η K κ ε` converges to `η` as `ε → 0`. -/
theorem tendsto_forwardPassRollout_zero
    (hdyn : ∀ t, Continuous (fun p : EuclideanSpace ℝ nx × (∀ j, EuclideanSpace ℝ (m j)) ↦
      dyn t p.1 p.2)) (hfeas : η.IsFeasible dyn) :
    (∀ s : Fin (T + 2),
      Tendsto (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).state s) (𝓝 0) (𝓝 (η.state s))) ∧
    ∀ (i : ι) (t : Fin (T + 1)),
      Tendsto (fun ε : ℝ ↦ (forwardPassRollout dyn η K κ ε).ctrl i t) (𝓝 0) (𝓝 (η.ctrl i t)) := by
  have h0 := forwardPassRollout_zero K κ hfeas
  refine ⟨fun s ↦ ?_, fun i t ↦ ?_⟩
  · simpa only [ContinuousAt, h0] using
      (continuous_forwardPassRollout_state_aux K κ η hdyn s).continuousAt (x := 0)
  · have hs := continuous_forwardPassRollout_state_aux K κ η hdyn t.castSucc
    simpa only [ContinuousAt, h0] using
      (continuous_ctrl_of_continuous_state K κ η i t hs).continuousAt (x := 0)

/-- **Backtracking line-search proximity termination**: for any finite player set `ι`, continuous
dynamics `dyn`, dynamically feasible nominal trajectory `η`, and tolerance `δ > 0`, there exists a
halving iteration `k : ℕ` with step size $\varepsilon = 2^{-k} \in (0, 1]$ keeping every rolled-out
state and player control within Euclidean distance `< δ` of `η`. -/
theorem exists_halving_step_close [Finite ι]
    (hdyn : ∀ t, Continuous (fun p : EuclideanSpace ℝ nx × (∀ j, EuclideanSpace ℝ (m j)) ↦
      dyn t p.1 p.2)) (hfeas : η.IsFeasible dyn) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ((2 : ℝ)⁻¹) ^ k ∈ Set.Ioc 0 1 ∧
      (∀ s, dist ((forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)).state s) (η.state s) < δ) ∧
      ∀ i t, dist ((forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)).ctrl i t) (η.ctrl i t) < δ := by
  have hlim := tendsto_forwardPassRollout_zero K κ hdyn hfeas
  have hhalf : Tendsto (fun k : ℕ ↦ ((2 : ℝ)⁻¹) ^ k) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
  have hev_state : ∀ᶠ k : ℕ in atTop,
      ∀ s, dist ((forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)).state s) (η.state s) < δ :=
    Filter.eventually_all.mpr fun s ↦
      ((hlim.1 s).comp hhalf).eventually (Metric.ball_mem_nhds (η.state s) hδ)
  have hev_ctrl : ∀ᶠ k : ℕ in atTop, ∀ p : ι × Fin (T + 1),
      dist ((forwardPassRollout dyn η K κ (((2 : ℝ)⁻¹) ^ k)).ctrl p.1 p.2)
        (η.ctrl p.1 p.2) < δ :=
    Filter.eventually_all.mpr fun p ↦
      ((hlim.2 p.1 p.2).comp hhalf).eventually (Metric.ball_mem_nhds (η.ctrl p.1 p.2) hδ)
  obtain ⟨k, hks, hkc⟩ := (hev_state.and hev_ctrl).exists
  refine ⟨k, ⟨by positivity, pow_le_one₀ (by positivity) (by norm_num)⟩, hks, fun i t ↦ hkc (i, t)⟩

end RolloutLimit

end Rollout

/-! ### 4. Multi-Modal Mixture Reference Policies -/

section Mixture

private lemma integrable_finset_sum_smul_measure {M α : Type*} [MeasurableSpace α]
    (s : Finset M) (c : M → ℝ≥0) (μ : M → Measure α) {f : α → ℝ}
    (hf : ∀ m ∈ s, Integrable f (μ m)) : Integrable f (∑ m ∈ s, (c m : ℝ≥0∞) • μ m) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have ha_int : Integrable f ((c a : ℝ≥0∞) • μ a) :=
      (hf a (Finset.mem_insert_self a s)).smul_measure_nnreal
    exact ha_int.add_measure (ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm))

private lemma integral_finset_sum_smul_measure {M α : Type*} [MeasurableSpace α]
    (s : Finset M) (c : M → ℝ≥0) (μ : M → Measure α) {f : α → ℝ}
    (hf : ∀ m ∈ s, Integrable f (μ m)) :
    ∫ u, f u ∂(∑ m ∈ s, (c m : ℝ≥0∞) • μ m) = ∑ m ∈ s, (c m : ℝ) * ∫ u, f u ∂(μ m) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_int : Integrable f ((c a : ℝ≥0∞) • μ a) :=
      (hf a (Finset.mem_insert_self a s)).smul_measure_nnreal
    have hs_int := integrable_finset_sum_smul_measure s c μ
      fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)
    rw [integral_add_measure ha_int hs_int, ih fun m hm ↦ hf m (Finset.mem_insert_of_mem hm)]
    congr 1
    change ∫ u, f u ∂(c a • μ a) = (c a : ℝ) * ∫ u, f u ∂(μ a)
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]

variable {M : Type*} [Fintype M]

/-- A weight vector `w : M → ℝ` over a finite mode set `M` lies in the probability simplex if every
weight is nonnegative and the weights sum to `1`. -/
def IsSimplexWeights (w : M → ℝ) : Prop := (∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1

lemma isSimplexWeights_def (w : M → ℝ) :
    IsSimplexWeights w = ((∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1) := by rfl

@[simp]
lemma isSimplexWeights_iff {w : M → ℝ} :
    IsSimplexWeights w ↔ (∀ m, 0 ≤ w m) ∧ ∑ m, w m = 1 := by rfl

section MixtureKernel

variable {X U : Type*} [MeasurableSpace X] [MeasurableSpace U]

/-- Multi-modal mixture kernel $\sum_{m} \alpha_m \tilde{\pi}^m(\cdot \mid x)$ formed as a finite
weighted sum of component kernels `comp m`. -/
noncomputable def mixtureKernel (w : M → ℝ) (comp : M → Kernel X U) : Kernel X U where
  toFun x := ∑ m, ENNReal.ofReal (w m) • comp m x
  measurable' := Measure.measurable_of_measurable_coe _ fun s hs ↦ by
    simp only [sum_apply, smul_apply, smul_eq_mul]
    exact Finset.measurable_sum Finset.univ fun m _ ↦
      measurable_const.mul ((Measure.measurable_coe hs).comp (comp m).measurable)

lemma mixtureKernel_def (w : M → ℝ) (comp : M → Kernel X U) (x : X) :
    mixtureKernel w comp x = ∑ m, ENNReal.ofReal (w m) • comp m x := by rfl

@[simp]
lemma mixtureKernel_apply (w : M → ℝ) (comp : M → Kernel X U) (x : X) :
    mixtureKernel w comp x = ∑ m, ENNReal.ofReal (w m) • comp m x := by rfl

/-- Under probability-simplex weights `IsSimplexWeights w`, any convex combination `mixtureKernel`
of Markov component kernels is a Markov kernel. -/
theorem isMarkovKernel_mixtureKernel {w : M → ℝ} (hw : IsSimplexWeights w)
    (comp : M → Kernel X U) [∀ m, IsMarkovKernel (comp m)] :
    IsMarkovKernel (mixtureKernel w comp) where
  isProbabilityMeasure x :=
    { measure_univ := by
        rw [mixtureKernel_apply, sum_apply]
        simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
        rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ hw.1 m, hw.2, ENNReal.ofReal_one] }

end MixtureKernel

/-- Any finite convex combination `mixtureKernel` with stagewise simplex weights of admissible LQG
component policies satisfies `IsAdmissibleLQGPolicy`. -/
theorem isAdmissibleLQGPolicy_mixtureKernel {T : ℕ} {nx mi : Type*} [Fintype nx] [Fintype mi]
    {w : Fin (T + 1) → M → ℝ} (hw : ∀ t, IsSimplexWeights (w t))
    {comp : M → Fin (T + 1) → Kernel (EuclideanSpace ℝ nx) (EuclideanSpace ℝ mi)}
    (hcomp : ∀ m, IsAdmissibleLQGPolicy (comp m)) :
    IsAdmissibleLQGPolicy (fun t ↦ mixtureKernel (w t) (fun m ↦ comp m t)) := by
  rw [isAdmissibleLQGPolicy_iff]
  have hcomp' := fun m ↦ (isAdmissibleLQGPolicy_iff).mp (hcomp m)
  have hcoe : ∀ t x, (∑ m, ENNReal.ofReal (w t m) • comp m t x) =
      ∑ m, ((Real.toNNReal (w t m) : ℝ≥0) : ℝ≥0∞) • comp m t x :=
    fun t x ↦ Finset.sum_congr rfl fun m _ ↦ by rw [ENNReal.ofReal]
  refine ⟨fun t ↦ @isMarkovKernel_mixtureKernel _ _ _ _ _ _ _ (hw t)
      (fun m ↦ comp m t) (fun m ↦ (hcomp' m).1 t), fun t x ↦ ?_, fun t ↦ ?_⟩
  · rw [memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id, mixtureKernel_apply, hcoe]
    exact integrable_finset_sum_smul_measure Finset.univ (fun m ↦ Real.toNNReal (w t m))
      (fun m ↦ comp m t x) (f := fun u ↦ ‖u‖ ^ 2) fun m _ ↦
        (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp ((hcomp' m).2.1 t x)
  · choose Cm hCm_nonneg hCm_le using fun m ↦ (hcomp' m).2.2 t
    refine ⟨∑ m, w t m * Cm m, Finset.sum_nonneg fun m _ ↦ mul_nonneg ((hw t).1 m) (hCm_nonneg m),
      fun x ↦ ?_⟩
    rw [mixtureKernel_apply, hcoe,
      integral_finset_sum_smul_measure Finset.univ (fun m ↦ Real.toNNReal (w t m))
        (fun m ↦ comp m t x) (f := fun u ↦ ‖u‖ ^ 2) fun m _ ↦
          (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).mp ((hcomp' m).2.1 t x),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun m _ ↦ ?_
    rw [Real.coe_toNNReal (w t m) ((hw t).1 m), mul_assoc]
    exact mul_le_mul_of_nonneg_left (hCm_le m x) ((hw t).1 m)

end Mixture

end Papers.arxiv_2402_14174
