module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianshu Wen, Matthew J. Zahr, "An augmented
   Lagrangian trust-region method with inexact gradient evaluations to accelerate constrained
   optimization problems using model hyperreduction", arXiv:2405.14827 (arXiv:2405.14827v1),
   https://arxiv.org/abs/2405.14827. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.TrustRegion.PolyhedralFace
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# High-Dimensional Optimization Formulation, Augmented Lagrangian, and Adjoint Method

Formalization of Section 2 (`pdeopt.tex`) of Wen & Zahr (`arXiv:2405.14827v1`):
parametrized nonlinear high-dimensional models (HDMs) with elemental assembly, full-space
side-constrained optimization, augmented Lagrangian conversion and reduced-space reformulation,
adjoint residuals and unique adjoint solutions, gradient reconstruction, exact adjoint gradient
identity, and unassembled elemental decompositions.

## Main declarations

- **HDM & assembly**: `Papers.arxiv_2405_14827.ParametricHDM`, `matToCLM`, `elemState`,
  `elemNeighbor`, `residual`, `qoi`, `sideConstraint`, `boundBox`, `fullSpaceFeasible`,
  `IsFullSpaceMinimizer`.
- **Augmented Lagrangian & reduced space**: `augLagLagrangian`, `augLag`,
  `augLagElemLagrangian`, `augLag_eq_unassembled`, `IsUniquePrimalSol`, `reducedAugLag`,
  `IsReducedAugLagMinimizer`.
- **Adjoint & gradient reconstruction**: `adjointResidual`, `adjointLagrangian`,
  `adjointElemLagrangian`, `adjointResidual_eq_regroup`, `adjointResidual_eq_unassembled`,
  `adjointSolOfInvertible`, `gradReconstruct`, `gradReconstructVec`, `gradReconstructLagrangian`,
  `gradReconstructElemLagrangian`, `gradReconstruct_eq_regroup`,
  `gradReconstruct_eq_unassembled`, `hasGradientAt_reducedAugLag`, `gradient_reducedAugLag`.

## Source correspondence

From `pdeopt.tex` (`arXiv:2405.14827v1`, Section 2):
- Eq. (1), Eq. (2): `residual`.
- Eq. (3), Eq. (10): `boundBox`, `fullSpaceFeasible`, `IsFullSpaceMinimizer`.
- Eq. (5), Eq. (9): `augLagLagrangian`, `augLag`, `reducedAugLag`, `IsReducedAugLagMinimizer`.
- Eq. (11), Eq. (14): `adjointResidual`, `adjointLagrangian`,
  `adjointResidual_eq_regroup`, `adjointSolOfInvertible`.
- Eq. (16), Eq. (19): `gradReconstruct`, `gradReconstructVec`, `gradReconstructLagrangian`,
  `gradReconstruct_eq_regroup`, `hasGradientAt_reducedAugLag`, `gradient_reducedAugLag`.
- Eq. (20), Eq. (24):
  `augLag_eq_unassembled`, `adjointResidual_eq_unassembled`, `gradReconstruct_eq_unassembled`.

## Formalization Notes

None for Section 2.
-/

public section

namespace Papers.arxiv_2405_14827

noncomputable section

open Finset Set
open scoped InnerProductSpace Matrix RealInnerProductSpace

/-! ### Euclidean matrix continuous linear map helpers -/

/-- Continuous linear map on `EuclideanSpace ℝ` induced by a real matrix `A`. -/
def matToCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
  LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)

/-- Definitional unfolding of `matToCLM`. -/
lemma matToCLM_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    matToCLM A = LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A) := by rfl

/-- Evaluation of `matToCLM A` as matrix-vector multiplication on coordinates. -/
@[simp, grind =] lemma matToCLM_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin m) :
    matToCLM A x i = ∑ j : Fin n, A i j * x j := by
  simp only [matToCLM_def, LinearMap.coe_toContinuousLinearMap']
  change (Matrix.toLpLin 2 2 A x) i = ∑ j : Fin n, A i j * x j
  rw [Matrix.toLpLin_apply]
  rfl

/-- Composition of `matToCLM` corresponds to matrix multiplication. -/
@[simp] lemma matToCLM_comp {m n p : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    (matToCLM A).comp (matToCLM B) = matToCLM (A * B) := by
  ext x i
  simp only [ContinuousLinearMap.comp_apply, matToCLM_apply, Matrix.mul_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Hilbert adjoint of `matToCLM A` equals `matToCLM Aᵀ`. -/
@[simp] lemma adjoint_matToCLM {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    (matToCLM A).adjoint = matToCLM Aᵀ := by
  refine ContinuousLinearMap.ext fun v ↦ ext_inner_right ℝ fun u ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]
  simp only [matToCLM_def, LinearMap.coe_toContinuousLinearMap',
    EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (Matrix.toLpLin 2 2 A u).ofLp ⬝ᵥ v.ofLp =
    u.ofLp ⬝ᵥ (Matrix.toLpLin 2 2 Aᵀ v).ofLp
  simp only [Matrix.toLpLin_apply]
  change (A *ᵥ u.ofLp) ⬝ᵥ v.ofLp = u.ofLp ⬝ᵥ (Aᵀ *ᵥ v.ofLp)
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Inner-product identity `⟪u, matToCLM A v⟫ = ⟪matToCLM Aᵀ u, v⟫`. -/
lemma inner_matToCLM_right {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪u, matToCLM A v⟫_ℝ = ⟪matToCLM Aᵀ u, v⟫_ℝ := by
  rw [← adjoint_matToCLM A, ContinuousLinearMap.adjoint_inner_left]

/-! ### High-dimensional model and elemental assembly -/

/-- Parametrized discrete high-dimensional model (HDM) with elemental residual, objective, and
side-constraint assembly and parameter bound box `[μl, μu]` inside `Dcal`. -/
structure ParametricHDM where
  /-- Global primal state dimension `N_u`. -/
  Nu : ℕ
  /-- Parameter vector dimension `N_μ`. -/
  Nμ : ℕ
  /-- Side constraint dimension `N_c`. -/
  Nc : ℕ
  /-- Number of mesh elements `N_e`. -/
  Ne : ℕ
  /-- Elemental primal DoF counts `N_u^e`. -/
  Nue : Fin Ne → ℕ
  /-- Elemental neighbor DoF counts `N_u^{e'}`. -/
  Nue' : Fin Ne → ℕ
  /-- Parameter domain `Dcal ⊂ ℝ^{N_μ}`. -/
  Dcal : Set (EuclideanSpace ℝ (Fin Nμ))
  /-- Parameter lower bounds `μ_l`. -/
  μl : Fin Nμ → ℝ
  /-- Parameter upper bounds `μ_u`. -/
  μu : Fin Nμ → ℝ
  /-- Elemental-to-global state assembly operators `P_e`. -/
  Pe : ∀ e : Fin Ne, Matrix (Fin Nu) (Fin (Nue e)) ℝ
  /-- Neighbor elemental-to-global assembly operators `P_e'`. -/
  Pe' : ∀ e : Fin Ne, Matrix (Fin Nu) (Fin (Nue' e)) ℝ
  /-- Elemental residual maps `r_e(u_e, u_e', μ)`. -/
  re : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (Nue e)) → EuclideanSpace ℝ (Fin (Nue' e)) →
    EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (Nue e))
  /-- Elemental quantity-of-interest contributions `j_e(u_e, μ)`. -/
  je : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (Nue e)) → EuclideanSpace ℝ (Fin Nμ) → ℝ
  /-- Elemental side-constraint contributions `c_e(u_e, μ)`. -/
  ce : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (Nue e)) → EuclideanSpace ℝ (Fin Nμ) →
    EuclideanSpace ℝ (Fin Nc)

/-- Disassembled elemental DoFs `u_e = P_eᵀ u` for element `e`. -/
def elemState (P : ParametricHDM) (e : Fin P.Ne)
    (u : EuclideanSpace ℝ (Fin P.Nu)) : EuclideanSpace ℝ (Fin (P.Nue e)) :=
  matToCLM (P.Pe e)ᵀ u

lemma elemState_def (P : ParametricHDM) (e : Fin P.Ne)
    (u : EuclideanSpace ℝ (Fin P.Nu)) :
    elemState P e u = matToCLM (P.Pe e)ᵀ u := by rfl

/-- Disassembled neighbor DoFs `u_e' = (P_e')ᵀ u` for element `e`. -/
def elemNeighbor (P : ParametricHDM) (e : Fin P.Ne)
    (u : EuclideanSpace ℝ (Fin P.Nu)) : EuclideanSpace ℝ (Fin (P.Nue' e)) :=
  matToCLM (P.Pe' e)ᵀ u

lemma elemNeighbor_def (P : ParametricHDM) (e : Fin P.Ne)
    (u : EuclideanSpace ℝ (Fin P.Nu)) :
    elemNeighbor P e u = matToCLM (P.Pe' e)ᵀ u := by rfl

/-- Assembled global HDM residual `r(u, μ) = ∑ e, P_e r_e(u_e, u_e', μ)`. -/
def residual (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) : EuclideanSpace ℝ (Fin P.Nu) :=
  ∑ e : Fin P.Ne, matToCLM (P.Pe e) (P.re e (elemState P e u) (elemNeighbor P e u) μ)

lemma residual_def (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) :
    residual P u μ =
      ∑ e : Fin P.Ne,
        matToCLM (P.Pe e) (P.re e (elemState P e u) (elemNeighbor P e u) μ) := by rfl

/-- Assembled objective quantity of interest `j(u, μ) = ∑ e, j_e(u_e, μ)`. -/
def qoi (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) : ℝ :=
  ∑ e : Fin P.Ne, P.je e (elemState P e u) μ

lemma qoi_def (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) :
    qoi P u μ = ∑ e : Fin P.Ne, P.je e (elemState P e u) μ := by rfl

/-- Assembled vector of side constraints `c(u, μ) = ∑ e, c_e(u_e, μ)`. -/
def sideConstraint (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) : EuclideanSpace ℝ (Fin P.Nc) :=
  ∑ e : Fin P.Ne, P.ce e (elemState P e u) μ

lemma sideConstraint_def (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) :
    sideConstraint P u μ = ∑ e : Fin P.Ne, P.ce e (elemState P e u) μ := by rfl

/-- Parameter bound-constraint set `C = Dcal ∩ [μ_l, μ_u]` using `Optimization.euclideanBox`. -/
def boundBox (P : ParametricHDM) : Set (EuclideanSpace ℝ (Fin P.Nμ)) :=
  P.Dcal ∩ Optimization.euclideanBox P.μl P.μu

lemma boundBox_def (P : ParametricHDM) :
    boundBox P = P.Dcal ∩ Optimization.euclideanBox P.μl P.μu := by rfl

@[grind =] lemma mem_boundBox_iff (P : ParametricHDM)
    {μ : EuclideanSpace ℝ (Fin P.Nμ)} :
    μ ∈ boundBox P ↔ μ ∈ P.Dcal ∧ ∀ i, P.μl i ≤ μ i ∧ μ i ≤ P.μu i := Iff.rfl

/-- When the box `[μ_l, μ_u]` is contained in `Dcal`, `boundBox P` coincides with
`Optimization.euclideanBox P.μl P.μu`. -/
lemma boundBox_eq_euclideanBox (P : ParametricHDM)
    (hsub : Optimization.euclideanBox P.μl P.μu ⊆ P.Dcal) :
    boundBox P = Optimization.euclideanBox P.μl P.μu := by
  rw [boundBox_def P]
  exact Set.inter_eq_right.mpr hsub

/-- Full-space feasible set `{(u, μ) | μ ∈ C, r(u, μ) = 0, c(u, μ) = 0}`. -/
def fullSpaceFeasible (P : ParametricHDM) :
    Set (EuclideanSpace ℝ (Fin P.Nu) × EuclideanSpace ℝ (Fin P.Nμ)) :=
  {p | p.2 ∈ boundBox P ∧ residual P p.1 p.2 = 0 ∧ sideConstraint P p.1 p.2 = 0}

@[grind =] lemma mem_fullSpaceFeasible_iff (P : ParametricHDM)
    {p : EuclideanSpace ℝ (Fin P.Nu) × EuclideanSpace ℝ (Fin P.Nμ)} :
    p ∈ fullSpaceFeasible P ↔
      p.2 ∈ boundBox P ∧ residual P p.1 p.2 = 0 ∧ sideConstraint P p.1 p.2 = 0 := Iff.rfl

/-- Global optimality predicate for the full-space constrained optimization problem. -/
def IsFullSpaceMinimizer (P : ParametricHDM)
    (pStar : EuclideanSpace ℝ (Fin P.Nu) × EuclideanSpace ℝ (Fin P.Nμ)) : Prop :=
  pStar ∈ fullSpaceFeasible P ∧ IsMinOn (fun p ↦ qoi P p.1 p.2) (fullSpaceFeasible P) pStar

@[grind =] lemma isFullSpaceMinimizer_iff (P : ParametricHDM)
    {pStar : EuclideanSpace ℝ (Fin P.Nu) × EuclideanSpace ℝ (Fin P.Nμ)} :
    IsFullSpaceMinimizer P pStar ↔
      pStar ∈ fullSpaceFeasible P ∧ IsMinOn (fun p ↦ qoi P p.1 p.2) (fullSpaceFeasible P) pStar :=
  Iff.rfl

/-! ### Augmented Lagrangian and reduced-space problem -/

/-- Lagrangian component of the augmented Lagrangian: `ℓ^L(u, μ; θ) = j(u, μ) - ⟪θ, c(u, μ)⟫`. -/
def augLagLagrangian (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) : ℝ :=
  qoi P u μ - ⟪θ, sideConstraint P u μ⟫_ℝ

lemma augLagLagrangian_def (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) :
    augLagLagrangian P u μ θ = qoi P u μ - ⟪θ, sideConstraint P u μ⟫_ℝ := by rfl

/-- Augmented Lagrangian function `ℓ(u, μ; θ, τ) = ℓ^L(u, μ; θ) + (τ / 2) * ‖c(u, μ)‖ ^ 2`. -/
def augLag (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) : ℝ :=
  augLagLagrangian P u μ θ + (τ / 2) * ‖sideConstraint P u μ‖ ^ 2

lemma augLag_def (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) :
    augLag P u μ θ τ =
      augLagLagrangian P u μ θ + (τ / 2) * ‖sideConstraint P u μ‖ ^ 2 := by rfl

/-- Elemental contribution to the Lagrangian component:
`ℓ_e^L(u_e, μ; θ) = j_e(u_e, μ) - ⟪θ, c_e(u_e, μ)⟫`. -/
def augLagElemLagrangian (P : ParametricHDM) (e : Fin P.Ne)
    (ue : EuclideanSpace ℝ (Fin (P.Nue e))) (μ : EuclideanSpace ℝ (Fin P.Nμ))
    (θ : EuclideanSpace ℝ (Fin P.Nc)) : ℝ :=
  P.je e ue μ - ⟪θ, P.ce e ue μ⟫_ℝ

lemma augLagElemLagrangian_def (P : ParametricHDM) (e : Fin P.Ne)
    (ue : EuclideanSpace ℝ (Fin (P.Nue e))) (μ : EuclideanSpace ℝ (Fin P.Nμ))
    (θ : EuclideanSpace ℝ (Fin P.Nc)) :
    augLagElemLagrangian P e ue μ θ = P.je e ue μ - ⟪θ, P.ce e ue μ⟫_ℝ := by rfl

/-- Unassembled elemental decomposition of the augmented Lagrangian `ℓ`. -/
theorem augLag_eq_unassembled (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) :
    augLag P u μ θ τ =
      ∑ e : Fin P.Ne, augLagElemLagrangian P e (elemState P e u) μ θ +
        (τ / 2) * ‖∑ e : Fin P.Ne, P.ce e (elemState P e u) μ‖ ^ 2 := by
  simp only [augLag_def P, augLagLagrangian_def, qoi_def, sideConstraint_def,
    augLagElemLagrangian_def, inner_sum, Finset.sum_sub_distrib]

/-- Slack reformulation for inequality side constraints: `d ≥ 0` on `Fin Nc` is equivalent to
the existence of nonnegative slack variables `s ≥ 0` satisfying `d - s = 0`. -/
theorem exists_slack_sub_eq_zero_iff_nonneg {Nc : ℕ} (d : EuclideanSpace ℝ (Fin Nc)) :
    (∀ i, 0 ≤ d i) ↔
      ∃ s : EuclideanSpace ℝ (Fin Nc), (∀ i, 0 ≤ s i) ∧ d - s = 0 := by
  refine ⟨fun hd ↦ ⟨d, hd, sub_self d⟩, ?_⟩
  rintro ⟨s, hs, hds⟩ i
  have hi := congrFun (congrArg WithLp.ofLp hds) i
  change d i - s i = 0 at hi
  linarith [hs i]

/-- When side constraints vanish (`c(u, μ) = 0`), the augmented Lagrangian reduces to
`qoi P u μ`. -/
theorem augLag_eq_qoi_of_sideConstraint_eq_zero (P : ParametricHDM)
    {u : EuclideanSpace ℝ (Fin P.Nu)} {μ : EuclideanSpace ℝ (Fin P.Nμ)}
    (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) (hc : sideConstraint P u μ = 0) :
    augLag P u μ θ τ = qoi P u μ := by
  simp [augLag_def P, augLagLagrangian_def, hc]

/-- Primal solution map predicate: for every `μ ∈ P.Dcal`, `uStar μ` is the unique primal
root of `residual P · μ = 0`. -/
def IsUniquePrimalSol (P : ParametricHDM)
    (uStar : EuclideanSpace ℝ (Fin P.Nμ) → EuclideanSpace ℝ (Fin P.Nu)) : Prop :=
  ∀ μ ∈ P.Dcal, residual P (uStar μ) μ = 0 ∧ ∀ u, residual P u μ = 0 → u = uStar μ

@[grind =] lemma isUniquePrimalSol_iff (P : ParametricHDM)
    {uStar : EuclideanSpace ℝ (Fin P.Nμ) → EuclideanSpace ℝ (Fin P.Nu)} :
    IsUniquePrimalSol P uStar ↔
      ∀ μ ∈ P.Dcal, residual P (uStar μ) μ = 0 ∧ ∀ u, residual P u μ = 0 → u = uStar μ :=
  Iff.rfl

/-- Reduced-space augmented Lagrangian `f(μ; θ, τ) = ℓ(u^⋆(μ), μ; θ, τ)`. -/
def reducedAugLag (P : ParametricHDM)
    (uStar : EuclideanSpace ℝ (Fin P.Nμ) → EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) : ℝ :=
  augLag P (uStar μ) μ θ τ

lemma reducedAugLag_def (P : ParametricHDM)
    (uStar : EuclideanSpace ℝ (Fin P.Nμ) → EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) :
    reducedAugLag P uStar μ θ τ = augLag P (uStar μ) μ θ τ := by rfl

/-- Global optimality predicate for the bound-constrained reduced-space subproblem. -/
def IsReducedAugLagMinimizer (P : ParametricHDM)
    (uStar : EuclideanSpace ℝ (Fin P.Nμ) → EuclideanSpace ℝ (Fin P.Nu))
    (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ)
    (μStar : EuclideanSpace ℝ (Fin P.Nμ)) : Prop :=
  μStar ∈ boundBox P ∧ IsMinOn (fun μ ↦ reducedAugLag P uStar μ θ τ) (boundBox P) μStar

@[grind =] lemma isReducedAugLagMinimizer_iff (P : ParametricHDM)
    {uStar : EuclideanSpace ℝ (Fin P.Nμ) → EuclideanSpace ℝ (Fin P.Nu)}
    {θ : EuclideanSpace ℝ (Fin P.Nc)} {τ : ℝ} {μStar : EuclideanSpace ℝ (Fin P.Nμ)} :
    IsReducedAugLagMinimizer P uStar θ τ μStar ↔
      μStar ∈ boundBox P ∧ IsMinOn (fun μ ↦ reducedAugLag P uStar μ θ τ) (boundBox P) μStar :=
  Iff.rfl

/-- If `μStar` minimizes `reducedAugLag` on `boundBox P` and `(uStar μStar, μStar)` is feasible
for the full-space problem under unique primal solvability, then `(uStar μStar, μStar)` is a
global minimizer of the full-space optimization problem. -/
theorem isFullSpaceMinimizer_of_reducedAugLagMinimizer (P : ParametricHDM)
    {uStar : EuclideanSpace ℝ (Fin P.Nμ) → EuclideanSpace ℝ (Fin P.Nu)}
    (huStar : IsUniquePrimalSol P uStar) {θ : EuclideanSpace ℝ (Fin P.Nc)} {τ : ℝ}
    {μStar : EuclideanSpace ℝ (Fin P.Nμ)}
    (hmin : IsReducedAugLagMinimizer P uStar θ τ μStar)
    (hcStar : sideConstraint P (uStar μStar) μStar = 0) :
    IsFullSpaceMinimizer P (uStar μStar, μStar) := by
  have hresStar := (huStar μStar hmin.1.1).1
  refine ⟨⟨hmin.1, hresStar, hcStar⟩, fun ⟨u, μ⟩ ⟨hμ, hres, hc⟩ ↦ ?_⟩
  have hu : u = uStar μ := (huStar μ hμ.1).2 u hres
  subst hu
  have hle : reducedAugLag P uStar μStar θ τ ≤ reducedAugLag P uStar μ θ τ := hmin.2 hμ
  rw [reducedAugLag_def, augLag_eq_qoi_of_sideConstraint_eq_zero P θ τ hcStar,
    reducedAugLag_def, augLag_eq_qoi_of_sideConstraint_eq_zero P θ τ hc] at hle
  exact hle

/-! ### Private derivative helpers for unassembled chain rules -/

private lemma hasGradientAt_of_elem_sum_qoi {Nu Nμ Ne : ℕ} {Nue : Fin Ne → ℕ}
    (Pe : ∀ e : Fin Ne, Matrix (Fin Nu) (Fin (Nue e)) ℝ)
    (je : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (Nue e)) → EuclideanSpace ℝ (Fin Nμ) → ℝ)
    (u : EuclideanSpace ℝ (Fin Nu)) (μ : EuclideanSpace ℝ (Fin Nμ))
    (hje : ∀ e, DifferentiableAt ℝ (fun v ↦ je e v μ) (matToCLM (Pe e)ᵀ u)) :
    HasGradientAt (fun w ↦ ∑ e : Fin Ne, je e (matToCLM (Pe e)ᵀ w) μ)
      (∑ e : Fin Ne,
        matToCLM (Pe e) (gradient (fun v ↦ je e v μ) (matToCLM (Pe e)ᵀ u))) u := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hterm : ∀ e : Fin Ne, HasFDerivAt (fun w ↦ je e (matToCLM (Pe e)ᵀ w) μ)
      ((innerSL ℝ (matToCLM (Pe e) (gradient (fun v ↦ je e v μ) (matToCLM (Pe e)ᵀ u))))) u := by
    intro e
    have hgrad := (hje e).hasGradientAt.hasFDerivAt
    have hcomp := hgrad.comp u (matToCLM (Pe e)ᵀ).hasFDerivAt
    refine hcomp.congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    change ⟪gradient (fun v ↦ je e v μ) (matToCLM (Pe e)ᵀ u), matToCLM (Pe e)ᵀ h⟫_ℝ = _
    rw [inner_matToCLM_right, Matrix.transpose_transpose]
  refine (HasFDerivAt.fun_sum (fun e _ ↦ hterm e)).congr_fderiv ?_
  ext h
  simp only [FunLike.coe_sum, Finset.sum_apply, innerSL_apply_apply]
  rw [InnerProductSpace.toDual_apply_apply, sum_inner]

private lemma hasFDerivAt_elem_sum_map {Nu Nμ Nc Ne : ℕ} {Nue : Fin Ne → ℕ}
    (Pe : ∀ e : Fin Ne, Matrix (Fin Nu) (Fin (Nue e)) ℝ)
    (ce : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (Nue e)) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin Nc))
    (u : EuclideanSpace ℝ (Fin Nu)) (μ : EuclideanSpace ℝ (Fin Nμ))
    (hce : ∀ e, DifferentiableAt ℝ (fun v ↦ ce e v μ) (matToCLM (Pe e)ᵀ u)) :
    HasFDerivAt (fun w ↦ ∑ e : Fin Ne, ce e (matToCLM (Pe e)ᵀ w) μ)
      (∑ e : Fin Ne,
        (fderiv ℝ (fun v ↦ ce e v μ) (matToCLM (Pe e)ᵀ u)).comp (matToCLM (Pe e)ᵀ)) u :=
  HasFDerivAt.fun_sum fun e _ ↦
    (hce e).hasFDerivAt.comp u (matToCLM (Pe e)ᵀ).hasFDerivAt

private lemma hasFDerivAt_elem_residual {Nu Nμ Ne : ℕ} {Nue Nue' : Fin Ne → ℕ}
    (Pe : ∀ e : Fin Ne, Matrix (Fin Nu) (Fin (Nue e)) ℝ)
    (Pe' : ∀ e : Fin Ne, Matrix (Fin Nu) (Fin (Nue' e)) ℝ)
    (re : ∀ e : Fin Ne, EuclideanSpace ℝ (Fin (Nue e)) → EuclideanSpace ℝ (Fin (Nue' e)) →
      EuclideanSpace ℝ (Fin Nμ) → EuclideanSpace ℝ (Fin (Nue e)))
    (u : EuclideanSpace ℝ (Fin Nu)) (μ : EuclideanSpace ℝ (Fin Nμ))
    (hre : ∀ e, DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin (Nue e)) ×
      EuclideanSpace ℝ (Fin (Nue' e)) ↦ re e p.1 p.2 μ)
        (matToCLM (Pe e)ᵀ u, matToCLM (Pe' e)ᵀ u)) :
    HasFDerivAt
      (fun w ↦ ∑ e : Fin Ne, matToCLM (Pe e)
        (re e (matToCLM (Pe e)ᵀ w) (matToCLM (Pe' e)ᵀ w) μ))
      (∑ e : Fin Ne,
        (matToCLM (Pe e)).comp
          ((fderiv ℝ (fun v ↦ re e v (matToCLM (Pe' e)ᵀ u) μ) (matToCLM (Pe e)ᵀ u)).comp
              (matToCLM (Pe e)ᵀ) +
            (fderiv ℝ (fun v' ↦ re e (matToCLM (Pe e)ᵀ u) v' μ) (matToCLM (Pe' e)ᵀ u)).comp
              (matToCLM (Pe' e)ᵀ))) u := by
  refine HasFDerivAt.fun_sum fun e _ ↦ ?_
  set ue := matToCLM (Pe e)ᵀ u
  set ue' := matToCLM (Pe' e)ᵀ u
  have hpair := (matToCLM (Pe e)ᵀ).hasFDerivAt.prodMk (matToCLM (Pe' e)ᵀ).hasFDerivAt (x := u)
  have hcomp := (hre e).hasFDerivAt.comp u hpair
  have hsplit : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (Nue e)) ×
      EuclideanSpace ℝ (Fin (Nue' e)) ↦ re e p.1 p.2 μ) (ue, ue') =
        (fderiv ℝ (fun v ↦ re e v ue' μ) ue).comp
            (ContinuousLinearMap.fst ℝ _ _) +
          (fderiv ℝ (fun v' ↦ re e ue v' μ) ue').comp
            (ContinuousLinearMap.snd ℝ _ _) := by
    refine ContinuousLinearMap.ext fun ⟨h₁, h₂⟩ ↦ ?_
    have hfst : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (Nue e)) ×
        EuclideanSpace ℝ (Fin (Nue' e)) ↦ re e p.1 p.2 μ) (ue, ue') (h₁, 0) =
        fderiv ℝ (fun v ↦ re e v ue' μ) ue h₁ := by
      have hc : HasFDerivAt (fun v ↦ re e v ue' μ)
          ((fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (Nue e)) ×
            EuclideanSpace ℝ (Fin (Nue' e)) ↦ re e p.1 p.2 μ) (ue, ue')).comp
            ((ContinuousLinearMap.id ℝ _).prod (0 : _ →L[ℝ] _))) ue :=
        (hre e).hasFDerivAt.comp (f := fun v ↦ (v, ue')) ue
          ((hasFDerivAt_id ue).prodMk (hasFDerivAt_const ue' ue))
      simpa using congrArg (fun L ↦ L h₁) hc.fderiv.symm
    have hsnd : fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (Nue e)) ×
        EuclideanSpace ℝ (Fin (Nue' e)) ↦ re e p.1 p.2 μ) (ue, ue') (0, h₂) =
        fderiv ℝ (fun v' ↦ re e ue v' μ) ue' h₂ := by
      have hc : HasFDerivAt (fun v' ↦ re e ue v' μ)
          ((fderiv ℝ (fun p : EuclideanSpace ℝ (Fin (Nue e)) ×
            EuclideanSpace ℝ (Fin (Nue' e)) ↦ re e p.1 p.2 μ) (ue, ue')).comp
            ((0 : _ →L[ℝ] _) |>.prod (ContinuousLinearMap.id ℝ _))) ue' :=
        (hre e).hasFDerivAt.comp (f := fun v' ↦ (ue, v')) ue'
          ((hasFDerivAt_const ue ue').prodMk (hasFDerivAt_id ue'))
      simpa using congrArg (fun L ↦ L h₂) hc.fderiv.symm
    have hdecomp : (h₁, h₂) =
        ((h₁, (0 : EuclideanSpace ℝ (Fin (Nue' e)))) +
          ((0 : EuclideanSpace ℝ (Fin (Nue e))), h₂)) := by
      ext <;> simp
    rw [hdecomp, map_add, hfst, hsnd]
    simp
  have hinner := (matToCLM (Pe e)).hasFDerivAt.comp u hcomp
  refine hinner.congr_fderiv ?_
  rw [hsplit]
  ext v
  simp

/-! ### Adjoint residual and gradient reconstruction -/

/-- HDM adjoint residual
`r^λ(z, u, μ; θ, τ) = (∂_u r(u, μ))ᵀ z - (∂_u ℓ(u, μ; θ, τ))ᵀ`. -/
def adjointResidual (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin P.Nu) :=
  (fderiv ℝ (fun v ↦ residual P v μ) u).adjoint z - gradient (fun v ↦ augLag P v μ θ τ) u

lemma adjointResidual_def (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) :
    adjointResidual P z u μ θ τ =
      (fderiv ℝ (fun v ↦ residual P v μ) u).adjoint z -
        gradient (fun v ↦ augLag P v μ θ τ) u := by rfl

/-- Lagrangian part of the HDM adjoint residual:
`r^{L,λ}(z, u, μ; θ) = (∂_u r)ᵀ z - (∂_u j)ᵀ + (∂_u c)ᵀ θ`. -/
def adjointLagrangian (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) :
    EuclideanSpace ℝ (Fin P.Nu) :=
  (fderiv ℝ (fun v ↦ residual P v μ) u).adjoint z - gradient (fun v ↦ qoi P v μ) u +
    (fderiv ℝ (fun v ↦ sideConstraint P v μ) u).adjoint θ

lemma adjointLagrangian_def (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) :
    adjointLagrangian P z u μ θ =
      (fderiv ℝ (fun v ↦ residual P v μ) u).adjoint z - gradient (fun v ↦ qoi P v μ) u +
        (fderiv ℝ (fun v ↦ sideConstraint P v μ) u).adjoint θ := by rfl

/-- Regrouped form of the HDM adjoint residual:
`r^λ(z, u, μ; θ, τ) = r^{L,λ}(z, u, μ; θ) - τ (∂_u c(u, μ))ᵀ c(u, μ)`. -/
theorem adjointResidual_eq_regroup (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ)
    (hj : DifferentiableAt ℝ (fun v ↦ qoi P v μ) u)
    (hc : DifferentiableAt ℝ (fun v ↦ sideConstraint P v μ) u) :
    adjointResidual P z u μ θ τ =
      adjointLagrangian P z u μ θ -
        τ • (fderiv ℝ (fun v ↦ sideConstraint P v μ) u).adjoint (sideConstraint P u μ) := by
  have hinner : HasFDerivAt (fun v ↦ ⟪θ, sideConstraint P v μ⟫_ℝ)
      (innerSL ℝ ((fderiv ℝ (fun v ↦ sideConstraint P v μ) u).adjoint θ)) u := by
    have hf := (innerSL ℝ θ).hasFDerivAt.comp u hc.hasFDerivAt
    refine hf.congr_fderiv ?_
    ext h
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply]
    rw [ContinuousLinearMap.adjoint_inner_left]
  have hpen : HasFDerivAt (fun v ↦ (τ / 2) * ‖sideConstraint P v μ‖ ^ 2)
      (innerSL ℝ (τ • (fderiv ℝ (fun v ↦ sideConstraint P v μ) u).adjoint
        (sideConstraint P u μ))) u := by
    have hns := (hc.hasFDerivAt.norm_sq).const_mul (τ / 2)
    refine hns.congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    rw [real_inner_smul_left, ContinuousLinearMap.adjoint_inner_left]
    ring
  have hall : HasGradientAt (fun v ↦ augLag P v μ θ τ)
      (gradient (fun v ↦ qoi P v μ) u -
        (fderiv ℝ (fun v ↦ sideConstraint P v μ) u).adjoint θ +
        τ • (fderiv ℝ (fun v ↦ sideConstraint P v μ) u).adjoint (sideConstraint P u μ)) u := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hq := hj.hasGradientAt.hasFDerivAt
    have htot := (hq.sub hinner).add hpen
    refine htot.congr_fderiv ?_
    ext h
    simp only [add_apply, sub_apply, innerSL_apply_apply]
    rw [InnerProductSpace.toDual_apply_apply, InnerProductSpace.toDual_apply_apply,
      inner_add_left, inner_sub_left]
  rw [adjointResidual_def, adjointLagrangian_def, hall.gradient]
  abel

/-- Elemental Lagrangian adjoint residual contribution `r_e^{L,λ}(z_e, u_e, u_e', μ; θ)`. -/
def adjointElemLagrangian (P : ParametricHDM) (e : Fin P.Ne)
    (ze ue : EuclideanSpace ℝ (Fin (P.Nue e))) (ue' : EuclideanSpace ℝ (Fin (P.Nue' e)))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) :
    EuclideanSpace ℝ (Fin P.Nu) :=
  -(matToCLM (P.Pe e) (gradient (fun v ↦ P.je e v μ) ue)) +
    matToCLM (P.Pe e) ((fderiv ℝ (fun v ↦ P.ce e v μ) ue).adjoint θ) +
    matToCLM (P.Pe e) ((fderiv ℝ (fun v ↦ P.re e v ue' μ) ue).adjoint ze) +
    matToCLM (P.Pe' e) ((fderiv ℝ (fun v' ↦ P.re e ue v' μ) ue').adjoint ze)

/-- Unassembled elemental decomposition of the HDM adjoint residual `r^λ`. -/
theorem adjointResidual_eq_unassembled (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ)
    (hre : ∀ e, DifferentiableAt ℝ (fun p : EuclideanSpace ℝ (Fin (P.Nue e)) ×
      EuclideanSpace ℝ (Fin (P.Nue' e)) ↦ P.re e p.1 p.2 μ)
        (elemState P e u, elemNeighbor P e u))
    (hje : ∀ e, DifferentiableAt ℝ (fun v ↦ P.je e v μ) (elemState P e u))
    (hce : ∀ e, DifferentiableAt ℝ (fun v ↦ P.ce e v μ) (elemState P e u)) :
    adjointResidual P z u μ θ τ =
      ∑ e : Fin P.Ne, adjointElemLagrangian P e
        (elemState P e z) (elemState P e u) (elemNeighbor P e u) μ θ -
        τ • (∑ e : Fin P.Ne, matToCLM (P.Pe e)
            ((fderiv ℝ (fun v ↦ P.ce e v μ) (elemState P e u)).adjoint
              (sideConstraint P u μ))) := by
  have hj : DifferentiableAt ℝ (fun v ↦ qoi P v μ) u :=
    (hasGradientAt_of_elem_sum_qoi P.Pe P.je u μ hje).differentiableAt
  have hc_f := hasFDerivAt_elem_sum_map P.Pe P.ce u μ hce
  have hr_f := hasFDerivAt_elem_residual P.Pe P.Pe' P.re u μ hre
  have hc_eq : (fun v ↦ sideConstraint P v μ) =
      fun w ↦ ∑ e : Fin P.Ne, P.ce e (matToCLM (P.Pe e)ᵀ w) μ := rfl
  have hr_eq : (fun v ↦ residual P v μ) =
      fun w ↦ ∑ e : Fin P.Ne, matToCLM (P.Pe e)
        (P.re e (matToCLM (P.Pe e)ᵀ w) (matToCLM (P.Pe' e)ᵀ w) μ) := rfl
  rw [adjointResidual_eq_regroup P z u μ θ τ hj (by rw [hc_eq]; exact hc_f.differentiableAt)]
  have hgrad_j : gradient (fun v ↦ qoi P v μ) u =
      ∑ e : Fin P.Ne, matToCLM (P.Pe e) (gradient (fun v ↦ P.je e v μ) (elemState P e u)) :=
    (hasGradientAt_of_elem_sum_qoi P.Pe P.je u μ hje).gradient
  have hc_adj : ∀ w : EuclideanSpace ℝ (Fin P.Nc),
      (fderiv ℝ (fun v ↦ sideConstraint P v μ) u).adjoint w =
      ∑ e : Fin P.Ne, matToCLM (P.Pe e)
        ((fderiv ℝ (fun v ↦ P.ce e v μ) (elemState P e u)).adjoint w) := by
    intro w
    rw [hc_eq, hc_f.fderiv, map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_comp, adjoint_matToCLM, Matrix.transpose_transpose]
    rfl
  have hr_adj :
      (fderiv ℝ (fun v ↦ residual P v μ) u).adjoint z =
      ∑ e : Fin P.Ne,
        (matToCLM (P.Pe e)
          ((fderiv ℝ (fun v ↦ P.re e v (elemNeighbor P e u) μ) (elemState P e u)).adjoint
            (elemState P e z)) +
          matToCLM (P.Pe' e)
            ((fderiv ℝ (fun v' ↦ P.re e (elemState P e u) v' μ) (elemNeighbor P e u)).adjoint
              (elemState P e z))) := by
    rw [hr_eq, hr_f.fderiv, map_sum, FunLike.coe_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    rw [ContinuousLinearMap.adjoint_comp, map_add,
      ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_matToCLM, adjoint_matToCLM, Matrix.transpose_transpose, Matrix.transpose_transpose]
    simp [elemState_def, elemNeighbor_def]
  rw [adjointLagrangian_def, hr_adj, hgrad_j, hc_adj θ, hc_adj (sideConstraint P u μ)]
  simp only [adjointElemLagrangian, elemState_def, elemNeighbor_def]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib]
  abel

/-- Unique adjoint solution under invertibility of the residual Jacobian:
`λ^⋆ = (∂_u r)⁻ᵀ (∂_u ℓ)ᵀ`. -/
def adjointSolOfInvertible (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin P.Nu) :=
  (fderiv ℝ (fun v ↦ residual P v μ) u).adjoint.inverse (gradient (fun v ↦ augLag P v μ θ τ) u)

lemma adjointSolOfInvertible_def (P : ParametricHDM) (u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) :
    adjointSolOfInvertible P u μ θ τ =
      (fderiv ℝ (fun v ↦ residual P v μ) u).adjoint.inverse
        (gradient (fun v ↦ augLag P v μ θ τ) u) := by rfl

/-- When `fderiv ℝ (fun v ↦ residual P v μ) u` is invertible, `adjointSolOfInvertible` is the
unique vector `z` satisfying `adjointResidual P z u μ θ τ = 0`. -/
theorem adjointResidual_eq_zero_iff_of_isInvertible (P : ParametricHDM)
    {u : EuclideanSpace ℝ (Fin P.Nu)} {μ : EuclideanSpace ℝ (Fin P.Nμ)}
    {θ : EuclideanSpace ℝ (Fin P.Nc)} {τ : ℝ}
    (hinv : ((fderiv ℝ (fun v ↦ residual P v μ) u).adjoint).IsInvertible)
    (z : EuclideanSpace ℝ (Fin P.Nu)) :
    adjointResidual P z u μ θ τ = 0 ↔ z = adjointSolOfInvertible P u μ θ τ := by
  obtain ⟨e, he⟩ := hinv
  have hlin : (fderiv ℝ (fun v ↦ residual P v μ) u).adjoint = (e : _ →L[ℝ] _) := he.symm
  have hinv_eq : (fderiv ℝ (fun v ↦ residual P v μ) u).adjoint.inverse = e.symm := by
    rw [hlin]
    exact ContinuousLinearMap.inverse_equiv e
  rw [adjointResidual_def, sub_eq_zero, adjointSolOfInvertible, hinv_eq, hlin]
  change e z = gradient (fun v ↦ augLag P v μ θ τ) u ↔ _
  exact e.toEquiv.eq_symm_apply.symm

/-- Row-functional gradient reconstruction operator:
`g^λ(z, u, μ; θ, τ) = ∂_μ ℓ(u, μ; θ, τ) - zᵀ ∂_μ r(u, μ)`. -/
def gradReconstruct (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin P.Nμ)) :=
  fderiv ℝ (fun ν ↦ augLag P u ν θ τ) μ -
    (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ residual P u ν) μ)

lemma gradReconstruct_def (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) :
    gradReconstruct P z u μ θ τ =
      fderiv ℝ (fun ν ↦ augLag P u ν θ τ) μ -
        (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ residual P u ν) μ) := by rfl

/-- Column-vector form `(g^λ(z, u, μ; θ, τ))ᵀ` of `gradReconstruct` in `ℝ^{N_μ}`. -/
def gradReconstructVec (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ) :
    EuclideanSpace ℝ (Fin P.Nμ) :=
  gradient (fun ν ↦ augLag P u ν θ τ) μ - (fderiv ℝ (fun ν ↦ residual P u ν) μ).adjoint z

/-- `InnerProductSpace.toDual` sends `gradReconstructVec` to `gradReconstruct`. -/
theorem toDual_gradReconstructVec (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ)
    (hℓ : DifferentiableAt ℝ (fun ν ↦ augLag P u ν θ τ) μ) :
    InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin P.Nμ))
        (gradReconstructVec P z u μ θ τ) =
      gradReconstruct P z u μ θ τ := by
  ext v
  simp only [gradReconstructVec, gradReconstruct_def, InnerProductSpace.toDual_apply_apply,
    sub_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  rw [← InnerProductSpace.toDual_apply_apply, hℓ.hasGradientAt.gradient,
    toDual_gradient]

/-- Lagrangian part of the gradient reconstruction operator:
`g^{L,λ}(z, u, μ; θ) = ∂_μ j(u, μ) - θᵀ ∂_μ c(u, μ) - zᵀ ∂_μ r(u, μ)`. -/
def gradReconstructLagrangian (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin P.Nμ)) :=
  fderiv ℝ (fun ν ↦ qoi P u ν) μ -
    (innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ sideConstraint P u ν) μ) -
    (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ residual P u ν) μ)

lemma gradReconstructLagrangian_def (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) :
    gradReconstructLagrangian P z u μ θ =
      fderiv ℝ (fun ν ↦ qoi P u ν) μ -
        (innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ sideConstraint P u ν) μ) -
        (innerSL ℝ z).comp (fderiv ℝ (fun ν ↦ residual P u ν) μ) := by rfl

/-- Regrouped form of the gradient reconstruction operator:
`g^λ(z, u, μ; θ, τ) = g^{L,λ}(z, u, μ; θ) + τ c(u, μ)ᵀ ∂_μ c(u, μ)`. -/
theorem gradReconstruct_eq_regroup (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ)
    (hj : DifferentiableAt ℝ (fun ν ↦ qoi P u ν) μ)
    (hc : DifferentiableAt ℝ (fun ν ↦ sideConstraint P u ν) μ) :
    gradReconstruct P z u μ θ τ =
      gradReconstructLagrangian P z u μ θ +
        τ • (innerSL ℝ (sideConstraint P u μ)).comp
          (fderiv ℝ (fun ν ↦ sideConstraint P u ν) μ) := by
  have hinner : HasFDerivAt (fun ν ↦ ⟪θ, sideConstraint P u ν⟫_ℝ)
      ((innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ sideConstraint P u ν) μ)) μ :=
    (innerSL ℝ θ).hasFDerivAt.comp μ hc.hasFDerivAt
  have hpen : HasFDerivAt (fun ν ↦ (τ / 2) * ‖sideConstraint P u ν‖ ^ 2)
      (τ • (innerSL ℝ (sideConstraint P u μ)).comp
        (fderiv ℝ (fun ν ↦ sideConstraint P u ν) μ)) μ := by
    have hns := (hc.hasFDerivAt.norm_sq).const_mul (τ / 2)
    refine hns.congr_fderiv ?_
    ext h
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply, nsmul_eq_mul, Nat.cast_ofNat, smul_eq_mul]
    ring
  have hall : fderiv ℝ (fun ν ↦ augLag P u ν θ τ) μ =
      fderiv ℝ (fun ν ↦ qoi P u ν) μ -
        (innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ sideConstraint P u ν) μ) +
        τ • (innerSL ℝ (sideConstraint P u μ)).comp
          (fderiv ℝ (fun ν ↦ sideConstraint P u ν) μ) := by
    have hfd := (hj.hasFDerivAt.sub hinner).add hpen
    have heq : (fun ν ↦ augLag P u ν θ τ) =
        ((fun ν ↦ qoi P u ν) - fun ν ↦ ⟪θ, sideConstraint P u ν⟫_ℝ) +
          fun ν ↦ (τ / 2) * ‖sideConstraint P u ν‖ ^ 2 := rfl
    rw [heq]
    exact hfd.fderiv
  rw [gradReconstruct_def, gradReconstructLagrangian_def, hall]
  abel

/-- Elemental Lagrangian gradient reconstruction contribution:
`g_e^{L,λ}(z_e, u_e, u_e', μ; θ) = ∂_μ j_e - θᵀ ∂_μ c_e - z_eᵀ ∂_μ r_e`. -/
def gradReconstructElemLagrangian (P : ParametricHDM) (e : Fin P.Ne)
    (ze ue : EuclideanSpace ℝ (Fin (P.Nue e))) (ue' : EuclideanSpace ℝ (Fin (P.Nue' e)))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) :
    StrongDual ℝ (EuclideanSpace ℝ (Fin P.Nμ)) :=
  fderiv ℝ (fun ν ↦ P.je e ue ν) μ -
    (innerSL ℝ θ).comp (fderiv ℝ (fun ν ↦ P.ce e ue ν) μ) -
    (innerSL ℝ ze).comp (fderiv ℝ (fun ν ↦ P.re e ue ue' ν) μ)

/-- Unassembled elemental decomposition of the gradient reconstruction operator `g^λ`. -/
theorem gradReconstruct_eq_unassembled (P : ParametricHDM) (z u : EuclideanSpace ℝ (Fin P.Nu))
    (μ : EuclideanSpace ℝ (Fin P.Nμ)) (θ : EuclideanSpace ℝ (Fin P.Nc)) (τ : ℝ)
    (hre : ∀ e, DifferentiableAt ℝ (fun ν ↦ P.re e (elemState P e u) (elemNeighbor P e u) ν) μ)
    (hje : ∀ e, DifferentiableAt ℝ (fun ν ↦ P.je e (elemState P e u) ν) μ)
    (hce : ∀ e, DifferentiableAt ℝ (fun ν ↦ P.ce e (elemState P e u) ν) μ) :
    gradReconstruct P z u μ θ τ =
      ∑ e : Fin P.Ne, gradReconstructElemLagrangian P e
        (elemState P e z) (elemState P e u) (elemNeighbor P e u) μ θ +
        τ • (innerSL ℝ (∑ e : Fin P.Ne, P.ce e (elemState P e u) μ)).comp
          (∑ e : Fin P.Ne, fderiv ℝ (fun ν ↦ P.ce e (elemState P e u) ν) μ) := by
  have hj_f : HasFDerivAt (fun ν ↦ qoi P u ν)
      (∑ e : Fin P.Ne, fderiv ℝ (fun ν ↦ P.je e (elemState P e u) ν) μ) μ :=
    HasFDerivAt.fun_sum fun e _ ↦ (hje e).hasFDerivAt
  have hc_f : HasFDerivAt (fun ν ↦ sideConstraint P u ν)
      (∑ e : Fin P.Ne, fderiv ℝ (fun ν ↦ P.ce e (elemState P e u) ν) μ) μ :=
    HasFDerivAt.fun_sum fun e _ ↦ (hce e).hasFDerivAt
  have hr_f : HasFDerivAt (fun ν ↦ residual P u ν)
      (∑ e : Fin P.Ne, (matToCLM (P.Pe e)).comp
        (fderiv ℝ (fun ν ↦ P.re e (elemState P e u) (elemNeighbor P e u) ν) μ)) μ :=
    HasFDerivAt.fun_sum fun e _ ↦ (matToCLM (P.Pe e)).hasFDerivAt.comp μ (hre e).hasFDerivAt
  rw [gradReconstruct_eq_regroup P z u μ θ τ hj_f.differentiableAt hc_f.differentiableAt,
    gradReconstructLagrangian_def, hj_f.fderiv, hc_f.fderiv, hr_f.fderiv]
  ext v
  simp only [add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.comp_apply, smul_apply, innerSL_apply_apply, sideConstraint_def,
    gradReconstructElemLagrangian, elemState_def, smul_eq_mul]
  have hinner_θ : ⟪θ, ∑ e : Fin P.Ne,
      fderiv ℝ (fun ν ↦ P.ce e (matToCLM (P.Pe e)ᵀ u) ν) μ v⟫_ℝ =
      ∑ e : Fin P.Ne, ⟪θ, fderiv ℝ (fun ν ↦ P.ce e (matToCLM (P.Pe e)ᵀ u) ν) μ v⟫_ℝ :=
    inner_sum _ _ _
  have hinner_z : ⟪z, ∑ e : Fin P.Ne, matToCLM (P.Pe e)
      (fderiv ℝ (fun ν ↦ P.re e (matToCLM (P.Pe e)ᵀ u) (elemNeighbor P e u) ν) μ v)⟫_ℝ =
      ∑ e : Fin P.Ne, ⟪matToCLM (P.Pe e)ᵀ z,
        fderiv ℝ (fun ν ↦ P.re e (matToCLM (P.Pe e)ᵀ u) (elemNeighbor P e u) ν) μ v⟫_ℝ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun e _ ↦ inner_matToCLM_right (P.Pe e) z _
  rw [hinner_θ, hinner_z]
  simp only [Finset.sum_sub_distrib]

/-- **Adjoint gradient identity**: if the primal map `uStar` is differentiable at `μ` and
satisfies `r(uStar ν, ν) = 0` near `μ`, `(r, ℓ)` have joint Fréchet derivatives at `(uStar μ, μ)`,
and `lamStar` solves the adjoint equation `r^λ(lamStar, uStar μ, μ; θ, τ) = 0`, then
`reducedAugLag P uStar · θ τ` has gradient `gradReconstructVec P lamStar (uStar μ) μ θ τ`
at `μ`. -/
theorem hasGradientAt_reducedAugLag (P : ParametricHDM)
    {uStar : EuclideanSpace ℝ (Fin P.Nμ) → EuclideanSpace ℝ (Fin P.Nu)}
    {μ : EuclideanSpace ℝ (Fin P.Nμ)} {θ : EuclideanSpace ℝ (Fin P.Nc)} {τ : ℝ}
    {duStar : EuclideanSpace ℝ (Fin P.Nμ) →L[ℝ] EuclideanSpace ℝ (Fin P.Nu)}
    (huStar : HasFDerivAt uStar duStar μ)
    {drU : EuclideanSpace ℝ (Fin P.Nu) →L[ℝ] EuclideanSpace ℝ (Fin P.Nu)}
    {drMu : EuclideanSpace ℝ (Fin P.Nμ) →L[ℝ] EuclideanSpace ℝ (Fin P.Nu)}
    (hr : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin P.Nu) × EuclideanSpace ℝ (Fin P.Nμ) ↦
        residual P p.1 p.2)
      (drU.comp (ContinuousLinearMap.fst ℝ _ _) + drMu.comp (ContinuousLinearMap.snd ℝ _ _))
      (uStar μ, μ))
    {dℓU : StrongDual ℝ (EuclideanSpace ℝ (Fin P.Nu))}
    {dℓMu : StrongDual ℝ (EuclideanSpace ℝ (Fin P.Nμ))}
    (hℓ : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin P.Nu) × EuclideanSpace ℝ (Fin P.Nμ) ↦
        augLag P p.1 p.2 θ τ)
      (dℓU.comp (ContinuousLinearMap.fst ℝ _ _) + dℓMu.comp (ContinuousLinearMap.snd ℝ _ _))
      (uStar μ, μ))
    (hr_zero : ∀ᶠ ν in nhds μ, residual P (uStar ν) ν = 0)
    {lamStar : EuclideanSpace ℝ (Fin P.Nu)}
    (hadj : adjointResidual P lamStar (uStar μ) μ θ τ = 0) :
    HasGradientAt (fun ν ↦ reducedAugLag P uStar ν θ τ)
      (gradReconstructVec P lamStar (uStar μ) μ θ τ) μ := by
  have hr_u : HasFDerivAt (fun v ↦ residual P v μ) drU (uStar μ) := by
    have h := hr.comp (f := fun v ↦ (v, μ)) (uStar μ)
      ((hasFDerivAt_id (uStar μ)).prodMk (hasFDerivAt_const μ (uStar μ)))
    refine h.congr_fderiv ?_
    ext w; simp
  have hr_mu : HasFDerivAt (fun ν ↦ residual P (uStar μ) ν) drMu μ := by
    have h := hr.comp μ ((hasFDerivAt_const (uStar μ) μ).prodMk (hasFDerivAt_id μ))
    refine h.congr_fderiv ?_
    ext w; simp
  have hℓ_u : HasFDerivAt (fun v ↦ augLag P v μ θ τ) dℓU (uStar μ) := by
    have h := hℓ.comp (f := fun v ↦ (v, μ)) (uStar μ)
      ((hasFDerivAt_id (uStar μ)).prodMk (hasFDerivAt_const μ (uStar μ)))
    refine h.congr_fderiv ?_
    ext w; simp
  have hℓ_mu : HasFDerivAt (fun ν ↦ augLag P (uStar μ) ν θ τ) dℓMu μ := by
    have h := hℓ.comp μ ((hasFDerivAt_const (uStar μ) μ).prodMk (hasFDerivAt_id μ))
    refine h.congr_fderiv ?_
    ext w; simp
  have hr_comp : HasFDerivAt (fun ν ↦ residual P (uStar ν) ν)
      (drU.comp duStar + drMu) μ := by
    have h := hr.comp (f := fun ν ↦ (uStar ν, ν)) μ (huStar.prodMk (hasFDerivAt_id μ))
    refine h.congr_fderiv ?_
    ext w; simp
  have hr_comp_zero : drU.comp duStar + drMu = 0 := by
    have h0 : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin P.Nμ) ↦
        (0 : EuclideanSpace ℝ (Fin P.Nu))) 0 μ :=
      hasFDerivAt_const (𝕜 := ℝ) (0 : EuclideanSpace ℝ (Fin P.Nu)) μ
    exact (hr_comp.congr_of_eventuallyEq (hr_zero.mono fun _ h ↦ h.symm)).unique h0
  have hℓ_comp : HasFDerivAt (fun ν ↦ reducedAugLag P uStar ν θ τ)
      (dℓU.comp duStar + dℓMu) μ := by
    have h := hℓ.comp (f := fun ν ↦ (uStar ν, ν)) μ (huStar.prodMk (hasFDerivAt_id μ))
    refine h.congr_fderiv ?_
    ext w; simp
  have hadj' : drU.adjoint lamStar = gradient (fun v ↦ augLag P v μ θ τ) (uStar μ) := by
    rw [adjointResidual_def, sub_eq_zero, hr_u.fderiv] at hadj
    exact hadj
  rw [hasGradientAt_iff_hasFDerivAt]
  refine hℓ_comp.congr_fderiv ?_
  ext v
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, gradReconstructVec, hr_mu.fderiv]
  rw [inner_sub_left, ContinuousLinearMap.adjoint_inner_left]
  have hℓ_mu_grad : ⟪gradient (fun ν ↦ augLag P (uStar μ) ν θ τ) μ, v⟫_ℝ = dℓMu v := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      hℓ_mu.differentiableAt.hasGradientAt.gradient, toDual_gradient, hℓ_mu.fderiv]
  have hℓ_u_grad : dℓU (duStar v) = ⟪drU.adjoint lamStar, duStar v⟫_ℝ := by
    rw [hadj', ← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ),
      hℓ_u.differentiableAt.hasGradientAt.gradient, toDual_gradient, hℓ_u.fderiv]
  have hzero_v : drU (duStar v) + drMu v = 0 := by
    have := congrArg (fun L : _ →L[ℝ] _ ↦ L v) hr_comp_zero
    simpa using this
  have hinner_zero : ⟪lamStar, drU (duStar v)⟫_ℝ = -⟪lamStar, drMu v⟫_ℝ := by
    have hsum : ⟪lamStar, drU (duStar v)⟫_ℝ + ⟪lamStar, drMu v⟫_ℝ = 0 := by
      rw [← inner_add_right, hzero_v, inner_zero_right]
    linarith
  rw [hℓ_mu_grad, hℓ_u_grad, ContinuousLinearMap.adjoint_inner_left, hinner_zero]
  ring

/-- Equality form of the adjoint gradient identity:
`∇f(μ; θ, τ) = (g^λ(lamStar, u^⋆(μ), μ; θ, τ))ᵀ`. -/
theorem gradient_reducedAugLag (P : ParametricHDM)
    {uStar : EuclideanSpace ℝ (Fin P.Nμ) → EuclideanSpace ℝ (Fin P.Nu)}
    {μ : EuclideanSpace ℝ (Fin P.Nμ)} {θ : EuclideanSpace ℝ (Fin P.Nc)} {τ : ℝ}
    {duStar : EuclideanSpace ℝ (Fin P.Nμ) →L[ℝ] EuclideanSpace ℝ (Fin P.Nu)}
    (huStar : HasFDerivAt uStar duStar μ)
    {drU : EuclideanSpace ℝ (Fin P.Nu) →L[ℝ] EuclideanSpace ℝ (Fin P.Nu)}
    {drMu : EuclideanSpace ℝ (Fin P.Nμ) →L[ℝ] EuclideanSpace ℝ (Fin P.Nu)}
    (hr : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin P.Nu) × EuclideanSpace ℝ (Fin P.Nμ) ↦
        residual P p.1 p.2)
      (drU.comp (ContinuousLinearMap.fst ℝ _ _) + drMu.comp (ContinuousLinearMap.snd ℝ _ _))
      (uStar μ, μ))
    {dℓU : StrongDual ℝ (EuclideanSpace ℝ (Fin P.Nu))}
    {dℓMu : StrongDual ℝ (EuclideanSpace ℝ (Fin P.Nμ))}
    (hℓ : HasFDerivAt (fun p : EuclideanSpace ℝ (Fin P.Nu) × EuclideanSpace ℝ (Fin P.Nμ) ↦
        augLag P p.1 p.2 θ τ)
      (dℓU.comp (ContinuousLinearMap.fst ℝ _ _) + dℓMu.comp (ContinuousLinearMap.snd ℝ _ _))
      (uStar μ, μ))
    (hr_zero : ∀ᶠ ν in nhds μ, residual P (uStar ν) ν = 0)
    {lamStar : EuclideanSpace ℝ (Fin P.Nu)}
    (hadj : adjointResidual P lamStar (uStar μ) μ θ τ = 0) :
    gradient (fun ν ↦ reducedAugLag P uStar ν θ τ) μ =
      gradReconstructVec P lamStar (uStar μ) μ θ τ :=
  (hasGradientAt_reducedAugLag P huStar hr hℓ hr_zero hadj).gradient

end

end Papers.arxiv_2405_14827
