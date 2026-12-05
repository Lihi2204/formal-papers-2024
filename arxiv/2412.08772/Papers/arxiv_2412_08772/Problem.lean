/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Getachew K. Befekadu, "On improving
   generalization in a class of learning problems with the method of small parameters for
   weakly-controlled optimal gradient systems", arXiv:2412.08772,
   https://arxiv.org/abs/2412.08772. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08772.RegularPerturbationSensitivity
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.ToLin

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Problem Statement and Necessary Optimality Conditions (`arXiv:2412.08772`, Section 1)

Formalizes the weakly-controlled gradient learning optimal control problem from Section 1 of
Getachew K. Befekadu, *"On improving generalization in a class of learning problems with the method
of small parameters for weakly-controlled optimal gradient systems"* (`arXiv:2412.08772`):

* Empirical loss $J_0(\theta, \mathcal{Z}) = \frac{1}{m} \sum_{i=1}^m \ell(h_\theta(x_i), y_i)$ on
  $\mathbb{R}^p$ (`EuclideanSpace ℝ (Fin p)`), smoothness transfer, and gradient regularity.
* Nonlinear gradient-squared vector field
  $B(\theta, \tilde{\mathcal{Z}}^{(1)}) = [(\partial_{\theta_1} J_0)^2, \dots,
  (\partial_{\theta_p} J_0)^2]^T$, Hessian linear operator and matrix symmetry/semidefiniteness,
  and Jacobian transpose identities.
* Measurable $U$-valued admissible controls, controlled gradient state dynamics, Pontryagin
  Hamiltonian $H^\epsilon(\theta, p, u)$, and normal free-endpoint Pontryagin necessary optimality
  conditions, together with small-$\epsilon$ bounded-trajectory existence.

## Main declarations

* `Papers.arxiv_2412_08772.empiricalLoss`, `Papers.arxiv_2412_08772.empiricalLoss_def`,
  `Papers.arxiv_2412_08772.empiricalLoss_apply`,
  `Papers.arxiv_2412_08772.contDiff_empiricalLoss`,
  `Papers.arxiv_2412_08772.contDiff_gradient`: empirical loss functional and smoothness transfer.
* `Papers.arxiv_2412_08772.gradSqField`, `Papers.arxiv_2412_08772.gradSqField_def`,
  `Papers.arxiv_2412_08772.gradSqField_apply`, `Papers.arxiv_2412_08772.gradSqField_eq_inner`,
  `Papers.arxiv_2412_08772.contDiff_gradSqField`: coordinatewise gradient-squared field $B$.
* `Papers.arxiv_2412_08772.hessianLin`, `Papers.arxiv_2412_08772.hessianLin_def`,
  `Papers.arxiv_2412_08772.hessianLin_apply`, `Papers.arxiv_2412_08772.hessianLin_adjoint`,
  `Papers.arxiv_2412_08772.inner_hessianLin_nonneg_of_convexOn`,
  `Papers.arxiv_2412_08772.hessianMatrix`, `Papers.arxiv_2412_08772.hessianMatrix_def`,
  `Papers.arxiv_2412_08772.hessianMatrix_apply`,
  `Papers.arxiv_2412_08772.hessianMatrix_transpose`,
  `Papers.arxiv_2412_08772.hessianLin_apply_eq_mulVec`,
  `Papers.arxiv_2412_08772.posSemidef_hessianMatrix_of_convexOn`,
  `Papers.arxiv_2412_08772.jacobianMatrix`, `Papers.arxiv_2412_08772.jacobianMatrix_def`,
  `Papers.arxiv_2412_08772.jacobianMatrix_apply`,
  `Papers.arxiv_2412_08772.adjoint_apply_eq_transpose_mulVec`: second-order Hessian and Jacobian
  matrix representations.
* `Papers.arxiv_2412_08772.IsAdmissibleControl`,
  `Papers.arxiv_2412_08772.isAdmissibleControl_def`,
  `Papers.arxiv_2412_08772.isAdmissibleControl_iff`,
  `Papers.arxiv_2412_08772.isAdmissibleControl_const`,
  `Papers.arxiv_2412_08772.controlledDrift`, `Papers.arxiv_2412_08772.controlledDrift_def`,
  `Papers.arxiv_2412_08772.controlledDrift_apply`,
  `Papers.arxiv_2412_08772.controlledDrift_coord`,
  `Papers.arxiv_2412_08772.IsControlledState`, `Papers.arxiv_2412_08772.isControlledState_def`,
  `Papers.arxiv_2412_08772.isControlledState_iff`,
  `Papers.arxiv_2412_08772.isControlledState_initial`,
  `Papers.arxiv_2412_08772.ae_hasDerivAt_of_isControlledState`,
  `Papers.arxiv_2412_08772.eqOn_of_isControlledState`,
  `Papers.arxiv_2412_08772.hamiltonian`, `Papers.arxiv_2412_08772.hamiltonian_def`,
  `Papers.arxiv_2412_08772.hamiltonian_apply`,
  `Papers.arxiv_2412_08772.gradient_hamiltonian_costate`,
  `Papers.arxiv_2412_08772.neg_gradient_hamiltonian_state`,
  `Papers.arxiv_2412_08772.pontryagin_necessary_optimality`,
  `Papers.arxiv_2412_08772.exists_bounded_controlledState`,
  `Papers.arxiv_2412_08772.costFunctional`, `Papers.arxiv_2412_08772.costFunctional_def`,
  `Papers.arxiv_2412_08772.costFunctional_apply`,
  `Papers.arxiv_2412_08772.IsOptimalControl`, `Papers.arxiv_2412_08772.isOptimalControl_def`,
  `Papers.arxiv_2412_08772.isOptimalControl_iff`: controlled ODE, Hamiltonian partial
  derivatives, Pontryagin optimality conditions, small-$\epsilon$ trajectory existence, and
  variational cost functional.

## Source correspondence

* Main compiled TeX source in `arXiv:2412.08772` (`\label{S1}`,
  `\label{Eq1.1}`–`\label{Eq1.6}`, `arXiv:2412.08772`): all declarations in
  `Papers.arxiv_2412_08772`.

## Formalization Notes

None in Section 1.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2412_08772

/-! ### Empirical loss, gradient-squared vector field, and Hessian calculus -/

section EmpiricalLossAndFields

/-- Empirical loss functional $J_0(\theta, \mathcal{Z}) = \frac{1}{m} \sum_{i=1}^m
\ell(h_\theta(x_i), y_i)$ for a parameterized hypothesis family `h`, scalar loss `loss`, and
dataset `Z : Fin m → X × Y`. -/
@[expose] noncomputable def empiricalLoss {X Y : Type*} {p : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ) {m : ℕ}
    (Z : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin p)) : ℝ :=
  (m : ℝ)⁻¹ * ∑ i : Fin m, loss (h θ (Z i).1) (Z i).2

/-- Definitional unfolding of `empiricalLoss`. -/
theorem empiricalLoss_def {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m : ℕ} (Z : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin p)) :
    empiricalLoss h loss Z θ = (m : ℝ)⁻¹ * ∑ i : Fin m, loss (h θ (Z i).1) (Z i).2 := rfl

/-- Evaluation formula for `empiricalLoss`. -/
@[simp, grind =]
theorem empiricalLoss_apply {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m : ℕ} (Z : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin p)) :
    empiricalLoss h loss Z θ = (m : ℝ)⁻¹ * ∑ i : Fin m, loss (h θ (Z i).1) (Z i).2 := rfl

/-- Smoothness of `empiricalLoss h loss Z` inherited from $C^n$ regularity of `h` and `loss`. -/
theorem contDiff_empiricalLoss {X Y : Type*} {p : ℕ} {n : WithTop ℕ∞}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ) {m : ℕ} (Z : Fin m → X × Y)
    (hh : ∀ i : Fin m, ContDiff ℝ n (fun θ ↦ h θ (Z i).1))
    (hloss : ∀ i : Fin m, ContDiff ℝ n (fun yHat ↦ loss yHat (Z i).2)) :
    ContDiff ℝ n (empiricalLoss h loss Z) := by
  unfold empiricalLoss
  exact contDiff_const.mul (ContDiff.sum fun i _ ↦ (hloss i).comp (hh i))

/-- If $f : E \to \mathbb{R}$ is $C^{n+1}$ on a Hilbert space $E$, then its Riesz gradient
$\nabla f : E \to E$ is $C^n$. -/
theorem contDiff_gradient {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} {n : ℕ} (hf : ContDiff ℝ ((n : ℕ) + 1 : ℕ) f) :
    ContDiff ℝ n (gradient f) := by
  have hfd : ContDiff ℝ n (fderiv ℝ f) :=
    ((contDiff_succ_iff_fderiv (n := n)).mp hf).2.2
  have hgrad : gradient f = (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv ∘
      fderiv ℝ f := rfl
  rw [hgrad]
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.contDiff.comp hfd

/-- Nonlinear coordinatewise gradient-squared vector field
$B(\theta, \mathcal{Z}) = \bigl[(\partial_{\theta_1} J_0)^2, \dots,
(\partial_{\theta_p} J_0)^2\bigr]^T$ on `EuclideanSpace ℝ (Fin p)`. -/
@[expose] noncomputable def gradSqField {X Y : Type*} {p : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ) {m : ℕ}
    (Z : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin p) :=
  (EuclideanSpace.equiv (Fin p) ℝ).symm fun i ↦ (gradient (empiricalLoss h loss Z) θ).ofLp i ^ 2

/-- Definitional unfolding of `gradSqField`. -/
theorem gradSqField_def {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m : ℕ} (Z : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin p)) :
    gradSqField h loss Z θ =
      (EuclideanSpace.equiv (Fin p) ℝ).symm fun i ↦
        (gradient (empiricalLoss h loss Z) θ).ofLp i ^ 2 := rfl

/-- Coordinate evaluation of `gradSqField`. -/
@[simp, grind =]
theorem gradSqField_apply {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m : ℕ} (Z : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (gradSqField h loss Z θ).ofLp i = (gradient (empiricalLoss h loss Z) θ).ofLp i ^ 2 := rfl

/-- Inner-product expression for the $i$-th coordinate of `gradSqField`. -/
theorem gradSqField_eq_inner {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m : ℕ} (Z : Fin m → X × Y) (θ : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (gradSqField h loss Z θ).ofLp i =
      (inner ℝ (gradient (empiricalLoss h loss Z) θ) (EuclideanSpace.single i (1 : ℝ))) ^ 2 := by
  rw [gradSqField_apply, EuclideanSpace.inner_single_right, conj_trivial, one_mul]

/-- If `empiricalLoss h loss Z` is $C^{n+1}$, then `gradSqField h loss Z` is $C^n$. -/
theorem contDiff_gradSqField {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m : ℕ} (Z : Fin m → X × Y) {n : ℕ}
    (hJ : ContDiff ℝ ((n : ℕ) + 1 : ℕ) (empiricalLoss h loss Z)) :
    ContDiff ℝ n (gradSqField h loss Z) := by
  have hgrad : ContDiff ℝ n (gradient (empiricalLoss h loss Z)) := contDiff_gradient hJ
  have hcoord : ∀ i : Fin p,
      ContDiff ℝ n (fun θ ↦ (gradient (empiricalLoss h loss Z) θ).ofLp i ^ 2) := fun i ↦ by
    have heq : (fun θ ↦ (gradient (empiricalLoss h loss Z) θ).ofLp i ^ 2) =
        fun θ ↦ (innerSL ℝ (EuclideanSpace.single i (1 : ℝ))
          (gradient (empiricalLoss h loss Z) θ)) ^ 2 := by
      ext θ
      change (gradient (empiricalLoss h loss Z) θ).ofLp i ^ 2 =
        (inner ℝ (EuclideanSpace.single i (1 : ℝ)) (gradient (empiricalLoss h loss Z) θ)) ^ 2
      rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    rw [heq]
    exact ((innerSL ℝ (EuclideanSpace.single i (1 : ℝ))).contDiff.comp hgrad).pow 2
  exact (EuclideanSpace.equiv (Fin p) ℝ).symm.contDiff.comp (contDiff_pi.mpr hcoord)

/-- Hessian continuous linear operator $\nabla^2 f(\theta) := D(\nabla f)(\theta) \in
\mathcal{L}(E, E)$ of a scalar function $f : E \to \mathbb{R}$ on a Hilbert space $E$. -/
@[expose] noncomputable def hessianLin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (θ : E) : E →L[ℝ] E :=
  fderiv ℝ (gradient f) θ

/-- Definitional unfolding of `hessianLin`. -/
theorem hessianLin_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (θ : E) :
    hessianLin f θ = fderiv ℝ (gradient f) θ := rfl

/-- Application formula for `hessianLin`. -/
@[simp, grind =]
theorem hessianLin_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (f : E → ℝ) (θ v : E) :
    hessianLin f θ v = fderiv ℝ (gradient f) θ v := rfl

/-- Symmetry (self-adjointness) of `hessianLin f θ` for $C^2$ scalar functions $f$. -/
theorem hessianLin_adjoint {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f) (θ : E) :
    (hessianLin f θ).adjoint = hessianLin f θ := by
  let iso : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_fd : fderiv ℝ (gradient f) θ = iso ∘L fderiv ℝ (fderiv ℝ f) θ := by
    have hd2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) θ) θ :=
      (((contDiff_succ_iff_fderiv (n := 1)).mp hf).2.2.differentiable one_ne_zero θ).hasFDerivAt
    exact (iso.hasFDerivAt.comp θ hd2).fderiv
  have hinner : ∀ u v : E, inner ℝ (hessianLin f θ u) v = fderiv ℝ (fderiv ℝ f) θ u v :=
    fun u v ↦ by
      rw [hessianLin_apply, hgrad_fd, ContinuousLinearMap.comp_apply]
      exact InnerProductSpace.toDual_symm_apply
  have hsymm : IsSymmSndFDerivAt ℝ f θ := (hf.contDiffAt (x := θ)).isSymmSndFDerivAt (by simp)
  ext u
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, real_inner_comm,
    hinner v u, hinner u v, hsymm.eq v u]

/-- Nonnegativity of the Hessian quadratic form $\langle v, \nabla^2 f(\theta) v \rangle \ge 0$
for convex $C^2$ scalar functions $f : E \to \mathbb{R}$. -/
theorem inner_hessianLin_nonneg_of_convexOn {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {f : E → ℝ} (hf : ContDiff ℝ 2 f)
    (hconv : ConvexOn ℝ univ f) (θ v : E) :
    0 ≤ inner ℝ v (hessianLin f θ v) := by
  let g : ℝ → ℝ := fun t ↦ f (θ + t • v)
  have hg_conv : ConvexOn ℝ univ g := by
    refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
    dsimp only [g, smul_eq_mul]
    have hpt : θ + (a * s + b * t) • v = a • (θ + s • v) + b • (θ + t • v) := by
      calc
        θ + (a * s + b * t) • v = (a + b) • θ + (a * s + b * t) • v := by rw [hab, one_smul]
        _ = a • (θ + s • v) + b • (θ + t • v) := by module
    rw [hpt]
    exact hconv.2 (mem_univ _) (mem_univ _) ha hb hab
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (inner ℝ v (gradient f (θ + t • v))) t := fun t ↦ by
    have hfd : HasFDerivAt f (fderiv ℝ f (θ + t • v)) (θ + t • v) :=
      (hf.differentiable (by norm_num) (θ + t • v)).hasFDerivAt
    have hline : HasDerivAt (fun r : ℝ ↦ θ + r • v) v t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const v).const_add θ
    exact (hfd.comp_hasDerivAt t hline).congr_deriv (by
      rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, real_inner_comm])
  have hmono : Monotone (deriv g) :=
    monotoneOn_univ.mp (hg_conv.monotoneOn_deriv fun t _ ↦ (hg_deriv t).differentiableAt)
  have hderiv_eq : deriv g = fun t ↦ inner ℝ v (gradient f (θ + t • v)) := by
    ext t; exact (hg_deriv t).deriv
  rw [hderiv_eq] at hmono
  have hgrad_diff : DifferentiableAt ℝ (gradient f) θ :=
    (contDiff_gradient (n := 1) hf).differentiable one_ne_zero θ
  have hline : HasDerivAt (fun t : ℝ ↦ inner ℝ v (gradient f (θ + t • v)))
      (inner ℝ v (hessianLin f θ v)) 0 := by
    have h1 : HasDerivAt (fun t : ℝ ↦ θ + t • v) v 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add θ
    have hcomp : HasDerivAt (fun t : ℝ ↦ gradient f (θ + t • v)) (hessianLin f θ v) 0 := by
      have hfd0 : HasFDerivAt (gradient f) (hessianLin f θ) (θ + (0 : ℝ) • v) := by
        rw [zero_smul, add_zero]
        exact hgrad_diff.hasFDerivAt
      exact hfd0.comp_hasDerivAt 0 h1
    exact (innerSL ℝ v).hasFDerivAt.comp_hasDerivAt 0 hcomp
  exact (hmono.deriv_nonneg (x := 0)).trans_eq hline.deriv

/-- Coordinate Hessian matrix $\nabla^2 f(\theta) \in \mathbb{R}^{p \times p}$ of a scalar
function $f : \mathbb{R}^p \to \mathbb{R}$. -/
@[expose] noncomputable def hessianMatrix {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (hessianLin f θ (EuclideanSpace.single j (1 : ℝ)))

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) :
    hessianMatrix f θ = Matrix.of fun i j ↦
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (hessianLin f θ (EuclideanSpace.single j (1 : ℝ))) := rfl

/-- Entrywise evaluation of `hessianMatrix`. -/
@[simp, grind =]
theorem hessianMatrix_apply {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (i j : Fin p) :
    hessianMatrix f θ i j =
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (hessianLin f θ (EuclideanSpace.single j (1 : ℝ))) := rfl

/-- Symmetry of `hessianMatrix f θ` for $C^2$ scalar functions $f$. -/
theorem hessianMatrix_transpose {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ContDiff ℝ 2 f) (θ : EuclideanSpace ℝ (Fin p)) :
    (hessianMatrix f θ)ᵀ = hessianMatrix f θ := by
  ext i j
  rw [Matrix.transpose_apply, hessianMatrix_apply, hessianMatrix_apply]
  nth_rw 1 [← hessianLin_adjoint hf θ]
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

/-- Action of `hessianLin f θ` on a vector $v \in \mathbb{R}^p$ in coordinates via
`hessianMatrix f θ`. -/
theorem hessianLin_apply_eq_mulVec {p : ℕ} (f : EuclideanSpace ℝ (Fin p) → ℝ)
    (θ v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    (hessianLin f θ v).ofLp i = ((hessianMatrix f θ) *ᵥ v.ofLp) i := by
  have hrep : ∑ j : Fin p, v.ofLp j • EuclideanSpace.single j (1 : ℝ) = v := by
    have h0 := (EuclideanSpace.basisFun (Fin p) ℝ).sum_repr' v
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, conj_trivial] using h0
  calc
    (hessianLin f θ v).ofLp i
        = inner ℝ (EuclideanSpace.single i (1 : ℝ)) (hessianLin f θ v) := by
            rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    _ = inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (hessianLin f θ (∑ j : Fin p, v.ofLp j • EuclideanSpace.single j (1 : ℝ))) := by
            rw [hrep]
    _ = ∑ j : Fin p, v.ofLp j *
          inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (hessianLin f θ (EuclideanSpace.single j (1 : ℝ))) := by
            simp only [map_sum, map_smul, inner_sum, inner_smul_right]
    _ = ((hessianMatrix f θ) *ᵥ v.ofLp) i := by
            simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Positive semidefiniteness of `hessianMatrix f θ` for convex $C^2$ scalar functions $f$. -/
theorem posSemidef_hessianMatrix_of_convexOn {p : ℕ} {f : EuclideanSpace ℝ (Fin p) → ℝ}
    (hf : ContDiff ℝ 2 f) (hconv : ConvexOn ℝ univ f) (θ : EuclideanSpace ℝ (Fin p)) :
    (hessianMatrix f θ).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x ↦ ?_
  · ext i j
    rw [Matrix.conjTranspose_apply, star_trivial,
      ← Matrix.transpose_apply (hessianMatrix f θ) i j, hessianMatrix_transpose hf θ]
  · let v : EuclideanSpace ℝ (Fin p) := (EuclideanSpace.equiv (Fin p) ℝ).symm x
    have hv : v.ofLp = x := rfl
    have hquad : star x ⬝ᵥ (hessianMatrix f θ) *ᵥ x = inner ℝ v (hessianLin f θ v) := by
      rw [PiLp.inner_apply]
      simp only [RCLike.inner_apply, conj_trivial, dotProduct, star_trivial]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hv, ← hessianLin_apply_eq_mulVec f θ v i, mul_comm]
    rw [hquad]
    exact inner_hessianLin_nonneg_of_convexOn hf hconv θ v

/-- Coordinate Jacobian matrix $\nabla F(\theta) \in \mathbb{R}^{q \times p}$ of a map
$F : \mathbb{R}^p \to \mathbb{R}^q$. -/
@[expose] noncomputable def jacobianMatrix {p q : ℕ}
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin p)) : Matrix (Fin q) (Fin p) ℝ :=
  Matrix.of fun i j ↦
    inner ℝ (EuclideanSpace.single i (1 : ℝ)) (fderiv ℝ F θ (EuclideanSpace.single j (1 : ℝ)))

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def {p q : ℕ} (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin p)) :
    jacobianMatrix F θ = Matrix.of fun i j ↦
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (fderiv ℝ F θ (EuclideanSpace.single j (1 : ℝ))) := rfl

/-- Entrywise evaluation of `jacobianMatrix`. -/
@[simp, grind =]
theorem jacobianMatrix_apply {p q : ℕ} (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin p)) (i : Fin q) (j : Fin p) :
    jacobianMatrix F θ i j =
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (fderiv ℝ F θ (EuclideanSpace.single j (1 : ℝ))) := rfl

/-- Action of the inner-product adjoint $(DF(\theta))^* w$ in coordinates via the transposed
Jacobian matrix $(\nabla F(\theta))^T w$. -/
theorem adjoint_apply_eq_transpose_mulVec {p q : ℕ}
    (F : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin q))
    (θ : EuclideanSpace ℝ (Fin p)) (w : EuclideanSpace ℝ (Fin q)) (j : Fin p) :
    ((fderiv ℝ F θ).adjoint w).ofLp j = ((jacobianMatrix F θ)ᵀ *ᵥ w.ofLp) j := by
  have hrep : ∑ i : Fin q, w.ofLp i • EuclideanSpace.single i (1 : ℝ) = w := by
    have h0 := (EuclideanSpace.basisFun (Fin q) ℝ).sum_repr' w
    simpa [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left, conj_trivial] using h0
  calc
    ((fderiv ℝ F θ).adjoint w).ofLp j
        = inner ℝ (EuclideanSpace.single j (1 : ℝ)) ((fderiv ℝ F θ).adjoint w) := by
            rw [EuclideanSpace.inner_single_left, conj_trivial, one_mul]
    _ = inner ℝ (fderiv ℝ F θ (EuclideanSpace.single j (1 : ℝ))) w :=
            ContinuousLinearMap.adjoint_inner_right _ _ _
    _ = inner ℝ (fderiv ℝ F θ (EuclideanSpace.single j (1 : ℝ)))
          (∑ i : Fin q, w.ofLp i • EuclideanSpace.single i (1 : ℝ)) := by
            rw [hrep]
    _ = ∑ i : Fin q, w.ofLp i *
          inner ℝ (EuclideanSpace.single i (1 : ℝ))
            (fderiv ℝ F θ (EuclideanSpace.single j (1 : ℝ))) := by
            simp only [inner_sum, inner_smul_right, real_inner_comm (EuclideanSpace.single _ _)]
    _ = ((jacobianMatrix F θ)ᵀ *ᵥ w.ofLp) j := by
            simp [Matrix.mulVec, dotProduct, mul_comm]

end EmpiricalLossAndFields

/-! ### Controlled gradient ODE, Hamiltonian, and Pontryagin optimality -/

section OptimalControlProblem

/-- Admissibility of a scalar control $u : [0, T] \to U$: Lebesgue measurability on $[0, T]$
and pointwise membership $u(t) \in U$ for all $t \in [0, T]$. -/
@[expose] def IsAdmissibleControl (U : Set ℝ) (T : ℝ) (u : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, u t ∈ U

/-- Definitional unfolding of `IsAdmissibleControl`. -/
theorem isAdmissibleControl_def (U : Set ℝ) (T : ℝ) (u : ℝ → ℝ) :
    IsAdmissibleControl U T u =
      (AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, u t ∈ U) := rfl

/-- Characterization of `IsAdmissibleControl`. -/
@[simp, grind =]
theorem isAdmissibleControl_iff (U : Set ℝ) (T : ℝ) (u : ℝ → ℝ) :
    IsAdmissibleControl U T u ↔
      AEStronglyMeasurable u (volume.restrict (Icc 0 T)) ∧ ∀ t ∈ Icc 0 T, u t ∈ U := Iff.rfl

/-- Any constant control $u \equiv v$ with $v \in U$ is admissible on $[0, T]$. -/
theorem isAdmissibleControl_const {U : Set ℝ} {v : ℝ} (hv : v ∈ U) (T : ℝ) :
    IsAdmissibleControl U T (fun _ ↦ v) :=
  ⟨aestronglyMeasurable_const, fun _ _ ↦ hv⟩

/-- Controlled vector field
$-\nabla J_0(\theta, \mathcal{Z}^{(1)}) + \epsilon u B(\theta, \tilde{\mathcal{Z}}^{(1)})$
governing the weakly-controlled gradient system. -/
@[expose] noncomputable def controlledDrift {X Y : Type*} {p : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ) {m₁ : ℕ}
    (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ) (θ : EuclideanSpace ℝ (Fin p)) (u : ℝ) :
    EuclideanSpace ℝ (Fin p) :=
  -gradient (empiricalLoss h loss Z1) θ + (ε * u) • gradSqField h loss Z1Tilde θ

/-- Definitional unfolding of `controlledDrift`. -/
theorem controlledDrift_def {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m₁ : ℕ} (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (u : ℝ) :
    controlledDrift h loss Z1 Z1Tilde ε θ u =
      -gradient (empiricalLoss h loss Z1) θ + (ε * u) • gradSqField h loss Z1Tilde θ := rfl

/-- Evaluation formula for `controlledDrift`. -/
@[simp, grind =]
theorem controlledDrift_apply {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m₁ : ℕ} (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (u : ℝ) :
    controlledDrift h loss Z1 Z1Tilde ε θ u =
      -gradient (empiricalLoss h loss Z1) θ + (ε * u) • gradSqField h loss Z1Tilde θ := rfl

/-- Componentwise formula for `controlledDrift` matching
$-\partial_{\theta_i} J_0(\theta, \mathcal{Z}^{(1)}) +
\epsilon u (\partial_{\theta_i} J_0(\theta, \tilde{\mathcal{Z}}^{(1)}))^2$. -/
theorem controlledDrift_coord {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m₁ : ℕ} (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ)
    (θ : EuclideanSpace ℝ (Fin p)) (u : ℝ) (i : Fin p) :
    (controlledDrift h loss Z1 Z1Tilde ε θ u).ofLp i =
      -(gradient (empiricalLoss h loss Z1) θ).ofLp i +
        ε * u * (gradient (empiricalLoss h loss Z1Tilde) θ).ofLp i ^ 2 := by
  rw [controlledDrift_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    gradSqField_apply]

/-- Solution predicate for the weakly-controlled gradient ODE
$\dot{\theta}^\epsilon(t) = -\nabla J_0(\theta^\epsilon(t), \mathcal{Z}^{(1)}) +
\epsilon u(t) B(\theta^\epsilon(t), \tilde{\mathcal{Z}}^{(1)})$ on $[0, T]$ with
$\theta^\epsilon(0) = \theta_0$. -/
@[expose] def IsControlledState {X Y : Type*} {p : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ) {m₁ : ℕ}
    (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p)) (T : ℝ)
    (u : ℝ → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ContinuousOn θ (Icc 0 T) ∧
    ∀ t ∈ Icc 0 T, θ t = θ₀ + ∫ s in (0 : ℝ)..t, controlledDrift h loss Z1 Z1Tilde ε (θ s) (u s)

/-- Definitional unfolding of `IsControlledState`. -/
theorem isControlledState_def {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m₁ : ℕ} (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (T : ℝ) (u : ℝ → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ =
      (ContinuousOn θ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, θ t = θ₀ +
          ∫ s in (0 : ℝ)..t, controlledDrift h loss Z1 Z1Tilde ε (θ s) (u s)) := rfl

/-- Characterization of `IsControlledState`. -/
@[simp, grind =]
theorem isControlledState_iff {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m₁ : ℕ} (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (T : ℝ) (u : ℝ → ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ ↔
      ContinuousOn θ (Icc 0 T) ∧
        ∀ t ∈ Icc 0 T, θ t = θ₀ +
          ∫ s in (0 : ℝ)..t, controlledDrift h loss Z1 Z1Tilde ε (θ s) (u s) := Iff.rfl

/-- Initial condition $\theta(0) = \theta_0$ for any controlled state on $[0, T]$ ($0 \le T$). -/
theorem isControlledState_initial {X Y : Type*} {p : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ} {m₁ : ℕ}
    {Z1 Z1Tilde : Fin m₁ → X × Y} {ε : ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)} {T : ℝ}
    (hT : 0 ≤ T) {u : ℝ → ℝ} {θ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hθ : IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ) : θ 0 = θ₀ := by
  simpa only [intervalIntegral.integral_same, add_zero] using hθ.2 0 (left_mem_Icc.mpr hT)

/-- Almost-everywhere differential equation satisfied by a controlled state trajectory on
$[0, T]$. -/
theorem ae_hasDerivAt_of_isControlledState {X Y : Type*} {p : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ} {m₁ : ℕ}
    {Z1 Z1Tilde : Fin m₁ → X × Y} {ε : ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)} {T : ℝ}
    (hT : 0 ≤ T) (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) {θ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hθ : IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ) :
    ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt θ (controlledDrift h loss Z1 Z1Tilde ε (θ t) (u t)) t := by
  obtain ⟨M_U, hU⟩ := hu_bd
  have hf0_cont : Continuous (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) :=
    (contDiff_gradient (n := 1) hJ1).continuous.neg
  have hg_cont : Continuous (gradSqField h loss Z1Tilde) :=
    (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous
  obtain ⟨M_g, hg_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg_cont.comp_continuousOn hθ.1)
  have hint_g : IntegrableOn (fun s ↦ (ε * u s) • gradSqField h loss Z1Tilde (θ s)) (Icc 0 T) :=
    (integrableOn_const (C := |ε| * max M_U 0 * max M_g 0)
      (hs := measure_Icc_lt_top.ne)).mono'
      ((hu_meas.const_mul ε).smul
        ((hg_cont.comp_continuousOn hθ.1).aestronglyMeasurable measurableSet_Icc))
      (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
          rw [norm_smul, Real.norm_eq_abs, abs_mul]
          refine mul_le_mul (mul_le_mul_of_nonneg_left ((hU s hs).trans (le_max_left _ _))
            (abs_nonneg ε)) ((hg_bd s hs).trans (le_max_left _ _))
            (norm_nonneg _) (by positivity))
  have hint : IntegrableOn (fun s ↦ controlledDrift h loss Z1 Z1Tilde ε (θ s) (u s)) (Icc 0 T) :=
    ((hf0_cont.comp_continuousOn hθ.1).integrableOn_Icc).add hint_g
  exact (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hT hint).mpr (fun t ht ↦ by rw [isControlledState_initial hT hθ]; exact hθ.2 t ht) |>.2

/-- Uniqueness of bounded continuous solutions to the controlled gradient ODE on $[0, T]$. -/
theorem eqOn_of_isControlledState {X Y : Type*} {p : ℕ}
    {h : EuclideanSpace ℝ (Fin p) → X → ℝ} {loss : ℝ → Y → ℝ} {m₁ : ℕ}
    {Z1 Z1Tilde : Fin m₁ → X × Y} {ε : ℝ} {θ₀ : EuclideanSpace ℝ (Fin p)} {T R : ℝ}
    (hT : 0 ≤ T) (hR : 0 < R) (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    {u : ℝ → ℝ} (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc 0 T)))
    (hu_bd : ∃ M_U, ∀ t ∈ Icc 0 T, |u t| ≤ M_U) {θ₁ θ₂ : ℝ → EuclideanSpace ℝ (Fin p)}
    (hθ₁ : IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ₁)
    (hθ₂ : IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ₂)
    (hbd₁ : ∀ t ∈ Icc 0 T, θ₁ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R)
    (hbd₂ : ∀ t ∈ Icc 0 T, θ₂ t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin p)) R) :
    EqOn θ₁ θ₂ (Icc 0 T) := by
  let E := EuclideanSpace ℝ (Fin p)
  let f₀ : E → E := fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ
  let g : E → E := gradSqField h loss Z1Tilde
  have hf₀_c1 : ContDiff ℝ 1 f₀ := (contDiff_gradient (n := 1) hJ1).neg
  have hg_c1 : ContDiff ℝ 1 g := contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t
  let F : E × Unit → E := fun q ↦ f₀ q.1
  let G : E × Unit → E := fun q ↦ g q.1
  have hfst : Continuous (fun q : E × Unit ↦ q.1) := continuous_fst
  obtain ⟨M_f, L_f, hF_reg⟩ :=
    Dynamics.exists_isRegularControlField_cutoffControlField
      (hf₀_c1.continuous.comp hfst) (fun _ ↦ hf₀_c1)
      ((hf₀_c1.continuous_fderiv one_ne_zero).comp hfst) hR
  obtain ⟨M_g, L_g, hG_reg⟩ :=
    Dynamics.exists_isRegularControlField_cutoffControlField
      (hg_c1.continuous.comp hfst) (fun _ ↦ hg_c1)
      ((hg_c1.continuous_fderiv one_ne_zero).comp hfst) hR
  have hMf : 0 ≤ M_f := hF_reg.nonneg_bound
  have hLf : 0 ≤ L_f := hF_reg.nonneg_lip
  have hMg : 0 ≤ M_g := hG_reg.nonneg_bound
  have hLg : 0 ≤ L_g := hG_reg.nonneg_lip
  obtain ⟨M_U, hU⟩ := hu_bd
  let M_U' : ℝ := max M_U 0
  let F_tr : ℝ → E → E := fun s ϑ ↦
    Dynamics.cutoffControlField F R hR (ϑ, ()) +
      (ε * u s) • Dynamics.cutoffControlField G R hR (ϑ, ())
  have hF_car : ODE.IsCaratheodoryLipschitzOn F_tr 0 T (fun _ ↦ L_f + |ε| * M_U' * L_g) := by
    refine ⟨hT, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ by positivity,
      fun ϑ ↦ aestronglyMeasurable_const.add
        ((hu_meas.const_mul ε).smul aestronglyMeasurable_const),
      (integrableOn_const (C := M_f + |ε| * M_U' * M_g)
        (hs := measure_Icc_lt_top.ne)).mono'
        (aestronglyMeasurable_const.add ((hu_meas.const_mul ε).smul aestronglyMeasurable_const))
        ?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      have hg0 : ‖(ε * u s) • Dynamics.cutoffControlField G R hR (0, ())‖ ≤
          |ε| * M_U' * M_g := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (mul_le_mul_of_nonneg_left ((hU s hs).trans (le_max_left _ _))
          (abs_nonneg ε)) (hG_reg.norm_le 0 ()) (norm_nonneg _) (by positivity)
      exact (norm_add_le _ _).trans (add_le_add (hF_reg.norm_le 0 ()) hg0)
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs ϑ₁ ϑ₂
      rw [show F_tr s ϑ₁ - F_tr s ϑ₂ =
          (Dynamics.cutoffControlField F R hR (ϑ₁, ()) -
            Dynamics.cutoffControlField F R hR (ϑ₂, ())) +
          (ε * u s) • (Dynamics.cutoffControlField G R hR (ϑ₁, ()) -
            Dynamics.cutoffControlField G R hR (ϑ₂, ())) by
        dsimp only [F_tr]; rw [smul_sub]; abel]
      refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, abs_mul]
      have hle : ‖Dynamics.cutoffControlField F R hR (ϑ₁, ()) -
            Dynamics.cutoffControlField F R hR (ϑ₂, ())‖ +
          |ε| * |u s| * ‖Dynamics.cutoffControlField G R hR (ϑ₁, ()) -
            Dynamics.cutoffControlField G R hR (ϑ₂, ())‖ ≤
          L_f * ‖ϑ₁ - ϑ₂‖ + |ε| * M_U' * (L_g * ‖ϑ₁ - ϑ₂‖) :=
        add_le_add (hF_reg.lipschitz_state ϑ₁ ϑ₂ ()) (mul_le_mul (mul_le_mul_of_nonneg_left
          ((hU s hs).trans (le_max_left _ _)) (abs_nonneg ε))
          (hG_reg.lipschitz_state ϑ₁ ϑ₂ ()) (norm_nonneg _) (by positivity))
      exact hle.trans_eq (by ring)
  have hsol_tr : ∀ θ : ℝ → E, IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ →
      (∀ t ∈ Icc 0 T, θ t ∈ Metric.closedBall (0 : E) R) →
      ∀ t ∈ Icc 0 T, θ t = θ₀ + ∫ s in (0 : ℝ)..t, F_tr s (θ s) := fun θ hθ hbd t ht ↦ by
    rw [hθ.2 t ht]; congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    have hs_mem : s ∈ Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
    dsimp only [F_tr]
    rw [Dynamics.cutoffControlField_eq_of_mem_closedBall F hR (q := (θ s, ())) (hbd s hs_mem),
      Dynamics.cutoffControlField_eq_of_mem_closedBall G hR (q := (θ s, ())) (hbd s hs_mem)]
    rfl
  exact (hF_car.eqOn_forwardSol_of_eq_add_intervalIntegral hθ₁.1 (hsol_tr θ₁ hθ₁ hbd₁)).trans
    (hF_car.eqOn_forwardSol_of_eq_add_intervalIntegral hθ₂.1 (hsol_tr θ₂ hθ₂ hbd₂)).symm

/-- Pontryagin Hamiltonian $H^\epsilon(\theta, p, u) =
\langle p, -\nabla J_0(\theta, \mathcal{Z}^{(1)}) +
\epsilon u B(\theta, \tilde{\mathcal{Z}}^{(1)}) \rangle$ for the weakly-controlled
gradient system. -/
@[expose] noncomputable def hamiltonian {X Y : Type*} {p : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ) {m₁ : ℕ}
    (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ) (θ costate : EuclideanSpace ℝ (Fin p))
    (u : ℝ) : ℝ :=
  inner ℝ costate (controlledDrift h loss Z1 Z1Tilde ε θ u)

/-- Definitional unfolding of `hamiltonian`. -/
theorem hamiltonian_def {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m₁ : ℕ} (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ)
    (θ costate : EuclideanSpace ℝ (Fin p)) (u : ℝ) :
    hamiltonian h loss Z1 Z1Tilde ε θ costate u =
      inner ℝ costate (controlledDrift h loss Z1 Z1Tilde ε θ u) := rfl

/-- Evaluation formula for `hamiltonian`. -/
@[simp, grind =]
theorem hamiltonian_apply {X Y : Type*} {p : ℕ} (h : EuclideanSpace ℝ (Fin p) → X → ℝ)
    (loss : ℝ → Y → ℝ) {m₁ : ℕ} (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ)
    (θ costate : EuclideanSpace ℝ (Fin p)) (u : ℝ) :
    hamiltonian h loss Z1 Z1Tilde ε θ costate u =
      inner ℝ costate (controlledDrift h loss Z1 Z1Tilde ε θ u) := rfl

/-- Costate gradient identity $\nabla_p H^\epsilon(\theta, p, u) =
-\nabla J_0(\theta, \mathcal{Z}^{(1)}) + \epsilon u B(\theta, \tilde{\mathcal{Z}}^{(1)})$. -/
theorem gradient_hamiltonian_costate {X Y : Type*} {p : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ) {m₁ : ℕ}
    (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ) (θ costate : EuclideanSpace ℝ (Fin p))
    (u : ℝ) :
    gradient (fun q ↦ hamiltonian h loss Z1 Z1Tilde ε θ q u) costate =
      controlledDrift h loss Z1 Z1Tilde ε θ u := by
  let v := controlledDrift h loss Z1 Z1Tilde ε θ u
  have heq : (fun q ↦ hamiltonian h loss Z1 Z1Tilde ε θ q u) = fun q ↦ inner ℝ v q := by
    ext q; rw [hamiltonian_apply, real_inner_comm]
  rw [heq]
  refine ext_inner_right ℝ fun w ↦ ?_
  have hd : HasFDerivAt (fun q ↦ inner ℝ v q) (innerSL ℝ v) costate := (innerSL ℝ v).hasFDerivAt
  rw [inner_gradient_left, hd.fderiv]
  rfl

/-- Negative state gradient identity
$-\nabla_\theta H^\epsilon(\theta, p, u) = \nabla^2 J_0(\theta, \mathcal{Z}^{(1)}) p -
\epsilon u \bigl(DB(\theta, \tilde{\mathcal{Z}}^{(1)})\bigr)^* p$. -/
theorem neg_gradient_hamiltonian_state {X Y : Type*} {p : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ) {m₁ : ℕ}
    (Z1 Z1Tilde : Fin m₁ → X × Y) (ε : ℝ) (θ costate : EuclideanSpace ℝ (Fin p)) (u : ℝ)
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde)) :
    -gradient (fun ϑ ↦ hamiltonian h loss Z1 Z1Tilde ε ϑ costate u) θ =
      hessianLin (empiricalLoss h loss Z1) θ costate -
        (ε * u) • (fderiv ℝ (gradSqField h loss Z1Tilde) θ).adjoint costate := by
  have hd_drift : HasFDerivAt (fun ϑ ↦ controlledDrift h loss Z1 Z1Tilde ε ϑ u)
      (-hessianLin (empiricalLoss h loss Z1) θ +
        (ε * u) • fderiv ℝ (gradSqField h loss Z1Tilde) θ) θ := by
    have hd1 : HasFDerivAt (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ)
        (-hessianLin (empiricalLoss h loss Z1) θ) θ :=
      (contDiff_gradient (n := 1) hJ1).differentiable one_ne_zero θ |>.hasFDerivAt.neg
    have hd2 : HasFDerivAt (fun ϑ ↦ (ε * u) • gradSqField h loss Z1Tilde ϑ)
        ((ε * u) • fderiv ℝ (gradSqField h loss Z1Tilde) θ) θ :=
      (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).differentiable
        one_ne_zero θ |>.hasFDerivAt.const_smul (ε * u)
    exact hd1.add hd2
  have hd_ham : HasFDerivAt (fun ϑ ↦ hamiltonian h loss Z1 Z1Tilde ε ϑ costate u)
      ((innerSL ℝ costate).comp (-hessianLin (empiricalLoss h loss Z1) θ +
        (ε * u) • fderiv ℝ (gradSqField h loss Z1Tilde) θ)) θ :=
    (innerSL ℝ costate).hasFDerivAt.comp θ hd_drift
  have hgrad : gradient (fun ϑ ↦ hamiltonian h loss Z1 Z1Tilde ε ϑ costate u) θ =
      -hessianLin (empiricalLoss h loss Z1) θ costate +
        (ε * u) • (fderiv ℝ (gradSqField h loss Z1Tilde) θ).adjoint costate := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [inner_gradient_left, hd_ham.fderiv, ContinuousLinearMap.comp_apply]
    change inner ℝ costate ((-hessianLin (empiricalLoss h loss Z1) θ +
        (ε * u) • fderiv ℝ (gradSqField h loss Z1Tilde) θ) w) = _
    rw [add_apply, neg_apply, smul_apply, inner_add_right, inner_neg_right, inner_smul_right,
      ← ContinuousLinearMap.adjoint_inner_left, hessianLin_adjoint hJ1 θ,
      ← ContinuousLinearMap.adjoint_inner_left, inner_add_left, inner_neg_left, inner_smul_left,
      conj_trivial]
  rw [hgrad]; abel

/-- **Pontryagin Necessary Optimality Conditions** for the weakly-controlled gradient learning
problem under compact control constraint `U`, $C^2$ empirical/validation losses, and uniformly
bounded controlled trajectories on $[0, T]$. -/
theorem pontryagin_necessary_optimality
    {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (T R ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (hT : 0 < T) (hU : IsCompact U) (hR : 0 < R)
    (hJ1 : ContDiff ℝ 2 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (hΦ : ContDiff ℝ 2 Φ)
    (h_exist : ∀ u : ℝ → ℝ, IsAdmissibleControl U T u →
      ∃ θ : ℝ → EuclideanSpace ℝ (Fin p),
        IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ ∧
        ∀ t ∈ Icc 0 T, ‖θ t‖ < R)
    (u_opt : ℝ → ℝ) (θ_opt : ℝ → EuclideanSpace ℝ (Fin p))
    (hu_opt : IsAdmissibleControl U T u_opt)
    (hθ_opt : IsControlledState h loss Z1 Z1Tilde ε θ₀ T u_opt θ_opt)
    (hθ_opt_bd : ∀ t ∈ Icc 0 T, ‖θ_opt t‖ < R)
    (h_min : ∀ (u : ℝ → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin p)),
      IsAdmissibleControl U T u →
      IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ →
      (∀ t ∈ Icc 0 T, ‖θ t‖ < R) →
      Φ (θ_opt T) ≤ Φ (θ T)) :
    ∃ costate : ℝ → EuclideanSpace ℝ (Fin p),
      AbsolutelyContinuousOnInterval costate 0 T ∧
      costate T = -gradient Φ (θ_opt T) ∧
      (∀ t ∈ Icc 0 T,
        costate t = costate T - ∫ s in t..T,
          (hessianLin (empiricalLoss h loss Z1) (θ_opt s) (costate s) -
            (ε * u_opt s) •
              (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_opt s)).adjoint (costate s))) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 T),
        HasDerivAt costate
          (hessianLin (empiricalLoss h loss Z1) (θ_opt t) (costate t) -
            (ε * u_opt t) •
              (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_opt t)).adjoint (costate t)) t) ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U,
        hamiltonian h loss Z1 Z1Tilde ε (θ_opt t) (costate t) v ≤
          hamiltonian h loss Z1 Z1Tilde ε (θ_opt t) (costate t) (u_opt t) := by
  classical
  let E := EuclideanSpace ℝ (Fin p)
  have hu0_mem : u_opt 0 ∈ U := hu_opt.2 0 (left_mem_Icc.mpr hT.le)
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU
  have : Nonempty U := ⟨⟨u_opt 0, hu0_mem⟩⟩
  let f : E × U → E := fun q ↦ controlledDrift h loss Z1 Z1Tilde ε q.1 (q.2 : ℝ)
  have hf_cont : Continuous f := by
    have h1 : Continuous (fun q : E × U ↦ -gradient (empiricalLoss h loss Z1) q.1) :=
      (contDiff_gradient (n := 1) hJ1).continuous.neg.comp continuous_fst
    have h2 : Continuous (fun q : E × U ↦
        (ε * (q.2 : ℝ)) • gradSqField h loss Z1Tilde q.1) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).smul
        ((contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous.comp continuous_fst)
    exact h1.add h2
  have hf_c1 : ∀ v : U, ContDiff ℝ 1 (fun ϑ ↦ f (ϑ, v)) := fun v ↦
    (contDiff_gradient (n := 1) hJ1).neg.add
      ((contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).const_smul (ε * (v : ℝ)))
  have hf_fderiv : ∀ (ϑ : E) (v : U),
      fderiv ℝ (fun y ↦ f (y, v)) ϑ =
        -hessianLin (empiricalLoss h loss Z1) ϑ +
          (ε * (v : ℝ)) • fderiv ℝ (gradSqField h loss Z1Tilde) ϑ := fun ϑ v ↦ by
    have hd1 : HasFDerivAt (fun y ↦ -gradient (empiricalLoss h loss Z1) y)
        (-hessianLin (empiricalLoss h loss Z1) ϑ) ϑ :=
      (contDiff_gradient (n := 1) hJ1).differentiable one_ne_zero ϑ |>.hasFDerivAt.neg
    have hd2 : HasFDerivAt (fun y ↦ (ε * (v : ℝ)) • gradSqField h loss Z1Tilde y)
        ((ε * (v : ℝ)) • fderiv ℝ (gradSqField h loss Z1Tilde) ϑ) ϑ :=
      (contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).differentiable
        one_ne_zero ϑ |>.hasFDerivAt.const_smul (ε * (v : ℝ))
    exact (hd1.add hd2).fderiv
  have hf_df : Continuous (fun q : E × U ↦ fderiv ℝ (fun y ↦ f (y, q.2)) q.1) := by
    have heq : (fun q : E × U ↦ fderiv ℝ (fun y ↦ f (y, q.2)) q.1) = fun q ↦
        -hessianLin (empiricalLoss h loss Z1) q.1 +
          (ε * (q.2 : ℝ)) • fderiv ℝ (gradSqField h loss Z1Tilde) q.1 := by
      ext q : 1; exact hf_fderiv q.1 q.2
    rw [heq]
    have h1 : Continuous (fun q : E × U ↦ -hessianLin (empiricalLoss h loss Z1) q.1) :=
      ((contDiff_gradient (n := 1) hJ1).continuous_fderiv one_ne_zero).neg.comp continuous_fst
    have h2 : Continuous (fun q : E × U ↦
        (ε * (q.2 : ℝ)) • fderiv ℝ (gradSqField h loss Z1Tilde) q.1) :=
      (continuous_const.mul (continuous_subtype_val.comp continuous_snd)).smul
        (((contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous_fderiv
          one_ne_zero).comp continuous_fst)
    exact h1.add h2
  have h_ek_exist : ∀ w : Dynamics.EkelandControl 0 T U,
      ∃ θ : ℝ → E, IsControlledState h loss Z1 Z1Tilde ε θ₀ T (fun t ↦ (w.rep t : ℝ)) θ ∧
        ∀ t ∈ Icc 0 T, ‖θ t‖ < R := fun w ↦
    h_exist (fun t ↦ (w.rep t : ℝ))
      ⟨continuous_subtype_val.comp_aestronglyMeasurable w.aestronglyMeasurable_rep,
        fun t _ ↦ (w.rep t).2⟩
  let u_sub : ℝ → U := fun t ↦ if ht : t ∈ Icc 0 T then ⟨u_opt t, hu_opt.2 t ht⟩
    else ⟨u_opt 0, hu0_mem⟩
  have hu_sub_meas : AEStronglyMeasurable u_sub (volume.restrict (Icc 0 T)) := by
    have hmeas_val : AEStronglyMeasurable (fun t ↦ (u_sub t : ℝ))
        (volume.restrict (Icc 0 T)) := by
      refine hu_opt.1.congr ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      simp only [u_sub, ht, ↓reduceDIte]
    exact (Topology.IsEmbedding.subtypeVal.aestronglyMeasurable_comp_iff).mp hmeas_val
  let w_opt : Dynamics.EkelandControl 0 T U := Dynamics.EkelandControl.mk u_sub hu_sub_meas
  let traj : Dynamics.EkelandControl 0 T U → ℝ → E := fun w ↦ (h_ek_exist w).choose
  have htraj_cont : ∀ w, ContinuousOn (traj w) (Icc 0 T) := fun w ↦ (h_ek_exist w).choose_spec.1.1
  have htraj_sol : ∀ w, ∀ t ∈ Icc 0 T,
      traj w t = θ₀ + ∫ s in (0 : ℝ)..t, f (traj w s, w.rep s) :=
    fun w t ht ↦ (h_ek_exist w).choose_spec.1.2 t ht
  have htraj_bd : ∀ w, ∀ t ∈ Icc 0 T, ‖traj w t‖ < R :=
    fun w t ht ↦ (h_ek_exist w).choose_spec.2 t ht
  obtain ⟨M_U, hU_bd⟩ := hU.isBounded.subset_closedBall (0 : ℝ)
  have hU_abs : ∀ v ∈ U, |v| ≤ M_U := fun v hv ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hU_bd hv
  have hw_opt_ae : (fun t ↦ (w_opt.rep t : ℝ)) =ᵐ[volume.restrict (Icc 0 T)] u_opt := by
    filter_upwards [Dynamics.EkelandControl.rep_mk_ae u_sub hu_sub_meas,
      ae_restrict_mem measurableSet_Icc] with t hrep ht
    have hval : (w_opt.rep t : ℝ) = (u_sub t : ℝ) := congrArg Subtype.val hrep
    simpa only [u_sub, ht, ↓reduceDIte] using hval
  have hw_opt_state : IsControlledState h loss Z1 Z1Tilde ε θ₀ T u_opt (traj w_opt) := by
    refine ⟨htraj_cont w_opt, fun t ht ↦ ?_⟩
    rw [htraj_sol w_opt t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hae : ∀ᵐ s ∂volume, s ∈ Icc 0 T → (w_opt.rep s : ℝ) = u_opt s :=
      (ae_restrict_iff' measurableSet_Icc).mp hw_opt_ae
    filter_upwards [hae] with s hs hs_uIoc
    rw [uIoc_of_le ht.1] at hs_uIoc
    dsimp only [f]
    rw [hs ⟨hs_uIoc.1.le, hs_uIoc.2.trans ht.2⟩]
  have htraj_w_opt_eq : EqOn (traj w_opt) θ_opt (Icc 0 T) :=
    eqOn_of_isControlledState hT.le hR hJ1 hJ1t hu_opt.1
      ⟨M_U, fun t ht ↦ hU_abs (u_opt t) (hu_opt.2 t ht)⟩
      hw_opt_state hθ_opt
      (fun t ht ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact (htraj_bd w_opt t ht).le)
      (fun t ht ↦ by rw [Metric.mem_closedBall, dist_zero_right]; exact (hθ_opt_bd t ht).le)
  have h_opt_ek : ∀ w, Φ (traj w_opt T) ≤ Φ (traj w T) := fun w ↦ by
    have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
    rw [htraj_w_opt_eq hT_mem]
    exact h_min (fun t ↦ (w.rep t : ℝ)) (traj w)
      ⟨continuous_subtype_val.comp_aestronglyMeasurable w.aestronglyMeasurable_rep,
        fun t _ ↦ (w.rep t).2⟩
      (h_ek_exist w).choose_spec.1 (htraj_bd w)
  obtain ⟨costate, hp_ac, hp_T, hp_int, hp_max⟩ :=
    Dynamics.pontryagin_maximum_principle_freeEndpoint_bounded hT hR hf_cont hf_c1 hf_df
      (hΦ.of_le one_le_two) θ₀ w_opt traj htraj_cont htraj_sol htraj_bd h_opt_ek
  have hT_mem : T ∈ Icc 0 T := right_mem_Icc.mpr hT.le
  rw [htraj_w_opt_eq hT_mem] at hp_T
  have hadj_ae : ∀ᵐ s ∂volume.restrict (Icc 0 T),
      (fderiv ℝ (fun y ↦ f (y, w_opt.rep s)) (traj w_opt s)).adjoint (costate s) =
        -(hessianLin (empiricalLoss h loss Z1) (θ_opt s) (costate s) -
          (ε * u_opt s) •
            (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_opt s)).adjoint (costate s)) := by
    filter_upwards [hw_opt_ae, ae_restrict_mem measurableSet_Icc] with s hs_u hs_Icc
    dsimp only [f]
    rw [htraj_w_opt_eq hs_Icc, hf_fderiv (θ_opt s) (w_opt.rep s), hs_u,
      map_add, map_neg, map_smul, add_apply, neg_apply, smul_apply,
      hessianLin_adjoint hJ1 (θ_opt s)]
    module
  have hp_int' : ∀ t ∈ Icc 0 T,
      costate t = costate T - ∫ s in t..T,
        (hessianLin (empiricalLoss h loss Z1) (θ_opt s) (costate s) -
          (ε * u_opt s) •
            (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_opt s)).adjoint (costate s)) :=
    fun t ht ↦ by
      rw [hp_int t ht, sub_eq_add_neg, ← intervalIntegral.integral_neg]; congr 1
      refine intervalIntegral.integral_congr_ae ?_
      have hae : ∀ᵐ s ∂volume, s ∈ Icc 0 T →
          (fderiv ℝ (fun y ↦ f (y, w_opt.rep s)) (traj w_opt s)).adjoint (costate s) =
            -(hessianLin (empiricalLoss h loss Z1) (θ_opt s) (costate s) -
              (ε * u_opt s) •
                (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_opt s)).adjoint (costate s)) :=
        (ae_restrict_iff' measurableSet_Icc).mp hadj_ae
      filter_upwards [hae] with s hs hs_uIcc
      rw [uIoc_of_le ht.2] at hs_uIcc
      exact hs ⟨ht.1.trans hs_uIcc.1.le, hs_uIcc.2⟩
  have hint_rhs : IntegrableOn (fun s ↦
      hessianLin (empiricalLoss h loss Z1) (θ_opt s) (costate s) -
        (ε * u_opt s) •
          (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_opt s)).adjoint (costate s)) (Icc 0 T) := by
    have hp_cont : ContinuousOn costate (Icc 0 T) :=
      hp_ac.continuousOn.mono (by rw [uIcc_of_le hT.le])
    obtain ⟨Mp, hMp⟩ := isCompact_Icc.exists_bound_of_continuousOn hp_cont
    have hH_cont : Continuous (fun ϑ ↦ hessianLin (empiricalLoss h loss Z1) ϑ) :=
      (contDiff_gradient (n := 1) hJ1).continuous_fderiv one_ne_zero
    have hB_cont : Continuous (fun ϑ ↦ (fderiv ℝ (gradSqField h loss Z1Tilde) ϑ).adjoint) :=
      ContinuousLinearMap.adjoint.continuous.comp
        ((contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t).continuous_fderiv one_ne_zero)
    have h1 : IntegrableOn (fun s ↦ hessianLin (empiricalLoss h loss Z1) (θ_opt s) (costate s))
        (Icc 0 T) :=
      ((hH_cont.comp_continuousOn hθ_opt.1).clm_apply hp_cont).integrableOn_Icc
    obtain ⟨MB, hMB⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (hB_cont.comp_continuousOn hθ_opt.1)
    have h2 : IntegrableOn (fun s ↦ (ε * u_opt s) •
        (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_opt s)).adjoint (costate s)) (Icc 0 T) := by
      refine (integrableOn_const (C := |ε| * max M_U 0 * (max MB 0 * max Mp 0))
        (hs := measure_Icc_lt_top.ne)).mono'
        ((hu_opt.1.const_mul ε).smul
          (((hB_cont.comp_continuousOn hθ_opt.1).clm_apply hp_cont).aestronglyMeasurable
            measurableSet_Icc)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      rw [norm_smul, Real.norm_eq_abs, abs_mul]
      refine mul_le_mul (mul_le_mul_of_nonneg_left
        ((hU_abs (u_opt s) (hu_opt.2 s hs)).trans (le_max_left _ _)) (abs_nonneg ε)) ?_
        (norm_nonneg _) (by positivity)
      exact ((fderiv ℝ (gradSqField h loss Z1Tilde) (θ_opt s)).adjoint.le_opNorm
        (costate s)).trans (mul_le_mul ((hMB s hs).trans (le_max_left _ _))
          ((hMp s hs).trans (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _))
    exact h1.sub h2
  have hp_deriv : ∀ᵐ t ∂volume.restrict (Icc 0 T),
      HasDerivAt costate
        (hessianLin (empiricalLoss h loss Z1) (θ_opt t) (costate t) -
          (ε * u_opt t) •
            (fderiv ℝ (gradSqField h loss Z1Tilde) (θ_opt t)).adjoint (costate t)) t := by
    have hftc :=
      (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_sub_intervalIntegral_right
        (x := costate) hT.le hint_rhs).mpr fun t ht ↦ hp_int' t ht
    exact hftc.2
  refine ⟨costate, hp_ac, hp_T, hp_int', hp_deriv, ?_⟩
  filter_upwards [hp_max, hw_opt_ae, ae_restrict_mem measurableSet_Icc]
    with t ht_max hs_u hs_Icc v hv
  have h1 := ht_max ⟨v, hv⟩
  rw [htraj_w_opt_eq hs_Icc] at h1
  dsimp only [f] at h1
  rw [hs_u] at h1
  exact h1

/-- Small-`ε` existence and uniqueness of `Metric.ball 0 R`-bounded controlled trajectories
around an unperturbed nominal trajectory bounded in `Metric.ball 0 R₀` (`R₀ < R`). -/
theorem exists_bounded_controlledState
    {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (U : Set ℝ) (T R₀ R : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin p)) (θ0 : ℝ → EuclideanSpace ℝ (Fin p))
    (hR₀ : 0 < R₀) (hR : R₀ < R) (hT : 0 ≤ T) (hU : IsCompact U)
    (hJ1 : ContDiff ℝ 3 (empiricalLoss h loss Z1))
    (hJ1t : ContDiff ℝ 2 (empiricalLoss h loss Z1Tilde))
    (hθ0_cont : ContinuousOn θ0 (Icc 0 T))
    (hθ0_sol : ∀ t ∈ Icc 0 T,
      θ0 t = θ₀ + ∫ s in (0 : ℝ)..t, -gradient (empiricalLoss h loss Z1) (θ0 s))
    (hθ0_bd : ∀ t ∈ Icc 0 T, ‖θ0 t‖ < R₀) :
    ∃ ε₀ > 0, ∀ ε : ℝ, |ε| ≤ ε₀ → ∀ u : ℝ → ℝ, IsAdmissibleControl U T u →
      ∃ θ : ℝ → EuclideanSpace ℝ (Fin p),
        IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ ∧
        (∀ t ∈ Icc 0 T, θ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) ∧
        ∀ y : ℝ → EuclideanSpace ℝ (Fin p),
          IsControlledState h loss Z1 Z1Tilde ε θ₀ T u y →
          (∀ t ∈ Icc 0 T, y t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) →
          EqOn y θ (Icc 0 T) := by
  obtain ⟨M_U, hU_bd⟩ := hU.isBounded.subset_closedBall (0 : ℝ)
  have hU_abs : ∀ v ∈ U, |v| ≤ M_U := fun v hv ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hU_bd hv
  have hf₀_c1 : ContDiff ℝ 1 (fun ϑ ↦ -gradient (empiricalLoss h loss Z1) ϑ) :=
    (contDiff_gradient (n := 2) hJ1).of_le one_le_two |>.neg
  have hg_c1 : ContDiff ℝ 1 (gradSqField h loss Z1Tilde) :=
    contDiff_gradSqField h loss Z1Tilde (n := 1) hJ1t
  obtain ⟨ε₀, hε₀, hex⟩ := Dynamics.exists_bounded_perturbedTraj (M_U := M_U)
    hR₀ hR hT hf₀_c1 hg_c1 θ₀ θ0 hθ0_cont hθ0_sol hθ0_bd
  refine ⟨ε₀, hε₀, fun ε hε u hu ↦ ?_⟩
  obtain ⟨θ, hθ_c, hθ_s, hθ_b, hθ_u⟩ :=
    hex ε hε u hu.1 (fun t ht ↦ hU_abs (u t) (hu.2 t ht))
  exact ⟨θ, ⟨hθ_c, hθ_s⟩, hθ_b, fun y hy hy_b ↦ hθ_u y hy.1 hy.2 hy_b⟩

/-- Terminal validation cost functional $J^\epsilon[u] = \Phi(\theta(T))$ along a controlled
state trajectory $\theta$ at horizon $T$. -/
@[expose] def costFunctional {p : ℕ} (Φ : EuclideanSpace ℝ (Fin p) → ℝ) (T : ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin p)) : ℝ :=
  Φ (θ T)

/-- Definitional unfolding of `costFunctional`. -/
theorem costFunctional_def {p : ℕ} (Φ : EuclideanSpace ℝ (Fin p) → ℝ) (T : ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin p)) :
    costFunctional Φ T θ = Φ (θ T) := rfl

/-- Evaluation formula for `costFunctional`. -/
@[simp, grind =]
theorem costFunctional_apply {p : ℕ} (Φ : EuclideanSpace ℝ (Fin p) → ℝ) (T : ℝ)
    (θ : ℝ → EuclideanSpace ℝ (Fin p)) :
    costFunctional Φ T θ = Φ (θ T) := rfl

/-- Optimality predicate for an admissible control `u_opt` and its `Metric.ball 0 R`-bounded
trajectory `θ_opt` minimizing `costFunctional Φ T` over all admissible controls with
`Metric.ball 0 R`-bounded trajectories on `[0, T]`. -/
@[expose] def IsOptimalControl {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (T R ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (u_opt : ℝ → ℝ) (θ_opt : ℝ → EuclideanSpace ℝ (Fin p)) : Prop :=
  IsAdmissibleControl U T u_opt ∧
    IsControlledState h loss Z1 Z1Tilde ε θ₀ T u_opt θ_opt ∧
    (∀ t ∈ Icc 0 T, θ_opt t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) ∧
    ∀ (u : ℝ → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin p)),
      IsAdmissibleControl U T u →
      IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ →
      (∀ t ∈ Icc 0 T, θ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) →
      costFunctional Φ T θ_opt ≤ costFunctional Φ T θ

/-- Definitional unfolding of `IsOptimalControl`. -/
theorem isOptimalControl_def {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (T R ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (u_opt : ℝ → ℝ) (θ_opt : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsOptimalControl h loss Z1 Z1Tilde Φ U T R ε θ₀ u_opt θ_opt =
      (IsAdmissibleControl U T u_opt ∧
        IsControlledState h loss Z1 Z1Tilde ε θ₀ T u_opt θ_opt ∧
        (∀ t ∈ Icc 0 T, θ_opt t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) ∧
        ∀ (u : ℝ → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin p)),
          IsAdmissibleControl U T u →
          IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ →
          (∀ t ∈ Icc 0 T, θ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) →
          costFunctional Φ T θ_opt ≤ costFunctional Φ T θ) := rfl

/-- Characterization of `IsOptimalControl`. -/
@[simp, grind =]
theorem isOptimalControl_iff {X Y : Type*} {p m₁ : ℕ}
    (h : EuclideanSpace ℝ (Fin p) → X → ℝ) (loss : ℝ → Y → ℝ)
    (Z1 Z1Tilde : Fin m₁ → X × Y) (Φ : EuclideanSpace ℝ (Fin p) → ℝ)
    (U : Set ℝ) (T R ε : ℝ) (θ₀ : EuclideanSpace ℝ (Fin p))
    (u_opt : ℝ → ℝ) (θ_opt : ℝ → EuclideanSpace ℝ (Fin p)) :
    IsOptimalControl h loss Z1 Z1Tilde Φ U T R ε θ₀ u_opt θ_opt ↔
      IsAdmissibleControl U T u_opt ∧
        IsControlledState h loss Z1 Z1Tilde ε θ₀ T u_opt θ_opt ∧
        (∀ t ∈ Icc 0 T, θ_opt t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) ∧
        ∀ (u : ℝ → ℝ) (θ : ℝ → EuclideanSpace ℝ (Fin p)),
          IsAdmissibleControl U T u →
          IsControlledState h loss Z1 Z1Tilde ε θ₀ T u θ →
          (∀ t ∈ Icc 0 T, θ t ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin p)) R) →
          costFunctional Φ T θ_opt ≤ costFunctional Φ T θ := Iff.rfl

end OptimalControlProblem

end Papers.arxiv_2412_08772
