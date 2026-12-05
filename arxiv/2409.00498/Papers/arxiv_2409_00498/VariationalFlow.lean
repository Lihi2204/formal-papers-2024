module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wanyu Bian,
"An Optimal Control Approach for Inverse Problems with Deep Learnable Regularizers",
arXiv:2409.00498 (v1), https://arxiv.org/abs/2409.00498.
Original paper copyright (c) 2024 Wanyu Bian, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.ODE.GlobalSolution

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.ODE.Gronwall

/-!
# Variational Inverse Problem, Gradient Flow Dynamics, and Control Hamiltonian

This module formalizes the variational inverse problem, gradient flow state dynamics, optimal
control objective, and Pontryagin control Hamiltonian from Wanyu Bian, *An Optimal Control
Approach for Inverse Problems with Deep Learnable Regularizers* (`arXiv:2409.00498v1`). All
results are proved under standard Lean axioms on general real normed and Hilbert spaces, with a
concrete counterexample on `EuclideanSpace ℝ (Fin 1)` documenting the parameter-gradient
discrepancy when the running cost depends nontrivially on the control parameter.

## Main declarations

* `variationalEnergy`, `quadraticFidelity`: variational energy
  $\mathcal{E}(x; \theta) = \mathcal{D}(x, b) + \lambda \mathcal{R}(x; \theta)$ and quadratic
  linear-measurement fidelity $\mathcal{D}(x, b) = \frac{1}{2} \|A x - b\|^2$, together with
  nonnegativity, zero characterization (`quadraticFidelity_eq_zero_iff`), convexity
  (`convexOn_quadraticFidelity`), smoothness (`contDiff_quadraticFidelity`,
  `contDiff_variationalEnergy`), Hilbert-space Fréchet and gradient formulas
  (`hasFDerivAt_quadraticFidelity`, `hasGradientAt_quadraticFidelity`,
  `gradient_quadraticFidelity`, `gradient_variationalEnergy_state`,
  `gradient_variationalEnergy_quadraticFidelity`), and the gradient Lipschitz bound
  (`norm_gradient_quadraticFidelity_sub_le`).
* `gradientFlowField`, `gradientFlowTraj`: negative state-gradient
  drift $f(x, \theta) = -\nabla_x \mathcal{E}(x; \theta)$, $C^n$ regularity from $C^{n+1}$ joint
  energy regularity on arbitrary complete real Hilbert state spaces (`contDiff_gradientFlowField`),
  global existence and uniqueness on $\mathbb{R}$ and on $[0, T]$ via `ODE.globalSolution`
  (`existsUnique_gradientFlow_global`, `existsUnique_gradientFlow_on_Icc`), and energy dissipation
  identities (`hasDerivAt_energy_along_gradientFlow`, `energy_sub_eq_neg_integral_norm_gradient_sq`,
  `energy_le_of_gradientFlow`, `energy_terminal_le_initial_of_gradientFlow`,
  `energy_eq_initial_iff_gradient_eq_zero`).
* `paramControlCost`, `controlHamiltonian`: Bolza parameter-learning
  cost $J(\theta) = \Phi(x(T)) + \int_0^T r(x(t), \theta)\,\mathrm{d}t$ and Pontryagin Hamiltonian
  $H(x; p; \theta) = \langle p, f(x, \theta)\rangle - r(x, \theta)$, together with partial
  gradients in co-state, state, and parameter (`gradient_controlHamiltonian_costate`,
  `gradient_controlHamiltonian_state`, `gradient_controlHamiltonian_param`), state-only running
  cost specialization (`gradient_controlHamiltonian_param_stateOnly`), exact characterization of
  when the running-cost term vanishes (`gradient_controlHamiltonian_param_eq_adjoint_iff`), and a
  concrete counterexample (`erratum_hamiltonian_param_gradient_counterexample`).

## Source correspondence

Corresponds to `ref.tex` (`arXiv:2409.00498v1`):
* Section 2, `\label{eq:inverse_problem}` (lines 138–143): `variationalEnergy`,
  `quadraticFidelity`, `convexOn_quadraticFidelity`, `gradient_quadraticFidelity`,
  `gradient_variationalEnergy_quadraticFidelity`.
* Section 2, `\label{eq:gradient_flow}` and `(ODE)` (lines 145–159): `gradientFlowField`,
  `contDiff_gradientFlowField`, `gradientFlowTraj`, `existsUnique_gradientFlow_global`,
  `existsUnique_gradientFlow_on_Icc`, `energy_sub_eq_neg_integral_norm_gradient_sq`,
  `energy_le_of_gradientFlow`, `energy_eq_initial_iff_gradient_eq_zero`.
* Section 2, problem `(P)` (lines 150–160) and Section 3, `\label{eq:hamiltonian}` (lines
  163–166): `paramControlCost`, `controlHamiltonian`, `gradient_controlHamiltonian_costate`,
  `gradient_controlHamiltonian_state`, `gradient_controlHamiltonian_param`.
* Section 4.2, line 236: `gradient_controlHamiltonian_param_stateOnly`,
  `gradient_controlHamiltonian_param_eq_adjoint_iff`,
  `erratum_hamiltonian_param_gradient_counterexample`.

## Formalization Notes

* Section 4.2, line 236 (`arXiv:2409.00498v1`): the text writes
  $\nabla_\theta H(\mathbf{x}, \mathbf{p}, \theta) = \mathbf{p}^\top \nabla_\theta f(\mathbf{x},
  \theta)$ for the Hamiltonian defined in Section 3 (`\label{eq:hamiltonian}`, line 165) by
  $H(\mathbf{x}; \mathbf{p}; \theta) = \mathbf{p}^\top f(\mathbf{x}, \theta) - r(\mathbf{x},
  \theta)$. Differentiating with respect to $\theta$ produces the additional term
  $-\nabla_\theta r(\mathbf{x}, \theta)$ (`gradient_controlHamiltonian_param`). The stated formula
  holds if and only if $\nabla_\theta r(\mathbf{x}, \theta) = 0$
  (`gradient_controlHamiltonian_param_eq_adjoint_iff`), which holds whenever $r$ depends only on
  the state (`gradient_controlHamiltonian_param_stateOnly`) and fails for parameter-dependent
  running regularizers such as $r(x, \theta) = \frac{1}{2}\|\theta\|^2$ at $\theta \neq 0$
  (`erratum_hamiltonian_param_gradient_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2409_00498

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff NNReal

/-! ### 1. Variational Inverse Problem -/

section VariationalEnergyBasic

variable {X Y P : Type*}

/-- Variational energy functional `E(x; θ) = D(x, b) + λ R(x; θ)` combining a data-fidelity term
`D` against measurement `b` with a `λ`-weighted parameterized regularizer `R`. -/
def variationalEnergy (D : X → Y → ℝ) (R : X → P → ℝ) (b : Y) (lam : ℝ) (x : X) (θ : P) : ℝ :=
  D x b + lam * R x θ

theorem variationalEnergy_def (D : X → Y → ℝ) (R : X → P → ℝ) (b : Y) (lam : ℝ) :
    variationalEnergy D R b lam = fun x θ ↦ D x b + lam * R x θ :=
  rfl

@[simp, grind =]
theorem variationalEnergy_apply (D : X → Y → ℝ) (R : X → P → ℝ) (b : Y) (lam : ℝ) (x : X)
    (θ : P) :
    variationalEnergy D R b lam x θ = D x b + lam * R x θ :=
  rfl

/-- At zero regularization weight `λ = 0`, the variational energy reduces to the data-fidelity
term `D x b`. -/
theorem variationalEnergy_zero_reg (D : X → Y → ℝ) (R : X → P → ℝ) (b : Y) (x : X) (θ : P) :
    variationalEnergy D R b 0 x θ = D x b := by
  simp

/-- The variational energy is nonnegative whenever the fidelity term, regularization weight, and
regularizer value are nonnegative. -/
theorem variationalEnergy_nonneg {D : X → Y → ℝ} {R : X → P → ℝ} {b : Y} {lam : ℝ} {x : X}
    {θ : P} (hD : 0 ≤ D x b) (hlam : 0 ≤ lam) (hR : 0 ≤ R x θ) :
    0 ≤ variationalEnergy D R b lam x θ := by
  rw [variationalEnergy_apply]
  exact add_nonneg hD (mul_nonneg hlam hR)

end VariationalEnergyBasic

section QuadraticFidelityNormed

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Quadratic linear-measurement data fidelity `(1 / 2) * ‖A x - b‖ ^ 2` associated with a
continuous linear forward operator `A : X →L[ℝ] Y` and observed measurement `b : Y`. -/
noncomputable def quadraticFidelity (A : X →L[ℝ] Y) (x : X) (b : Y) : ℝ :=
  (1 / 2 : ℝ) * ‖A x - b‖ ^ 2

theorem quadraticFidelity_def (A : X →L[ℝ] Y) :
    quadraticFidelity A = fun x b ↦ (1 / 2 : ℝ) * ‖A x - b‖ ^ 2 :=
  rfl

@[simp, grind =]
theorem quadraticFidelity_apply (A : X →L[ℝ] Y) (x : X) (b : Y) :
    quadraticFidelity A x b = (1 / 2 : ℝ) * ‖A x - b‖ ^ 2 :=
  rfl

/-- The quadratic data-fidelity functional is everywhere nonnegative. -/
theorem quadraticFidelity_nonneg (A : X →L[ℝ] Y) (x : X) (b : Y) :
    0 ≤ quadraticFidelity A x b := by
  rw [quadraticFidelity_apply]
  positivity

/-- The quadratic data-fidelity functional vanishes if and only if `A x = b`. -/
theorem quadraticFidelity_eq_zero_iff (A : X →L[ℝ] Y) (x : X) (b : Y) :
    quadraticFidelity A x b = 0 ↔ A x = b := by
  rw [quadraticFidelity_apply, mul_eq_zero, sq_eq_zero_iff, norm_eq_zero, sub_eq_zero]
  norm_num

/-- For any bounded linear operator `A` and measurement `b`, the quadratic fidelity functional
`x ↦ (1 / 2) * ‖A x - b‖ ^ 2` is convex on `Set.univ`. -/
theorem convexOn_quadraticFidelity (A : X →L[ℝ] Y) (b : Y) :
    ConvexOn ℝ univ (fun x ↦ quadraticFidelity A x b) := by
  refine ⟨convex_univ, fun x₁ _ x₂ _ u v hu hv huv ↦ ?_⟩
  simp only [quadraticFidelity_apply, smul_eq_mul]
  have hlin : A (u • x₁ + v • x₂) - b = u • (A x₁ - b) + v • (A x₂ - b) := by
    calc
      A (u • x₁ + v • x₂) - b = u • A x₁ + v • A x₂ - (u + v) • b := by
        rw [map_add, map_smul, map_smul, huv, one_smul]
      _ = u • (A x₁ - b) + v • (A x₂ - b) := by
        rw [add_smul, smul_sub, smul_sub]
        abel
  have htri : ‖A (u • x₁ + v • x₂) - b‖ ≤ u * ‖A x₁ - b‖ + v * ‖A x₂ - b‖ := by
    rw [hlin]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
  have hsq₁ : ‖A (u • x₁ + v • x₂) - b‖ ^ 2 ≤ (u * ‖A x₁ - b‖ + v * ‖A x₂ - b‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have hsq₂ : (u * ‖A x₁ - b‖ + v * ‖A x₂ - b‖) ^ 2 ≤
      u * ‖A x₁ - b‖ ^ 2 + v * ‖A x₂ - b‖ ^ 2 := by
    have hv' : v = 1 - u := eq_sub_of_add_eq' huv
    subst hv'
    nlinarith [sq_nonneg (‖A x₁ - b‖ - ‖A x₂ - b‖), mul_nonneg hu hv]
  linarith

end QuadraticFidelityNormed

section QuadraticFidelityInner

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- When the observation space `Y` is a real inner product space, `quadraticFidelity A` is jointly
smooth (`C^∞`) on `X × Y`. -/
theorem contDiff_quadraticFidelity_prod (A : X →L[ℝ] Y) :
    ContDiff ℝ ∞ (fun p : X × Y ↦ quadraticFidelity A p.1 p.2) := by
  have hsub : ContDiff ℝ ∞ (fun p : X × Y ↦ A p.1 - p.2) :=
    (A.contDiff.comp contDiff_fst).sub contDiff_snd
  exact contDiff_const.mul (hsub.norm_sq ℝ)

/-- When the observation space `Y` is a real inner product space, `x ↦ quadraticFidelity A x b` is
smooth (`C^∞`) on `X`. -/
theorem contDiff_quadraticFidelity (A : X →L[ℝ] Y) (b : Y) :
    ContDiff ℝ ∞ (fun x ↦ quadraticFidelity A x b) :=
  (contDiff_quadraticFidelity_prod A).comp (contDiff_id.prodMk contDiff_const)

/-- Fréchet derivative of `y ↦ quadraticFidelity A y b` at `x`, given by the continuous linear
functional `v ↦ ⟪A x - b, A v⟫_ℝ`. -/
theorem hasFDerivAt_quadraticFidelity (A : X →L[ℝ] Y) (b : Y) (x : X) :
    HasFDerivAt (fun y ↦ quadraticFidelity A y b) ((innerSL ℝ (A x - b)).comp A) x := by
  have hsub : HasFDerivAt (fun y ↦ A y - b) A x := A.hasFDerivAt.sub_const b
  have hnsq : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * ‖A y - b‖ ^ 2)
      ((1 / 2 : ℝ) • (2 • (innerSL ℝ (A x - b)).comp A)) x :=
    hsub.norm_sq.const_mul (1 / 2 : ℝ)
  refine hnsq.congr_fderiv ?_
  ext v
  simp

end QuadraticFidelityInner

section QuadraticFidelityHilbert

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- On complete real Hilbert spaces `X` and `Y`, the gradient of `y ↦ quadraticFidelity A y b` at
`x` is `A.adjoint (A x - b)`. -/
theorem hasGradientAt_quadraticFidelity (A : X →L[ℝ] Y) (b : Y) (x : X) :
    HasGradientAt (fun y ↦ quadraticFidelity A y b) (A.adjoint (A x - b)) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_quadraticFidelity A b x).congr_fderiv ?_
  ext v
  simp [ContinuousLinearMap.adjoint_inner_left]

/-- Riesz gradient formula `∇_x ((1 / 2) ‖A x - b‖ ^ 2) = A* (A x - b)` on complete real Hilbert
spaces. -/
theorem gradient_quadraticFidelity (A : X →L[ℝ] Y) (b : Y) (x : X) :
    gradient (fun y ↦ quadraticFidelity A y b) x = A.adjoint (A x - b) :=
  (hasGradientAt_quadraticFidelity A b x).gradient

/-- The gradient of `quadraticFidelity A · b` is globally `‖A‖ ^ 2`-Lipschitz on `X`. -/
theorem norm_gradient_quadraticFidelity_sub_le (A : X →L[ℝ] Y) (b : Y) (x₁ x₂ : X) :
    ‖gradient (fun y ↦ quadraticFidelity A y b) x₁ -
        gradient (fun y ↦ quadraticFidelity A y b) x₂‖ ≤ ‖A‖ ^ 2 * ‖x₁ - x₂‖ := by
  rw [gradient_quadraticFidelity, gradient_quadraticFidelity]
  have hsub : A.adjoint (A x₁ - b) - A.adjoint (A x₂ - b) = A.adjoint (A (x₁ - x₂)) := by
    rw [← map_sub, sub_sub_sub_cancel_right, ← map_sub]
  rw [hsub]
  calc
    ‖A.adjoint (A (x₁ - x₂))‖ ≤ ‖(A.adjoint : Y →L[ℝ] X)‖ * ‖A (x₁ - x₂)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖A‖ * ‖A (x₁ - x₂)‖ := by rw [LinearIsometryEquiv.norm_map]
    _ ≤ ‖A‖ * (‖A‖ * ‖x₁ - x₂‖) :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm A (x₁ - x₂)) (norm_nonneg A)
    _ = ‖A‖ ^ 2 * ‖x₁ - x₂‖ := by ring

end QuadraticFidelityHilbert

section VariationalEnergyCalculus

variable {X Y P : Type*}

/-- Joint `C^n` smoothness of `variationalEnergy D R b lam` on `X × P` from `C^n` smoothness of
`x ↦ D x b` and `(x, θ) ↦ R x θ`. -/
theorem contDiff_variationalEnergy [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {D : X → Y → ℝ} {R : X → P → ℝ} {b : Y} {lam : ℝ}
    {n : WithTop ℕ∞} (hD : ContDiff ℝ n (fun x ↦ D x b))
    (hR : ContDiff ℝ n (fun p : X × P ↦ R p.1 p.2)) :
    ContDiff ℝ n (fun p : X × P ↦ variationalEnergy D R b lam p.1 p.2) :=
  (hD.comp contDiff_fst).add (contDiff_const.mul hR)

/-- State `C^n` smoothness of `x ↦ variationalEnergy D R b lam x θ` from `C^n` smoothness of
`x ↦ D x b` and `x ↦ R x θ`. -/
theorem contDiff_variationalEnergy_state [NormedAddCommGroup X] [NormedSpace ℝ X]
    {D : X → Y → ℝ} {R : X → P → ℝ} {b : Y} {lam : ℝ} {θ : P} {n : WithTop ℕ∞}
    (hD : ContDiff ℝ n (fun x ↦ D x b)) (hR : ContDiff ℝ n (fun x ↦ R x θ)) :
    ContDiff ℝ n (fun x ↦ variationalEnergy D R b lam x θ) :=
  hD.add (contDiff_const.mul hR)

/-- State gradient of `variationalEnergy D R b lam` at `x` from `HasGradientAt` witnesses for the
fidelity and regularizer terms. -/
theorem hasGradientAt_variationalEnergy_state [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {D : X → Y → ℝ} {R : X → P → ℝ} (b : Y) (lam : ℝ) {θ : P} {x gD gR : X}
    (hD : HasGradientAt (fun y ↦ D y b) gD x) (hR : HasGradientAt (fun y ↦ R y θ) gR x) :
    HasGradientAt (fun y ↦ variationalEnergy D R b lam y θ) (gD + lam • gR) x := by
  rw [hasGradientAt_iff_hasFDerivAt] at hD hR ⊢
  refine (hD.add (hR.const_mul lam)).congr_fderiv ?_
  ext v
  simp [map_add, map_smul]

/-- State gradient decomposition `∇_x E(x; θ) = ∇_x D(x, b) + λ • ∇_x R(x; θ)` for differentiable
fidelity and regularizer functionals on a complete real Hilbert space. -/
theorem gradient_variationalEnergy_state [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [CompleteSpace X] {D : X → Y → ℝ} {R : X → P → ℝ} (b : Y) (lam : ℝ) {θ : P} {x : X}
    (hD : DifferentiableAt ℝ (fun y ↦ D y b) x) (hR : DifferentiableAt ℝ (fun y ↦ R y θ) x) :
    gradient (fun y ↦ variationalEnergy D R b lam y θ) x =
      gradient (fun y ↦ D y b) x + lam • gradient (fun y ↦ R y θ) x :=
  (hasGradientAt_variationalEnergy_state b lam hD.hasGradientAt hR.hasGradientAt).gradient

/-- Specialization of the state gradient of `variationalEnergy` to `quadraticFidelity A`:
`∇_x ((1 / 2) ‖A x - b‖ ^ 2 + λ R(x; θ)) = A* (A x - b) + λ • ∇_x R(x; θ)`. -/
theorem gradient_variationalEnergy_quadraticFidelity [NormedAddCommGroup X]
    [InnerProductSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] (A : X →L[ℝ] Y) {R : X → P → ℝ} (b : Y) (lam : ℝ) {θ : P} {x : X}
    (hR : DifferentiableAt ℝ (fun y ↦ R y θ) x) :
    gradient (fun y ↦ variationalEnergy (quadraticFidelity A) R b lam y θ) x =
      A.adjoint (A x - b) + lam • gradient (fun y ↦ R y θ) x :=
  (hasGradientAt_variationalEnergy_state b lam
    (hasGradientAt_quadraticFidelity A b x) hR.hasGradientAt).gradient

end VariationalEnergyCalculus

/-! ### 2. Gradient Flow ODE and Energy Dissipation -/

section GradientFlow

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Negative state-gradient vector field `f(x, θ) = -∇_x E(x; θ)` governing the gradient flow of a
parameterized energy `E_fn : X → P → ℝ` on a complete real Hilbert space `X`. -/
noncomputable def gradientFlowField (E_fn : X → P → ℝ) (p : X × P) : X :=
  -gradient (fun y ↦ E_fn y p.2) p.1

theorem gradientFlowField_def (E_fn : X → P → ℝ) :
    gradientFlowField E_fn = fun p ↦ -gradient (fun y ↦ E_fn y p.2) p.1 :=
  rfl

@[simp, grind =]
theorem gradientFlowField_apply (E_fn : X → P → ℝ) (p : X × P) :
    gradientFlowField E_fn p = -gradient (fun y ↦ E_fn y p.2) p.1 :=
  rfl

/-- If `(x, θ) ↦ E_fn x θ` is `C^(n + 1)` on `X × P` for a complete real Hilbert space `X` and a
real normed parameter space `P`, then `gradientFlowField E_fn` is `C^n` on `X × P`, with no
finite-dimensionality assumption on `X` or `P`. -/
theorem contDiff_gradientFlowField [NormedAddCommGroup P] [NormedSpace ℝ P] {E_fn : X → P → ℝ}
    {n : WithTop ℕ∞} (hE : ContDiff ℝ (n + 1) (fun p : X × P ↦ E_fn p.1 p.2)) :
    ContDiff ℝ n (gradientFlowField E_fn) := by
  obtain ⟨hDiff, _, hfderiv⟩ := contDiff_succ_iff_fderiv.mp hE
  let inlX : X →L[ℝ] X × P := ContinuousLinearMap.inl ℝ X P
  let precompInl : StrongDual ℝ (X × P) →L[ℝ] StrongDual ℝ X :=
    LinearMap.mkContinuous
      { toFun := fun φ ↦ φ.comp inlX
        map_add' := fun φ₁ φ₂ ↦ by ext v; simp
        map_smul' := fun c φ ↦ by ext v; simp }
      ‖inlX‖
      (fun φ ↦ by
        rw [mul_comm]
        exact ContinuousLinearMap.opNorm_comp_le φ inlX)
  have hpart : ∀ p : X × P,
      fderiv ℝ (fun y ↦ E_fn y p.2) p.1 =
        precompInl (fderiv ℝ (fun q : X × P ↦ E_fn q.1 q.2) p) := by
    intro p
    have hinj : HasFDerivAt (fun y : X ↦ (y, p.2)) inlX p.1 :=
      (hasFDerivAt_id p.1).prodMk (hasFDerivAt_const p.2 p.1)
    exact ((hDiff p).hasFDerivAt.comp p.1 hinj).fderiv
  have hgrad : gradientFlowField E_fn =
      fun p : X × P ↦ -((toDual ℝ X).symm.toContinuousLinearEquiv
        (precompInl (fderiv ℝ (fun q : X × P ↦ E_fn q.1 q.2) p))) := by
    ext p : 1
    rw [gradientFlowField_apply, gradient, hpart p]
    rfl
  rw [hgrad]
  exact ((toDual ℝ X).symm.toContinuousLinearEquiv.contDiff.comp
    (precompInl.contDiff.comp hfderiv)).neg

/-- Positive `ℝ≥0` Lipschitz constant extracted from an existential real Lipschitz bound on
`x ↦ gradientFlowField E_fn (x, θ)`. -/
noncomputable def gradientFlowLipschitzConst {E_fn : X → P → ℝ} {θ : P}
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖) :
    ℝ≥0 :=
  Real.toNNReal (max hLip.choose 1)

theorem gradientFlowLipschitzConst_def {E_fn : X → P → ℝ} {θ : P}
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖) :
    gradientFlowLipschitzConst hLip = Real.toNNReal (max hLip.choose 1) :=
  rfl

@[simp, grind =]
theorem coe_gradientFlowLipschitzConst {E_fn : X → P → ℝ} {θ : P}
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖) :
    (gradientFlowLipschitzConst hLip : ℝ) = max hLip.choose 1 :=
  Real.coe_toNNReal _ (le_trans zero_le_one (le_max_right _ _))

/-- `LipschitzWith` witness for `x ↦ gradientFlowField E_fn (x, θ)` obtained from an existential
real Lipschitz bound. -/
theorem lipschitzWith_gradientFlowField {E_fn : X → P → ℝ} {θ : P}
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖) :
    LipschitzWith (gradientFlowLipschitzConst hLip) (fun x ↦ gradientFlowField E_fn (x, θ)) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, coe_gradientFlowLipschitzConst]
  exact (hLip.choose_spec x₁ x₂).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- Global trajectory `t ↦ x(t)` of the autonomous gradient flow `x'(t) = -∇_x E(x(t); θ)` with
initial state `x(0) = x₀`, constructed on all of `ℝ` via `ODE.globalSolution` whenever the drift is
globally Lipschitz in the state variable. -/
noncomputable def gradientFlowTraj (E_fn : X → P → ℝ) (θ : P)
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) : ℝ → X :=
  ODE.globalSolution (fun x ↦ gradientFlowField E_fn (x, θ))
    (lipschitzWith_gradientFlowField hLip) x₀

theorem gradientFlowTraj_def (E_fn : X → P → ℝ) (θ : P)
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) :
    gradientFlowTraj E_fn θ hLip x₀ =
      ODE.globalSolution (fun x ↦ gradientFlowField E_fn (x, θ))
        (lipschitzWith_gradientFlowField hLip) x₀ :=
  rfl

@[simp, grind =]
theorem gradientFlowTraj_zero (E_fn : X → P → ℝ) (θ : P)
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) :
    gradientFlowTraj E_fn θ hLip x₀ 0 = x₀ :=
  ODE.globalSolution_zero _ _ x₀

/-- Integral equation satisfied by `gradientFlowTraj` at every time `t : ℝ`. -/
theorem gradientFlowTraj_eq_integral (E_fn : X → P → ℝ) (θ : P)
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) (t : ℝ) :
    gradientFlowTraj E_fn θ hLip x₀ t =
      x₀ + ∫ s in (0 : ℝ)..t, gradientFlowField E_fn (gradientFlowTraj E_fn θ hLip x₀ s, θ) :=
  ODE.globalSolution_eq_integral _ _ x₀ t

/-- Continuity of the global gradient-flow trajectory `gradientFlowTraj`. -/
theorem continuous_gradientFlowTraj (E_fn : X → P → ℝ) (θ : P)
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) :
    Continuous (gradientFlowTraj E_fn θ hLip x₀) :=
  ODE.continuous_globalSolution_apply _ _ x₀

/-- At every time `t : ℝ`, `gradientFlowTraj` satisfies
`x'(t) = gradientFlowField E_fn (x(t), θ)`. -/
theorem hasDerivAt_gradientFlowTraj (E_fn : X → P → ℝ) (θ : P)
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) (t : ℝ) :
    HasDerivAt (gradientFlowTraj E_fn θ hLip x₀)
      (gradientFlowField E_fn (gradientFlowTraj E_fn θ hLip x₀ t, θ)) t :=
  ODE.hasDerivAt_globalSolution _ _ x₀ t

/-- Any global solution of `γ'(t) = gradientFlowField E_fn (γ(t), θ)` with `γ 0 = x₀` coincides
with `gradientFlowTraj E_fn θ hLip x₀`. -/
theorem eq_gradientFlowTraj {E_fn : X → P → ℝ} {θ : P}
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    {x₀ : X} {γ : ℝ → X} (hγ₀ : γ 0 = x₀)
    (hγ : ∀ t : ℝ, HasDerivAt γ (gradientFlowField E_fn (γ t, θ)) t) :
    γ = gradientFlowTraj E_fn θ hLip x₀ := by
  rw [gradientFlowTraj_def, ← hγ₀]
  exact ODE.eq_globalSolution _ (lipschitzWith_gradientFlowField hLip) hγ

/-- Global existence and uniqueness on `ℝ` for the gradient-flow initial value problem
`γ(0) = x₀`, `γ'(t) = -∇_x E(γ(t); θ)` when the gradient-flow field is globally Lipschitz in `x`. -/
theorem existsUnique_gradientFlow_global {E_fn : X → P → ℝ} {θ : P}
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) :
    ∃! γ : ℝ → X, γ 0 = x₀ ∧
      ∀ t : ℝ, HasDerivAt γ (gradientFlowField E_fn (γ t, θ)) t := by
  refine ⟨gradientFlowTraj E_fn θ hLip x₀,
    ⟨gradientFlowTraj_zero E_fn θ hLip x₀, hasDerivAt_gradientFlowTraj E_fn θ hLip x₀⟩, ?_⟩
  rintro γ ⟨hγ₀, hγ⟩
  exact eq_gradientFlowTraj hLip hγ₀ hγ

/-- Existence and `Set.EqOn`-uniqueness on `[0, T]` for the gradient-flow initial value problem
`γ(0) = x₀`, `γ'(t) = -∇_x E(γ(t); θ)` (`t ∈ [0, T]`). -/
theorem existsUnique_gradientFlow_on_Icc {E_fn : X → P → ℝ} {θ : P} (T : ℝ)
    (hLip : ∃ L : ℝ, ∀ x₁ x₂ : X,
      ‖gradientFlowField E_fn (x₁, θ) - gradientFlowField E_fn (x₂, θ)‖ ≤ L * ‖x₁ - x₂‖)
    (x₀ : X) :
    ∃ γ : ℝ → X,
      (γ 0 = x₀ ∧ ∀ t ∈ Icc 0 T, HasDerivAt γ (gradientFlowField E_fn (γ t, θ)) t) ∧
      ∀ γ₂ : ℝ → X, γ₂ 0 = x₀ →
        (∀ t ∈ Icc 0 T, HasDerivAt γ₂ (gradientFlowField E_fn (γ₂ t, θ)) t) →
        EqOn γ₂ γ (Icc 0 T) := by
  let γ := gradientFlowTraj E_fn θ hLip x₀
  refine ⟨γ, ⟨gradientFlowTraj_zero E_fn θ hLip x₀,
    fun t _ ↦ hasDerivAt_gradientFlowTraj E_fn θ hLip x₀ t⟩, ?_⟩
  intro γ₂ hγ₂₀ hγ₂ t ht
  have hcont₂ : ContinuousOn γ₂ (Icc 0 T) :=
    fun s hs ↦ (hγ₂ s hs).continuousAt.continuousWithinAt
  have hcont₁ : ContinuousOn γ (Icc 0 T) :=
    (continuous_gradientFlowTraj E_fn θ hLip x₀).continuousOn
  have hdist := dist_le_of_trajectories_ODE
    (v := fun _ z ↦ gradientFlowField E_fn (z, θ))
    (K := gradientFlowLipschitzConst hLip) (a := 0) (b := T) (f := γ₂) (g := γ) (δ := 0)
    (fun _ ↦ lipschitzWith_gradientFlowField hLip)
    hcont₂ (fun s hs ↦ (hγ₂ s (Ico_subset_Icc_self hs)).hasDerivWithinAt)
    hcont₁ (fun s _ ↦ (hasDerivAt_gradientFlowTraj E_fn θ hLip x₀ s).hasDerivWithinAt)
    (by simp [γ, hγ₂₀]) t ht
  rw [zero_mul] at hdist
  exact dist_le_zero.mp hdist

/-- Instantaneous energy dissipation law `(d/dt) E(x(t); θ) = -‖∇_x E(x(t); θ)‖ ^ 2` along any
curve solving `x'(t) = gradientFlowField E_fn (x(t), θ)` at `t`. -/
theorem hasDerivAt_energy_along_gradientFlow {E_fn : X → P → ℝ} {θ : P} {x : ℝ → X} {t : ℝ}
    (hE : DifferentiableAt ℝ (fun y ↦ E_fn y θ) (x t))
    (hx : HasDerivAt x (gradientFlowField E_fn (x t, θ)) t) :
    HasDerivAt (fun s ↦ E_fn (x s) θ) (-‖gradient (fun y ↦ E_fn y θ) (x t)‖ ^ 2) t := by
  have hgrad : HasFDerivAt (fun y ↦ E_fn y θ)
      (toDual ℝ X (gradient (fun y ↦ E_fn y θ) (x t))) (x t) :=
    hE.hasGradientAt.hasFDerivAt
  have hcomp := hgrad.comp_hasDerivAt t hx
  refine hcomp.congr_deriv ?_
  rw [gradientFlowField_apply, toDual_apply_apply, inner_neg_right, real_inner_self_eq_norm_sq]

/-- Integral energy dissipation identity
`E(x(T); θ) - E(x(0); θ) = -∫ t in 0..T, ‖∇_x E(x(t); θ)‖ ^ 2` along a gradient-flow trajectory on
`[0, T]` (`0 ≤ T`) for a `C^1` state energy functional. -/
theorem energy_sub_eq_neg_integral_norm_gradient_sq {E_fn : X → P → ℝ} {θ : P} {x : ℝ → X}
    {T : ℝ} (hT : 0 ≤ T) (hE : ContDiff ℝ 1 (fun y ↦ E_fn y θ))
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (gradientFlowField E_fn (x t, θ)) t) :
    E_fn (x T) θ - E_fn (x 0) θ =
      -∫ t in (0 : ℝ)..T, ‖gradient (fun y ↦ E_fn y θ) (x t)‖ ^ 2 := by
  obtain ⟨hDiff, hContFDeriv⟩ := contDiff_one_iff_fderiv.mp hE
  have hContGrad : Continuous (gradient (fun y ↦ E_fn y θ)) :=
    (toDual ℝ X).symm.continuous.comp hContFDeriv
  have hContX : ContinuousOn x (uIcc 0 T) := by
    rw [uIcc_of_le hT]
    exact fun t ht ↦ (hx t ht).continuousAt.continuousWithinAt
  have hContSq : ContinuousOn (fun t ↦ ‖gradient (fun y ↦ E_fn y θ) (x t)‖ ^ 2) (uIcc 0 T) :=
    ((continuous_norm.pow 2).comp hContGrad).comp_continuousOn hContX
  have hint : IntervalIntegrable (fun t ↦ -‖gradient (fun y ↦ E_fn y θ) (x t)‖ ^ 2) volume 0 T :=
    hContSq.neg.intervalIntegrable
  have hderiv : ∀ t ∈ uIcc 0 T,
      HasDerivAt (fun s ↦ E_fn (x s) θ) (-‖gradient (fun y ↦ E_fn y θ) (x t)‖ ^ 2) t := by
    rw [uIcc_of_le hT]
    exact fun t ht ↦ hasDerivAt_energy_along_gradientFlow (hDiff (x t)) (hx t ht)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_neg] at hftc
  exact hftc.symm

/-- Monotone decrease of `t ↦ E_fn (x t) θ` along a gradient-flow trajectory on `[0, T]`. -/
theorem energy_le_of_gradientFlow {E_fn : X → P → ℝ} {θ : P} {x : ℝ → X} {T : ℝ}
    (hE : Differentiable ℝ (fun y ↦ E_fn y θ))
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (gradientFlowField E_fn (x t, θ)) t)
    {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ Icc 0 T) (ht₂ : t₂ ∈ Icc 0 T) (hle : t₁ ≤ t₂) :
    E_fn (x t₂) θ ≤ E_fn (x t₁) θ := by
  have hanti : AntitoneOn (fun s ↦ E_fn (x s) θ) (Icc 0 T) := by
    have hderiv : ∀ t ∈ Icc 0 T,
        HasDerivAt (fun s ↦ E_fn (x s) θ) (-‖gradient (fun y ↦ E_fn y θ) (x t)‖ ^ 2) t :=
      fun t ht ↦ hasDerivAt_energy_along_gradientFlow (hE (x t)) (hx t ht)
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv t (interior_subset ht)).hasDerivWithinAt)
      (fun t _ ↦ neg_nonpos.mpr (sq_nonneg _))
  exact hanti ht₁ ht₂ hle

/-- Terminal-vs-initial energy inequality `E_fn (x T) θ ≤ E_fn (x 0) θ` along a gradient-flow
trajectory on `[0, T]` (`0 ≤ T`). -/
theorem energy_terminal_le_initial_of_gradientFlow {E_fn : X → P → ℝ} {θ : P} {x : ℝ → X}
    {T : ℝ} (hT : 0 ≤ T) (hE : Differentiable ℝ (fun y ↦ E_fn y θ))
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (gradientFlowField E_fn (x t, θ)) t) :
    E_fn (x T) θ ≤ E_fn (x 0) θ :=
  energy_le_of_gradientFlow hE hx (left_mem_Icc.mpr hT) (right_mem_Icc.mpr hT) hT

/-- On a nontrivial horizon `0 < T`, the terminal energy along a gradient-flow trajectory equals
the initial energy if and only if the state gradient vanishes at every `t ∈ [0, T]`. -/
theorem energy_eq_initial_iff_gradient_eq_zero {E_fn : X → P → ℝ} {θ : P} {x : ℝ → X} {T : ℝ}
    (hT : 0 < T) (hE : ContDiff ℝ 1 (fun y ↦ E_fn y θ))
    (hx : ∀ t ∈ Icc 0 T, HasDerivAt x (gradientFlowField E_fn (x t, θ)) t) :
    E_fn (x T) θ = E_fn (x 0) θ ↔ ∀ t ∈ Icc 0 T, gradient (fun y ↦ E_fn y θ) (x t) = 0 := by
  have hDiff : Differentiable ℝ (fun y ↦ E_fn y θ) := (contDiff_one_iff_fderiv.mp hE).1
  constructor
  · intro heq t ht
    have hconst : ∀ s ∈ Icc 0 T, E_fn (x s) θ = E_fn (x 0) θ := by
      intro s hs
      have h₁ : E_fn (x s) θ ≤ E_fn (x 0) θ :=
        energy_le_of_gradientFlow hDiff hx (left_mem_Icc.mpr hT.le) hs hs.1
      have h₂ : E_fn (x T) θ ≤ E_fn (x s) θ :=
        energy_le_of_gradientFlow hDiff hx hs (right_mem_Icc.mpr hT.le) hs.2
      linarith
    have hd₀ : HasDerivWithinAt (fun s ↦ E_fn (x s) θ) 0 (Icc 0 T) t :=
      (hasDerivWithinAt_const t (Icc 0 T) (E_fn (x 0) θ)).congr hconst (hconst t ht)
    have hd₁ : HasDerivWithinAt (fun s ↦ E_fn (x s) θ)
        (-‖gradient (fun y ↦ E_fn y θ) (x t)‖ ^ 2) (Icc 0 T) t :=
      (hasDerivAt_energy_along_gradientFlow (hDiff (x t)) (hx t ht)).hasDerivWithinAt
    have hzero : -‖gradient (fun y ↦ E_fn y θ) (x t)‖ ^ 2 = 0 :=
      (uniqueDiffOn_Icc hT t ht).eq_deriv (Icc 0 T) hd₁ hd₀
    rwa [neg_eq_zero, sq_eq_zero_iff, norm_eq_zero] at hzero
  · intro hzero
    have hint_eq := energy_sub_eq_neg_integral_norm_gradient_sq hT.le hE hx
    have hint_zero : ∫ t in (0 : ℝ)..T, ‖gradient (fun y ↦ E_fn y θ) (x t)‖ ^ 2 = 0 := by
      have hcongr : (∫ t in (0 : ℝ)..T, ‖gradient (fun y ↦ E_fn y θ) (x t)‖ ^ 2) =
          ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun t ht ↦ ?_
        rw [uIcc_of_le hT.le] at ht
        simp [hzero t ht]
      rw [hcongr, intervalIntegral.integral_zero]
    linarith

end GradientFlow

/-! ### 3. Parameter Optimal Control Cost and Control Hamiltonian -/

section ControlCost

variable {X P : Type*}

/-- Bolza optimal-control objective `J(θ) = Φ(x(T)) + ∫ t in 0..T, r(x(t), θ)` combining terminal
cost `Φ` at horizon `T` with running cost `r`. -/
noncomputable def paramControlCost (Φ : X → ℝ) (r : X × P → ℝ) (T : ℝ) (x : ℝ → X) (θ : P) : ℝ :=
  Φ (x T) + ∫ t in (0 : ℝ)..T, r (x t, θ)

theorem paramControlCost_def (Φ : X → ℝ) (r : X × P → ℝ) (T : ℝ) :
    paramControlCost Φ r T = fun x θ ↦ Φ (x T) + ∫ t in (0 : ℝ)..T, r (x t, θ) :=
  rfl

@[simp, grind =]
theorem paramControlCost_apply (Φ : X → ℝ) (r : X × P → ℝ) (T : ℝ) (x : ℝ → X) (θ : P) :
    paramControlCost Φ r T x θ = Φ (x T) + ∫ t in (0 : ℝ)..T, r (x t, θ) :=
  rfl

/-- At zero time horizon `T = 0`, the Bolza control cost reduces to the initial terminal evaluation
`Φ (x 0)`. -/
theorem paramControlCost_zero_horizon (Φ : X → ℝ) (r : X × P → ℝ) (x : ℝ → X) (θ : P) :
    paramControlCost Φ r 0 x θ = Φ (x 0) := by
  simp

end ControlCost

section HamiltonianBasic

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]

/-- Pontryagin control Hamiltonian `H(x; p; θ) = ⟪p, f(x, θ)⟫_ℝ - r(x, θ)` pairing co-state `p`
against state drift `f(x, θ)` and subtracting running cost `r(x, θ)`. -/
def controlHamiltonian (f : X × P → X) (r : X × P → ℝ) (x p : X) (θ : P) : ℝ :=
  inner ℝ p (f (x, θ)) - r (x, θ)

theorem controlHamiltonian_def (f : X × P → X) (r : X × P → ℝ) :
    controlHamiltonian f r = fun x p θ ↦ inner ℝ p (f (x, θ)) - r (x, θ) :=
  rfl

@[simp, grind =]
theorem controlHamiltonian_apply (f : X × P → X) (r : X × P → ℝ) (x p : X) (θ : P) :
    controlHamiltonian f r x p θ = inner ℝ p (f (x, θ)) - r (x, θ) :=
  rfl

/-- At zero co-state `p = 0`, the control Hamiltonian equals `-r(x, θ)`. -/
theorem controlHamiltonian_zero_costate (f : X × P → X) (r : X × P → ℝ) (x : X) (θ : P) :
    controlHamiltonian f r x 0 θ = -r (x, θ) := by
  simp

end HamiltonianBasic

section HamiltonianCostateState

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Fréchet derivative of `controlHamiltonian` with respect to the co-state `p`, given by the Riesz
functional `toDual ℝ X (f (x, θ))`. -/
theorem hasFDerivAt_controlHamiltonian_costate (f : X × P → X) (r : X × P → ℝ) (x p : X)
    (θ : P) :
    HasFDerivAt (fun q ↦ controlHamiltonian f r x q θ) (toDual ℝ X (f (x, θ))) p := by
  have hlin : HasFDerivAt (fun q ↦ inner ℝ (f (x, θ)) q) (toDual ℝ X (f (x, θ))) p :=
    (toDual ℝ X (f (x, θ))).hasFDerivAt
  have hswap : (fun q ↦ controlHamiltonian f r x q θ) =
      fun q ↦ inner ℝ (f (x, θ)) q - r (x, θ) := by
    ext q
    simp [real_inner_comm]
  rw [hswap]
  simpa using hlin.sub_const (r (x, θ))

/-- Co-state gradient `HasGradientAt` witness for `controlHamiltonian`:
`∇_p H(x; p; θ) = f(x, θ)`. -/
theorem hasGradientAt_controlHamiltonian_costate (f : X × P → X) (r : X × P → ℝ) (x p : X)
    (θ : P) :
    HasGradientAt (fun q ↦ controlHamiltonian f r x q θ) (f (x, θ)) p :=
  hasFDerivAt_controlHamiltonian_costate f r x p θ

/-- Co-state gradient identity `∇_p H(x; p; θ) = f(x, θ)` recovering the forward drift. -/
theorem gradient_controlHamiltonian_costate (f : X × P → X) (r : X × P → ℝ) (x p : X) (θ : P) :
    gradient (fun q ↦ controlHamiltonian f r x q θ) p = f (x, θ) :=
  (hasGradientAt_controlHamiltonian_costate f r x p θ).gradient

/-- Fréchet derivative of `controlHamiltonian` with respect to the state `x`. -/
theorem hasFDerivAt_controlHamiltonian_state {f : X × P → X} {r : X × P → ℝ} {x : X} (p : X)
    {θ : P} (hf : DifferentiableAt ℝ (fun y ↦ f (y, θ)) x)
    (hr : DifferentiableAt ℝ (fun y ↦ r (y, θ)) x) :
    HasFDerivAt (fun y ↦ controlHamiltonian f r y p θ)
      ((toDual ℝ X p).comp (fderiv ℝ (fun y ↦ f (y, θ)) x) - fderiv ℝ (fun y ↦ r (y, θ)) x) x :=
  ((toDual ℝ X p).hasFDerivAt.comp x hf.hasFDerivAt).sub hr.hasFDerivAt

/-- State gradient `HasGradientAt` witness for `controlHamiltonian`:
`∇_x H(x; p; θ) = (D_x f(x, θ))* p - ∇_x r(x, θ)`. -/
theorem hasGradientAt_controlHamiltonian_state {f : X × P → X} {r : X × P → ℝ} {x : X} (p : X)
    {θ : P} (hf : DifferentiableAt ℝ (fun y ↦ f (y, θ)) x)
    (hr : DifferentiableAt ℝ (fun y ↦ r (y, θ)) x) :
    HasGradientAt (fun y ↦ controlHamiltonian f r y p θ)
      ((fderiv ℝ (fun y ↦ f (y, θ)) x).adjoint p - gradient (fun y ↦ r (y, θ)) x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_controlHamiltonian_state p hf hr).congr_fderiv ?_
  ext v
  simp [map_sub, ContinuousLinearMap.adjoint_inner_left]

/-- State gradient formula `∇_x H(x; p; θ) = (D_x f(x, θ))* p - ∇_x r(x, θ)`. -/
theorem gradient_controlHamiltonian_state {f : X × P → X} {r : X × P → ℝ} {x : X} (p : X)
    {θ : P} (hf : DifferentiableAt ℝ (fun y ↦ f (y, θ)) x)
    (hr : DifferentiableAt ℝ (fun y ↦ r (y, θ)) x) :
    gradient (fun y ↦ controlHamiltonian f r y p θ) x =
      (fderiv ℝ (fun y ↦ f (y, θ)) x).adjoint p - gradient (fun y ↦ r (y, θ)) x :=
  (hasGradientAt_controlHamiltonian_state p hf hr).gradient

end HamiltonianCostateState

section HamiltonianParamFDeriv

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Fréchet derivative of `controlHamiltonian` with respect to the control parameter `θ`. -/
theorem hasFDerivAt_controlHamiltonian_param {f : X × P → X} {r : X × P → ℝ} {x : X} (p : X)
    {θ : P} (hf : DifferentiableAt ℝ (fun η ↦ f (x, η)) θ)
    (hr : DifferentiableAt ℝ (fun η ↦ r (x, η)) θ) :
    HasFDerivAt (fun η ↦ controlHamiltonian f r x p η)
      ((toDual ℝ X p).comp (fderiv ℝ (fun η ↦ f (x, η)) θ) - fderiv ℝ (fun η ↦ r (x, η)) θ) θ :=
  ((toDual ℝ X p).hasFDerivAt.comp θ hf.hasFDerivAt).sub hr.hasFDerivAt

end HamiltonianParamFDeriv

section HamiltonianParam

variable {X P : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup P] [InnerProductSpace ℝ P] [CompleteSpace P]

/-- Parameter gradient `HasGradientAt` witness for `controlHamiltonian`:
`∇_θ H(x; p; θ) = (D_θ f(x, θ))* p - ∇_θ r(x, θ)`. -/
theorem hasGradientAt_controlHamiltonian_param {f : X × P → X} {r : X × P → ℝ} {x : X} (p : X)
    {θ : P} (hf : DifferentiableAt ℝ (fun η ↦ f (x, η)) θ)
    (hr : DifferentiableAt ℝ (fun η ↦ r (x, η)) θ) :
    HasGradientAt (fun η ↦ controlHamiltonian f r x p η)
      ((fderiv ℝ (fun η ↦ f (x, η)) θ).adjoint p - gradient (fun η ↦ r (x, η)) θ) θ := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (hasFDerivAt_controlHamiltonian_param p hf hr).congr_fderiv ?_
  ext u
  simp [map_sub, ContinuousLinearMap.adjoint_inner_left]

/-- Exact parameter gradient formula `∇_θ H(x; p; θ) = (D_θ f(x, θ))* p - ∇_θ r(x, θ)` on complete
real Hilbert spaces `X` and `P`. -/
theorem gradient_controlHamiltonian_param {f : X × P → X} {r : X × P → ℝ} {x : X} (p : X)
    {θ : P} (hf : DifferentiableAt ℝ (fun η ↦ f (x, η)) θ)
    (hr : DifferentiableAt ℝ (fun η ↦ r (x, η)) θ) :
    gradient (fun η ↦ controlHamiltonian f r x p η) θ =
      (fderiv ℝ (fun η ↦ f (x, η)) θ).adjoint p - gradient (fun η ↦ r (x, η)) θ :=
  (hasGradientAt_controlHamiltonian_param p hf hr).gradient

/-- When the running cost depends only on the state (`r(x, θ) = r₀(x)`), the parameter gradient of
the Hamiltonian simplifies to `(D_θ f(x, θ))* p`. -/
theorem gradient_controlHamiltonian_param_stateOnly {f : X × P → X} (r₀ : X → ℝ) {x : X} (p : X)
    {θ : P} (hf : DifferentiableAt ℝ (fun η ↦ f (x, η)) θ) :
    gradient (fun η ↦ controlHamiltonian f (fun q : X × P ↦ r₀ q.1) x p η) θ =
      (fderiv ℝ (fun η ↦ f (x, η)) θ).adjoint p := by
  rw [gradient_controlHamiltonian_param p hf (differentiableAt_const (r₀ x))]
  have hconst : gradient (fun _ : P ↦ r₀ x) θ = 0 := (hasGradientAt_const θ (r₀ x)).gradient
  exact sub_eq_self.mpr hconst

/-- For differentiable parameter maps `η ↦ f(x, η)` and `η ↦ r(x, η)`, the parameter gradient of
`controlHamiltonian` equals `(D_θ f(x, θ))* p` if and only if `∇_θ r(x, θ) = 0`. -/
theorem gradient_controlHamiltonian_param_eq_adjoint_iff {f : X × P → X} {r : X × P → ℝ} {x : X}
    (p : X) {θ : P} (hf : DifferentiableAt ℝ (fun η ↦ f (x, η)) θ)
    (hr : DifferentiableAt ℝ (fun η ↦ r (x, η)) θ) :
    gradient (fun η ↦ controlHamiltonian f r x p η) θ =
      (fderiv ℝ (fun η ↦ f (x, η)) θ).adjoint p ↔ gradient (fun η ↦ r (x, η)) θ = 0 := by
  rw [gradient_controlHamiltonian_param p hf hr, sub_eq_self]

/-- Concrete witness on `EuclideanSpace ℝ (Fin 1)` showing that for a smooth variational energy
gradient-flow drift `f = gradientFlowField (variationalEnergy (quadraticFidelity A) R b lam)` and
quadratic parameter running regularizer `r(x, θ) = (1 / 2) ‖θ‖ ^ 2`, at any `θ ≠ 0` the Hamiltonian
parameter gradient `∇_θ H(x; p; θ)` is strictly distinct from `(D_θ f(x, θ))* p`. -/
theorem erratum_hamiltonian_param_gradient_counterexample :
    ∃ (A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1))
      (R : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ)
      (b : EuclideanSpace ℝ (Fin 1)) (lam : ℝ)
      (x p θ : EuclideanSpace ℝ (Fin 1)),
      0 < lam ∧ (∀ y η, 0 ≤ R y η) ∧
      ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ R q.1 q.2) ∧
      θ ≠ 0 ∧
      let f := gradientFlowField (variationalEnergy (quadraticFidelity A) R b lam)
      let r : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) → ℝ :=
        fun q ↦ (1 / 2 : ℝ) * ‖q.2‖ ^ 2
      ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ r ∧
      gradient (fun η ↦ controlHamiltonian f r x p η) θ ≠
        (fderiv ℝ (fun η ↦ f (x, η)) θ).adjoint p := by
  let A : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 1))
  let R : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y η ↦ (1 / 2 : ℝ) * ‖y - η‖ ^ 2
  let b : EuclideanSpace ℝ (Fin 1) := 0
  let lam : ℝ := 1
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have he₀ : e₀ ≠ 0 := by
    intro h
    have h1 : (e₀ : Fin 1 → ℝ) 0 = 1 := by simp [e₀]
    have h0 : (e₀ : Fin 1 → ℝ) 0 = 0 := by simp [h]
    linarith
  have hR_smooth :
      ContDiff ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ R q.1 q.2) :=
    contDiff_const.mul ((contDiff_fst.sub contDiff_snd).norm_sq ℝ)
  refine ⟨A, R, b, lam, e₀, e₀, e₀, zero_lt_one, fun y η ↦ by positivity, hR_smooth, he₀, ?_⟩
  dsimp only
  have hE_smooth : ContDiff ℝ (∞ + 1)
      (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦
        variationalEnergy (quadraticFidelity A) R b lam q.1 q.2) := by
    change ContDiff ℝ ∞ _
    exact contDiff_variationalEnergy (contDiff_quadraticFidelity A b) hR_smooth
  have hf_smooth :
      ContDiff ℝ ∞ (gradientFlowField (variationalEnergy (quadraticFidelity A) R b lam)) :=
    contDiff_gradientFlowField hE_smooth
  have hr_smooth : ContDiff ℝ ∞
      (fun q : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖q.2‖ ^ 2) :=
    contDiff_const.mul (contDiff_snd.norm_sq ℝ)
  refine ⟨hf_smooth, hr_smooth, ?_⟩
  have hf_diff : DifferentiableAt ℝ
      (fun η ↦ gradientFlowField (variationalEnergy (quadraticFidelity A) R b lam) (e₀, η)) e₀ :=
    ((hf_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by decide)) e₀
  have hr_hasGrad : HasGradientAt
      (fun η : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) * ‖η‖ ^ 2) e₀ e₀ := by
    have hg := hasGradientAt_quadraticFidelity A 0 e₀
    simpa only [quadraticFidelity_apply, A, ContinuousLinearMap.id_apply, sub_zero,
      ContinuousLinearMap.adjoint_id] using hg
  rw [ne_eq, gradient_controlHamiltonian_param_eq_adjoint_iff e₀ hf_diff
    hr_hasGrad.differentiableAt, hr_hasGrad.gradient]
  exact he₀

end HamiltonianParam

end Papers.arxiv_2409_00498
