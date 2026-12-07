module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shahriar Akbar Sakib, Shaowu Pan,
"Learning Noise-Robust Stable Koopman Operator for Control with Hankel DMD",
arXiv:2408.06607v6, https://arxiv.org/abs/2408.06607v6.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Dynamics.Semigroup.Koopman
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.StateRollout

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Controlled Koopman Operator, Polyflow Lifting, Rollout Loss, and Koopman-MPC

Formalization of Sections II.A–F and II.H of Sakib and Pan,
*Learning Noise-Robust Stable Koopman Operator for Control with Hankel DMD* (`arXiv:2408.06607`):

1. **Controlled Koopman operator on extended state-input space** (Section II.A,
   `\label{eq:nonlinear_system}`, `\label{eq:extended_dynamics}`):
   extended state `(x, u) : (Fin n → ℝ) × (ℕ → Fin m → ℝ)`, left-shift operator `leftShift`,
   extended dynamics `extendedDynamics`, and the Koopman composition operator
   `controlledKoopmanOp` reusing `Dynamics.Semigroup.discreteKoopmanOp`, together with its
   linearity, multiplicative algebra-homomorphism property, and exact trajectory-iteration law.
2. **Lifted linear predictor and bilinear realization** (Section II.B,
   `\label{eq:lifted-linear-predictor}`, `\label{eq:bilinear_definition}`):
   the lifted linear state trajectory `liftedLinearState` (reusing `Matrix.controlTrajectory`),
   predicted output `liftedLinearOutput`, exact variation-of-constants expansion, and the bilinear
   realization `bilinearState` / `bilinearOutput`.
3. **Polyflow basis functions and Krylov-shift invariance** (Section II.D, `\label{eq:polyflow}`,
   `\label{eq:linear_embedding}`, `\label{eq:unknown_recursive}`):
   known-dynamics Polyflow map `polyflowLift` and unknown-dynamics recursive map
   `recursivePolyflowLift` on `Fin N × Fin n → ℝ`, state-recovery readout projection
   `polyflowReadout` (`C *ᵥ T_N(x) = x` when `0 < N`), block-shift identity for autonomous
   zero-input dynamics, exact finite-dimensional Koopman invariance when the `N`-th iterate lies
   in the linear span of the first `N` iterates, and exact trajectory matching for linear systems.
4. **One-step EDMD loss and multi-step rollout loss** (Sections II.C and II.E,
   `\label{eq:one-step loss}`, `\label{eq:optimization_with_roll-out}`):
   `oneStepEdmdLoss` and `rolloutLoss` with exact nonnegativity, exact reduction of `R = 1`
   rollout loss to one-step EDMD loss, zero-loss characterization on exact lifted linear
   predictors, and monotonicity in rollout horizon `R` (curriculum rollout schedule, Section II.F).
5. **Koopman Model Predictive Control (KMPC) objective and convexity** (Section II.H,
   `\label{eq:mpc_cost}`):
   `kmpcCost`, `kmpcFeasibleSet`, convexity of the feasible control set, convexity and
   nonnegativity of `kmpcCost` when `Q_N`, `Q`, `R` are positive semidefinite, and strict convexity
   when `R` is positive definite.

## Main declarations

- `Papers.arxiv_2408_06607.leftShift`, `Papers.arxiv_2408_06607.extendedDynamics`,
  `controlledKoopmanOp`, `controlledKoopmanOp_iterate`,
  `controlledKoopmanOp_add`, `controlledKoopmanOp_smul`,
  `Papers.arxiv_2408_06607.controlledKoopmanOp_mul`.
- `Papers.arxiv_2408_06607.liftedLinearState`, `Papers.arxiv_2408_06607.liftedLinearOutput`,
  `liftedLinearState_eq_pow_add_sum`, `bilinearState`,
  `Papers.arxiv_2408_06607.bilinearOutput`.
- `Papers.arxiv_2408_06607.polyflowLift`, `Papers.arxiv_2408_06607.recursivePolyflowLift`,
  `polyflowReadout`, `polyflowReadout_mulVec_polyflowLift`,
  `Papers.arxiv_2408_06607.polyflowLift_zeroInput_shift`,
  `Papers.arxiv_2408_06607.polyflowLift_exact_linear_embedding`,
  `Papers.arxiv_2408_06607.polyflowLift_linear_dynamics`.
- `Papers.arxiv_2408_06607.oneStepEdmdLoss`, `Papers.arxiv_2408_06607.rolloutLoss`,
  `rolloutLoss_nonneg`, `rolloutLoss_one_eq_oneStepEdmdLoss`,
  `rolloutLoss_eq_zero_of_exact_lifted`, `rolloutLoss_mono`.
- `Papers.arxiv_2408_06607.kmpcCost`, `Papers.arxiv_2408_06607.kmpcFeasibleSet`,
  `Papers.arxiv_2408_06607.convex_kmpcFeasibleSet`, `Papers.arxiv_2408_06607.kmpcCost_nonneg`,
  `Papers.arxiv_2408_06607.convexOn_kmpcCost`, `Papers.arxiv_2408_06607.strictConvexOn_kmpcCost`.

## Source correspondence

Formalizes `root.tex`:
- Section II.A (`\label{eq:nonlinear_system}`, `\label{eq:extended_dynamics}`, lines 143–180):
  `leftShift`, `extendedDynamics`, `controlledKoopmanOp`, `controlledKoopmanOp_iterate`.
- Section II.B (`\label{eq:lifted-linear-predictor}`, `\label{eq:bilinear_definition}`,
  lines 184–233): `liftedLinearState`, `liftedLinearOutput`,
  `liftedLinearState_eq_pow_add_sum`, `bilinearState`, `bilinearOutput`.
- Section II.C (`\label{eq:one-step loss}`, lines 238–251): `oneStepEdmdLoss`.
- Section II.D (`\label{eq:polyflow}`, `\label{eq:linear_embedding}`,
  `\label{eq:unknown_recursive}`, lines 253–317): `polyflowLift`, `recursivePolyflowLift`,
  `polyflowReadout`, `polyflowReadout_mulVec_polyflowLift`, `polyflowLift_zeroInput_shift`,
  `polyflowLift_exact_linear_embedding`, `polyflowLift_linear_dynamics`.
- Section II.E–F (`\label{eq:optimization_with_roll-out}`, lines 320–349): `rolloutLoss`,
  `rolloutLoss_nonneg`, `rolloutLoss_one_eq_oneStepEdmdLoss`,
  `rolloutLoss_eq_zero_of_exact_lifted`, `rolloutLoss_mono`.
- Section II.H (`\label{eq:mpc_cost}`, lines 373–388): `kmpcCost`, `kmpcFeasibleSet`,
  `convex_kmpcFeasibleSet`, `kmpcCost_nonneg`, `convexOn_kmpcCost`, `strictConvexOn_kmpcCost`.
-/

@[expose] public section

open Matrix PaperLib Dynamics Dynamics.Semigroup
open scoped Matrix

namespace Papers.arxiv_2408_06607

/-! ### 1. Controlled Koopman Operator on Extended State-Input Space -/

section ControlledKoopman

variable {X U : Type*}

/-- Left-shift operator $(\mathcal{S}\mathbf{u})(i) = \mathbf{u}(i + 1)$ on control sequences
$\mathbf{u} : \mathbb{N} \to U$. -/
def leftShift (u : ℕ → U) : ℕ → U :=
  fun i ↦ u (i + 1)

/-- Definitional unfolding of `Papers.arxiv_2408_06607.leftShift`. -/
lemma leftShift_def (u : ℕ → U) : leftShift u = fun i ↦ u (i + 1) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2408_06607.leftShift`. -/
@[simp, grind =]
lemma leftShift_apply (u : ℕ → U) (i : ℕ) : leftShift u i = u (i + 1) := rfl

/-- Iterating `leftShift` `k` times shifts the sequence index by `k`. -/
theorem leftShift_iterate (u : ℕ → U) (k i : ℕ) :
    (leftShift (U := U))^[k] u i = u (i + k) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply, ih, leftShift_apply]
    exact congrArg u (by omega)

/-- Extended discrete-time dynamics
$F(x, \mathbf{u}) = (f(x, \mathbf{u}(0)), \mathcal{S}\mathbf{u})$ on the extended state-input
space $X \times U^{\mathbb{N}}$. -/
def extendedDynamics (f : X → U → X) (χ : X × (ℕ → U)) : X × (ℕ → U) :=
  (f χ.1 (χ.2 0), leftShift χ.2)

/-- Definitional unfolding of `Papers.arxiv_2408_06607.extendedDynamics`. -/
lemma extendedDynamics_def (f : X → U → X) :
    extendedDynamics f = fun χ ↦ (f χ.1 (χ.2 0), leftShift χ.2) := rfl

/-- Pointwise evaluation of `Papers.arxiv_2408_06607.extendedDynamics`. -/
@[simp, grind =]
lemma extendedDynamics_apply (f : X → U → X) (x : X) (u : ℕ → U) :
    extendedDynamics f (x, u) = (f x (u 0), leftShift u) := rfl

/-- Iterating the extended dynamics `k` times produces the `k`-step state rollout paired with the
`k`-times left-shifted control sequence. -/
theorem extendedDynamics_iterate (f : X → U → X) (k : ℕ) (x : X) (u : ℕ → U) :
    (extendedDynamics f)^[k] (x, u) =
      (Dynamics.stateRollout (fun _ ↦ f) x u k, (leftShift (U := U))^[k] u) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, extendedDynamics_apply, Dynamics.stateRollout_succ,
      leftShift_iterate, zero_add, Function.iterate_succ_apply']

/-- Koopman composition operator $(\mathcal{K}\psi)(\chi) = \psi(F(\chi))$ for a controlled
discrete-time system $x^+ = f(x, u)$, reusing `Dynamics.Semigroup.discreteKoopmanOp`. -/
def controlledKoopmanOp (f : X → U → X) {F : Type*} (ψ : X × (ℕ → U) → F) :
    X × (ℕ → U) → F :=
  discreteKoopmanOp (extendedDynamics f) ψ

/-- Definitional unfolding of `Papers.arxiv_2408_06607.controlledKoopmanOp`. -/
lemma controlledKoopmanOp_def (f : X → U → X) {F : Type*} (ψ : X × (ℕ → U) → F) :
    controlledKoopmanOp f ψ = discreteKoopmanOp (extendedDynamics f) ψ := rfl

/-- Pointwise evaluation of `Papers.arxiv_2408_06607.controlledKoopmanOp`. -/
@[simp, grind =]
lemma controlledKoopmanOp_apply (f : X → U → X) {F : Type*} (ψ : X × (ℕ → U) → F)
    (x : X) (u : ℕ → U) :
    controlledKoopmanOp f ψ (x, u) = ψ (f x (u 0), leftShift u) := rfl

/-- `k`-step evolution under `controlledKoopmanOp` evaluates the observable at the `k`-step
nonlinear state rollout and `k`-shifted control sequence. -/
theorem controlledKoopmanOp_iterate (f : X → U → X) {F : Type*} (k : ℕ)
    (ψ : X × (ℕ → U) → F) (x : X) (u : ℕ → U) :
    (controlledKoopmanOp f)^[k] ψ (x, u) =
      ψ (Dynamics.stateRollout (fun _ ↦ f) x u k, fun i ↦ u (i + k)) := by
  have hiter : (controlledKoopmanOp f)^[k] ψ =
      discreteKoopmanOp ((extendedDynamics f)^[k]) ψ :=
    discreteKoopmanOp_iterate (extendedDynamics f) k ψ
  rw [hiter, discreteKoopmanOp_apply, extendedDynamics_iterate]
  congr 2
  funext i
  exact leftShift_iterate u k i

/-- Additivity of `controlledKoopmanOp` on additive observables. -/
lemma controlledKoopmanOp_add (f : X → U → X) {F : Type*} [Add F]
    (ψ₁ ψ₂ : X × (ℕ → U) → F) :
    controlledKoopmanOp f (ψ₁ + ψ₂) =
      controlledKoopmanOp f ψ₁ + controlledKoopmanOp f ψ₂ := rfl

/-- Scalar homogeneity of `controlledKoopmanOp`. -/
lemma controlledKoopmanOp_smul (f : X → U → X) {R F : Type*} [SMul R F]
    (c : R) (ψ : X × (ℕ → U) → F) :
    controlledKoopmanOp f (c • ψ) = c • controlledKoopmanOp f ψ := rfl

/-- Multiplicativity of `controlledKoopmanOp` on ring-valued observables. -/
lemma controlledKoopmanOp_mul (f : X → U → X) {F : Type*} [Mul F]
    (ψ₁ ψ₂ : X × (ℕ → U) → F) :
    controlledKoopmanOp f (ψ₁ * ψ₂) =
      controlledKoopmanOp f ψ₁ * controlledKoopmanOp f ψ₂ := rfl

end ControlledKoopman

/-! ### 2. Lifted Linear Predictor and Bilinear Realization -/

section LiftedLinearAndBilinear

variable {R : Type*} [CommRing R]
variable {n m p : Type*} [Fintype m] [Fintype p]

/-- Lifted state trajectory $z_k$ of the lifted linear predictor $(A, B, C)$ starting at
$z_0 = \Phi(x_0)$ with recurrence $z_{k+1} = A z_k + B u_k$, defined directly via
`Matrix.controlTrajectory`. -/
def liftedLinearState (A : Matrix p p R) (B : Matrix p m R) (Φ : (n → R) → (p → R))
    (x₀ : n → R) (u : ℕ → m → R) : ℕ → p → R :=
  Matrix.controlTrajectory A B (Φ x₀) u

/-- Definitional unfolding of `Papers.arxiv_2408_06607.liftedLinearState`. -/
lemma liftedLinearState_def (A : Matrix p p R) (B : Matrix p m R) (Φ : (n → R) → (p → R))
    (x₀ : n → R) (u : ℕ → m → R) :
    liftedLinearState A B Φ x₀ u = Matrix.controlTrajectory A B (Φ x₀) u := rfl

/-- At step `0`, the lifted state equals `Φ x₀`. -/
@[simp, grind =]
lemma liftedLinearState_zero (A : Matrix p p R) (B : Matrix p m R) (Φ : (n → R) → (p → R))
    (x₀ : n → R) (u : ℕ → m → R) :
    liftedLinearState A B Φ x₀ u 0 = Φ x₀ := rfl

/-- One-step recurrence for the lifted linear predictor: `z_{k+1} = A z_k + B u_k`. -/
@[simp, grind =]
lemma liftedLinearState_succ (A : Matrix p p R) (B : Matrix p m R) (Φ : (n → R) → (p → R))
    (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    liftedLinearState A B Φ x₀ u (k + 1) =
      A *ᵥ liftedLinearState A B Φ x₀ u k + B *ᵥ u k := rfl

/-- Variation-of-constants expansion of the lifted linear state:
$z_r = A^r \Phi(x_0) + \sum_{k=0}^{r-1} A^{r-1-k} B u_k$. -/
theorem liftedLinearState_eq_pow_add_sum [DecidableEq p] (A : Matrix p p R) (B : Matrix p m R)
    (Φ : (n → R) → (p → R)) (x₀ : n → R) (u : ℕ → m → R) (r : ℕ) :
    liftedLinearState A B Φ x₀ u r =
      (A ^ r) *ᵥ Φ x₀ + ∑ k ∈ Finset.range r, (A ^ (r - 1 - k)) *ᵥ (B *ᵥ u k) := by
  simpa [liftedLinearState] using Matrix.controlTrajectory_eq_pow_add_sum A B (Φ x₀) u r

/-- Predicted state $\hat{x}_k = C z_k$ of the lifted linear predictor $(A, B, C)$. -/
def liftedLinearOutput (A : Matrix p p R) (B : Matrix p m R) (C : Matrix n p R)
    (Φ : (n → R) → (p → R)) (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) : n → R :=
  C *ᵥ liftedLinearState A B Φ x₀ u k

/-- Definitional unfolding of `Papers.arxiv_2408_06607.liftedLinearOutput`. -/
lemma liftedLinearOutput_def (A : Matrix p p R) (B : Matrix p m R) (C : Matrix n p R)
    (Φ : (n → R) → (p → R)) (x₀ : n → R) (u : ℕ → m → R) :
    liftedLinearOutput A B C Φ x₀ u = fun k ↦ C *ᵥ liftedLinearState A B Φ x₀ u k := rfl

/-- Pointwise evaluation of `Papers.arxiv_2408_06607.liftedLinearOutput`. -/
@[simp, grind =]
lemma liftedLinearOutput_apply (A : Matrix p p R) (B : Matrix p m R) (C : Matrix n p R)
    (Φ : (n → R) → (p → R)) (x₀ : n → R) (u : ℕ → m → R) (k : ℕ) :
    liftedLinearOutput A B C Φ x₀ u k = C *ᵥ liftedLinearState A B Φ x₀ u k := rfl

/-- State trajectory of the bilinear realization
$z_{k+1} = A z_k + \sum_{i} u_k^{(i)} B_i z_k$ from Section II.B (`eq:bilinear_definition`). -/
def bilinearState (A : Matrix p p R) (B : m → Matrix p p R) (z₀ : p → R)
    (u : ℕ → m → R) : ℕ → p → R
  | 0 => z₀
  | k + 1 => A *ᵥ bilinearState A B z₀ u k +
      ∑ i : m, u k i • (B i *ᵥ bilinearState A B z₀ u k)

/-- At step `0`, `bilinearState` equals `z₀`. -/
@[simp, grind =]
lemma bilinearState_zero (A : Matrix p p R) (B : m → Matrix p p R) (z₀ : p → R)
    (u : ℕ → m → R) :
    bilinearState A B z₀ u 0 = z₀ := rfl

/-- One-step recurrence for `bilinearState`. -/
@[simp, grind =]
lemma bilinearState_succ (A : Matrix p p R) (B : m → Matrix p p R) (z₀ : p → R)
    (u : ℕ → m → R) (k : ℕ) :
    bilinearState A B z₀ u (k + 1) =
      A *ᵥ bilinearState A B z₀ u k + ∑ i : m, u k i • (B i *ᵥ bilinearState A B z₀ u k) := rfl

/-- Under zero control input, the bilinear realization coincides with the autonomous linear
evolution `z_{k+1} = A z_k`. -/
theorem bilinearState_zero_control [DecidableEq p] (A : Matrix p p R) (B : m → Matrix p p R)
    (z₀ : p → R) (k : ℕ) :
    bilinearState A B z₀ 0 k = (A ^ k) *ᵥ z₀ := by
  induction k with
  | zero => simp
  | succ k ih =>
    simp [bilinearState_succ, ih, pow_succ', Matrix.mulVec_mulVec]

/-- Output trajectory $x_k = C z_k$ of the bilinear realization. -/
def bilinearOutput (A : Matrix p p R) (B : m → Matrix p p R) (C : Matrix n p R)
    (z₀ : p → R) (u : ℕ → m → R) (k : ℕ) : n → R :=
  C *ᵥ bilinearState A B z₀ u k

/-- Pointwise evaluation of `Papers.arxiv_2408_06607.bilinearOutput`. -/
@[simp, grind =]
lemma bilinearOutput_apply (A : Matrix p p R) (B : m → Matrix p p R) (C : Matrix n p R)
    (z₀ : p → R) (u : ℕ → m → R) (k : ℕ) :
    bilinearOutput A B C z₀ u k = C *ᵥ bilinearState A B z₀ u k := rfl

end LiftedLinearAndBilinear

/-! ### 3. Polyflow Basis Functions and Krylov-Shift Structure -/

section Polyflow

variable {n m : ℕ}

/-- Recursive Polyflow basis function of order `N` generated by an autonomous map
$g : \mathbb{R}^n \to \mathbb{R}^n$ (`eq:unknown_recursive`):
block `i : Fin N` holds the `i`-th iterate $g^{(i)}(x)$, giving lifted dimension $N \times n$. -/
def recursivePolyflowLift (g : (Fin n → ℝ) → (Fin n → ℝ)) (N : ℕ) (x : Fin n → ℝ) :
    Fin N × Fin n → ℝ :=
  fun ⟨i, j⟩ ↦ g^[i.1] x j

/-- Definitional unfolding of `Papers.arxiv_2408_06607.recursivePolyflowLift`. -/
lemma recursivePolyflowLift_def (g : (Fin n → ℝ) → (Fin n → ℝ)) (N : ℕ) :
    recursivePolyflowLift g N = fun x p ↦ g^[p.1.1] x p.2 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2408_06607.recursivePolyflowLift`. -/
@[simp, grind =]
lemma recursivePolyflowLift_apply (g : (Fin n → ℝ) → (Fin n → ℝ)) (N : ℕ)
    (x : Fin n → ℝ) (i : Fin N) (j : Fin n) :
    recursivePolyflowLift g N x (i, j) = g^[i.1] x j := rfl

/-- Known-dynamics Polyflow basis function $T_N(x)$ of order `N` (`eq:polyflow`), obtained by
recursively applying the zero-input transition $x \mapsto f(x, 0)$. -/
def polyflowLift (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (N : ℕ) (x : Fin n → ℝ) :
    Fin N × Fin n → ℝ :=
  recursivePolyflowLift (fun y ↦ f y 0) N x

/-- Definitional unfolding of `Papers.arxiv_2408_06607.polyflowLift`. -/
lemma polyflowLift_def (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (N : ℕ) :
    polyflowLift f N = recursivePolyflowLift (fun y ↦ f y 0) N := rfl

/-- Entrywise evaluation of `Papers.arxiv_2408_06607.polyflowLift`. -/
@[simp, grind =]
lemma polyflowLift_apply (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (N : ℕ)
    (x : Fin n → ℝ) (i : Fin N) (j : Fin n) :
    polyflowLift f N x (i, j) = (fun y ↦ f y 0)^[i.1] x j := rfl

/-- Canonical readout matrix $C \in \mathbb{R}^{n \times (N \times n)}$ selecting block `0`
(the original state $x$) from the Polyflow lifted vector $T_N(x)$. -/
def polyflowReadout (n N : ℕ) : Matrix (Fin n) (Fin N × Fin n) ℝ :=
  Matrix.of fun j ⟨i, j'⟩ ↦ if i.1 = 0 ∧ j = j' then 1 else 0

/-- Definitional unfolding of `Papers.arxiv_2408_06607.polyflowReadout`. -/
lemma polyflowReadout_def (n N : ℕ) :
    polyflowReadout n N = Matrix.of fun j ⟨i, j'⟩ ↦ if i.1 = 0 ∧ j = j' then 1 else 0 := rfl

/-- Entrywise evaluation of `Papers.arxiv_2408_06607.polyflowReadout`. -/
@[simp, grind =]
lemma polyflowReadout_apply (n N : ℕ) (j : Fin n) (i : Fin N) (j' : Fin n) :
    polyflowReadout n N j (i, j') = if i.1 = 0 ∧ j = j' then 1 else 0 := rfl

/-- Exact state recovery: for any positive Polyflow order `0 < N`, multiplying `polyflowReadout`
into `recursivePolyflowLift g N x` recovers `x`. -/
theorem polyflowReadout_mulVec_recursivePolyflowLift {N : ℕ} (hN : 0 < N)
    (g : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    polyflowReadout n N *ᵥ recursivePolyflowLift g N x = x := by
  ext j
  change ∑ p : Fin N × Fin n,
      polyflowReadout n N j p * recursivePolyflowLift g N x p = x j
  rw [Fintype.sum_prod_type]
  simp only [polyflowReadout_apply, recursivePolyflowLift_apply]
  have hinner (i : Fin N) :
      ∑ j' : Fin n, (if i.1 = 0 ∧ j = j' then (1 : ℝ) else 0) * g^[i.1] x j' =
        if i = ⟨0, hN⟩ then g^[0] x j else 0 := by
    by_cases hi : i = ⟨0, hN⟩
    · subst hi
      simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    · have hi0 : i.1 ≠ 0 := fun hval ↦ hi (Fin.ext hval)
      simp [hi, hi0]
  have hsum : ∑ i : Fin N, ∑ j' : Fin n,
      (if i.1 = 0 ∧ j = j' then (1 : ℝ) else 0) * g^[i.1] x j' =
      ∑ i : Fin N, (if i = ⟨0, hN⟩ then g^[0] x j else 0) :=
    Finset.sum_congr rfl fun i _ ↦ hinner i
  rw [hsum]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rfl

/-- Exact state recovery for known-dynamics `polyflowLift` whenever `0 < N`. -/
theorem polyflowReadout_mulVec_polyflowLift {N : ℕ} (hN : 0 < N)
    (f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    polyflowReadout n N *ᵥ polyflowLift f N x = x :=
  polyflowReadout_mulVec_recursivePolyflowLift hN (fun y ↦ f y 0) x

/-- **Krylov / Hankel block-shift identity**: under one zero-input step $x \mapsto g(x)$, block
`i` of `recursivePolyflowLift g N (g x)` equals block `i + 1` of `recursivePolyflowLift g N x`
for every `i` with `i + 1 < N`. -/
theorem polyflowLift_zeroInput_shift (g : (Fin n → ℝ) → (Fin n → ℝ)) {N : ℕ}
    (x : Fin n → ℝ) (i : Fin N) (hi : i.1 + 1 < N) (j : Fin n) :
    recursivePolyflowLift g N (g x) (i, j) =
      recursivePolyflowLift g N x (⟨i.1 + 1, hi⟩, j) := by
  simp only [recursivePolyflowLift_apply]
  exact congrFun (Function.iterate_succ_apply g i.1 x).symm j

/-- **Exact finite-dimensional Koopman closure of Polyflow**: if the `N`-th iterate $g^{(N)}(x)$
lies in the linear span of the preceding blocks with matrix coefficients $M_0, \dots, M_{N-1}$,
then the companion block-shift matrix $A$ satisfies $T_N(g(x)) = A \, T_N(x)$ identically on
$\mathbb{R}^n$. -/
theorem polyflowLift_exact_linear_embedding (g : (Fin n → ℝ) → (Fin n → ℝ)) {N : ℕ}
    (M : Fin N → Matrix (Fin n) (Fin n) ℝ)
    (hclosure : ∀ x : Fin n → ℝ, g^[N] x = ∑ k : Fin N, M k *ᵥ (g^[k.1] x)) :
    ∃ A : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ,
      ∀ x : Fin n → ℝ, recursivePolyflowLift g N (g x) = A *ᵥ recursivePolyflowLift g N x := by
  let A : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
    Matrix.of fun ⟨i, j⟩ ⟨k, l⟩ ↦
      if i.1 + 1 < N then
        if k.1 = i.1 + 1 ∧ j = l then 1 else 0
      else
        M k j l
  refine ⟨A, fun x ↦ ?_⟩
  ext ⟨i, j⟩
  change g^[i.1] (g x) j = ∑ p : Fin N × Fin n, A (i, j) p * recursivePolyflowLift g N x p
  rw [Fintype.sum_prod_type]
  simp only [A, Matrix.of_apply, recursivePolyflowLift_apply]
  by_cases hi : i.1 + 1 < N
  · have hinner (k : Fin N) :
        ∑ l : Fin n,
          (if i.1 + 1 < N then (if k.1 = i.1 + 1 ∧ j = l then (1 : ℝ) else 0) else M k j l) *
            g^[k.1] x l =
          if k = ⟨i.1 + 1, hi⟩ then g^[i.1 + 1] x j else 0 := by
      simp only [hi, ↓reduceIte]
      by_cases hk : k = ⟨i.1 + 1, hi⟩
      · subst hk
        simp only [true_and, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
      · have hk' : k.1 ≠ i.1 + 1 := fun hval ↦ hk (Fin.ext hval)
        simp [hk, hk']
    have hsum :
        ∑ k : Fin N, ∑ l : Fin n,
          (if i.1 + 1 < N then (if k.1 = i.1 + 1 ∧ j = l then (1 : ℝ) else 0) else M k j l) *
            g^[k.1] x l =
          g^[i.1 + 1] x j := by
      rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    exact congrFun (Function.iterate_succ_apply g i.1 x).symm j
  · have hinner (k : Fin N) :
        ∑ l : Fin n,
          (if i.1 + 1 < N then (if k.1 = i.1 + 1 ∧ j = l then (1 : ℝ) else 0) else M k j l) *
            g^[k.1] x l =
          (M k *ᵥ g^[k.1] x) j := by
      simp [hi, Matrix.mulVec, dotProduct]
    have hiN : i.1.succ = N := Nat.le_antisymm i.2 (Nat.not_lt.mp hi)
    have hiter : g^[i.1] (g x) j = g^[N] x j := by
      rw [← Function.iterate_succ_apply g i.1 x, hiN]
    rw [Finset.sum_congr rfl fun k _ ↦ hinner k, hiter, hclosure x, Finset.sum_apply]

/-- **Exact Polyflow linear embedding for linear dynamics**: for any linear map $g(x) = L x$, the
Polyflow lift of any order `N` satisfies $T_N(L x) = (I_N \otimes L) T_N(x)$, where the block
diagonal matrix acts by $L$ on every block. -/
theorem polyflowLift_linear_dynamics (L : Matrix (Fin n) (Fin n) ℝ) (N : ℕ) :
    ∃ A : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ,
      ∀ x : Fin n → ℝ,
        recursivePolyflowLift (fun y ↦ L *ᵥ y) N (L *ᵥ x) =
          A *ᵥ recursivePolyflowLift (fun y ↦ L *ᵥ y) N x := by
  let A : Matrix (Fin N × Fin n) (Fin N × Fin n) ℝ :=
    Matrix.of fun ⟨i, j⟩ ⟨k, l⟩ ↦ if i = k then L j l else 0
  refine ⟨A, fun x ↦ ?_⟩
  ext ⟨i, j⟩
  have hcomm (k : ℕ) (y : Fin n → ℝ) :
      (fun z ↦ L *ᵥ z)^[k] (L *ᵥ y) = L *ᵥ ((fun z ↦ L *ᵥ z)^[k] y) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
  change (fun y ↦ L *ᵥ y)^[i.1] (L *ᵥ x) j =
    ∑ p : Fin N × Fin n, A (i, j) p * recursivePolyflowLift (fun y ↦ L *ᵥ y) N x p
  rw [Fintype.sum_prod_type]
  simp only [A, Matrix.of_apply, recursivePolyflowLift_apply]
  have hinner (k : Fin N) :
      ∑ l : Fin n, (if i = k then L j l else 0) * (fun y ↦ L *ᵥ y)^[k.1] x l =
        if k = i then (L *ᵥ (fun y ↦ L *ᵥ y)^[i.1] x) j else 0 := by
    by_cases hk : k = i
    · subst hk; simp [Matrix.mulVec, dotProduct]
    · have hk' : i ≠ k := Ne.symm hk
      simp [hk, hk']
  rw [Finset.sum_congr rfl fun k _ ↦ hinner k]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  exact congrFun (hcomm i.1 x) j

end Polyflow

/-! ### 4. One-Step EDMD Loss and Multi-Step Rollout Loss -/

section Losses

variable {n m p : ℕ}

/-- Squared Euclidean norm $\sum_i (v_i)^2 = \|v\|_2^2$ on `Fin p → ℝ`. -/
def sqEuclidNorm (v : Fin p → ℝ) : ℝ :=
  ∑ i : Fin p, (v i) ^ 2

/-- Definitional unfolding of `Papers.arxiv_2408_06607.sqEuclidNorm`. -/
lemma sqEuclidNorm_def (v : Fin p → ℝ) : sqEuclidNorm v = ∑ i : Fin p, (v i) ^ 2 := rfl

/-- Pointwise nonnegativity of `Papers.arxiv_2408_06607.sqEuclidNorm`. -/
lemma sqEuclidNorm_nonneg (v : Fin p → ℝ) : 0 ≤ sqEuclidNorm v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `sqEuclidNorm v` equals the squared `EuclideanSpace` norm `‖WithLp.toLp 2 v‖ ^ 2`. -/
theorem sqEuclidNorm_eq_euclidean_norm_sq (v : Fin p → ℝ) :
    sqEuclidNorm v = ‖(WithLp.toLp 2 v : EuclideanSpace ℝ (Fin p))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [sqEuclidNorm]

/-- `sqEuclidNorm v = 0` if and only if `v = 0`. -/
theorem sqEuclidNorm_eq_zero_iff (v : Fin p → ℝ) : sqEuclidNorm v = 0 ↔ v = 0 := by
  rw [sqEuclidNorm_eq_euclidean_norm_sq, sq_eq_zero_iff, norm_eq_zero]
  constructor
  · intro h; ext i; exact congrArg (fun w : EuclideanSpace ℝ (Fin p) ↦ w i) h
  · intro h; subst h; rfl

/-- One-step EDMD prediction loss (`eq:one-step loss`):
$\sum_{j=1}^{K} \|\Phi(x_j^+) - A\Phi(x_j) - B u_j\|_2^2$. -/
def oneStepEdmdLoss {K : ℕ} (Φ : (Fin n → ℝ) → (Fin p → ℝ))
    (x xPlus : Fin K → Fin n → ℝ) (u : Fin K → Fin m → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) : ℝ :=
  ∑ j : Fin K, sqEuclidNorm (Φ (xPlus j) - A *ᵥ Φ (x j) - B *ᵥ u j)

/-- Definitional unfolding of `Papers.arxiv_2408_06607.oneStepEdmdLoss`. -/
lemma oneStepEdmdLoss_def {K : ℕ} (Φ : (Fin n → ℝ) → (Fin p → ℝ))
    (x xPlus : Fin K → Fin n → ℝ) (u : Fin K → Fin m → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) :
    oneStepEdmdLoss Φ x xPlus u A B =
      ∑ j : Fin K, sqEuclidNorm (Φ (xPlus j) - A *ᵥ Φ (x j) - B *ᵥ u j) := rfl

/-- Nonnegativity of `Papers.arxiv_2408_06607.oneStepEdmdLoss`. -/
theorem oneStepEdmdLoss_nonneg {K : ℕ} (Φ : (Fin n → ℝ) → (Fin p → ℝ))
    (x xPlus : Fin K → Fin n → ℝ) (u : Fin K → Fin m → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) :
    0 ≤ oneStepEdmdLoss Φ x xPlus u A B :=
  Finset.sum_nonneg fun _ _ ↦ sqEuclidNorm_nonneg _

/-- Multi-step rollout loss (`eq:optimization_with_roll-out`):
$\sum_{j=1}^{M} \sum_{r=1}^{R} \bigl\| \Phi(x_{r,j}) - A^r \Phi(x_{0,j}) - \sum_{k=0}^{r-1}
A^{r-k-1} B u_{k,j} \bigr\|_2^2$. -/
def rolloutLoss {M : ℕ} (R : ℕ) (Φ : (Fin n → ℝ) → (Fin p → ℝ))
    (xTraj : Fin M → ℕ → Fin n → ℝ) (uTraj : Fin M → ℕ → Fin m → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) : ℝ :=
  ∑ j : Fin M, ∑ r ∈ Finset.Icc 1 R,
    sqEuclidNorm (Φ (xTraj j r) - (A ^ r) *ᵥ Φ (xTraj j 0) -
      ∑ k ∈ Finset.range r, (A ^ (r - 1 - k)) *ᵥ (B *ᵥ uTraj j k))

/-- Definitional unfolding of `Papers.arxiv_2408_06607.rolloutLoss`. -/
lemma rolloutLoss_def {M : ℕ} (R : ℕ) (Φ : (Fin n → ℝ) → (Fin p → ℝ))
    (xTraj : Fin M → ℕ → Fin n → ℝ) (uTraj : Fin M → ℕ → Fin m → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) :
    rolloutLoss R Φ xTraj uTraj A B =
      ∑ j : Fin M, ∑ r ∈ Finset.Icc 1 R,
        sqEuclidNorm (Φ (xTraj j r) - (A ^ r) *ᵥ Φ (xTraj j 0) -
          ∑ k ∈ Finset.range r, (A ^ (r - 1 - k)) *ᵥ (B *ᵥ uTraj j k)) := rfl

/-- Nonnegativity of `Papers.arxiv_2408_06607.rolloutLoss`. -/
theorem rolloutLoss_nonneg {M : ℕ} (R : ℕ) (Φ : (Fin n → ℝ) → (Fin p → ℝ))
    (xTraj : Fin M → ℕ → Fin n → ℝ) (uTraj : Fin M → ℕ → Fin m → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) :
    0 ≤ rolloutLoss R Φ xTraj uTraj A B :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sqEuclidNorm_nonneg _

/-- Rewriting the rollout loss directly in terms of `liftedLinearState`:
the inner residual at step `r` is `Φ (xTraj j r) - liftedLinearState A B Φ (xTraj j 0)
(uTraj j) r`. -/
theorem rolloutLoss_eq_sum_liftedLinearState {M : ℕ} (R : ℕ)
    (Φ : (Fin n → ℝ) → (Fin p → ℝ))
    (xTraj : Fin M → ℕ → Fin n → ℝ) (uTraj : Fin M → ℕ → Fin m → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) :
    rolloutLoss R Φ xTraj uTraj A B =
      ∑ j : Fin M, ∑ r ∈ Finset.Icc 1 R,
        sqEuclidNorm (Φ (xTraj j r) - liftedLinearState A B Φ (xTraj j 0) (uTraj j) r) := by
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  rw [liftedLinearState_eq_pow_add_sum, sub_add_eq_sub_sub]

/-- **Exact reduction of `R = 1` rollout loss to one-step EDMD loss**: when rollout length is `1`,
`rolloutLoss 1` equals `oneStepEdmdLoss` on the pairs `(x_{0,j}, u_{0,j}, x_{1,j})`. -/
theorem rolloutLoss_one_eq_oneStepEdmdLoss {M : ℕ} (Φ : (Fin n → ℝ) → (Fin p → ℝ))
    (xTraj : Fin M → ℕ → Fin n → ℝ) (uTraj : Fin M → ℕ → Fin m → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) :
    rolloutLoss 1 Φ xTraj uTraj A B =
      oneStepEdmdLoss Φ (fun j ↦ xTraj j 0) (fun j ↦ xTraj j 1) (fun j ↦ uTraj j 0) A B := by
  simp [rolloutLoss, oneStepEdmdLoss]

/-- **Zero rollout loss for an exact lifted linear predictor**: if every trajectory satisfies
$\Phi(x_{k+1,j}) = A \Phi(x_{k,j}) + B u_{k,j}$ for $k < R$, then the $R$-step rollout loss is
identically `0`. -/
theorem rolloutLoss_eq_zero_of_exact_lifted {M : ℕ} (R : ℕ) (Φ : (Fin n → ℝ) → (Fin p → ℝ))
    (xTraj : Fin M → ℕ → Fin n → ℝ) (uTraj : Fin M → ℕ → Fin m → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (hexact : ∀ (j : Fin M) (k : ℕ), k < R →
      Φ (xTraj j (k + 1)) = A *ᵥ Φ (xTraj j k) + B *ᵥ uTraj j k) :
    rolloutLoss R Φ xTraj uTraj A B = 0 := by
  rw [rolloutLoss_eq_sum_liftedLinearState]
  refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun r hr ↦ ?_
  rw [Finset.mem_Icc] at hr
  have hmatch : ∀ k ≤ R, Φ (xTraj j k) = liftedLinearState A B Φ (xTraj j 0) (uTraj j) k := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [hexact j k (Nat.lt_of_succ_le hk), ih (Nat.le_of_succ_le hk), liftedLinearState_succ]
  rw [hmatch r hr.2, sub_self, (sqEuclidNorm_eq_zero_iff _).mpr rfl]

/-- **Monotonicity of rollout loss in the rollout horizon**: for `R₁ ≤ R₂`, the `R₁`-step rollout
loss is at most the `R₂`-step rollout loss. -/
theorem rolloutLoss_mono {M : ℕ} {R₁ R₂ : ℕ} (hR : R₁ ≤ R₂) (Φ : (Fin n → ℝ) → (Fin p → ℝ))
    (xTraj : Fin M → ℕ → Fin n → ℝ) (uTraj : Fin M → ℕ → Fin m → ℝ)
    (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ) :
    rolloutLoss R₁ Φ xTraj uTraj A B ≤ rolloutLoss R₂ Φ xTraj uTraj A B := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hR)
    fun _ _ _ ↦ sqEuclidNorm_nonneg _

end Losses

/-! ### 5. Koopman Model Predictive Control (KMPC) Convexity -/

section KoopmanMPC

variable {n m p : ℕ}

/-- Extension of a finite-horizon control sequence `u : Fin Np → Fin m → ℝ` by zero beyond `Np`. -/
def extendHorizonControl {Np : ℕ} (u : Fin Np → Fin m → ℝ) : ℕ → Fin m → ℝ :=
  fun k ↦ if h : k < Np then u ⟨k, h⟩ else 0

/-- Lifted state at step `k` along a finite-horizon control sequence `u : Fin Np → Fin m → ℝ`. -/
def kmpcState {Np : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (z₀ : Fin p → ℝ) (u : Fin Np → Fin m → ℝ) (k : ℕ) : Fin p → ℝ :=
  Matrix.controlTrajectory A B z₀ (extendHorizonControl u) k

/-- Affine dependence of `kmpcState` on the control sequence `u`: convex combinations of control
sequences produce the corresponding convex combinations of lifted states. -/
theorem kmpcState_convex_comb {Np : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (z₀ : Fin p → ℝ) (u v : Fin Np → Fin m → ℝ) {a b : ℝ} (hab : a + b = 1) (k : ℕ) :
    kmpcState A B z₀ (a • u + b • v) k =
      a • kmpcState A B z₀ u k + b • kmpcState A B z₀ v k := by
  induction k with
  | zero =>
    ext i
    simp [kmpcState, ← add_mul, hab]
  | succ k ih =>
    have hext : extendHorizonControl (a • u + b • v) k =
        a • extendHorizonControl u k + b • extendHorizonControl v k := by
      ext j
      by_cases hk : k < Np
      · simp [extendHorizonControl, hk]
      · simp [extendHorizonControl, hk]
    simp only [kmpcState, Matrix.controlTrajectory_succ] at ih ⊢
    rw [ih, hext, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
      Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Tracking error $e_k(u) = r_k - C z_k(u)$ in the KMPC problem (`eq:mpc_cost`). -/
def kmpcError {Np : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin p) ℝ) (z₀ : Fin p → ℝ) (ref : ℕ → Fin n → ℝ)
    (u : Fin Np → Fin m → ℝ) (k : ℕ) : Fin n → ℝ :=
  ref k - C *ᵥ kmpcState A B z₀ u k

/-- Affine dependence of `kmpcError` on the control sequence `u`. -/
theorem kmpcError_convex_comb {Np : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin p) ℝ) (z₀ : Fin p → ℝ) (ref : ℕ → Fin n → ℝ)
    (u v : Fin Np → Fin m → ℝ) {a b : ℝ} (hab : a + b = 1) (k : ℕ) :
    kmpcError A B C z₀ ref (a • u + b • v) k =
      a • kmpcError A B C z₀ ref u k + b • kmpcError A B C z₀ ref v k := by
  simp only [kmpcError, kmpcState_convex_comb A B z₀ u v hab k, Matrix.mulVec_add,
    Matrix.mulVec_smul]
  ext i
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  calc
    ref k i - (a * (C *ᵥ kmpcState A B z₀ u k) i + b * (C *ᵥ kmpcState A B z₀ v k) i)
        = (a + b) * ref k i -
            (a * (C *ᵥ kmpcState A B z₀ u k) i + b * (C *ᵥ kmpcState A B z₀ v k) i) := by
              rw [hab, one_mul]
    _ = a * (ref k i - (C *ᵥ kmpcState A B z₀ u k) i) +
          b * (ref k i - (C *ᵥ kmpcState A B z₀ v k) i) := by ring

/-- Quadratic Koopman-MPC cost functional (`eq:mpc_cost`):
$J(u) = e_{N_p}^\top Q_N e_{N_p} + \sum_{k=0}^{N_p-1} (e_k^\top Q e_k + u_k^\top R u_k)$. -/
def kmpcCost {Np : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin p) ℝ) (Q QN : Matrix (Fin n) (Fin n) ℝ)
    (Rmat : Matrix (Fin m) (Fin m) ℝ) (z₀ : Fin p → ℝ) (ref : ℕ → Fin n → ℝ)
    (u : Fin Np → Fin m → ℝ) : ℝ :=
  dotProduct (kmpcError A B C z₀ ref u Np) (QN *ᵥ kmpcError A B C z₀ ref u Np) +
    ∑ k : Fin Np,
      (dotProduct (kmpcError A B C z₀ ref u k.1) (Q *ᵥ kmpcError A B C z₀ ref u k.1) +
        dotProduct (u k) (Rmat *ᵥ u k))

/-- Definitional unfolding of `Papers.arxiv_2408_06607.kmpcCost`. -/
lemma kmpcCost_def {Np : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin p) ℝ) (Q QN : Matrix (Fin n) (Fin n) ℝ)
    (Rmat : Matrix (Fin m) (Fin m) ℝ) (z₀ : Fin p → ℝ) (ref : ℕ → Fin n → ℝ)
    (u : Fin Np → Fin m → ℝ) :
    kmpcCost A B C Q QN Rmat z₀ ref u =
      dotProduct (kmpcError A B C z₀ ref u Np) (QN *ᵥ kmpcError A B C z₀ ref u Np) +
        ∑ k : Fin Np,
          (dotProduct (kmpcError A B C z₀ ref u k.1) (Q *ᵥ kmpcError A B C z₀ ref u k.1) +
            dotProduct (u k) (Rmat *ᵥ u k)) := rfl

/-- Box-constrained feasible control set of the KMPC problem (`eq:mpc_cost`):
$z_{\min} \le z_k(u) \le z_{\max}$ for $k = 0, \dots, N_p$ and $u_{\min} \le u_k \le u_{\max}$
for $k = 0, \dots, N_p - 1$. -/
def kmpcFeasibleSet {Np : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (z₀ zMin zMax : Fin p → ℝ) (uMin uMax : Fin m → ℝ) :
    Set (Fin Np → Fin m → ℝ) :=
  {u | (∀ k ≤ Np, ∀ i : Fin p,
          zMin i ≤ kmpcState A B z₀ u k i ∧ kmpcState A B z₀ u k i ≤ zMax i) ∧
       (∀ k : Fin Np, ∀ j : Fin m, uMin j ≤ u k j ∧ u k j ≤ uMax j)}

/-- **Convexity of the KMPC feasible set**: because `kmpcState` is affine in the control sequence
`u`, the state and input box constraints define a convex subset of control sequences. -/
theorem convex_kmpcFeasibleSet {Np : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin m) ℝ)
    (z₀ zMin zMax : Fin p → ℝ) (uMin uMax : Fin m → ℝ) :
    Convex ℝ (kmpcFeasibleSet (Np := Np) A B z₀ zMin zMax uMin uMax) := by
  intro u hu v hv a b ha hb hab
  refine ⟨fun k hk i ↦ ?_, fun k j ↦ ?_⟩
  · have hcomb := congrFun (kmpcState_convex_comb A B z₀ u v hab k) i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hcomb
    rw [hcomb]
    have hu_i := hu.1 k hk i
    have hv_i := hv.1 k hk i
    constructor
    · calc
        zMin i = a * zMin i + b * zMin i := by rw [← add_mul, hab, one_mul]
        _ ≤ a * kmpcState A B z₀ u k i + b * kmpcState A B z₀ v k i :=
            add_le_add (mul_le_mul_of_nonneg_left hu_i.1 ha) (mul_le_mul_of_nonneg_left hv_i.1 hb)
    · calc
        a * kmpcState A B z₀ u k i + b * kmpcState A B z₀ v k i
            ≤ a * zMax i + b * zMax i :=
              add_le_add (mul_le_mul_of_nonneg_left hu_i.2 ha) (mul_le_mul_of_nonneg_left hv_i.2 hb)
        _ = zMax i := by rw [← add_mul, hab, one_mul]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hu_j := hu.2 k j
    have hv_j := hv.2 k j
    constructor
    · calc
        uMin j = a * uMin j + b * uMin j := by rw [← add_mul, hab, one_mul]
        _ ≤ a * u k j + b * v k j :=
            add_le_add (mul_le_mul_of_nonneg_left hu_j.1 ha) (mul_le_mul_of_nonneg_left hv_j.1 hb)
    · calc
        a * u k j + b * v k j ≤ a * uMax j + b * uMax j :=
          add_le_add (mul_le_mul_of_nonneg_left hu_j.2 ha) (mul_le_mul_of_nonneg_left hv_j.2 hb)
        _ = uMax j := by rw [← add_mul, hab, one_mul]

private lemma quadForm_nonneg_of_posSemidef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (x : Fin d → ℝ) :
    0 ≤ dotProduct x (M *ᵥ x) := by
  simpa [star_trivial] using hM.dotProduct_mulVec_nonneg x

private lemma quadForm_pos_of_posDef {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosDef) {x : Fin d → ℝ} (hx : x ≠ 0) :
    0 < dotProduct x (M *ᵥ x) := by
  simpa [star_trivial] using hM.dotProduct_mulVec_pos hx

private lemma quadForm_convex_identity {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) (x y : Fin d → ℝ) {a b : ℝ} (hab : a + b = 1) :
    a * dotProduct x (M *ᵥ x) + b * dotProduct y (M *ᵥ y) -
        dotProduct (a • x + b • y) (M *ᵥ (a • x + b • y)) =
      a * b * dotProduct (x - y) (M *ᵥ (x - y)) := by
  have hsymm_dot : dotProduct y (M *ᵥ x) = dotProduct x (M *ᵥ y) := by
    calc
      y ⬝ᵥ M *ᵥ x = (y ᵥ* M) ⬝ᵥ x := Matrix.dotProduct_mulVec y M x
      _ = (Mᵀ *ᵥ y) ⬝ᵥ x := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ y) ⬝ᵥ x := by rw [hM.eq]
      _ = x ⬝ᵥ M *ᵥ y := dotProduct_comm _ _
  have hexp1 : dotProduct (a • x + b • y) (M *ᵥ (a • x + b • y)) =
      a ^ 2 * dotProduct x (M *ᵥ x) + 2 * a * b * dotProduct x (M *ᵥ y) +
        b ^ 2 * dotProduct y (M *ᵥ y) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, hsymm_dot]
    ring
  have hexp2 : dotProduct (x - y) (M *ᵥ (x - y)) =
      dotProduct x (M *ᵥ x) - 2 * dotProduct x (M *ᵥ y) + dotProduct y (M *ᵥ y) := by
    rw [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, hsymm_dot]
    ring
  rw [hexp1, hexp2]
  have hb : b = 1 - a := by linarith
  subst hb
  ring

/-- Nonnegativity of `kmpcCost` whenever `Q`, `QN`, and `Rmat` are positive semidefinite. -/
theorem kmpcCost_nonneg {Np : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin p) ℝ) {Q QN : Matrix (Fin n) (Fin n) ℝ}
    {Rmat : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : Rmat.PosSemidef)
    (z₀ : Fin p → ℝ) (ref : ℕ → Fin n → ℝ) (u : Fin Np → Fin m → ℝ) :
    0 ≤ kmpcCost A B C Q QN Rmat z₀ ref u := by
  refine add_nonneg (quadForm_nonneg_of_posSemidef hQN _) ?_
  exact Finset.sum_nonneg fun k _ ↦
    add_nonneg (quadForm_nonneg_of_posSemidef hQ _) (quadForm_nonneg_of_posSemidef hR _)

/-- **Convexity of the Koopman-MPC quadratic program** (Section I and Section II.H):
when `Q`, `QN`, and `Rmat` are positive semidefinite, `kmpcCost` is a convex function on the
entire control space (and hence on `kmpcFeasibleSet`). -/
theorem convexOn_kmpcCost {Np : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (B : Matrix (Fin p) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin p) ℝ) {Q QN : Matrix (Fin n) (Fin n) ℝ}
    {Rmat : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : Rmat.PosSemidef)
    (z₀ : Fin p → ℝ) (ref : ℕ → Fin n → ℝ) :
    ConvexOn ℝ Set.univ (kmpcCost (Np := Np) A B C Q QN Rmat z₀ ref) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab ↦ ?_⟩
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have hQN_symm : QN.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQN.1
  have hR_symm : Rmat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.1
  have htermN :
      dotProduct (kmpcError A B C z₀ ref (a • u + b • v) Np)
          (QN *ᵥ kmpcError A B C z₀ ref (a • u + b • v) Np) ≤
        a * dotProduct (kmpcError A B C z₀ ref u Np) (QN *ᵥ kmpcError A B C z₀ ref u Np) +
          b * dotProduct (kmpcError A B C z₀ ref v Np) (QN *ᵥ kmpcError A B C z₀ ref v Np) := by
    rw [kmpcError_convex_comb A B C z₀ ref u v hab Np]
    have hid := quadForm_convex_identity hQN_symm (kmpcError A B C z₀ ref u Np)
      (kmpcError A B C z₀ ref v Np) hab
    have hnn := mul_nonneg (mul_nonneg ha hb) (quadForm_nonneg_of_posSemidef hQN
      (kmpcError A B C z₀ ref u Np - kmpcError A B C z₀ ref v Np))
    linarith
  have htermk (k : Fin Np) :
      dotProduct (kmpcError A B C z₀ ref (a • u + b • v) k.1)
          (Q *ᵥ kmpcError A B C z₀ ref (a • u + b • v) k.1) +
        dotProduct ((a • u + b • v) k) (Rmat *ᵥ (a • u + b • v) k) ≤
        a * (dotProduct (kmpcError A B C z₀ ref u k.1) (Q *ᵥ kmpcError A B C z₀ ref u k.1) +
              dotProduct (u k) (Rmat *ᵥ u k)) +
          b * (dotProduct (kmpcError A B C z₀ ref v k.1) (Q *ᵥ kmpcError A B C z₀ ref v k.1) +
                dotProduct (v k) (Rmat *ᵥ v k)) := by
    rw [kmpcError_convex_comb A B C z₀ ref u v hab k.1]
    have hidQ := quadForm_convex_identity hQ_symm (kmpcError A B C z₀ ref u k.1)
      (kmpcError A B C z₀ ref v k.1) hab
    have hidR := quadForm_convex_identity hR_symm (u k) (v k) hab
    have hnnQ := mul_nonneg (mul_nonneg ha hb) (quadForm_nonneg_of_posSemidef hQ
      (kmpcError A B C z₀ ref u k.1 - kmpcError A B C z₀ ref v k.1))
    have hnnR := mul_nonneg (mul_nonneg ha hb) (quadForm_nonneg_of_posSemidef hR (u k - v k))
    have hu_k : (a • u + b • v) k = a • u k + b • v k := rfl
    rw [hu_k]
    linarith
  have hsum :
      ∑ k : Fin Np,
        (dotProduct (kmpcError A B C z₀ ref (a • u + b • v) k.1)
            (Q *ᵥ kmpcError A B C z₀ ref (a • u + b • v) k.1) +
          dotProduct ((a • u + b • v) k) (Rmat *ᵥ (a • u + b • v) k)) ≤
      a * ∑ k : Fin Np,
            (dotProduct (kmpcError A B C z₀ ref u k.1) (Q *ᵥ kmpcError A B C z₀ ref u k.1) +
              dotProduct (u k) (Rmat *ᵥ u k)) +
        b * ∑ k : Fin Np,
              (dotProduct (kmpcError A B C z₀ ref v k.1) (Q *ᵥ kmpcError A B C z₀ ref v k.1) +
                dotProduct (v k) (Rmat *ᵥ v k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun k _ ↦ htermk k
  simp only [kmpcCost, smul_eq_mul]
  linarith

/-- **Strict convexity of the Koopman-MPC quadratic program under positive-definite control
regularization**: when `Q`, `QN` are positive semidefinite and `Rmat` is positive definite,
`kmpcCost` is strictly convex on the control space, ensuring at most one optimal control sequence
on any convex feasible set. -/
theorem strictConvexOn_kmpcCost {Np : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (B : Matrix (Fin p) (Fin m) ℝ) (C : Matrix (Fin n) (Fin p) ℝ)
    {Q QN : Matrix (Fin n) (Fin n) ℝ} {Rmat : Matrix (Fin m) (Fin m) ℝ}
    (hQ : Q.PosSemidef) (hQN : QN.PosSemidef) (hR : Rmat.PosDef)
    (z₀ : Fin p → ℝ) (ref : ℕ → Fin n → ℝ) :
    StrictConvexOn ℝ Set.univ (kmpcCost (Np := Np) A B C Q QN Rmat z₀ ref) := by
  refine ⟨convex_univ, fun u _ v _ huv a b ha hb hab ↦ ?_⟩
  have hQ_symm : Q.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQ.1
  have hQN_symm : QN.IsSymm := Matrix.isHermitian_iff_isSymm.mp hQN.1
  have hR_symm : Rmat.IsSymm := Matrix.isHermitian_iff_isSymm.mp hR.1
  obtain ⟨k₀, hk₀⟩ : ∃ k : Fin Np, u k ≠ v k := by
    by_contra h
    push Not at h
    exact huv (funext h)
  have htermN :
      dotProduct (kmpcError A B C z₀ ref (a • u + b • v) Np)
          (QN *ᵥ kmpcError A B C z₀ ref (a • u + b • v) Np) ≤
        a * dotProduct (kmpcError A B C z₀ ref u Np) (QN *ᵥ kmpcError A B C z₀ ref u Np) +
          b * dotProduct (kmpcError A B C z₀ ref v Np) (QN *ᵥ kmpcError A B C z₀ ref v Np) := by
    rw [kmpcError_convex_comb A B C z₀ ref u v hab Np]
    have hid := quadForm_convex_identity hQN_symm (kmpcError A B C z₀ ref u Np)
      (kmpcError A B C z₀ ref v Np) hab
    have hnn := mul_nonneg (mul_nonneg ha.le hb.le) (quadForm_nonneg_of_posSemidef hQN
      (kmpcError A B C z₀ ref u Np - kmpcError A B C z₀ ref v Np))
    linarith
  have htermk_le (k : Fin Np) :
      dotProduct (kmpcError A B C z₀ ref (a • u + b • v) k.1)
          (Q *ᵥ kmpcError A B C z₀ ref (a • u + b • v) k.1) +
        dotProduct ((a • u + b • v) k) (Rmat *ᵥ (a • u + b • v) k) ≤
        a * (dotProduct (kmpcError A B C z₀ ref u k.1) (Q *ᵥ kmpcError A B C z₀ ref u k.1) +
              dotProduct (u k) (Rmat *ᵥ u k)) +
          b * (dotProduct (kmpcError A B C z₀ ref v k.1) (Q *ᵥ kmpcError A B C z₀ ref v k.1) +
                dotProduct (v k) (Rmat *ᵥ v k)) := by
    rw [kmpcError_convex_comb A B C z₀ ref u v hab k.1]
    have hidQ := quadForm_convex_identity hQ_symm (kmpcError A B C z₀ ref u k.1)
      (kmpcError A B C z₀ ref v k.1) hab
    have hidR := quadForm_convex_identity hR_symm (u k) (v k) hab
    have hnnQ := mul_nonneg (mul_nonneg ha.le hb.le) (quadForm_nonneg_of_posSemidef hQ
      (kmpcError A B C z₀ ref u k.1 - kmpcError A B C z₀ ref v k.1))
    have hnnR := mul_nonneg (mul_nonneg ha.le hb.le) (quadForm_nonneg_of_posSemidef hR.posSemidef
      (u k - v k))
    have hu_k : (a • u + b • v) k = a • u k + b • v k := rfl
    rw [hu_k]
    linarith
  have htermk_lt :
      dotProduct (kmpcError A B C z₀ ref (a • u + b • v) k₀.1)
          (Q *ᵥ kmpcError A B C z₀ ref (a • u + b • v) k₀.1) +
        dotProduct ((a • u + b • v) k₀) (Rmat *ᵥ (a • u + b • v) k₀) <
        a * (dotProduct (kmpcError A B C z₀ ref u k₀.1) (Q *ᵥ kmpcError A B C z₀ ref u k₀.1) +
              dotProduct (u k₀) (Rmat *ᵥ u k₀)) +
          b * (dotProduct (kmpcError A B C z₀ ref v k₀.1) (Q *ᵥ kmpcError A B C z₀ ref v k₀.1) +
                dotProduct (v k₀) (Rmat *ᵥ v k₀)) := by
    rw [kmpcError_convex_comb A B C z₀ ref u v hab k₀.1]
    have hidQ := quadForm_convex_identity hQ_symm (kmpcError A B C z₀ ref u k₀.1)
      (kmpcError A B C z₀ ref v k₀.1) hab
    have hidR := quadForm_convex_identity hR_symm (u k₀) (v k₀) hab
    have hnnQ := mul_nonneg (mul_nonneg ha.le hb.le) (quadForm_nonneg_of_posSemidef hQ
      (kmpcError A B C z₀ ref u k₀.1 - kmpcError A B C z₀ ref v k₀.1))
    have hposR : 0 < a * b * dotProduct (u k₀ - v k₀) (Rmat *ᵥ (u k₀ - v k₀)) :=
      mul_pos (mul_pos ha hb) (quadForm_pos_of_posDef hR (sub_ne_zero.mpr hk₀))
    have hu_k : (a • u + b • v) k₀ = a • u k₀ + b • v k₀ := rfl
    rw [hu_k]
    linarith
  have hsum :
      ∑ k : Fin Np,
        (dotProduct (kmpcError A B C z₀ ref (a • u + b • v) k.1)
            (Q *ᵥ kmpcError A B C z₀ ref (a • u + b • v) k.1) +
          dotProduct ((a • u + b • v) k) (Rmat *ᵥ (a • u + b • v) k)) <
      a * ∑ k : Fin Np,
            (dotProduct (kmpcError A B C z₀ ref u k.1) (Q *ᵥ kmpcError A B C z₀ ref u k.1) +
              dotProduct (u k) (Rmat *ᵥ u k)) +
        b * ∑ k : Fin Np,
              (dotProduct (kmpcError A B C z₀ ref v k.1) (Q *ᵥ kmpcError A B C z₀ ref v k.1) +
                dotProduct (v k) (Rmat *ᵥ v k)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_lt_sum (fun k _ ↦ htermk_le k) ⟨k₀, Finset.mem_univ _, htermk_lt⟩
  simp only [kmpcCost, smul_eq_mul]
  linarith

end KoopmanMPC

end Papers.arxiv_2408_06607
