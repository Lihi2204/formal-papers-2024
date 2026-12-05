module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Zuyev, Peter Benner, "Iterative
   approximations of periodic trajectories for nonlinear systems with discontinuous inputs",
   arXiv:2401.00310 (v1), https://arxiv.org/abs/2401.00310v1, DOI:
   https://doi.org/10.1109/LCSYS.2025.3579409. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.ContinuousGramian
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import PaperLib.Analysis.ODE.Caratheodory

/-!
# Carriers, Carathéodory Boundary Value Problems, and Operator Setup

This module formalizes Section 1 and the operator definitions of Section 2 of Zuyev and Benner
(`arXiv:2401.00310v1`):

- State space $\mathbb{R}^n$ equipped with the Euclidean norm (`StateVec n`), matrices with the
  induced Euclidean $2$-norm (`open scoped Matrix.Norms.L2Operator`), the trajectory Banach space
  $X = C([0, \tau]; \mathbb{R}^n)$ (`TrajSpace n τ`), the zero-initial-value subspace
  $\mathring{X} = \{x \in X \mid x(0) = 0\}$ (`zeroInitSubspace`), and domain-constrained
  trajectory sets $X_D = C([0, \tau]; D)$ (`TrajectoryInDomain`).
- Admissible measurable controls $u \in L^\infty([0, \tau]; \mathbb{R}^n)$ (`IsAdmissibleControl`)
  and their essential supremum norm $\|u\|_{L^\infty[0, \tau]}$ (`controlEssSupNorm`).
- Carathéodory solutions (`IsCaratheodorySolution`) of the control-affine system (1.1), the
  variation-of-constants integral representation (1.3) (`IsVariationOfConstantsSolution`), and
  their equivalence (`isCaratheodorySolution_iff_isVariationOfConstantsSolution`).
- Periodic boundary condition (1.2) (`SatisfiesPeriodicBC`), the nonresonance condition $(A1)$
  $\det(e^{-\tau A} - I) \neq 0$ (`HasNonresonantPeriod`), the initial data formula (1.4)
  (`periodicInitialValue`), and existence and uniqueness of periodic Carathéodory solutions in the
  linear case $g \equiv 0$.
- General affine boundary condition (2.1) $\mathcal{B}(x) = \beta$ (`SatisfiesAffineBC`), periodic
  boundary functional (2.2) (`periodicBoundaryFunctional`), boundary matrix
  $\mathcal{B}_\tau = \mathcal{B}(e^{tA})$ (`boundaryMatrix`), restricted operator norm
  $\|\mathcal{B}\|_0$ (`restrictedBoundaryNorm`), functional $c(x)$ in (2.4)
  (`boundaryConstFunctional`), generating operator $\mathcal{F}(x)$ in (2.3)
  (`picardBoundaryOperator`), and simple iteration sequence $x^{(k)} = \mathcal{F}(x^{(k-1)})$
  (`simpleIterSeq`).
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace Papers.arxiv_2401_00310

/-! ### Section 1: State Space, Trajectory Space, and Matrix Exponential Operators -/

/-- Column vector state space $\mathbb{R}^n$ equipped with the Euclidean norm $\|\xi\|$. -/
abbrev StateVec (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Compact time interval $[0, \tau] \subset \mathbb{R}$. -/
abbrev TimeInterval (τ : ℝ) : Set ℝ := Set.Icc 0 τ

/-- Banach space $X = C([0, \tau]; \mathbb{R}^n)$ equipped with the supremum norm
$\|x\|_X = \sup_{t \in [0, \tau]} \|x(t)\|$. -/
abbrev TrajSpace (n : ℕ) (τ : ℝ) : Type := C(TimeInterval τ, StateVec n)

/-- Left endpoint $0 \in [0, \tau]$ as an element of `TimeInterval τ` for $\tau \ge 0$. -/
def initTime {τ : ℝ} (hτ : 0 ≤ τ) : TimeInterval τ := ⟨0, Set.left_mem_Icc.mpr hτ⟩

@[simp]
theorem coe_initTime {τ : ℝ} (hτ : 0 ≤ τ) : ((initTime hτ : TimeInterval τ) : ℝ) = 0 := by rfl

/-- Right endpoint $\tau \in [0, \tau]$ as an element of `TimeInterval τ` for $\tau \ge 0$. -/
def finalTime {τ : ℝ} (hτ : 0 ≤ τ) : TimeInterval τ := ⟨τ, Set.right_mem_Icc.mpr hτ⟩

@[simp]
theorem coe_finalTime {τ : ℝ} (hτ : 0 ≤ τ) : ((finalTime hτ : TimeInterval τ) : ℝ) = τ := by rfl

/-- Continuous extension of $x \in C([0, \tau]; \mathbb{R}^n)$ to $\mathbb{R}$ via projection onto
$[0, \tau]$, used inside interval integrals over subintervals of $[0, \tau]$. -/
noncomputable def trajAt {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : TrajSpace n τ) (s : ℝ) : StateVec n :=
  x (Set.projIcc 0 τ hτ s)

theorem trajAt_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : TrajSpace n τ) (s : ℝ) :
    trajAt hτ x s = x (Set.projIcc 0 τ hτ s) := by rfl

@[simp]
theorem trajAt_coe {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : TrajSpace n τ) (t : TimeInterval τ) :
    trajAt hτ x (t : ℝ) = x t := by
  simp [trajAt, Set.projIcc_val]

theorem trajAt_of_mem {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : TrajSpace n τ) {s : ℝ}
    (hs : s ∈ Set.Icc 0 τ) :
    trajAt hτ x s = x ⟨s, hs⟩ := by
  simp [trajAt, Set.projIcc_of_mem hτ hs]

@[simp]
theorem trajAt_zero_time {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : TrajSpace n τ) :
    trajAt hτ x 0 = x (initTime hτ) :=
  trajAt_of_mem hτ x (Set.left_mem_Icc.mpr hτ)

@[simp]
theorem trajAt_final_time {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : TrajSpace n τ) :
    trajAt hτ x τ = x (finalTime hτ) :=
  trajAt_of_mem hτ x (Set.right_mem_Icc.mpr hτ)

theorem continuous_trajAt {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : TrajSpace n τ) :
    Continuous (trajAt hτ x) :=
  x.continuous.comp continuous_projIcc

theorem norm_trajAt_le {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : TrajSpace n τ) (s : ℝ) :
    ‖trajAt hτ x s‖ ≤ ‖x‖ :=
  ContinuousMap.norm_coe_le_norm x (Set.projIcc 0 τ hτ s)

@[simp]
theorem trajAt_add {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x y : TrajSpace n τ) (s : ℝ) :
    trajAt hτ (x + y) s = trajAt hτ x s + trajAt hτ y s := by rfl

@[simp]
theorem trajAt_sub {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x y : TrajSpace n τ) (s : ℝ) :
    trajAt hτ (x - y) s = trajAt hτ x s - trajAt hτ y s := by rfl

@[simp]
theorem trajAt_smul {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (c : ℝ) (x : TrajSpace n τ) (s : ℝ) :
    trajAt hτ (c • x) s = c • trajAt hτ x s := by rfl

@[simp]
theorem trajAt_zero {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) :
    trajAt hτ (0 : TrajSpace n τ) s = 0 := by rfl

/-- Pointwise evaluation functional $x \mapsto x(t)$ on $X = C([0, \tau]; \mathbb{R}^n)$ as a
continuous linear map. -/
noncomputable def evalTrajCLM {n : ℕ} {τ : ℝ} (t : TimeInterval τ) :
    TrajSpace n τ →L[ℝ] StateVec n :=
  ContinuousMap.evalCLM ℝ t

@[simp]
theorem evalTrajCLM_apply {n : ℕ} {τ : ℝ} (t : TimeInterval τ) (x : TrajSpace n τ) :
    evalTrajCLM t x = x t := by rfl

theorem norm_evalTrajCLM_le {n : ℕ} {τ : ℝ} (t : TimeInterval τ) :
    ‖(evalTrajCLM t : TrajSpace n τ →L[ℝ] StateVec n)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    simpa [one_mul] using ContinuousMap.norm_coe_le_norm x t

/-- The closed linear subspace $\mathring{X} = \{x \in X \mid x(0) = 0\}$ of trajectories vanishing
at $t = 0$. -/
noncomputable def zeroInitSubspace (n : ℕ) (τ : ℝ) (hτ : 0 ≤ τ) :
    Submodule ℝ (TrajSpace n τ) :=
  LinearMap.ker (evalTrajCLM (n := n) (initTime hτ)).toLinearMap

@[simp]
theorem mem_zeroInitSubspace_iff {n : ℕ} {τ : ℝ} {hτ : 0 ≤ τ} {x : TrajSpace n τ} :
    x ∈ zeroInitSubspace n τ hτ ↔ x (initTime hτ) = 0 := by
  rfl

/-- Domain membership predicate $X_D = C([0, \tau]; D) = \{x \in X \mid \forall t \in [0, \tau],\,
x(t) \in D\}$. -/
def TrajectoryInDomain {n : ℕ} {τ : ℝ} (D : Set (StateVec n)) (x : TrajSpace n τ) : Prop :=
  ∀ t : TimeInterval τ, x t ∈ D

theorem trajectoryInDomain_def {n : ℕ} {τ : ℝ} (D : Set (StateVec n)) (x : TrajSpace n τ) :
    TrajectoryInDomain D x = (∀ t : TimeInterval τ, x t ∈ D) := by rfl

@[simp]
theorem trajectoryInDomain_iff {n : ℕ} {τ : ℝ} {D : Set (StateVec n)} {x : TrajSpace n τ} :
    TrajectoryInDomain D x ↔ ∀ t : TimeInterval τ, x t ∈ D := by rfl

theorem TrajectoryInDomain.trajAt_mem {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) {D : Set (StateVec n)}
    {x : TrajSpace n τ} (hx : TrajectoryInDomain D x) (s : ℝ) :
    trajAt hτ x s ∈ D :=
  hx (Set.projIcc 0 τ hτ s)

theorem TrajectoryInDomain.mono {n : ℕ} {τ : ℝ} {D₁ D₂ : Set (StateVec n)}
    (hsub : D₁ ⊆ D₂) {x : TrajSpace n τ} (hx : TrajectoryInDomain D₁ x) :
    TrajectoryInDomain D₂ x :=
  fun t ↦ hsub (hx t)

/-- Continuous linear operator on $\mathbb{R}^n$ (`StateVec n`) induced by an $n \times n$ matrix
$A$. -/
noncomputable def matCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    StateVec n →L[ℝ] StateVec n :=
  Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A

theorem matCLM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matCLM A = Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ) A := by rfl

@[simp]
theorem norm_matCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ‖matCLM A‖ = ‖A‖ :=
  Matrix.l2_opNorm_toEuclideanCLM A

@[simp]
theorem matCLM_one {n : ℕ} :
    matCLM (1 : Matrix (Fin n) (Fin n) ℝ) = ContinuousLinearMap.id ℝ (StateVec n) :=
  map_one (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))

@[simp]
theorem matCLM_zero {n : ℕ} :
    matCLM (0 : Matrix (Fin n) (Fin n) ℝ) = 0 :=
  map_zero (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ))

theorem matCLM_mul {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matCLM (A * B) = (matCLM A).comp (matCLM B) :=
  map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A B

@[simp]
theorem matCLM_mul_apply {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) (v : StateVec n) :
    matCLM (A * B) v = matCLM A (matCLM B v) := by
  rw [matCLM_mul, ContinuousLinearMap.comp_apply]

theorem matCLM_add {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matCLM (A + B) = matCLM A + matCLM B :=
  map_add (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A B

theorem matCLM_sub {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matCLM (A - B) = matCLM A - matCLM B :=
  map_sub (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A B

theorem matCLM_neg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matCLM (-A) = -matCLM A :=
  map_neg (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) A

theorem matCLM_smul {n : ℕ} (c : ℝ) (A : Matrix (Fin n) (Fin n) ℝ) :
    matCLM (c • A) = c • matCLM A :=
  map_smul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)) c A

@[simp]
theorem ofLp_matCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : StateVec n) :
    (matCLM A v).ofLp = A *ᵥ v.ofLp :=
  Matrix.ofLp_toEuclideanCLM A v

@[simp]
theorem matCLM_toLp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    matCLM A (WithLp.toLp 2 v) = WithLp.toLp 2 (A *ᵥ v) :=
  Matrix.toEuclideanCLM_toLp A v

/-- Matrix representation of a continuous linear operator on $\mathbb{R}^n$ (`StateVec n`). -/
noncomputable def matFromCLM {n : ℕ} (L : StateVec n →L[ℝ] StateVec n) :
    Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm L

theorem matFromCLM_def {n : ℕ} (L : StateVec n →L[ℝ] StateVec n) :
    matFromCLM L = (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm L := by rfl

@[simp]
theorem matCLM_matFromCLM {n : ℕ} (L : StateVec n →L[ℝ] StateVec n) :
    matCLM (matFromCLM L) = L :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).apply_symm_apply L

@[simp]
theorem matFromCLM_matCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matFromCLM (matCLM A) = A :=
  (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℝ)).symm_apply_apply A

@[simp]
theorem norm_matFromCLM {n : ℕ} (L : StateVec n →L[ℝ] StateVec n) :
    ‖matFromCLM L‖ = ‖L‖ := by
  rw [← norm_matCLM (matFromCLM L), matCLM_matFromCLM]

/-- Matrix exponential $e^{tA} = \exp(t A)$ for $A \in \mathrm{Mat}(n \times n, \mathbb{R})$. -/
noncomputable def matExp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  NormedSpace.exp (t • A)

theorem matExp_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    matExp A t = NormedSpace.exp (t • A) := by rfl

@[simp]
theorem matExp_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matExp A 0 = 1 := by
  simp [matExp]

theorem matExp_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    matExp A (s + t) = matExp A s * matExp A t := by
  rw [matExp, matExp, matExp, add_smul,
    Matrix.exp_add_of_commute (s • A) (t • A) (((Commute.refl A).smul_left s).smul_right t)]

@[simp]
theorem matExp_neg_mul_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    matExp A (-t) * matExp A t = 1 := by
  rw [← matExp_add, neg_add_cancel, matExp_zero]

@[simp]
theorem matExp_mul_neg_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    matExp A t * matExp A (-t) = 1 := by
  rw [← matExp_add, add_neg_cancel, matExp_zero]

theorem continuous_matExp {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (matExp A) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_exp_smul_const A t).continuousAt

/-- Continuous linear operator $e^{tA}$ acting on $\mathbb{R}^n$ (`StateVec n`). -/
noncomputable def matExpCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    StateVec n →L[ℝ] StateVec n :=
  matCLM (matExp A t)

theorem matExpCLM_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    matExpCLM A t = matCLM (matExp A t) := by rfl

@[simp]
theorem norm_matExpCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) :
    ‖matExpCLM A t‖ = ‖matExp A t‖ :=
  norm_matCLM (matExp A t)

@[simp]
theorem matExpCLM_zero {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    matExpCLM A 0 = ContinuousLinearMap.id ℝ (StateVec n) := by
  simp [matExpCLM]

theorem matExpCLM_add {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) :
    matExpCLM A (s + t) = (matExpCLM A s).comp (matExpCLM A t) := by
  rw [matExpCLM, matExp_add, matCLM_mul]; rfl

@[simp]
theorem matExpCLM_add_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (s t : ℝ) (v : StateVec n) :
    matExpCLM A (s + t) v = matExpCLM A s (matExpCLM A t v) := by
  rw [matExpCLM_add, ContinuousLinearMap.comp_apply]

@[simp]
theorem matExpCLM_neg_apply_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (v : StateVec n) :
    matExpCLM A (-t) (matExpCLM A t v) = v := by
  rw [← matExpCLM_add_apply, neg_add_cancel, matExpCLM_zero, ContinuousLinearMap.id_apply]

@[simp]
theorem matExpCLM_apply_neg_self {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (t : ℝ) (v : StateVec n) :
    matExpCLM A t (matExpCLM A (-t) v) = v := by
  rw [← matExpCLM_add_apply, add_neg_cancel, matExpCLM_zero, ContinuousLinearMap.id_apply]

theorem continuous_matExpCLM {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    Continuous (matExpCLM A) :=
  Matrix.continuous_toEuclideanCLM.comp (continuous_matExp A)

/-! ### Admissible Controls in $L^\infty([0, \tau]; \mathbb{R}^n)$ -/

/-- An input signal $u : \mathbb{R} \to \mathbb{R}^n$ is an admissible control on $[0, \tau]$
($u \in L^\infty([0, \tau]; \mathbb{R}^n)$) if it belongs to `MemLp u ⊤` with respect to Lebesgue
measure restricted to $[0, \tau]$. -/
def IsAdmissibleControl {n : ℕ} (τ : ℝ) (u : ℝ → StateVec n) : Prop :=
  MemLp u ⊤ (volume.restrict (Set.Icc 0 τ))

theorem isAdmissibleControl_def {n : ℕ} (τ : ℝ) (u : ℝ → StateVec n) :
    IsAdmissibleControl τ u = MemLp u ⊤ (volume.restrict (Set.Icc 0 τ)) := by rfl

@[simp]
theorem isAdmissibleControl_iff {n : ℕ} {τ : ℝ} {u : ℝ → StateVec n} :
    IsAdmissibleControl τ u ↔ MemLp u ⊤ (volume.restrict (Set.Icc 0 τ)) := by rfl

/-- Essential supremum norm $\|u\|_{L^\infty[0, \tau]}$ of a control $u$ on $[0, \tau]$. -/
noncomputable def controlEssSupNorm {n : ℕ} (τ : ℝ) (u : ℝ → StateVec n) : ℝ :=
  (eLpNorm u ⊤ (volume.restrict (Set.Icc 0 τ))).toReal

theorem controlEssSupNorm_def {n : ℕ} (τ : ℝ) (u : ℝ → StateVec n) :
    controlEssSupNorm τ u = (eLpNorm u ⊤ (volume.restrict (Set.Icc 0 τ))).toReal := by rfl

theorem controlEssSupNorm_nonneg {n : ℕ} (τ : ℝ) (u : ℝ → StateVec n) :
    0 ≤ controlEssSupNorm τ u :=
  ENNReal.toReal_nonneg

theorem IsAdmissibleControl.integrableOn {n : ℕ} {τ : ℝ} {u : ℝ → StateVec n}
    (hu : IsAdmissibleControl τ u) :
    IntegrableOn u (Set.Icc 0 τ) volume :=
  hu.integrable le_top

theorem IsAdmissibleControl.intervalIntegrable {n : ℕ} {τ : ℝ} {u : ℝ → StateVec n}
    (hu : IsAdmissibleControl τ u) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 τ) (hb : b ∈ Set.Icc 0 τ) :
    IntervalIntegrable u volume a b := by
  refine (hu.integrableOn.mono_set ?_).intervalIntegrable
  exact Set.uIcc_subset_Icc ha hb

theorem IsAdmissibleControl.ae_norm_le {n : ℕ} {τ : ℝ} {u : ℝ → StateVec n}
    (hu : IsAdmissibleControl τ u) :
    ∀ᵐ s ∂volume.restrict (Set.Icc 0 τ), ‖u s‖ ≤ controlEssSupNorm τ u := by
  have h1 := ae_le_eLpNormEssSup (f := u) (μ := volume.restrict (Set.Icc 0 τ))
  have hfin : eLpNorm u ⊤ (volume.restrict (Set.Icc 0 τ)) ≠ ⊤ := hu.eLpNorm_lt_top.ne
  filter_upwards [h1] with s hs
  rw [← eLpNorm_exponent_top, ← ofReal_norm] at hs
  · have hle := ENNReal.toReal_mono hfin hs
    rwa [ENNReal.toReal_ofReal (norm_nonneg (u s))] at hle
  · exact hu.aestronglyMeasurable

/-! ### Carathéodory Solutions and Variation of Constants (Equations (1.1)–(1.4)) -/

/-- A trajectory $x \in C([0, \tau]; \mathbb{R}^n)$ is a Carathéodory solution of system (1.1)
$\dot x(t) = A x(t) + g(x(t)) + u(t)$ on $[0, \tau]$ if the right-hand side is integrable on
$[0, \tau]$ and $x(t) = x(0) + \int_0^t [A x(s) + g(x(s)) + u(s)] \, ds$ for all
$t \in [0, \tau]$. -/
def IsCaratheodorySolution {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) : Prop :=
  IntegrableOn (fun s ↦ g (trajAt hτ x s) + u s) (Set.Icc 0 τ) volume ∧
    ∀ t : TimeInterval τ,
      x t = x (initTime hτ) +
        ∫ s in (0 : ℝ)..(t : ℝ), (matCLM A (trajAt hτ x s) + g (trajAt hτ x s) + u s)

theorem isCaratheodorySolution_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) :
    IsCaratheodorySolution hτ A g u x =
      (IntegrableOn (fun s ↦ g (trajAt hτ x s) + u s) (Set.Icc 0 τ) volume ∧
        ∀ t : TimeInterval τ,
          x t = x (initTime hτ) +
            ∫ s in (0 : ℝ)..(t : ℝ), (matCLM A (trajAt hτ x s) + g (trajAt hτ x s) + u s)) := by
  rfl

/-- Variation-of-constants integral equation (1.3):
$x(t) = e^{tA} x(0) + \int_0^t e^{(t-s)A} [g(x(s)) + u(s)] \, ds$ for all $t \in [0, \tau]$. -/
def IsVariationOfConstantsSolution {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) : Prop :=
  IntegrableOn (fun s ↦ g (trajAt hτ x s) + u s) (Set.Icc 0 τ) volume ∧
    ∀ t : TimeInterval τ,
      x t = matExpCLM A (t : ℝ) (x (initTime hτ)) +
        ∫ s in (0 : ℝ)..(t : ℝ), matExpCLM A ((t : ℝ) - s) (g (trajAt hτ x s) + u s)

theorem isVariationOfConstantsSolution_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) :
    IsVariationOfConstantsSolution hτ A g u x =
      (IntegrableOn (fun s ↦ g (trajAt hτ x s) + u s) (Set.Icc 0 τ) volume ∧
        ∀ t : TimeInterval τ,
          x t = matExpCLM A (t : ℝ) (x (initTime hτ)) +
            ∫ s in (0 : ℝ)..(t : ℝ), matExpCLM A ((t : ℝ) - s) (g (trajAt hτ x s) + u s)) := by
  rfl

private noncomputable def toPiCLM (n : ℕ) : StateVec n →L[ℝ] (Fin n → ℝ) :=
  (EuclideanSpace.equiv (Fin n) ℝ : StateVec n →L[ℝ] (Fin n → ℝ))

private noncomputable def ofPiCLM (n : ℕ) : (Fin n → ℝ) →L[ℝ] StateVec n :=
  ((EuclideanSpace.equiv (Fin n) ℝ).symm : (Fin n → ℝ) →L[ℝ] StateVec n)

@[simp]
private lemma toPiCLM_apply {n : ℕ} (v : StateVec n) : toPiCLM n v = v.ofLp := by rfl

@[simp]
private lemma ofPiCLM_apply {n : ℕ} (v : Fin n → ℝ) : ofPiCLM n v = WithLp.toLp 2 v := by rfl

private lemma intervalIntegrable_of_integrableOn_Icc {E : Type*} [NormedAddCommGroup E]
    {τ : ℝ} {f : ℝ → E} (hf : IntegrableOn f (Set.Icc 0 τ) volume) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 τ) (hb : b ∈ Set.Icc 0 τ) :
    IntervalIntegrable f volume a b :=
  (hf.mono_set (Set.uIcc_subset_Icc ha hb)).intervalIntegrable

private lemma intervalIntegrable_exp_mulVec {n : ℕ} {τ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) {f : ℝ → StateVec n}
    (hf : IntegrableOn f (Set.Icc 0 τ) volume) (t : ℝ) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 τ) (hb : b ∈ Set.Icc 0 τ) :
    IntervalIntegrable (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (f s).ofLp) volume a b := by
  have hf_ab : IntervalIntegrable (fun s ↦ (f s).ofLp) volume a b :=
    intervalIntegrable_of_integrableOn_Icc ((toPiCLM n).integrable_comp hf) ha hb
  have heq : (fun s ↦ NormedSpace.exp ((t - s) • A) *ᵥ (f s).ofLp) =
      ∑ i : Fin n, ∑ j : Fin n,
        fun s ↦ (matExp A (t - s)) i j • Pi.single (M := fun _ : Fin n ↦ ℝ) i ((f s).ofLp j) := by
    ext s i
    simp [matExp, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [heq]
  refine IntervalIntegrable.sum Finset.univ fun i _ ↦ ?_
  refine IntervalIntegrable.sum Finset.univ fun j _ ↦ ?_
  have hMij : ContinuousOn (fun s ↦ (matExp A (t - s)) i j) (Set.uIcc a b) :=
    (((continuous_apply j).comp
      (continuous_apply i : Continuous fun N : Matrix (Fin n) (Fin n) ℝ ↦ N i)).comp
        ((continuous_matExp A).comp (continuous_const.sub continuous_id))).continuousOn
  let L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ) :=
    (LinearMap.single ℝ (fun _ : Fin n ↦ ℝ) i).toContinuousLinearMap.comp
      (ContinuousLinearMap.proj (R := ℝ) j)
  have hfij : IntervalIntegrable
      (fun s ↦ Pi.single (M := fun _ : Fin n ↦ ℝ) i ((f s).ofLp j)) volume a b :=
    ⟨L.integrable_comp hf_ab.1, L.integrable_comp hf_ab.2⟩
  exact hfij.continuousOn_smul hMij

private lemma intervalIntegrable_exp_clm_apply {n : ℕ} {τ : ℝ}
    (A : Matrix (Fin n) (Fin n) ℝ) {f : ℝ → StateVec n}
    (hf : IntegrableOn f (Set.Icc 0 τ) volume) (t : ℝ) {a b : ℝ}
    (ha : a ∈ Set.Icc 0 τ) (hb : b ∈ Set.Icc 0 τ) :
    IntervalIntegrable (fun s ↦ matExpCLM A (t - s) (f s)) volume a b := by
  have hint := intervalIntegrable_exp_mulVec A hf t ha hb
  exact ⟨(ofPiCLM n).integrable_comp hint.1, (ofPiCLM n).integrable_comp hint.2⟩

private lemma toLp_linearVariationOfConstants_eq {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {f : ℝ → StateVec n}
    (hf : IntegrableOn f (Set.Icc 0 τ) volume) (x₀ : StateVec n) (t : TimeInterval τ) :
    WithLp.toLp 2 (Matrix.linearVariationOfConstants A (fun s ↦ (f s).ofLp) 0 x₀.ofLp (t : ℝ)) =
      matExpCLM A (t : ℝ) x₀ + ∫ s in (0 : ℝ)..(t : ℝ), matExpCLM A ((t : ℝ) - s) (f s) := by
  rw [Matrix.linearVariationOfConstants_def]
  change ofPiCLM n (NormedSpace.exp (((t : ℝ) - 0) • A) *ᵥ x₀.ofLp +
    ∫ s in (0 : ℝ)..(t : ℝ), NormedSpace.exp (((t : ℝ) - s) • A) *ᵥ (f s).ofLp) = _
  rw [map_add, sub_zero]
  congr 1
  have hint : IntervalIntegrable
      (fun s ↦ NormedSpace.exp (((t : ℝ) - s) • A) *ᵥ (f s).ofLp) volume 0 (t : ℝ) :=
    intervalIntegrable_exp_mulVec A hf (t : ℝ) (Set.left_mem_Icc.mpr hτ) t.2
  rw [← (ofPiCLM n).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr fun s _ ↦ ?_
  change WithLp.toLp 2 (NormedSpace.exp (((t : ℝ) - s) • A) *ᵥ (f s).ofLp) = _
  rw [← matCLM_toLp]; rfl

/-- **Equivalence of the Carathéodory integral equation and variation of constants (1.3)**:
a continuous trajectory $x \in C([0, \tau]; \mathbb{R}^n)$ satisfies the Carathéodory integral
equation of (1.1) if and only if it satisfies the variation-of-constants equation (1.3). -/
theorem isCaratheodorySolution_iff_isVariationOfConstantsSolution {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) :
    IsCaratheodorySolution hτ A g u x ↔ IsVariationOfConstantsSolution hτ A g u x := by
  let f : ℝ → StateVec n := fun s ↦ g (trajAt hτ x s) + u s
  refine ⟨fun ⟨hint, hsol⟩ ↦ ⟨hint, fun t ↦ ?_⟩, fun ⟨hint, hvoc⟩ ↦ ⟨hint, fun t ↦ ?_⟩⟩
  · have hf_int : IntervalIntegrable (fun s ↦ (f s).ofLp) volume 0 τ :=
      intervalIntegrable_of_integrableOn_Icc ((toPiCLM n).integrable_comp hint)
        (Set.left_mem_Icc.mpr hτ) (Set.right_mem_Icc.mpr hτ)
    have hx_cont : ContinuousOn (fun s ↦ (trajAt hτ x s).ofLp) (Set.Icc 0 τ) :=
      ((toPiCLM n).continuous.comp (continuous_trajAt hτ x)).continuousOn
    have hx_eq : ∀ s ∈ Set.Icc 0 τ, (trajAt hτ x s).ofLp = (trajAt hτ x 0).ofLp +
        ∫ r in (0 : ℝ)..s, (A *ᵥ (trajAt hτ x r).ofLp + (f r).ofLp) := fun s hs ↦ by
      have hts := hsol ⟨s, hs⟩
      rw [trajAt_of_mem hτ x hs, trajAt_zero_time hτ x]
      have he := congrArg (toPiCLM n) hts
      rw [map_add] at he
      have hint_s : IntervalIntegrable
          (fun r ↦ matCLM A (trajAt hτ x r) + g (trajAt hτ x r) + u r) volume 0 s := by
        have hA_int : IntegrableOn (fun r ↦ matCLM A (trajAt hτ x r)) (Set.Icc 0 τ) volume :=
          ((matCLM A).continuous.comp (continuous_trajAt hτ x)).continuousOn.integrableOn_Icc
        have hsum_int : IntegrableOn
            (fun r ↦ matCLM A (trajAt hτ x r) + g (trajAt hτ x r) + u r)
            (Set.Icc 0 τ) volume := by
          convert hA_int.add hint using 1
          ext r; simp [add_assoc]
        exact intervalIntegrable_of_integrableOn_Icc hsum_int (Set.left_mem_Icc.mpr hτ) hs
      rw [← (toPiCLM n).intervalIntegral_comp_comm hint_s] at he
      exact he.trans (congrArg ((x (initTime hτ)).ofLp + ·)
        (intervalIntegral.integral_congr fun r _ ↦ by
          change (matCLM A (trajAt hτ x r) + g (trajAt hτ x r) + u r).ofLp =
            A *ᵥ (trajAt hτ x r).ofLp + (f r).ofLp
          rw [WithLp.ofLp_add, WithLp.ofLp_add, ofLp_matCLM_apply, add_assoc]
          rfl))
    have hvoc_t := Matrix.eq_linearVariationOfConstants_of_integralEq hτ hx_cont hf_int hx_eq
      (t : ℝ) t.2
    have h1 := congrArg (WithLp.toLp 2) hvoc_t
    rw [trajAt_zero_time hτ x] at h1
    have h2 := toLp_linearVariationOfConstants_eq hτ A hint (x (initTime hτ)) t
    simpa [trajAt_coe, f] using h1.trans h2
  · have hf_int : IntervalIntegrable (fun s ↦ (f s).ofLp) volume 0 τ :=
      intervalIntegrable_of_integrableOn_Icc ((toPiCLM n).integrable_comp hint)
        (Set.left_mem_Icc.mpr hτ) (Set.right_mem_Icc.mpr hτ)
    have hlin_eq : ∀ s ∈ Set.Icc 0 τ, (trajAt hτ x s).ofLp =
        Matrix.linearVariationOfConstants A (fun r ↦ (f r).ofLp) 0 (x (initTime hτ)).ofLp s :=
      fun s hs ↦ by
        have h1 := hvoc ⟨s, hs⟩
        have h2 := toLp_linearVariationOfConstants_eq hτ A hint (x (initTime hτ)) ⟨s, hs⟩
        rw [trajAt_of_mem hτ x hs]
        exact congrArg WithLp.ofLp (h1.trans h2.symm)
    have hint_t := Matrix.integralEq_linearVariationOfConstants A (x (initTime hτ)).ofLp hτ
      hf_int (t : ℝ) t.2
    rw [← hlin_eq (t : ℝ) t.2] at hint_t
    have hcong : ∫ s in (0 : ℝ)..(t : ℝ),
        (A *ᵥ Matrix.linearVariationOfConstants A (fun r ↦ (f r).ofLp) 0
          (x (initTime hτ)).ofLp s + (f s).ofLp) =
        ∫ s in (0 : ℝ)..(t : ℝ), (A *ᵥ (trajAt hτ x s).ofLp + (f s).ofLp) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      have hs' : s ∈ Set.Icc 0 τ := Set.uIcc_subset_Icc (Set.left_mem_Icc.mpr hτ) t.2 hs
      rw [hlin_eq s hs']
    rw [hcong] at hint_t
    have htoLp := congrArg (ofPiCLM n) hint_t
    rw [map_add] at htoLp
    have hint_rhs : IntervalIntegrable
        (fun s ↦ A *ᵥ (trajAt hτ x s).ofLp + (f s).ofLp) volume 0 (t : ℝ) := by
      have hA_cont : Continuous (fun s ↦ A *ᵥ (trajAt hτ x s).ofLp) :=
        ((toPiCLM n).continuous.comp
          ((matCLM A).continuous.comp (continuous_trajAt hτ x)))
      exact (hA_cont.intervalIntegrable 0 (t : ℝ)).add
        (intervalIntegrable_of_integrableOn_Icc ((toPiCLM n).integrable_comp hint)
          (Set.left_mem_Icc.mpr hτ) t.2)
    rw [← (ofPiCLM n).intervalIntegral_comp_comm hint_rhs] at htoLp
    rw [ofPiCLM_apply, trajAt_coe] at htoLp
    refine htoLp.trans (congrArg (x (initTime hτ) + ·)
      (intervalIntegral.integral_congr fun s _ ↦ ?_))
    rw [ofPiCLM_apply, WithLp.toLp_add, ← matCLM_toLp]
    simp [f, add_assoc]

/-- Periodic boundary condition (1.2): $x(\tau) = x(0)$. -/
def SatisfiesPeriodicBC {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : TrajSpace n τ) : Prop :=
  x (finalTime hτ) = x (initTime hτ)

theorem satisfiesPeriodicBC_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : TrajSpace n τ) :
    SatisfiesPeriodicBC hτ x = (x (finalTime hτ) = x (initTime hτ)) := by rfl

@[simp]
theorem satisfiesPeriodicBC_iff {n : ℕ} {τ : ℝ} {hτ : 0 ≤ τ} {x : TrajSpace n τ} :
    SatisfiesPeriodicBC hτ x ↔ x (finalTime hτ) = x (initTime hτ) := by rfl

/-- Dominant linearization / nonresonance assumption $(A1)$: $\det(e^{-\tau A} - I) \neq 0$. -/
def HasNonresonantPeriod {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) : Prop :=
  (matExp A (-τ) - 1).det ≠ 0

theorem hasNonresonantPeriod_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (τ : ℝ) :
    HasNonresonantPeriod A τ = ((matExp A (-τ) - 1).det ≠ 0) := by rfl

@[simp]
theorem hasNonresonantPeriod_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {τ : ℝ} :
    HasNonresonantPeriod A τ ↔ (matExp A (-τ) - 1).det ≠ 0 := by rfl

/-- Initial value representation (1.4) for a $\tau$-periodic trajectory:
$x_0 = (e^{-\tau A} - I)^{-1} \int_0^\tau e^{-sA} [g(x(s)) + u(s)] \, ds$. -/
noncomputable def periodicInitialValue {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) : StateVec n :=
  matCLM (matExp A (-τ) - 1)⁻¹
    (∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (g (trajAt hτ x s) + u s))

theorem periodicInitialValue_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (g : StateVec n → StateVec n) (u : ℝ → StateVec n)
    (x : TrajSpace n τ) :
    periodicInitialValue hτ A g u x =
      matCLM (matExp A (-τ) - 1)⁻¹
        (∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (g (trajAt hτ x s) + u s)) := by rfl

/-- **Initial value formula (1.4)**: if $x$ is a Carathéodory solution of (1.1)–(1.2) on $[0, \tau]$
and assumption $(A1)$ holds, then $x(0)$ is given by formula (1.4) (`periodicInitialValue`). -/
theorem init_eq_periodicInitialValue_of_periodic_solution {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    {A : Matrix (Fin n) (Fin n) ℝ} {g : StateVec n → StateVec n} {u : ℝ → StateVec n}
    {x : TrajSpace n τ} (hA1 : HasNonresonantPeriod A τ)
    (hsol : IsCaratheodorySolution hτ A g u x) (hper : SatisfiesPeriodicBC hτ x) :
    x (initTime hτ) = periodicInitialValue hτ A g u x := by
  obtain ⟨hint, hvoc⟩ :=
    (isCaratheodorySolution_iff_isVariationOfConstantsSolution hτ A g u x).mp hsol
  have hτ_eq := hvoc (finalTime hτ)
  rw [satisfiesPeriodicBC_iff.mp hper, coe_finalTime] at hτ_eq
  have hmul := congrArg (matExpCLM A (-τ)) hτ_eq
  rw [map_add, matExpCLM_neg_apply_self] at hmul
  have hint_exp : IntervalIntegrable
      (fun s ↦ matExpCLM A (τ - s) (g (trajAt hτ x s) + u s)) volume 0 τ :=
    intervalIntegrable_exp_clm_apply A hint τ
      (Set.left_mem_Icc.mpr hτ) (Set.right_mem_Icc.mpr hτ)
  rw [← (matExpCLM A (-τ)).intervalIntegral_comp_comm hint_exp] at hmul
  have hcong : ∫ s in (0 : ℝ)..τ,
      matExpCLM A (-τ) (matExpCLM A (τ - s) (g (trajAt hτ x s) + u s)) =
      ∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (g (trajAt hτ x s) + u s) := by
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [← matExpCLM_add_apply, show -τ + (τ - s) = -s by ring]
  rw [hcong] at hmul
  have hsub : matCLM (matExp A (-τ) - 1) (x (initTime hτ)) =
      ∫ s in (0 : ℝ)..τ, matExpCLM A (-s) (g (trajAt hτ x s) + u s) := by
    rw [matCLM_sub, sub_apply, matCLM_one, ContinuousLinearMap.id_apply]
    exact sub_eq_of_eq_add' hmul
  rw [periodicInitialValue, ← hsub, ← matCLM_mul_apply,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA1), matCLM_one,
    ContinuousLinearMap.id_apply]

/-! ### Section 2: General Affine Boundary Conditions and Simple Iteration Operator -/

/-- General affine boundary condition (2.1): $\mathcal{B}(x) = \beta$. -/
def SatisfiesAffineBC {n : ℕ} {τ : ℝ}
    (B : TrajSpace n τ →L[ℝ] StateVec n) (β : StateVec n) (x : TrajSpace n τ) : Prop :=
  B x = β

theorem satisfiesAffineBC_def {n : ℕ} {τ : ℝ}
    (B : TrajSpace n τ →L[ℝ] StateVec n) (β : StateVec n) (x : TrajSpace n τ) :
    SatisfiesAffineBC B β x = (B x = β) := by rfl

@[simp]
theorem satisfiesAffineBC_iff {n : ℕ} {τ : ℝ}
    {B : TrajSpace n τ →L[ℝ] StateVec n} {β : StateVec n} {x : TrajSpace n τ} :
    SatisfiesAffineBC B β x ↔ B x = β := by rfl

/-- Periodic boundary operator $\mathcal{B}(x) = x(\tau) - x(0)$ from (2.2). -/
noncomputable def periodicBoundaryFunctional {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    TrajSpace n τ →L[ℝ] StateVec n :=
  evalTrajCLM (finalTime hτ) - evalTrajCLM (initTime hτ)

theorem periodicBoundaryFunctional_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) :
    periodicBoundaryFunctional (n := n) hτ =
      evalTrajCLM (finalTime hτ) - evalTrajCLM (initTime hτ) := by rfl

@[simp]
theorem periodicBoundaryFunctional_apply {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (x : TrajSpace n τ) :
    periodicBoundaryFunctional hτ x = x (finalTime hτ) - x (initTime hτ) := by rfl

theorem satisfiesAffineBC_periodicBoundaryFunctional_zero_iff {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (x : TrajSpace n τ) :
    SatisfiesAffineBC (periodicBoundaryFunctional hτ) 0 x ↔ SatisfiesPeriodicBC hτ x := by
  simp [SatisfiesAffineBC, SatisfiesPeriodicBC, sub_eq_zero]

/-- Continuous linear map $\xi_0 \mapsto (t \mapsto e^{tA} \xi_0)$ from $\mathbb{R}^n$ into
$X = C([0, \tau]; \mathbb{R}^n)$. -/
noncomputable def expTrajCLM {n : ℕ} {τ : ℝ} (A : Matrix (Fin n) (Fin n) ℝ) :
    StateVec n →L[ℝ] TrajSpace n τ :=
  LinearMap.mkContinuous
    { toFun := fun ξ₀ ↦
        ⟨fun t ↦ matExpCLM A (t : ℝ) ξ₀,
          ((continuous_matExpCLM A).comp continuous_subtype_val).clm_apply continuous_const⟩
      map_add' := fun ξ₁ ξ₂ ↦ by ext t; simp
      map_smul' := fun c ξ ↦ by ext t; simp }
    (⨆ t : TimeInterval τ, ‖matExpCLM A (t : ℝ)‖)
    (fun ξ₀ ↦ by
      by_cases hne : (Set.Icc (0 : ℝ) τ).Nonempty
      · have hne' : Nonempty (TimeInterval τ) := hne.to_subtype
        have hbdd : BddAbove (Set.range fun t : TimeInterval τ ↦ ‖matExpCLM A (t : ℝ)‖) :=
          (isCompact_range
            (((continuous_matExpCLM A).comp continuous_subtype_val).norm)).bddAbove
        have hC0 : 0 ≤ ⨆ t : TimeInterval τ, ‖matExpCLM A (t : ℝ)‖ :=
          le_ciSup_of_le hbdd ⟨hne.some, hne.some_mem⟩ (norm_nonneg _)
        refine (ContinuousMap.norm_le _ (mul_nonneg hC0 (norm_nonneg ξ₀))).mpr fun t ↦ ?_
        exact ((matExpCLM A (t : ℝ)).le_opNorm ξ₀).trans
          (mul_le_mul_of_nonneg_right (le_ciSup hbdd t) (norm_nonneg ξ₀))
      · have hempty : IsEmpty (TimeInterval τ) := ⟨fun t ↦ hne ⟨t.1, t.2⟩⟩
        have h0 : (⨆ t : TimeInterval τ, ‖matExpCLM A (t : ℝ)‖) = 0 := by
          simp
        rw [h0, zero_mul]
        exact (ContinuousMap.norm_le _ le_rfl).mpr fun t ↦ (hempty.false t).elim)

@[simp]
theorem expTrajCLM_apply {n : ℕ} {τ : ℝ} (A : Matrix (Fin n) (Fin n) ℝ) (ξ₀ : StateVec n)
    (t : TimeInterval τ) :
    expTrajCLM A ξ₀ t = matExpCLM A (t : ℝ) ξ₀ := by rfl

/-- Constant $n \times n$ matrix $\mathcal{B}_\tau = \mathcal{B}(e^{tA})$ representing the action
of $\mathcal{B}$ on homogeneous exponential trajectories $\xi(t) = e^{tA} \xi_0$. -/
noncomputable def boundaryMatrix {n : ℕ} {τ : ℝ}
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  matFromCLM (B.comp (expTrajCLM A))

theorem boundaryMatrix_def {n : ℕ} {τ : ℝ}
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ) :
    boundaryMatrix B A = matFromCLM (B.comp (expTrajCLM A)) := by rfl

@[simp]
theorem matCLM_boundaryMatrix_apply {n : ℕ} {τ : ℝ}
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ) (ξ₀ : StateVec n) :
    matCLM (boundaryMatrix B A) ξ₀ = B (expTrajCLM A ξ₀) := by
  simp [boundaryMatrix]

/-- Norm of the restriction of $\mathcal{B}$ to $\mathring{X} = \{x \in X \mid x(0) = 0\}$:
$\|\mathcal{B}\|_0 := \sup_{x \in \mathring{X},\, \|x\| \le 1} \|\mathcal{B}(x)\|$. -/
noncomputable def restrictedBoundaryNorm {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ zeroInitSubspace n τ hτ, ‖x‖ ≤ 1 ∧ r = ‖B x‖}

theorem restrictedBoundaryNorm_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) :
    restrictedBoundaryNorm hτ B =
      sSup {r : ℝ | ∃ x ∈ zeroInitSubspace n τ hτ, ‖x‖ ≤ 1 ∧ r = ‖B x‖} := by rfl

private lemma bddAbove_restrictedBoundarySet {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) :
    BddAbove {r : ℝ | ∃ x ∈ zeroInitSubspace n τ hτ, ‖x‖ ≤ 1 ∧ r = ‖B x‖} := by
  refine ⟨‖B‖, ?_⟩
  rintro r ⟨x, -, hx1, rfl⟩
  exact (B.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg B) hx1)

private lemma zero_mem_restrictedBoundarySet {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) :
    (0 : ℝ) ∈ {r : ℝ | ∃ x ∈ zeroInitSubspace n τ hτ, ‖x‖ ≤ 1 ∧ r = ‖B x‖} :=
  ⟨0, Submodule.zero_mem _, by simp, by simp⟩

theorem restrictedBoundaryNorm_nonneg {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) :
    0 ≤ restrictedBoundaryNorm hτ B :=
  le_csSup (bddAbove_restrictedBoundarySet hτ B) (zero_mem_restrictedBoundarySet hτ B)

theorem restrictedBoundaryNorm_le_opNorm {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) :
    restrictedBoundaryNorm hτ B ≤ ‖B‖ := by
  refine csSup_le ⟨0, zero_mem_restrictedBoundarySet hτ B⟩ ?_
  rintro r ⟨x, -, hx1, rfl⟩
  exact (B.le_opNorm x).trans (mul_le_of_le_one_right (norm_nonneg B) hx1)

theorem norm_apply_le_restrictedBoundaryNorm_mul {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) {x : TrajSpace n τ} (hx : x (initTime hτ) = 0) :
    ‖B x‖ ≤ restrictedBoundaryNorm hτ B * ‖x‖ := by
  by_cases hnorm : ‖x‖ = 0
  · simp [norm_eq_zero.mp hnorm]
  · have hpos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hnorm)
    let y : TrajSpace n τ := ‖x‖⁻¹ • x
    have hy0 : y ∈ zeroInitSubspace n τ hτ :=
      Submodule.smul_mem (zeroInitSubspace n τ hτ) ‖x‖⁻¹ hx
    have hy_norm : ‖y‖ ≤ 1 := by
      simp only [y, norm_smul, norm_inv, norm_norm]
      exact le_of_eq (inv_mul_cancel₀ hnorm)
    have hmem : ‖B y‖ ∈ {r : ℝ | ∃ z ∈ zeroInitSubspace n τ hτ, ‖z‖ ≤ 1 ∧ r = ‖B z‖} :=
      ⟨y, hy0, hy_norm, rfl⟩
    have hle : ‖B y‖ ≤ restrictedBoundaryNorm hτ B :=
      le_csSup (bddAbove_restrictedBoundarySet hτ B) hmem
    have hBy : ‖B y‖ = ‖x‖⁻¹ * ‖B x‖ := by
      simp [y, map_smul, norm_smul]
    rw [hBy, inv_mul_le_iff₀ hpos] at hle
    rwa [mul_comm] at hle

/-- Convolution trajectory $t \mapsto \int_0^t e^{(t-s)A} f(s) \, ds$ as an element of
$X = C([0, \tau]; \mathbb{R}^n)$ when $f$ is integrable on $[0, \tau]$ (and $0$ otherwise). -/
noncomputable def volterraForcingTraj {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → StateVec n) : TrajSpace n τ := by
  classical
  exact if hf : IntegrableOn f (Set.Icc 0 τ) volume then
    ⟨fun t ↦ ∫ s in (0 : ℝ)..(t : ℝ), matExpCLM A ((t : ℝ) - s) (f s), by
      have hf_lp : IntervalIntegrable (fun s ↦ (f s).ofLp) volume 0 τ :=
        intervalIntegrable_of_integrableOn_Icc ((toPiCLM n).integrable_comp hf)
          (Set.left_mem_Icc.mpr hτ) (Set.right_mem_Icc.mpr hτ)
      have hcont_voc := Matrix.continuousOn_linearVariationOfConstants A (0 : Fin n → ℝ) hτ hf_lp
      have hcont_sub : Continuous
          (fun t : TimeInterval τ ↦
            WithLp.toLp 2
              (Matrix.linearVariationOfConstants A (fun s ↦ (f s).ofLp) 0 (0 : StateVec n).ofLp
                (t : ℝ))) :=
        (ofPiCLM n).continuous.comp
          (hcont_voc.comp_continuous continuous_subtype_val fun t ↦ t.2)
      refine hcont_sub.congr fun t ↦ ?_
      rw [toLp_linearVariationOfConstants_eq hτ A hf 0 t, map_zero, zero_add]⟩
  else 0

theorem volterraForcingTraj_apply_of_integrableOn {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) {f : ℝ → StateVec n}
    (hf : IntegrableOn f (Set.Icc 0 τ) volume) (t : TimeInterval τ) :
    volterraForcingTraj hτ A f t =
      ∫ s in (0 : ℝ)..(t : ℝ), matExpCLM A ((t : ℝ) - s) (f s) := by
  unfold volterraForcingTraj
  rw [dite_eq_left_of_eq_true (eq_true hf)]
  rfl

@[simp]
theorem volterraForcingTraj_initTime {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (A : Matrix (Fin n) (Fin n) ℝ) (f : ℝ → StateVec n) :
    volterraForcingTraj hτ A f (initTime hτ) = 0 := by
  unfold volterraForcingTraj
  split_ifs with hf
  · change ∫ s in (0 : ℝ)..((initTime hτ : TimeInterval τ) : ℝ),
        matExpCLM A (((initTime hτ : TimeInterval τ) : ℝ) - s) (f s) = 0
    rw [coe_initTime, intervalIntegral.integral_same]
  · rfl

/-- Vector functional $c : X_D \to \mathbb{R}^n$ from equation (2.4):
$c(x) = \mathcal{B}_\tau^{-1} \beta - \mathcal{B}_\tau^{-1} \mathcal{B}\left(t \mapsto
\int_0^t e^{(t-s)A} [g(x(s)) + u(s)] \, ds\right)$. -/
noncomputable def boundaryConstFunctional {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (β : StateVec n)
    (x : TrajSpace n τ) : StateVec n :=
  matCLM (boundaryMatrix B A)⁻¹ β -
    matCLM (boundaryMatrix B A)⁻¹
      (B (volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s)))

theorem boundaryConstFunctional_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (β : StateVec n)
    (x : TrajSpace n τ) :
    boundaryConstFunctional hτ B A g u β x =
      matCLM (boundaryMatrix B A)⁻¹ β -
        matCLM (boundaryMatrix B A)⁻¹
          (B (volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s))) := by rfl

/-- Nonlinear generating operator $\mathcal{F} : X_D \to X$ from equation (2.3):
$\mathcal{F}(x)(t) = e^{tA} c(x) + \int_0^t e^{(t-s)A} [g(x(s)) + u(s)] \, ds$. -/
noncomputable def picardBoundaryOperator {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (β : StateVec n)
    (x : TrajSpace n τ) : TrajSpace n τ :=
  expTrajCLM A (boundaryConstFunctional hτ B A g u β x) +
    volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s)

theorem picardBoundaryOperator_def {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (β : StateVec n)
    (x : TrajSpace n τ) :
    picardBoundaryOperator hτ B A g u β x =
      expTrajCLM A (boundaryConstFunctional hτ B A g u β x) +
        volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s) := by rfl

@[simp]
theorem picardBoundaryOperator_initTime {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (β : StateVec n)
    (x : TrajSpace n τ) :
    picardBoundaryOperator hτ B A g u β x (initTime hτ) =
      boundaryConstFunctional hτ B A g u β x := by
  change expTrajCLM A (boundaryConstFunctional hτ B A g u β x) (initTime hτ) +
    volterraForcingTraj hτ A (fun s ↦ g (trajAt hτ x s) + u s) (initTime hτ) = _
  rw [volterraForcingTraj_initTime, add_zero, expTrajCLM_apply, coe_initTime,
    matExpCLM_zero, ContinuousLinearMap.id_apply]

/-- Simple iteration sequence $x^{(k)} = \mathcal{F}(x^{(k-1)})$ for $k = 1, 2, \dots$ starting
from $x^{(0)}$. -/
noncomputable def simpleIterSeq {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (β : StateVec n)
    (x₀ : TrajSpace n τ) : ℕ → TrajSpace n τ
  | 0 => x₀
  | k + 1 => picardBoundaryOperator hτ B A g u β (simpleIterSeq hτ B A g u β x₀ k)

@[simp]
theorem simpleIterSeq_zero {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (β : StateVec n)
    (x₀ : TrajSpace n τ) :
    simpleIterSeq hτ B A g u β x₀ 0 = x₀ := by rfl

@[simp]
theorem simpleIterSeq_succ {n : ℕ} {τ : ℝ} (hτ : 0 ≤ τ)
    (B : TrajSpace n τ →L[ℝ] StateVec n) (A : Matrix (Fin n) (Fin n) ℝ)
    (g : StateVec n → StateVec n) (u : ℝ → StateVec n) (β : StateVec n)
    (x₀ : TrajSpace n τ) (k : ℕ) :
    simpleIterSeq hτ B A g u β x₀ (k + 1) =
      picardBoundaryOperator hτ B A g u β (simpleIterSeq hτ B A g u β x₀ k) := by rfl

/-! ### LTV State-Transition Matrix -/

section LtvStateTransition

private lemma isCaratheodoryLipschitzOn_leftMul {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) {a b : ℝ} (hab : a ≤ b) :
    ODE.IsCaratheodoryLipschitzOn (fun r X ↦ A r * X) a b (fun r ↦ ‖A r‖) := by
  refine ⟨hab, hA.norm.continuousOn.integrableOn_Icc,
    Filter.Eventually.of_forall fun _ ↦ norm_nonneg _,
    fun X ↦ (hA.mul continuous_const).continuousOn.aestronglyMeasurable measurableSet_Icc,
    ?_, Filter.Eventually.of_forall fun r X Y ↦ ?_⟩
  · simpa only [Matrix.mul_zero] using integrableOn_zero
  · rw [← Matrix.mul_sub]
    exact norm_mul_le (A r) (X - Y)

/-- State-transition matrix $\Phi_A(t, s)$ solving $\partial_t \Phi_A(t, s) = A(t) \Phi_A(t, s)$
with $\Phi_A(s, s) = I$ for a continuous matrix-valued generator $A : \mathbb{R} \to \mathbb{R}^{n
\times n}$. -/
noncomputable def ltvStateTransition {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ)
    (t s : ℝ) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact if hA : Continuous A then
    if hst : s ≤ t then
      (isCaratheodoryLipschitzOn_leftMul hA hst).forwardSol 1 t
    else
      (isCaratheodoryLipschitzOn_leftMul hA (le_of_not_ge hst)).backwardSol 1 t
  else 1

theorem ltvStateTransition_self {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) (s : ℝ) :
    ltvStateTransition A s s = 1 := by
  unfold ltvStateTransition
  split_ifs with hA hss
  · exact (isCaratheodoryLipschitzOn_leftMul hA hss).forwardSol_initial 1
  · exact absurd le_rfl hss
  · rfl

theorem ltvStateTransition_zero_zero {n : ℕ} (A : ℝ → Matrix (Fin n) (Fin n) ℝ) :
    ltvStateTransition A 0 0 = 1 :=
  ltvStateTransition_self A 0

private lemma ltvStateTransition_eq_forwardSol {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) {s b t : ℝ}
    (hsb : s ≤ b) (ht : t ∈ Set.Icc s b) :
    ltvStateTransition A t s =
      (isCaratheodoryLipschitzOn_leftMul hA hsb).forwardSol 1 t := by
  have hst : s ≤ t := ht.1
  have hltv : ltvStateTransition A t s =
      (isCaratheodoryLipschitzOn_leftMul hA hst).forwardSol 1 t := by
    unfold ltvStateTransition
    simp only [hA, hst, ↓reduceDIte]
  rw [hltv]
  let hf_sb := isCaratheodoryLipschitzOn_leftMul hA hsb
  let hf_st := isCaratheodoryLipschitzOn_leftMul hA hst
  have heq := hf_st.eqOn_forwardSol_of_eq_add_intervalIntegral
    ((hf_sb.continuousOn_forwardSol 1).mono (Set.Icc_subset_Icc_right ht.2))
    (fun r hr ↦ hf_sb.forwardSol_eq_add_intervalIntegral 1 r ⟨hr.1, hr.2.trans ht.2⟩)
  exact (heq (Set.right_mem_Icc.mpr hst)).symm

private lemma ltvStateTransition_eq_backwardSol {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) {a s t : ℝ}
    (has : a ≤ s) (ht : t ∈ Set.Icc a s) :
    ltvStateTransition A t s =
      (isCaratheodoryLipschitzOn_leftMul hA has).backwardSol 1 t := by
  by_cases hst : s ≤ t
  · have hts : t = s := le_antisymm ht.2 hst
    subst hts
    rw [ltvStateTransition_self,
      (isCaratheodoryLipschitzOn_leftMul hA has).backwardSol_terminal]
  · have hts : t ≤ s := ht.2
    have hltv : ltvStateTransition A t s =
        (isCaratheodoryLipschitzOn_leftMul hA hts).backwardSol 1 t := by
      unfold ltvStateTransition
      simp only [hA, hst, ↓reduceDIte]
    rw [hltv]
    let hf_as := isCaratheodoryLipschitzOn_leftMul hA has
    let hf_ts := isCaratheodoryLipschitzOn_leftMul hA hts
    have heq := hf_ts.eqOn_backwardSol_of_eq_sub_intervalIntegral
      ((hf_as.continuousOn_backwardSol 1).mono (Set.Icc_subset_Icc_left ht.1))
      (fun r hr ↦ hf_as.backwardSol_eq_sub_intervalIntegral 1 r ⟨ht.1.trans hr.1, hr.2⟩)
    exact (heq (Set.left_mem_Icc.mpr hts)).symm

theorem continuous_ltvStateTransition {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (s : ℝ) :
    Continuous (fun t ↦ ltvStateTransition A t s) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  let a := min t₀ s - 1
  let b := max t₀ s + 1
  have has : a ≤ s := by linarith [min_le_right t₀ s]
  have hsb : s ≤ b := by linarith [le_max_right t₀ s]
  have hcont_left : ContinuousOn (fun t ↦ ltvStateTransition A t s) (Set.Icc a s) :=
    ((isCaratheodoryLipschitzOn_leftMul hA has).continuousOn_backwardSol 1).congr
      fun t ht ↦ ltvStateTransition_eq_backwardSol hA has ht
  have hcont_right : ContinuousOn (fun t ↦ ltvStateTransition A t s) (Set.Icc s b) :=
    ((isCaratheodoryLipschitzOn_leftMul hA hsb).continuousOn_forwardSol 1).congr
      fun t ht ↦ ltvStateTransition_eq_forwardSol hA hsb ht
  have hcont_ab : ContinuousOn (fun t ↦ ltvStateTransition A t s) (Set.Icc a b) := by
    have hunion : Set.Icc a b = Set.Icc a s ∪ Set.Icc s b :=
      (Set.Icc_union_Icc_eq_Icc has hsb).symm
    rw [hunion]
    exact hcont_left.union_of_isClosed hcont_right isClosed_Icc isClosed_Icc
  refine hcont_ab.continuousAt (Icc_mem_nhds ?_ ?_)
  · linarith [min_le_left t₀ s]
  · linarith [le_max_left t₀ s]

private lemma ltvStateTransition_eq_one_add_integral {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t s : ℝ) :
    ltvStateTransition A t s = 1 + ∫ r in s..t, A r * ltvStateTransition A r s := by
  rcases le_total s t with hst | hts
  · let hf := isCaratheodoryLipschitzOn_leftMul hA hst
    rw [ltvStateTransition_eq_forwardSol hA hst (Set.right_mem_Icc.mpr hst),
      hf.forwardSol_eq_add_intervalIntegral 1 t (Set.right_mem_Icc.mpr hst)]
    congr 1
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hst] at hr
    rw [ltvStateTransition_eq_forwardSol hA hst hr]
  · let hf := isCaratheodoryLipschitzOn_leftMul hA hts
    rw [ltvStateTransition_eq_backwardSol hA hts (Set.left_mem_Icc.mpr hts),
      hf.backwardSol_eq_sub_intervalIntegral 1 t (Set.left_mem_Icc.mpr hts),
      intervalIntegral.integral_symm t s, sub_eq_add_neg]
    congr 2
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [Set.uIcc_of_le hts] at hr
    rw [ltvStateTransition_eq_backwardSol hA hts hr]

theorem hasDerivAt_ltvStateTransition {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t s : ℝ) :
    HasDerivAt (fun r ↦ ltvStateTransition A r s)
      (A t * ltvStateTransition A t s) t := by
  have hcont : Continuous (fun r ↦ A r * ltvStateTransition A r s) :=
    hA.mul (continuous_ltvStateTransition hA s)
  have hint := intervalIntegral.integral_hasDerivAt_right
    (hcont.intervalIntegrable s t)
    (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
    hcont.continuousAt
  have heq : (fun r ↦ ltvStateTransition A r s) =
      fun r ↦ 1 + ∫ u in s..r, A u * ltvStateTransition A u s :=
    funext fun r ↦ ltvStateTransition_eq_one_add_integral hA r s
  rw [heq]
  exact (hint.const_add (1 : Matrix (Fin n) (Fin n) ℝ))

private lemma eq_ltvStateTransition_mul_of_hasDerivAt {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A)
    {X : ℝ → Matrix (Fin n) (Fin n) ℝ} {s : ℝ}
    (hX : ∀ r, HasDerivAt X (A r * X r) r) (t : ℝ) :
    X t = ltvStateTransition A t s * X s := by
  have hX_cont : Continuous X := continuous_iff_continuousAt.mpr fun r ↦ (hX r).continuousAt
  have hX_int : ∀ u, X u = X s + ∫ r in s..u, A r * X r := fun u ↦ by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r _ ↦ hX r) ((hA.mul hX_cont).intervalIntegrable s u)
    rw [hftc, add_sub_cancel]
  have hY_int : ∀ u, ltvStateTransition A u s * X s =
      X s + ∫ r in s..u, A r * (ltvStateTransition A r s * X s) := fun u ↦ by
    conv_lhs => rw [ltvStateTransition_eq_one_add_integral hA u s, add_mul, one_mul]
    congr 1
    let R : Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
      (ContinuousLinearMap.mul ℝ (Matrix (Fin n) (Fin n) ℝ)).flip (X s)
    have hcont_f : Continuous (fun r ↦ A r * ltvStateTransition A r s) :=
      hA.mul (continuous_ltvStateTransition hA s)
    have hR := R.intervalIntegral_comp_comm (hcont_f.intervalIntegrable (μ := volume) s u)
    change R (∫ r in s..u, A r * ltvStateTransition A r s) = _
    rw [← hR]
    refine intervalIntegral.integral_congr fun r _ ↦ ?_
    change (A r * ltvStateTransition A r s) * X s = A r * (ltvStateTransition A r s * X s)
    rw [Matrix.mul_assoc]
  rcases le_total s t with hst | hts
  · let hf := isCaratheodoryLipschitzOn_leftMul hA hst
    have h1 := hf.eqOn_forwardSol_of_eq_add_intervalIntegral hX_cont.continuousOn
      (fun u _ ↦ hX_int u) (Set.right_mem_Icc.mpr hst)
    have h2 := hf.eqOn_forwardSol_of_eq_add_intervalIntegral
      ((continuous_ltvStateTransition hA s).mul continuous_const).continuousOn
      (fun u _ ↦ hY_int u) (Set.right_mem_Icc.mpr hst)
    exact h1.trans h2.symm
  · let hf := isCaratheodoryLipschitzOn_leftMul hA hts
    have hX_back : ∀ u ∈ Set.Icc t s, X u = X s - ∫ r in u..s, A r * X r := fun u _ ↦ by
      rw [hX_int u, intervalIntegral.integral_symm u s, sub_eq_add_neg]
    have hY_back : ∀ u ∈ Set.Icc t s, ltvStateTransition A u s * X s =
        X s - ∫ r in u..s, A r * (ltvStateTransition A r s * X s) := fun u _ ↦ by
      rw [hY_int u, intervalIntegral.integral_symm u s, sub_eq_add_neg]
    have h1 := hf.eqOn_backwardSol_of_eq_sub_intervalIntegral hX_cont.continuousOn
      hX_back (Set.left_mem_Icc.mpr hts)
    have h2 := hf.eqOn_backwardSol_of_eq_sub_intervalIntegral
      ((continuous_ltvStateTransition hA s).mul continuous_const).continuousOn
      hY_back (Set.left_mem_Icc.mpr hts)
    exact h1.trans h2.symm

theorem ltvStateTransition_mul {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t u s : ℝ) :
    ltvStateTransition A t u * ltvStateTransition A u s = ltvStateTransition A t s :=
  (eq_ltvStateTransition_mul_of_hasDerivAt hA
    (fun r ↦ hasDerivAt_ltvStateTransition hA r s) t).symm

theorem ltvStateTransition_mul_swap_eq_one {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t s : ℝ) :
    ltvStateTransition A t s * ltvStateTransition A s t = 1 := by
  rw [ltvStateTransition_mul hA t s t, ltvStateTransition_self]

theorem isUnit_ltvStateTransition {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t s : ℝ) :
    IsUnit (ltvStateTransition A t s) :=
  ⟨⟨ltvStateTransition A t s, ltvStateTransition A s t,
    ltvStateTransition_mul_swap_eq_one hA t s,
    ltvStateTransition_mul_swap_eq_one hA s t⟩, rfl⟩

theorem inv_ltvStateTransition {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t s : ℝ) :
    (ltvStateTransition A t s)⁻¹ = ltvStateTransition A s t :=
  Matrix.inv_eq_right_inv (ltvStateTransition_mul_swap_eq_one hA t s)

private noncomputable def transposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℝ →L[ℝ] Matrix (Fin n) (Fin n) ℝ :=
  (Matrix.transposeLinearEquiv (Fin n) (Fin n) ℝ ℝ).toLinearMap.toContinuousLinearMap

private lemma transposeCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    transposeCLM n M = Mᵀ := rfl

private lemma continuous_neg_transpose {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) :
    Continuous (fun r ↦ -(A r)ᵀ) := by
  have heq : (fun r ↦ -(A r)ᵀ) = fun r ↦ -(transposeCLM n (A r)) := rfl
  rw [heq]
  exact ((transposeCLM n).continuous.comp hA).neg

private lemma ltvStateTransition_eq_transpose_neg_transpose {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t s : ℝ) :
    ltvStateTransition A t s =
      (ltvStateTransition (fun r ↦ -(A r)ᵀ) s t)ᵀ := by
  let B : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r ↦ -(A r)ᵀ
  have hB : Continuous B := continuous_neg_transpose hA
  let Ψ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun r ↦ (ltvStateTransition B r t)ᵀ
  have hΨ_deriv : ∀ r, HasDerivAt Ψ (-(Ψ r * A r)) r := fun r ↦ by
    have hd := (transposeCLM n).hasFDerivAt.comp_hasDerivAt r
      (hasDerivAt_ltvStateTransition hB r t)
    refine hd.congr_deriv ?_
    rw [transposeCLM_apply, Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  have hprod_deriv : ∀ r, HasDerivAt (fun u ↦ Ψ u * ltvStateTransition A u t) 0 r := fun r ↦ by
    have hd := (hΨ_deriv r).mul (hasDerivAt_ltvStateTransition hA r t)
    refine hd.congr_deriv ?_
    rw [neg_mul, Matrix.mul_assoc, neg_add_cancel]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun r _ ↦ hprod_deriv r) intervalIntegrable_const (a := t) (b := s)
  rw [intervalIntegral.integral_zero] at hftc
  have hprod_one : Ψ s * ltvStateTransition A s t = 1 := by
    have hts : Ψ t * ltvStateTransition A t t = 1 := by
      simp [Ψ, ltvStateTransition_self]
    have heq : Ψ s * ltvStateTransition A s t = Ψ t * ltvStateTransition A t t :=
      sub_eq_zero.mp hftc.symm
    exact heq.trans hts
  calc ltvStateTransition A t s
      = 1 * ltvStateTransition A t s := (Matrix.one_mul _).symm
    _ = (Ψ s * ltvStateTransition A s t) * ltvStateTransition A t s := by rw [hprod_one]
    _ = Ψ s * (ltvStateTransition A s t * ltvStateTransition A t s) := Matrix.mul_assoc _ _ _
    _ = Ψ s * 1 := by rw [ltvStateTransition_mul_swap_eq_one hA s t]
    _ = Ψ s := Matrix.mul_one _

theorem continuous_ltvStateTransition_right {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t : ℝ) :
    Continuous (fun s ↦ ltvStateTransition A t s) := by
  have hB : Continuous (fun r ↦ -(A r)ᵀ) := continuous_neg_transpose hA
  have heq : (fun s ↦ ltvStateTransition A t s) =
      fun s ↦ transposeCLM n (ltvStateTransition (fun r ↦ -(A r)ᵀ) s t) :=
    funext fun s ↦ ltvStateTransition_eq_transpose_neg_transpose hA t s
  rw [heq]
  exact (transposeCLM n).continuous.comp (continuous_ltvStateTransition hB t)

theorem hasDerivAt_ltvStateTransition_right {n : ℕ}
    {A : ℝ → Matrix (Fin n) (Fin n) ℝ} (hA : Continuous A) (t s : ℝ) :
    HasDerivAt (fun r ↦ ltvStateTransition A t r)
      (-(ltvStateTransition A t s * A s)) s := by
  have hB : Continuous (fun r ↦ -(A r)ᵀ) := continuous_neg_transpose hA
  have heq : (fun r ↦ ltvStateTransition A t r) =
      fun r ↦ transposeCLM n (ltvStateTransition (fun u ↦ -(A u)ᵀ) r t) :=
    funext fun r ↦ ltvStateTransition_eq_transpose_neg_transpose hA t r
  rw [heq]
  have hd := (transposeCLM n).hasFDerivAt.comp_hasDerivAt s
    (hasDerivAt_ltvStateTransition hB s t)
  refine hd.congr_deriv ?_
  rw [ltvStateTransition_eq_transpose_neg_transpose hA t s, transposeCLM_apply,
    Matrix.neg_mul, Matrix.transpose_neg, Matrix.transpose_mul, Matrix.transpose_transpose]

theorem ltvStateTransition_const {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (t s : ℝ) :
    ltvStateTransition (fun _ ↦ A) t s = NormedSpace.exp ((t - s) • A) := by
  have hX : ∀ r, HasDerivAt (fun u ↦ NormedSpace.exp ((u - s) • A))
      (A * NormedSpace.exp ((r - s) • A)) r := fun r ↦ by
    have h1 : HasDerivAt (fun u ↦ NormedSpace.exp (u • A))
        (NormedSpace.exp ((r - s) • A) * A) (r - s) :=
      hasDerivAt_exp_smul_const A (r - s)
    have hd := h1.scomp r ((hasDerivAt_id r).sub_const s)
    refine hd.congr_deriv ?_
    rw [one_smul]
    exact (((Commute.refl A).smul_left (r - s)).exp_left).eq
  have h := eq_ltvStateTransition_mul_of_hasDerivAt (A := fun _ ↦ A) (s := s) continuous_const hX t
  simpa using h.symm

end LtvStateTransition

end Papers.arxiv_2401_00310
