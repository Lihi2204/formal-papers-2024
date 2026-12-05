module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaguang Yang, "A computationally efficient
   arc-search interior-point algorithm for nonlinear constrained optimization", arXiv:2406.00436
   (v1), https://arxiv.org/abs/2406.00436. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Optimization.NonlinearProgramming.KarushKuhnTucker
public import PaperLib.Optimization.NonlinearProgramming.SecondOrder
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Core Definitions for the Arc-Search Interior-Point Algorithm (`arxiv-2406.00436`)

This module formalizes the primal-dual problem setup of Section 2 and Section 3 of Yaguang Yang's
paper on arc-search interior-point algorithms for nonlinear constrained optimization on the
canonical `Optimization.NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) (Fin p)` carrier.

## Main declarations

- `BlockIdx`, `State`, `stateToVec`, `vecToState`: primal-dual vector `v = (x, y, w, s, z)` and its
  block-coordinate representation matching the `2 × 2` partition `fromBlocks A B C D` of `k'(v)`.
- `eqJac`, `ineqJac`, `lagrangian`, `lagGradX`, `lagGradS`, `kktMap`, `merit`, `dualMeasure`:
  constraint Jacobians, augmented Lagrangian, KKT residual map `k(v)`, merit function
  `φ(v) = ‖k(v)‖₂²`, and duality measure `μ = (zᵀ s) / p`.
- `kktBlockA`, `kktBlockB`, `kktBlockC`, `kktBlockD`, `kktJacobian`, `schurMatrixL`,
  `schurMatrixH`: the exact KKT Jacobian `k'(v)` and its Schur-complement matrices, together with
  `hasFDerivAt_kktMapVec` proving that `kktJacobian` is the genuine Fréchet derivative of `kktMap`.
- `arcEval`, `FirstOrderSystem`, `secondOrderRHSExact`, `secondOrderRHSApprox`,
  `SecondOrderSystem`: the ellipse search formula and the first- and second-order linear systems.
- `omegaSet`, `AlgoVariant`: the wide-neighborhood region `Ω(ε)` and algorithm variants 1–3.
-/

public section

namespace Papers.arxiv_2406_00436

open scoped BigOperators Matrix Gradient RealInnerProductSpace
open Matrix Optimization

/-! ### 1. Primal-Dual State and Block Indexing -/

/-- Block index `(Fin n ⊕ Fin m) ⊕ (Fin p ⊕ (Fin p ⊕ Fin p))` matching `(x, y) | (w, s, z)` and
the `2 × 2` block partition `k'(v) = [[A, B], [C, D]]` of Lemma 4.7. -/
abbrev BlockIdx (n m p : ℕ) : Type :=
  (Fin n ⊕ Fin m) ⊕ (Fin p ⊕ (Fin p ⊕ Fin p))

/-- Primal-dual state `v = (x, y, w, s, z)` for a nonlinear program with `n` decision variables,
`m` equality constraints, and `p` inequality constraints (with slack `s` and multipliers `w, z`). -/
@[ext]
structure State (n m p : ℕ) where
  /-- Primal decision vector `x ∈ ℝⁿ`. -/
  x : EuclideanSpace ℝ (Fin n)
  /-- Equality-constraint multiplier vector `y ∈ ℝᵐ`. -/
  y : Fin m → ℝ
  /-- Inequality-constraint multiplier vector `w ∈ ℝᵖ`. -/
  w : Fin p → ℝ
  /-- Slack (relaxation) vector `s ∈ ℝᵖ`. -/
  s : Fin p → ℝ
  /-- Complementarity multiplier vector `z ∈ ℝᵖ`. -/
  z : Fin p → ℝ

/-- Pack a `State n m p` into a `BlockIdx n m p → ℝ` coordinate vector. -/
def stateToVec {n m p : ℕ} (v : State n m p) : BlockIdx n m p → ℝ :=
  Sum.elim (Sum.elim v.x.ofLp v.y) (Sum.elim v.w (Sum.elim v.s v.z))

theorem stateToVec_def {n m p : ℕ} (v : State n m p) :
    stateToVec v = Sum.elim (Sum.elim v.x.ofLp v.y) (Sum.elim v.w (Sum.elim v.s v.z)) := by rfl

@[simp] theorem stateToVec_x {n m p : ℕ} (v : State n m p) (i : Fin n) :
    stateToVec v (Sum.inl (Sum.inl i)) = v.x.ofLp i := by rfl

@[simp] theorem stateToVec_y {n m p : ℕ} (v : State n m p) (j : Fin m) :
    stateToVec v (Sum.inl (Sum.inr j)) = v.y j := by rfl

@[simp] theorem stateToVec_w {n m p : ℕ} (v : State n m p) (i : Fin p) :
    stateToVec v (Sum.inr (Sum.inl i)) = v.w i := by rfl

@[simp] theorem stateToVec_s {n m p : ℕ} (v : State n m p) (i : Fin p) :
    stateToVec v (Sum.inr (Sum.inr (Sum.inl i))) = v.s i := by rfl

@[simp] theorem stateToVec_z {n m p : ℕ} (v : State n m p) (i : Fin p) :
    stateToVec v (Sum.inr (Sum.inr (Sum.inr i))) = v.z i := by rfl

/-- Unpack a `BlockIdx n m p → ℝ` coordinate vector into a `State n m p`. -/
def vecToState {n m p : ℕ} (u : BlockIdx n m p → ℝ) : State n m p where
  x := WithLp.toLp 2 (fun i ↦ u (Sum.inl (Sum.inl i)))
  y := fun j ↦ u (Sum.inl (Sum.inr j))
  w := fun i ↦ u (Sum.inr (Sum.inl i))
  s := fun i ↦ u (Sum.inr (Sum.inr (Sum.inl i)))
  z := fun i ↦ u (Sum.inr (Sum.inr (Sum.inr i)))

theorem vecToState_def {n m p : ℕ} (u : BlockIdx n m p → ℝ) :
    vecToState u =
      { x := WithLp.toLp 2 (fun i ↦ u (Sum.inl (Sum.inl i)))
        y := fun j ↦ u (Sum.inl (Sum.inr j))
        w := fun i ↦ u (Sum.inr (Sum.inl i))
        s := fun i ↦ u (Sum.inr (Sum.inr (Sum.inl i)))
        z := fun i ↦ u (Sum.inr (Sum.inr (Sum.inr i))) } := by rfl

@[simp] theorem vecToState_x {n m p : ℕ} (u : BlockIdx n m p → ℝ) (i : Fin n) :
    (vecToState u).x.ofLp i = u (Sum.inl (Sum.inl i)) := by rfl

@[simp] theorem vecToState_y {n m p : ℕ} (u : BlockIdx n m p → ℝ) (j : Fin m) :
    (vecToState u).y j = u (Sum.inl (Sum.inr j)) := by rfl

@[simp] theorem vecToState_w {n m p : ℕ} (u : BlockIdx n m p → ℝ) (i : Fin p) :
    (vecToState u).w i = u (Sum.inr (Sum.inl i)) := by rfl

@[simp] theorem vecToState_s {n m p : ℕ} (u : BlockIdx n m p → ℝ) (i : Fin p) :
    (vecToState u).s i = u (Sum.inr (Sum.inr (Sum.inl i))) := by rfl

@[simp] theorem vecToState_z {n m p : ℕ} (u : BlockIdx n m p → ℝ) (i : Fin p) :
    (vecToState u).z i = u (Sum.inr (Sum.inr (Sum.inr i))) := by rfl

@[simp] theorem vecToState_stateToVec {n m p : ℕ} (v : State n m p) :
    vecToState (stateToVec v) = v := by
  ext i <;> rfl

@[simp] theorem stateToVec_vecToState {n m p : ℕ} (u : BlockIdx n m p → ℝ) :
    stateToVec (vecToState u) = u := by
  ext (⟨i | j⟩ | ⟨i | ⟨i | i⟩⟩) <;> rfl

/-- Strict positivity predicate `(w, s, z) > 0` for interior-point iterates. -/
def IsStrictlyPositive {n m p : ℕ} (v : State n m p) : Prop :=
  (∀ i, 0 < v.w i) ∧ (∀ i, 0 < v.s i) ∧ (∀ i, 0 < v.z i)

theorem isStrictlyPositive_def {n m p : ℕ} (v : State n m p) :
    IsStrictlyPositive v = ((∀ i, 0 < v.w i) ∧ (∀ i, 0 < v.s i) ∧ (∀ i, 0 < v.z i)) := by rfl

@[simp] theorem isStrictlyPositive_iff {n m p : ℕ} (v : State n m p) :
    IsStrictlyPositive v ↔ (∀ i, 0 < v.w i) ∧ (∀ i, 0 < v.s i) ∧ (∀ i, 0 < v.z i) := by rfl

/-- Nonnegativity predicate `(w, s, z) ≥ 0`. -/
def IsNonneg {n m p : ℕ} (v : State n m p) : Prop :=
  (∀ i, 0 ≤ v.w i) ∧ (∀ i, 0 ≤ v.s i) ∧ (∀ i, 0 ≤ v.z i)

theorem isNonneg_def {n m p : ℕ} (v : State n m p) :
    IsNonneg v = ((∀ i, 0 ≤ v.w i) ∧ (∀ i, 0 ≤ v.s i) ∧ (∀ i, 0 ≤ v.z i)) := by rfl

@[simp] theorem isNonneg_iff {n m p : ℕ} (v : State n m p) :
    IsNonneg v ↔ (∀ i, 0 ≤ v.w i) ∧ (∀ i, 0 ≤ v.s i) ∧ (∀ i, 0 ≤ v.z i) := by rfl

theorem IsStrictlyPositive.isNonneg {n m p : ℕ} {v : State n m p} (hv : IsStrictlyPositive v) :
    IsNonneg v :=
  ⟨fun i ↦ le_of_lt (hv.1 i), fun i ↦ le_of_lt (hv.2.1 i), fun i ↦ le_of_lt (hv.2.2 i)⟩

/-! ### 2. Constraint Jacobians, Lagrangian, KKT Map, Merit Function, and Duality Measure -/

/-- Canonical finite-dimensional nonlinear program type on `ℝⁿ` with `m` equalities and
`p` inequalities. -/
abbrev NLP (n m p : ℕ) : Type :=
  NonlinearProgram (EuclideanSpace ℝ (Fin n)) (Fin m) (Fin p)

/-- Equality-constraint Jacobian `∇h(x) ∈ ℝⁿˣᵐ` whose `j`-th column is `∇h_j(x)`. -/
noncomputable def eqJac {n m p : ℕ} (P : NLP n m p) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (∇ (P.eqCon j) x).ofLp i

theorem eqJac_def {n m p : ℕ} (P : NLP n m p) (x : EuclideanSpace ℝ (Fin n)) :
    eqJac P x = Matrix.of fun i j ↦ (∇ (P.eqCon j) x).ofLp i := by rfl

@[simp] theorem eqJac_apply {n m p : ℕ} (P : NLP n m p) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : Fin m) : eqJac P x i j = (∇ (P.eqCon j) x).ofLp i := by rfl

/-- Inequality-constraint Jacobian `∇g(x) ∈ ℝⁿˣᵖ` whose `j`-th column is `∇g_j(x)`. -/
noncomputable def ineqJac {n m p : ℕ} (P : NLP n m p) (x : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun i j ↦ (∇ (P.ineqCon j) x).ofLp i

theorem ineqJac_def {n m p : ℕ} (P : NLP n m p) (x : EuclideanSpace ℝ (Fin n)) :
    ineqJac P x = Matrix.of fun i j ↦ (∇ (P.ineqCon j) x).ofLp i := by rfl

@[simp] theorem ineqJac_apply {n m p : ℕ} (P : NLP n m p) (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (j : Fin p) : ineqJac P x i j = (∇ (P.ineqCon j) x).ofLp i := by rfl

/-- Slack-reformulated Lagrangian `L(x, y, w, s, z) = f(x) - yᵀh(x) - wᵀ(g(x) - s) - zᵀs`
(equation `(lagrangian1)`). -/
def lagrangian {n m p : ℕ} (P : NLP n m p) (v : State n m p) : ℝ :=
  P.lagrangian v.x v.y v.w + ∑ i : Fin p, (v.w i - v.z i) * v.s i

theorem lagrangian_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    lagrangian P v = P.lagrangian v.x v.y v.w + ∑ i : Fin p, (v.w i - v.z i) * v.s i := by rfl

theorem lagrangian_eq_expanded {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    lagrangian P v =
      P.obj v.x - (∑ j : Fin m, v.y j * P.eqCon j v.x) -
      (∑ i : Fin p, v.w i * (P.ineqCon i v.x - v.s i)) -
      (∑ i : Fin p, v.z i * v.s i) := by
  rw [lagrangian_def, NonlinearProgram.lagrangian_apply]
  have h1 : ∑ i : Fin p, v.w i * (P.ineqCon i v.x - v.s i) =
      (∑ i : Fin p, v.w i * P.ineqCon i v.x) - ∑ i : Fin p, v.w i * v.s i := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
  have h2 : ∑ i : Fin p, (v.w i - v.z i) * v.s i =
      (∑ i : Fin p, v.w i * v.s i) - ∑ i : Fin p, v.z i * v.s i := by
    rw [← Finset.sum_sub_distrib]; congr 1; ext i; ring
  rw [h1, h2]; ring

/-- Primal Lagrangian gradient `∇_x L(v) = ∇f(x) - ∇h(x) y - ∇g(x) w` (eq. `(dlagrangian)`). -/
noncomputable def lagGradX {n m p : ℕ} (P : NLP n m p) (v : State n m p) : Fin n → ℝ :=
  (∇ P.obj v.x).ofLp - eqJac P v.x *ᵥ v.y - ineqJac P v.x *ᵥ v.w

theorem lagGradX_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    lagGradX P v = (∇ P.obj v.x).ofLp - eqJac P v.x *ᵥ v.y - ineqJac P v.x *ᵥ v.w := by rfl

@[simp] theorem lagGradX_apply {n m p : ℕ} (P : NLP n m p) (v : State n m p) (i : Fin n) :
    lagGradX P v i = (∇ P.obj v.x).ofLp i - (∑ j : Fin m, (∇ (P.eqCon j) v.x).ofLp i * v.y j) -
      (∑ j : Fin p, (∇ (P.ineqCon j) v.x).ofLp i * v.w j) := by
  simp [lagGradX_def, Matrix.mulVec, dotProduct]

private lemma euclideanSpace_sum_ofLp {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (∑ a ∈ s, f a).ofLp i = ∑ a ∈ s, (f a).ofLp i := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]

/-- Bridge between `lagGradX P v` and `∇ (fun x ↦ P.lagrangian x v.y v.w) v.x`. -/
theorem lagGradX_eq_gradient_lagrangian {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hf : DifferentiableAt ℝ P.obj v.x) (hEq : ∀ j, DifferentiableAt ℝ (P.eqCon j) v.x)
    (hIneq : ∀ i, DifferentiableAt ℝ (P.ineqCon i) v.x) :
    lagGradX P v = (∇ (fun x ↦ P.lagrangian x v.y v.w) v.x).ofLp := by
  rw [P.gradient_lagrangian v.y v.w hf hEq hIneq]
  ext i
  simp [lagGradX_apply, PiLp.sub_apply, euclideanSpace_sum_ofLp, mul_comm]

/-- Slack Lagrangian gradient `∇_s L(v) = w - z` (eq. `(dlagrangian)`). -/
def lagGradS {n m p : ℕ} (v : State n m p) : Fin p → ℝ :=
  fun i ↦ v.w i - v.z i

theorem lagGradS_def {n m p : ℕ} (v : State n m p) :
    lagGradS v = fun i ↦ v.w i - v.z i := by rfl

@[simp] theorem lagGradS_apply {n m p : ℕ} (v : State n m p) (i : Fin p) :
    lagGradS v i = v.w i - v.z i := by rfl

/-- KKT residual map `k(v) = (∇_x L(v), h(x), g(x) - s, w - z, Z s)` (eq. `(KKT1)`). -/
noncomputable def kktMap {n m p : ℕ} (P : NLP n m p) (v : State n m p) : BlockIdx n m p → ℝ :=
  Sum.elim
    (Sum.elim (lagGradX P v) (fun j ↦ P.eqCon j v.x))
    (Sum.elim (fun i ↦ P.ineqCon i v.x - v.s i)
      (Sum.elim (fun i ↦ v.w i - v.z i) (fun i ↦ v.z i * v.s i)))

theorem kktMap_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    kktMap P v =
      Sum.elim
        (Sum.elim (lagGradX P v) (fun j ↦ P.eqCon j v.x))
        (Sum.elim (fun i ↦ P.ineqCon i v.x - v.s i)
          (Sum.elim (fun i ↦ v.w i - v.z i) (fun i ↦ v.z i * v.s i))) := by rfl

@[simp] theorem kktMap_x {n m p : ℕ} (P : NLP n m p) (v : State n m p) (i : Fin n) :
    kktMap P v (Sum.inl (Sum.inl i)) = lagGradX P v i := by rfl

@[simp] theorem kktMap_y {n m p : ℕ} (P : NLP n m p) (v : State n m p) (j : Fin m) :
    kktMap P v (Sum.inl (Sum.inr j)) = P.eqCon j v.x := by rfl

@[simp] theorem kktMap_w {n m p : ℕ} (P : NLP n m p) (v : State n m p) (i : Fin p) :
    kktMap P v (Sum.inr (Sum.inl i)) = P.ineqCon i v.x - v.s i := by rfl

@[simp] theorem kktMap_s {n m p : ℕ} (P : NLP n m p) (v : State n m p) (i : Fin p) :
    kktMap P v (Sum.inr (Sum.inr (Sum.inl i))) = v.w i - v.z i := by rfl

@[simp] theorem kktMap_z {n m p : ℕ} (P : NLP n m p) (v : State n m p) (i : Fin p) :
    kktMap P v (Sum.inr (Sum.inr (Sum.inr i))) = v.z i * v.s i := by rfl

/-- Coordinate-vector version of `kktMap`, acting on `BlockIdx n m p → ℝ`. -/
noncomputable def kktMapVec {n m p : ℕ} (P : NLP n m p) (u : BlockIdx n m p → ℝ) :
    BlockIdx n m p → ℝ :=
  kktMap P (vecToState u)

theorem kktMapVec_def {n m p : ℕ} (P : NLP n m p) (u : BlockIdx n m p → ℝ) :
    kktMapVec P u = kktMap P (vecToState u) := by rfl

@[simp] theorem kktMapVec_stateToVec {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    kktMapVec P (stateToVec v) = kktMap P v := by
  simp [kktMapVec_def]

/-- Squared Euclidean norm merit function `φ(v) = ‖k(v)‖₂²` (eq. `(phiV)`). -/
noncomputable def merit {n m p : ℕ} (P : NLP n m p) (v : State n m p) : ℝ :=
  ∑ idx : BlockIdx n m p, (kktMap P v idx) ^ 2

theorem merit_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    merit P v = ∑ idx : BlockIdx n m p, (kktMap P v idx) ^ 2 := by rfl

theorem merit_nonneg {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    0 ≤ merit P v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

theorem merit_eq_dotProduct {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    merit P v = kktMap P v ⬝ᵥ kktMap P v := by
  simp [merit_def, dotProduct, sq]

/-- Expanded five-block decomposition of the merit function `φ(v) = ‖k(v)‖₂²`. -/
theorem merit_eq_sum_blocks {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    merit P v =
      (∑ i : Fin n, (lagGradX P v i) ^ 2) +
      (∑ j : Fin m, (P.eqCon j v.x) ^ 2) +
      (∑ i : Fin p, (P.ineqCon i v.x - v.s i) ^ 2) +
      (∑ i : Fin p, (v.w i - v.z i) ^ 2) +
      (∑ i : Fin p, (v.z i * v.s i) ^ 2) := by
  simp only [merit_def, Fintype.sum_sum_type, kktMap_x, kktMap_y, kktMap_w, kktMap_s, kktMap_z]
  ring

theorem merit_eq_zero_iff {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    merit P v = 0 ↔ kktMap P v = 0 := by
  rw [merit_def, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)]
  constructor
  · intro h; ext idx; exact sq_eq_zero_iff.mp (h idx (Finset.mem_univ idx))
  · intro h idx _; simp [h]

/-- Equivalence between `k(v) = 0, (w, s, z) ≥ 0` and `Optimization.NonlinearProgram.IsKKTPoint`. -/
theorem kktMap_eq_zero_iff_isKKTPoint {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    (kktMap P v = 0 ∧ IsNonneg v) ↔
      P.IsKKTPoint v.x v.y v.w ∧ v.w = v.z ∧ (∀ i, v.s i = P.ineqCon i v.x) := by
  rw [NonlinearProgram.isKKTPoint_iff_gradient, NonlinearProgram.isFeasible_iff]
  constructor
  · rintro ⟨hk, hw, hs, hz⟩
    have hx : lagGradX P v = 0 := by
      ext i; exact congr_fun hk (Sum.inl (Sum.inl i))
    have heq : ∀ j, P.eqCon j v.x = 0 := fun j ↦ congr_fun hk (Sum.inl (Sum.inr j))
    have hgs : ∀ i, P.ineqCon i v.x = v.s i := fun i ↦
      sub_eq_zero.mp (congr_fun hk (Sum.inr (Sum.inl i)))
    have hwz : v.w = v.z := by
      ext i; exact sub_eq_zero.mp (congr_fun hk (Sum.inr (Sum.inr (Sum.inl i))))
    have hzs : ∀ i, v.z i * v.s i = 0 := fun i ↦ congr_fun hk (Sum.inr (Sum.inr (Sum.inr i)))
    refine ⟨⟨⟨heq, fun i ↦ by rw [hgs i]; exact hs i⟩, hw, fun i ↦ ?_, ?_⟩,
      hwz, fun i ↦ (hgs i).symm⟩
    · rw [hwz, hgs i]; exact hzs i
    · ext i
      have hxi := congr_fun hx i
      simp only [lagGradX_apply, Pi.zero_apply] at hxi
      simp only [PiLp.sub_apply, euclideanSpace_sum_ofLp, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply]
      linarith [show ∑ j : Fin m, v.y j * (∇ (P.eqCon j) v.x).ofLp i =
          ∑ j : Fin m, (∇ (P.eqCon j) v.x).ofLp i * v.y j from
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _,
        show ∑ j : Fin p, v.w j * (∇ (P.ineqCon j) v.x).ofLp i =
          ∑ j : Fin p, (∇ (P.ineqCon j) v.x).ofLp i * v.w j from
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
  · rintro ⟨⟨⟨heq, hineq⟩, hw, hcs, hgrad⟩, hwz, hs⟩
    refine ⟨?_, hw, fun i ↦ by rw [hs i]; exact hineq i, fun i ↦ by rw [← hwz]; exact hw i⟩
    ext (⟨i | j⟩ | ⟨i | ⟨i | i⟩⟩)
    · simp only [kktMap_x, lagGradX_apply, Pi.zero_apply]
      have hgi := congr_arg (fun u : EuclideanSpace ℝ (Fin n) ↦ u.ofLp i) hgrad
      simp only [PiLp.sub_apply, euclideanSpace_sum_ofLp, PiLp.smul_apply, smul_eq_mul,
        PiLp.zero_apply] at hgi
      linarith [show ∑ j : Fin m, v.y j * (∇ (P.eqCon j) v.x).ofLp i =
          ∑ j : Fin m, (∇ (P.eqCon j) v.x).ofLp i * v.y j from
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _,
        show ∑ j : Fin p, v.w j * (∇ (P.ineqCon j) v.x).ofLp i =
          ∑ j : Fin p, (∇ (P.ineqCon j) v.x).ofLp i * v.w j from
            Finset.sum_congr rfl fun j _ ↦ mul_comm _ _]
    · exact heq j
    · simp [hs i]
    · simp [hwz]
    · simp only [kktMap_z, Pi.zero_apply, hs i, ← hwz]; exact hcs i

/-- Duality measure `μ = (zᵀ s) / p` (eq. `(dualM)`). -/
noncomputable def dualMeasure {n m p : ℕ} (v : State n m p) : ℝ :=
  (v.z ⬝ᵥ v.s) / (p : ℝ)

theorem dualMeasure_def {n m p : ℕ} (v : State n m p) :
    dualMeasure v = (v.z ⬝ᵥ v.s) / (p : ℝ) := by rfl

theorem dualMeasure_pos {n m p : ℕ} (hp : 0 < p) {v : State n m p} (hv : IsStrictlyPositive v) :
    0 < dualMeasure v := by
  rw [dualMeasure_def]
  refine div_pos ?_ (Nat.cast_pos.mpr hp)
  have : Nonempty (Fin p) := ⟨⟨0, hp⟩⟩
  exact Finset.sum_pos (fun i _ ↦ mul_pos (hv.2.2 i) (hv.2.1 i)) Finset.univ_nonempty

/-! ### 3. Block KKT Jacobian `k'(v)` and Exact Fréchet Derivative Proof -/

/-- Upper-left block `A(v) = [[∇²_x L(v), -∇h(x)], [(∇h(x))ᵀ, 0]]` of `k'(v)`. -/
noncomputable def kktBlockA {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (P.lagrangianHessianMatrix v.x v.y v.w) (-(eqJac P v.x)) (eqJac P v.x)ᵀ 0

theorem kktBlockA_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    kktBlockA P v = Matrix.fromBlocks
      (P.lagrangianHessianMatrix v.x v.y v.w) (-(eqJac P v.x)) (eqJac P v.x)ᵀ 0 := by rfl

/-- Upper-right block `B(v) = [[-∇g(x), 0, 0], [0, 0, 0]]` of `k'(v)`. -/
noncomputable def kktBlockB {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    Matrix (Fin n ⊕ Fin m) (Fin p ⊕ (Fin p ⊕ Fin p)) ℝ :=
  Matrix.fromBlocks (-(ineqJac P v.x)) 0 0 0

theorem kktBlockB_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    kktBlockB P v = Matrix.fromBlocks (-(ineqJac P v.x)) 0 0 0 := by rfl

/-- Lower-left block `C(v) = [[(∇g(x))ᵀ, 0], [0, 0], [0, 0]]` of `k'(v)`. -/
noncomputable def kktBlockC {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    Matrix (Fin p ⊕ (Fin p ⊕ Fin p)) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (ineqJac P v.x)ᵀ 0 0 0

theorem kktBlockC_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    kktBlockC P v = Matrix.fromBlocks (ineqJac P v.x)ᵀ 0 0 0 := by rfl

/-- Top-right `p × 2p` subblock `[-I, 0]` of `D(v)`. -/
def kktBlockDTopRight (p : ℕ) : Matrix (Fin p) (Fin p ⊕ Fin p) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun k ↦ (-(1 : Matrix (Fin p) (Fin p) ℝ)) i k) (fun _ ↦ 0) j

/-- Bottom-left `2p × p` subblock `[I; 0]` of `D(v)`. -/
def kktBlockDBotLeft (p : ℕ) : Matrix (Fin p ⊕ Fin p) (Fin p) ℝ :=
  Matrix.of fun i j ↦ Sum.elim (fun r ↦ (1 : Matrix (Fin p) (Fin p) ℝ) r j) (fun _ ↦ 0) i

/-- Lower-right `3p × 3p` block `D(v) = [[0, -I, 0], [I, 0, -I], [0, Z, S]]` of `k'(v)`. -/
def kktBlockD {n m p : ℕ} (v : State n m p) :
    Matrix (Fin p ⊕ (Fin p ⊕ Fin p)) (Fin p ⊕ (Fin p ⊕ Fin p)) ℝ :=
  Matrix.fromBlocks
    (0 : Matrix (Fin p) (Fin p) ℝ)
    (kktBlockDTopRight p)
    (kktBlockDBotLeft p)
    (Matrix.fromBlocks 0 (-1) (Matrix.diagonal v.z) (Matrix.diagonal v.s))

theorem kktBlockD_def {n m p : ℕ} (v : State n m p) :
    kktBlockD v = Matrix.fromBlocks
      (0 : Matrix (Fin p) (Fin p) ℝ)
      (kktBlockDTopRight p)
      (kktBlockDBotLeft p)
      (Matrix.fromBlocks 0 (-1) (Matrix.diagonal v.z) (Matrix.diagonal v.s)) := by rfl

/-- Full KKT Jacobian matrix `k'(v)` in `(x, y) | (w, s, z)` block form (eq. `(firstJacobian)`). -/
noncomputable def kktJacobian {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    Matrix (BlockIdx n m p) (BlockIdx n m p) ℝ :=
  Matrix.fromBlocks (kktBlockA P v) (kktBlockB P v) (kktBlockC P v) (kktBlockD v)

theorem kktJacobian_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    kktJacobian P v =
      Matrix.fromBlocks (kktBlockA P v) (kktBlockB P v) (kktBlockC P v) (kktBlockD v) := by rfl

private lemma kktBlockDTopRight_mulVec {p : ℕ} (s z : Fin p → ℝ) (i : Fin p) :
    (kktBlockDTopRight p *ᵥ Sum.elim s z) i = -s i := by
  simp only [kktBlockDTopRight, Matrix.mulVec, dotProduct, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
  change ((-(1 : Matrix (Fin p) (Fin p) ℝ)) *ᵥ s) i = -s i
  rw [Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]

private lemma kktBlockDBotLeft_mulVec_inl {p : ℕ} (w : Fin p → ℝ) (i : Fin p) :
    (kktBlockDBotLeft p *ᵥ w) (Sum.inl i) = w i := by
  simp only [kktBlockDBotLeft, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inl]
  change ((1 : Matrix (Fin p) (Fin p) ℝ) *ᵥ w) i = w i
  simp

private lemma kktBlockDBotLeft_mulVec_inr {p : ℕ} (w : Fin p → ℝ) (i : Fin p) :
    (kktBlockDBotLeft p *ᵥ w) (Sum.inr i) = 0 := by
  simp only [kktBlockDBotLeft, Matrix.mulVec, dotProduct, Matrix.of_apply, Sum.elim_inr,
    zero_mul, Finset.sum_const_zero]

/-- Action of `k'(v)` on a primal-dual direction `d = (dx, dy, dw, ds, dz)`, block by block. -/
theorem kktJacobian_mulVec_x {n m p : ℕ} (P : NLP n m p) (v d : State n m p) (i : Fin n) :
    (kktJacobian P v *ᵥ stateToVec d) (Sum.inl (Sum.inl i)) =
      (P.lagrangianHessianMatrix v.x v.y v.w *ᵥ d.x.ofLp) i -
        (eqJac P v.x *ᵥ d.y) i - (ineqJac P v.x *ᵥ d.w) i := by
  simp only [kktJacobian_def, kktBlockA_def, kktBlockB_def, stateToVec_def,
    Matrix.fromBlocks_mulVec, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Pi.add_apply, Matrix.neg_mulVec, Pi.neg_apply, Matrix.zero_mulVec, add_zero]
  ring

theorem kktJacobian_mulVec_y {n m p : ℕ} (P : NLP n m p) (v d : State n m p) (j : Fin m) :
    (kktJacobian P v *ᵥ stateToVec d) (Sum.inl (Sum.inr j)) =
      ((eqJac P v.x)ᵀ *ᵥ d.x.ofLp) j := by
  simp [kktJacobian_def, kktBlockA_def, kktBlockB_def, stateToVec_def, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr]

theorem kktJacobian_mulVec_w {n m p : ℕ} (P : NLP n m p) (v d : State n m p) (i : Fin p) :
    (kktJacobian P v *ᵥ stateToVec d) (Sum.inr (Sum.inl i)) =
      ((ineqJac P v.x)ᵀ *ᵥ d.x.ofLp) i - d.s i := by
  simp only [kktJacobian_def, kktBlockC_def, kktBlockD_def, stateToVec_def,
    Matrix.fromBlocks_mulVec, Sum.elim_inr, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Pi.add_apply, Matrix.zero_mulVec, zero_add, add_zero, kktBlockDTopRight_mulVec]
  ring

theorem kktJacobian_mulVec_s {n m p : ℕ} (P : NLP n m p) (v d : State n m p) (i : Fin p) :
    (kktJacobian P v *ᵥ stateToVec d) (Sum.inr (Sum.inr (Sum.inl i))) = d.w i - d.z i := by
  simp only [kktJacobian_def, kktBlockC_def, kktBlockD_def, stateToVec_def,
    Matrix.fromBlocks_mulVec, Sum.elim_inr, Sum.elim_inl, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Pi.add_apply, Matrix.zero_mulVec, Pi.zero_apply, zero_add, add_zero,
    kktBlockDBotLeft_mulVec_inl, Matrix.neg_mulVec, Matrix.one_mulVec, Pi.neg_apply]
  ring

theorem kktJacobian_mulVec_z {n m p : ℕ} (P : NLP n m p) (v d : State n m p) (i : Fin p) :
    (kktJacobian P v *ᵥ stateToVec d) (Sum.inr (Sum.inr (Sum.inr i))) =
      v.z i * d.s i + v.s i * d.z i := by
  simp [kktJacobian_def, kktBlockC_def, kktBlockD_def, stateToVec_def, Matrix.fromBlocks_mulVec,
    Sum.elim_comp_inl, Sum.elim_comp_inr, kktBlockDBotLeft_mulVec_inr, Matrix.mulVec_diagonal]

/-- Continuous linear map associated to the KKT Jacobian matrix `k'(v)`. -/
noncomputable def kktJacobianCLM {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    (BlockIdx n m p → ℝ) →L[ℝ] (BlockIdx n m p → ℝ) :=
  LinearMap.toContinuousLinearMap (Matrix.toLin' (kktJacobian P v))

theorem kktJacobianCLM_apply {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (u : BlockIdx n m p → ℝ) :
    kktJacobianCLM P v u = kktJacobian P v *ᵥ u := by rfl

/-- Projection from `BlockIdx n m p → ℝ` to the primal coordinate `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def projXCLM (n m p : ℕ) :
    (BlockIdx n m p → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 (fun i ↦ u (Sum.inl (Sum.inl i)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private lemma projXCLM_apply {n m p : ℕ} (u : BlockIdx n m p → ℝ) :
    projXCLM n m p u = (vecToState u).x := rfl

private lemma hasFDerivAt_coord_grad {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) (i : Fin n) :
    HasFDerivAt (fun x' ↦ (∇ φ x').ofLp i)
      ((EuclideanSpace.proj i).comp (fderiv ℝ (∇ φ) x)) x := by
  have hdiff : DifferentiableAt ℝ (∇ φ) x := by
    have hf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
      (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    let toDualInv :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm.toContinuousLinearMap
    have hgrad : (∇ φ) = toDualInv ∘ fderiv ℝ φ := by ext y; rfl
    rw [hgrad]
    exact toDualInv.differentiableAt.comp x hf
  exact (EuclideanSpace.proj i).hasFDerivAt.comp x hdiff.hasFDerivAt

private lemma fderiv_grad_apply_coord {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x d : EuclideanSpace ℝ (Fin n)} (hφ : ContDiffAt ℝ 2 φ x) (i : Fin n) :
    (fderiv ℝ (∇ φ) x d).ofLp i = (hessianMatrix φ x *ᵥ d.ofLp) i := by
  have hf : DifferentiableAt ℝ (fderiv ℝ φ) x :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd : d = ∑ j : Fin n, d.ofLp j • EuclideanSpace.single j (1 : ℝ) := by
    ext k; simp [Pi.single_apply]
  conv_lhs => rw [hd]
  rw [map_sum]
  simp only [euclideanSpace_sum_ofLp, map_smul, PiLp.smul_apply, smul_eq_mul,
    Matrix.mulVec, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← hessianMatrix_eq_fderiv_gradient hf j i,
    show hessianMatrix φ x j i = hessianMatrix φ x i j from
      congr_fun (congr_fun (hessianMatrix_isSymm hφ).eq i) j, mul_comm]

private lemma hasFDerivAt_scalar_fn {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hφ : DifferentiableAt ℝ φ x) :
    HasFDerivAt φ (innerSL ℝ (∇ φ x)) x := by
  have h := hφ.hasFDerivAt
  convert h using 1
  ext d
  simp [gradient, InnerProductSpace.toDual_symm_apply]

/-- **Exact Fréchet derivative theorem**: for a `C²` nonlinear program, `kktJacobian P v` is the
genuine Fréchet derivative of `kktMapVec P` at `stateToVec v`. -/
theorem hasFDerivAt_kktMapVec {n m p : ℕ} (P : NLP n m p) (v : State n m p)
    (hf : ContDiffAt ℝ 2 P.obj v.x)
    (hEq : ∀ j, ContDiffAt ℝ 2 (P.eqCon j) v.x)
    (hIneq : ∀ i, ContDiffAt ℝ 2 (P.ineqCon i) v.x) :
    HasFDerivAt (kktMapVec P) (kktJacobianCLM P v) (stateToVec v) := by
  have hpi : kktJacobianCLM P v =
      ContinuousLinearMap.pi fun idx ↦
        (ContinuousLinearMap.proj (R := ℝ) idx).comp (kktJacobianCLM P v) := by
    ext d idx; rfl
  rw [hpi, hasFDerivAt_pi]
  intro idx
  let u₀ := stateToVec v
  have hpx : HasFDerivAt (projXCLM n m p) (projXCLM n m p) u₀ := (projXCLM n m p).hasFDerivAt
  have hpx0 : projXCLM n m p u₀ = v.x := by simp [projXCLM_apply, u₀]
  rcases idx with (i | j) | (i | (i | i))
  · -- Row 1: ∇_x L(v) = ∇f(x) - ∑ y_j ∇h_j(x) - ∑ w_j ∇g_j(x)
    have hfun : (fun u ↦ kktMapVec P u (Sum.inl (Sum.inl i))) =
        fun u ↦ (∇ P.obj (projXCLM n m p u)).ofLp i -
          (∑ j : Fin m, (∇ (P.eqCon j) (projXCLM n m p u)).ofLp i * u (Sum.inl (Sum.inr j))) -
          (∑ j : Fin p, (∇ (P.ineqCon j) (projXCLM n m p u)).ofLp i * u (Sum.inr (Sum.inl j))) := by
      ext u; simp [kktMapVec_def, lagGradX_apply, projXCLM_apply]
    rw [hfun]
    have h1 : HasFDerivAt (fun u ↦ (∇ P.obj (projXCLM n m p u)).ofLp i)
        (((EuclideanSpace.proj i).comp (fderiv ℝ (∇ P.obj) v.x)).comp (projXCLM n m p)) u₀ :=
      (hpx0.symm ▸ hasFDerivAt_coord_grad hf i).comp u₀ hpx
    have h2 : HasFDerivAt
        (fun u ↦ ∑ j : Fin m,
          (∇ (P.eqCon j) (projXCLM n m p u)).ofLp i * u (Sum.inl (Sum.inr j)))
        (∑ j : Fin m,
          ((∇ (P.eqCon j) v.x).ofLp i •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
              (Sum.inl (Sum.inr j)) +
            v.y j • (((EuclideanSpace.proj i).comp (fderiv ℝ (∇ (P.eqCon j)) v.x)).comp
              (projXCLM n m p)))) u₀ := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have ha : HasFDerivAt (fun u ↦ (∇ (P.eqCon j) (projXCLM n m p u)).ofLp i)
          (((EuclideanSpace.proj i).comp (fderiv ℝ (∇ (P.eqCon j)) v.x)).comp (projXCLM n m p))
          u₀ :=
        (hpx0.symm ▸ hasFDerivAt_coord_grad (hEq j) i).comp u₀ hpx
      have hb : HasFDerivAt (fun u : BlockIdx n m p → ℝ ↦ u (Sum.inl (Sum.inr j)))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
            (Sum.inl (Sum.inr j))) u₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
          (Sum.inl (Sum.inr j))).hasFDerivAt
      simpa [hpx0, u₀] using ha.fun_mul hb
    have h3 : HasFDerivAt
        (fun u ↦ ∑ j : Fin p,
          (∇ (P.ineqCon j) (projXCLM n m p u)).ofLp i * u (Sum.inr (Sum.inl j)))
        (∑ j : Fin p,
          ((∇ (P.ineqCon j) v.x).ofLp i •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
              (Sum.inr (Sum.inl j)) +
            v.w j • (((EuclideanSpace.proj i).comp (fderiv ℝ (∇ (P.ineqCon j)) v.x)).comp
              (projXCLM n m p)))) u₀ := by
      refine HasFDerivAt.fun_sum fun j _ ↦ ?_
      have ha : HasFDerivAt (fun u ↦ (∇ (P.ineqCon j) (projXCLM n m p u)).ofLp i)
          (((EuclideanSpace.proj i).comp (fderiv ℝ (∇ (P.ineqCon j)) v.x)).comp (projXCLM n m p))
          u₀ :=
        (hpx0.symm ▸ hasFDerivAt_coord_grad (hIneq j) i).comp u₀ hpx
      have hb : HasFDerivAt (fun u : BlockIdx n m p → ℝ ↦ u (Sum.inr (Sum.inl j)))
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
            (Sum.inr (Sum.inl j))) u₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
          (Sum.inr (Sum.inl j))).hasFDerivAt
      simpa [hpx0, u₀] using ha.fun_mul hb
    have hEqD :
        (ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inl i))).comp (kktJacobianCLM P v) =
          (((EuclideanSpace.proj i).comp (fderiv ℝ (∇ P.obj) v.x)).comp (projXCLM n m p)) -
          (∑ j : Fin m,
            ((∇ (P.eqCon j) v.x).ofLp i •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
                (Sum.inl (Sum.inr j)) +
              v.y j • (((EuclideanSpace.proj i).comp (fderiv ℝ (∇ (P.eqCon j)) v.x)).comp
                (projXCLM n m p)))) -
          (∑ j : Fin p,
            ((∇ (P.ineqCon j) v.x).ofLp i •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
                (Sum.inr (Sum.inl j)) +
              v.w j • (((EuclideanSpace.proj i).comp (fderiv ℝ (∇ (P.ineqCon j)) v.x)).comp
                (projXCLM n m p)))) := by
      ext d
      have hdx : d = stateToVec (vecToState d) := (stateToVec_vecToState d).symm
      conv_lhs => rw [hdx]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, kktJacobianCLM_apply,
        kktJacobian_mulVec_x, P.lagrangianHessianMatrix_eq_sub v.y v.w hf hEq hIneq]
      rw [Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.sum_mulVec, Matrix.sum_mulVec]
      simp only [FunLike.coe_sub, FunLike.coe_sum, FunLike.coe_add, FunLike.coe_smul,
        ContinuousLinearMap.coe_comp, Pi.sub_apply, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
        Function.comp_apply, ContinuousLinearMap.proj_apply, PiLp.proj_apply, smul_eq_mul,
        projXCLM_apply, fderiv_grad_apply_coord hf, fderiv_grad_apply_coord (hEq _),
        fderiv_grad_apply_coord (hIneq _), Matrix.smul_mulVec,
        Matrix.mulVec, dotProduct, eqJac_apply, ineqJac_apply, vecToState_x, vecToState_y,
        vecToState_w, Finset.sum_add_distrib]
      ring
    rw [hEqD]
    exact (h1.fun_sub h2).fun_sub h3
  · -- Row 2: h_j(x)
    have hdiff : DifferentiableAt ℝ (P.eqCon j) v.x :=
      (hEq j).differentiableAt (by norm_num)
    have h1 := (hpx0.symm ▸ hasFDerivAt_scalar_fn hdiff).comp u₀ hpx
    have hEqD :
        (ContinuousLinearMap.proj (R := ℝ) (Sum.inl (Sum.inr j))).comp (kktJacobianCLM P v) =
          (innerSL ℝ (∇ (P.eqCon j) (projXCLM n m p u₀))).comp (projXCLM n m p) := by
      ext d
      have hdx : d = stateToVec (vecToState d) := (stateToVec_vecToState d).symm
      conv_lhs => rw [hdx]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, kktJacobianCLM_apply,
        kktJacobian_mulVec_y, hpx0, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
        projXCLM_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [Matrix.mulVec, dotProduct, eqJac_apply, mul_comm]
    rw [hEqD]
    exact h1
  · -- Row 3: g_i(x) - s_i
    have hdiff : DifferentiableAt ℝ (P.ineqCon i) v.x :=
      (hIneq i).differentiableAt (by norm_num)
    have h1 := (hpx0.symm ▸ hasFDerivAt_scalar_fn hdiff).comp u₀ hpx
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
      (Sum.inr (Sum.inr (Sum.inl i)))).hasFDerivAt (x := u₀)
    have hEqD :
        (ContinuousLinearMap.proj (R := ℝ) (Sum.inr (Sum.inl i))).comp (kktJacobianCLM P v) =
          (innerSL ℝ (∇ (P.ineqCon i) (projXCLM n m p u₀))).comp (projXCLM n m p) -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
            (Sum.inr (Sum.inr (Sum.inl i))) := by
      ext d
      have hdx : d = stateToVec (vecToState d) := (stateToVec_vecToState d).symm
      conv_lhs => rw [hdx]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, kktJacobianCLM_apply,
        kktJacobian_mulVec_w, hpx0, FunLike.coe_sub, Pi.sub_apply, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, projXCLM_apply, EuclideanSpace.inner_eq_star_dotProduct]
      simp [Matrix.mulVec, dotProduct, ineqJac_apply, mul_comm]
    rw [hEqD]
    exact h1.fun_sub h2
  · -- Row 4: w_i - z_i
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
      (Sum.inr (Sum.inl i))).hasFDerivAt (x := u₀)
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
      (Sum.inr (Sum.inr (Sum.inr i)))).hasFDerivAt (x := u₀)
    have hEqD :
        (ContinuousLinearMap.proj (R := ℝ) (Sum.inr (Sum.inr (Sum.inl i)))).comp
            (kktJacobianCLM P v) =
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
            (Sum.inr (Sum.inl i)) -
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
            (Sum.inr (Sum.inr (Sum.inr i))) := by
      ext d
      have hdx : d = stateToVec (vecToState d) := (stateToVec_vecToState d).symm
      conv_lhs => rw [hdx]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, kktJacobianCLM_apply,
        kktJacobian_mulVec_s]
      simp
    rw [hEqD]
    exact h1.fun_sub h2
  · -- Row 5: z_i * s_i
    have h1 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
      (Sum.inr (Sum.inr (Sum.inr i)))).hasFDerivAt (x := u₀)
    have h2 := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
      (Sum.inr (Sum.inr (Sum.inl i)))).hasFDerivAt (x := u₀)
    have hEqD :
        (ContinuousLinearMap.proj (R := ℝ) (Sum.inr (Sum.inr (Sum.inr i)))).comp
            (kktJacobianCLM P v) =
          u₀ (Sum.inr (Sum.inr (Sum.inr i))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
              (Sum.inr (Sum.inr (Sum.inl i))) +
          u₀ (Sum.inr (Sum.inr (Sum.inl i))) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : BlockIdx n m p ↦ ℝ)
              (Sum.inr (Sum.inr (Sum.inr i))) := by
      ext d
      have hdx : d = stateToVec (vecToState d) := (stateToVec_vecToState d).symm
      conv_lhs => rw [hdx]
      rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, kktJacobianCLM_apply,
        kktJacobian_mulVec_z]
      simp [u₀]
    rw [hEqD]
    exact h1.fun_mul h2

/-! ### 4. Schur-Complement Matrices, Arc Formula, Linear Systems, and Neighborhood -/

/-- Schur-complement matrix `L̄(v) = ∇²_x L(v) + ∇g(x) S⁻¹ Z (∇g(x))ᵀ` (Assumption `(B3)`). -/
noncomputable def schurMatrixL {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    Matrix (Fin n) (Fin n) ℝ :=
  P.lagrangianHessianMatrix v.x v.y v.w +
    ineqJac P v.x * Matrix.diagonal (fun i ↦ (v.s i)⁻¹ * v.z i) * (ineqJac P v.x)ᵀ

theorem schurMatrixL_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    schurMatrixL P v = P.lagrangianHessianMatrix v.x v.y v.w +
      ineqJac P v.x * Matrix.diagonal (fun i ↦ (v.s i)⁻¹ * v.z i) * (ineqJac P v.x)ᵀ := by rfl

/-- Equality-constraint Schur complement `H̄(v) = (∇h(x))ᵀ L̄(v)⁻¹ ∇h(x)` (Lemma 4.7). -/
noncomputable def schurMatrixH {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    Matrix (Fin m) (Fin m) ℝ :=
  (eqJac P v.x)ᵀ * (schurMatrixL P v)⁻¹ * eqJac P v.x

theorem schurMatrixH_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) :
    schurMatrixH P v = (eqJac P v.x)ᵀ * (schurMatrixL P v)⁻¹ * eqJac P v.x := by rfl

/-- Elliptic arc formula `v(α) = v - v̇ sin(α) + v̈ (1 - cos(α))` (eq. `(vAlpha)`). -/
noncomputable def arcEval {n m p : ℕ} (v vdot vddot : State n m p) (α : ℝ) : State n m p :=
  vecToState (fun idx ↦
    stateToVec v idx - stateToVec vdot idx * Real.sin α +
      stateToVec vddot idx * (1 - Real.cos α))

theorem arcEval_def {n m p : ℕ} (v vdot vddot : State n m p) (α : ℝ) :
    arcEval v vdot vddot α = vecToState (fun idx ↦
      stateToVec v idx - stateToVec vdot idx * Real.sin α +
        stateToVec vddot idx * (1 - Real.cos α)) := by rfl

@[simp] theorem stateToVec_arcEval {n m p : ℕ} (v vdot vddot : State n m p) (α : ℝ)
    (idx : BlockIdx n m p) :
    stateToVec (arcEval v vdot vddot α) idx =
      stateToVec v idx - stateToVec vdot idx * Real.sin α +
        stateToVec vddot idx * (1 - Real.cos α) := by
  simp [arcEval_def]

@[simp] theorem arcEval_zero {n m p : ℕ} (v vdot vddot : State n m p) :
    arcEval v vdot vddot 0 = v := by
  rw [← vecToState_stateToVec (arcEval v vdot vddot 0), ← vecToState_stateToVec v]
  congr 1; ext idx; simp

@[simp] theorem arcEval_x {n m p : ℕ} (v vdot vddot : State n m p) (α : ℝ) (i : Fin n) :
    (arcEval v vdot vddot α).x.ofLp i =
      v.x.ofLp i - vdot.x.ofLp i * Real.sin α + vddot.x.ofLp i * (1 - Real.cos α) := by rfl

@[simp] theorem arcEval_y {n m p : ℕ} (v vdot vddot : State n m p) (α : ℝ) (j : Fin m) :
    (arcEval v vdot vddot α).y j =
      v.y j - vdot.y j * Real.sin α + vddot.y j * (1 - Real.cos α) := by rfl

@[simp] theorem arcEval_w {n m p : ℕ} (v vdot vddot : State n m p) (α : ℝ) (i : Fin p) :
    (arcEval v vdot vddot α).w i =
      v.w i - vdot.w i * Real.sin α + vddot.w i * (1 - Real.cos α) := by rfl

@[simp] theorem arcEval_s {n m p : ℕ} (v vdot vddot : State n m p) (α : ℝ) (i : Fin p) :
    (arcEval v vdot vddot α).s i =
      v.s i - vdot.s i * Real.sin α + vddot.s i * (1 - Real.cos α) := by rfl

@[simp] theorem arcEval_z {n m p : ℕ} (v vdot vddot : State n m p) (α : ℝ) (i : Fin p) :
    (arcEval v vdot vddot α).z i =
      v.z i - vdot.z i * Real.sin α + vddot.z i * (1 - Real.cos α) := by rfl

/-- Centering indicator vector `ē = (0, 0, 0, 0, e)` with `1`s in the complementarity block. -/
def centeringVec (n m p : ℕ) : BlockIdx n m p → ℝ :=
  Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)))

@[simp] theorem centeringVec_x {n m p : ℕ} (i : Fin n) :
    centeringVec n m p (Sum.inl (Sum.inl i)) = 0 := by rfl

@[simp] theorem centeringVec_y {n m p : ℕ} (j : Fin m) :
    centeringVec n m p (Sum.inl (Sum.inr j)) = 0 := by rfl

@[simp] theorem centeringVec_w {n m p : ℕ} (i : Fin p) :
    centeringVec n m p (Sum.inr (Sum.inl i)) = 0 := by rfl

@[simp] theorem centeringVec_s {n m p : ℕ} (i : Fin p) :
    centeringVec n m p (Sum.inr (Sum.inr (Sum.inl i))) = 0 := by rfl

@[simp] theorem centeringVec_z {n m p : ℕ} (i : Fin p) :
    centeringVec n m p (Sum.inr (Sum.inr (Sum.inr i))) = 1 := by rfl

/-- Right-hand side `k(v) - σ μ ē` of the first-order linear system `(firstOrderM)`. -/
noncomputable def firstOrderRHS {n m p : ℕ} (P : NLP n m p) (v : State n m p) (σ : ℝ) :
    BlockIdx n m p → ℝ :=
  fun idx ↦ kktMap P v idx - σ * dualMeasure v * centeringVec n m p idx

theorem firstOrderRHS_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) (σ : ℝ) :
    firstOrderRHS P v σ =
      fun idx ↦ kktMap P v idx - σ * dualMeasure v * centeringVec n m p idx := by rfl

/-- First-order linear system `k'(v) v̇ = k(v) - σ μ ē` (eq. `(firstOrderM)`). -/
def FirstOrderSystem {n m p : ℕ} (P : NLP n m p) (v : State n m p) (σ : ℝ)
    (vdot : State n m p) : Prop :=
  kktJacobian P v *ᵥ stateToVec vdot = firstOrderRHS P v σ

theorem firstOrderSystem_def {n m p : ℕ} (P : NLP n m p) (v : State n m p) (σ : ℝ)
    (vdot : State n m p) :
    FirstOrderSystem P v σ vdot =
      (kktJacobian P v *ᵥ stateToVec vdot = firstOrderRHS P v σ) := by rfl

theorem FirstOrderSystem.row_w_sub_z {n m p : ℕ} {P : NLP n m p} {v vdot : State n m p} {σ : ℝ}
    (h : FirstOrderSystem P v σ vdot) (i : Fin p) :
    vdot.w i - vdot.z i = v.w i - v.z i := by
  have hi := congr_fun h (Sum.inr (Sum.inr (Sum.inl i)))
  rw [kktJacobian_mulVec_s] at hi
  simpa [firstOrderRHS_def] using hi

theorem FirstOrderSystem.row_zs {n m p : ℕ} {P : NLP n m p} {v vdot : State n m p} {σ : ℝ}
    (h : FirstOrderSystem P v σ vdot) (i : Fin p) :
    v.z i * vdot.s i + v.s i * vdot.z i = v.z i * v.s i - σ * dualMeasure v := by
  have hi := congr_fun h (Sum.inr (Sum.inr (Sum.inr i)))
  rw [kktJacobian_mulVec_z] at hi
  simpa [firstOrderRHS_def] using hi

/-- Third-order directional term `(∇³_x L(v)) v̇_x v̇_x` computed via the Fréchet derivative of
`x ↦ P.lagrangianHessianMatrix x v.y v.w *ᵥ vdot.x.ofLp` along `vdot.x` (eq. `(Lxx)`). -/
noncomputable def lagThirdDerivVec {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) :
    Fin n → ℝ :=
  fderiv ℝ (fun x' ↦ P.lagrangianHessianMatrix x' v.y v.w *ᵥ vdot.x.ofLp) v.x vdot.x

theorem lagThirdDerivVec_def {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) :
    lagThirdDerivVec P v vdot =
      fderiv ℝ (fun x' ↦ P.lagrangianHessianMatrix x' v.y v.w *ᵥ vdot.x.ofLp) v.x vdot.x := by rfl

/-- Second-order cross-term `(∇²_x h(x)) v̇_y v̇_x = ∑_j v̇_y_j (∇² h_j(x)) v̇_x` (eq. `(hyx)`). -/
noncomputable def eqHessMulVec {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) : Fin n → ℝ :=
  fun k ↦ ∑ j : Fin m, vdot.y j * (hessianMatrix (P.eqCon j) v.x *ᵥ vdot.x.ofLp) k

theorem eqHessMulVec_def {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) :
    eqHessMulVec P v vdot =
      fun k ↦ ∑ j : Fin m, vdot.y j * (hessianMatrix (P.eqCon j) v.x *ᵥ vdot.x.ofLp) k := by rfl

/-- Second-order cross-term `(∇²_x g(x)) v̇_w v̇_x = ∑_j v̇_w_j (∇² g_j(x)) v̇_x` (eq. `(gzx)`). -/
noncomputable def ineqHessMulVec {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) : Fin n → ℝ :=
  fun k ↦ ∑ j : Fin p, vdot.w j * (hessianMatrix (P.ineqCon j) v.x *ᵥ vdot.x.ofLp) k

theorem ineqHessMulVec_def {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) :
    ineqHessMulVec P v vdot =
      fun k ↦ ∑ j : Fin p, vdot.w j * (hessianMatrix (P.ineqCon j) v.x *ᵥ vdot.x.ofLp) k := by rfl

/-- Quadratic form vector `(∇²_x h(x))ᵀ v̇_x v̇_x` with entries `v̇_xᵀ (∇² h_j(x)) v̇_x`
(eq. `(hxx)`). -/
noncomputable def eqHessQuad {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) : Fin m → ℝ :=
  fun j ↦ vdot.x.ofLp ⬝ᵥ (hessianMatrix (P.eqCon j) v.x *ᵥ vdot.x.ofLp)

theorem eqHessQuad_def {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) :
    eqHessQuad P v vdot =
      fun j ↦ vdot.x.ofLp ⬝ᵥ (hessianMatrix (P.eqCon j) v.x *ᵥ vdot.x.ofLp) := by rfl

/-- Quadratic form vector `(∇²_x g(x))ᵀ v̇_x v̇_x` with entries `v̇_xᵀ (∇² g_i(x)) v̇_x`
(eq. `(gxx)`). -/
noncomputable def ineqHessQuad {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) : Fin p → ℝ :=
  fun i ↦ vdot.x.ofLp ⬝ᵥ (hessianMatrix (P.ineqCon i) v.x *ᵥ vdot.x.ofLp)

theorem ineqHessQuad_def {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) :
    ineqHessQuad P v vdot =
      fun i ↦ vdot.x.ofLp ⬝ᵥ (hessianMatrix (P.ineqCon i) v.x *ᵥ vdot.x.ofLp) := by rfl

/-- Right-hand side of the exact second-order system `(secondOrder)` (used in Algorithms 3.1
and 3.2). -/
noncomputable def secondOrderRHSExact {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) :
    BlockIdx n m p → ℝ :=
  Sum.elim
    (Sum.elim
      (fun k ↦ -(lagThirdDerivVec P v vdot k) +
        2 * eqHessMulVec P v vdot k + 2 * ineqHessMulVec P v vdot k)
      (fun j ↦ -(eqHessQuad P v vdot j)))
    (Sum.elim
      (fun i ↦ -(ineqHessQuad P v vdot i))
      (Sum.elim (fun _ ↦ 0) (fun i ↦ -2 * vdot.z i * vdot.s i)))

theorem secondOrderRHSExact_def {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) :
    secondOrderRHSExact P v vdot =
      Sum.elim
        (Sum.elim
          (fun k ↦ -(lagThirdDerivVec P v vdot k) +
            2 * eqHessMulVec P v vdot k + 2 * ineqHessMulVec P v vdot k)
          (fun j ↦ -(eqHessQuad P v vdot j)))
        (Sum.elim
          (fun i ↦ -(ineqHessQuad P v vdot i))
          (Sum.elim (fun _ ↦ 0) (fun i ↦ -2 * vdot.z i * vdot.s i))) := by rfl

/-- Right-hand side of the approximate second-order system `(secondOrderM)` omitting third-order
derivatives (used in Algorithm 3.3). -/
noncomputable def secondOrderRHSApprox {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) :
    BlockIdx n m p → ℝ :=
  Sum.elim
    (Sum.elim
      (fun k ↦ 2 * (ineqHessMulVec P v vdot k + eqHessMulVec P v vdot k))
      (fun j ↦ -(eqHessQuad P v vdot j)))
    (Sum.elim
      (fun i ↦ -(ineqHessQuad P v vdot i))
      (Sum.elim (fun _ ↦ 0) (fun i ↦ -2 * vdot.z i * vdot.s i)))

theorem secondOrderRHSApprox_def {n m p : ℕ} (P : NLP n m p) (v vdot : State n m p) :
    secondOrderRHSApprox P v vdot =
      Sum.elim
        (Sum.elim
          (fun k ↦ 2 * (ineqHessMulVec P v vdot k + eqHessMulVec P v vdot k))
          (fun j ↦ -(eqHessQuad P v vdot j)))
        (Sum.elim
          (fun i ↦ -(ineqHessQuad P v vdot i))
          (Sum.elim (fun _ ↦ 0) (fun i ↦ -2 * vdot.z i * vdot.s i))) := by rfl

/-- Selector for the three infeasible arc-search interior-point algorithms of Section 3:
`algo1` = Algorithm 3.1 (`mainAlgo0`, `[yiy22]`), `algo2` = Algorithm 3.2 (`mainAlgo2`),
`algo3` = Algorithm 3.3 (`mainAlgo1`). -/
inductive AlgoVariant : Type
  | algo1
  | algo2
  | algo3
  deriving DecidableEq

/-- Second-order RHS selected by an algorithm variant (`secondOrder` for `algo1`/`algo2`,
`secondOrderM` for `algo3`). -/
noncomputable def secondOrderRHS {n m p : ℕ} (alg : AlgoVariant) (P : NLP n m p)
    (v vdot : State n m p) : BlockIdx n m p → ℝ :=
  match alg with
  | .algo1 | .algo2 => secondOrderRHSExact P v vdot
  | .algo3 => secondOrderRHSApprox P v vdot

theorem secondOrderRHS_def {n m p : ℕ} (alg : AlgoVariant) (P : NLP n m p)
    (v vdot : State n m p) :
    secondOrderRHS alg P v vdot =
      match alg with
      | .algo1 | .algo2 => secondOrderRHSExact P v vdot
      | .algo3 => secondOrderRHSApprox P v vdot := by rfl

/-- Second-order linear system `k'(v) v̈ = rhs(v, v̇)` (eqs. `(secondOrder)` / `(secondOrderM)`). -/
def SecondOrderSystem {n m p : ℕ} (alg : AlgoVariant) (P : NLP n m p)
    (v vdot vddot : State n m p) : Prop :=
  kktJacobian P v *ᵥ stateToVec vddot = secondOrderRHS alg P v vdot

theorem secondOrderSystem_def {n m p : ℕ} (alg : AlgoVariant) (P : NLP n m p)
    (v vdot vddot : State n m p) :
    SecondOrderSystem alg P v vdot vddot =
      (kktJacobian P v *ᵥ stateToVec vddot = secondOrderRHS alg P v vdot) := by rfl

theorem SecondOrderSystem.row_w_sub_z {n m p : ℕ} {alg : AlgoVariant} {P : NLP n m p}
    {v vdot vddot : State n m p} (h : SecondOrderSystem alg P v vdot vddot) (i : Fin p) :
    vddot.w i - vddot.z i = 0 := by
  have hi := congr_fun h (Sum.inr (Sum.inr (Sum.inl i)))
  rw [kktJacobian_mulVec_s] at hi
  cases alg <;> simpa [secondOrderRHS, secondOrderRHSExact, secondOrderRHSApprox] using hi

theorem SecondOrderSystem.row_zs {n m p : ℕ} {alg : AlgoVariant} {P : NLP n m p}
    {v vdot vddot : State n m p} (h : SecondOrderSystem alg P v vdot vddot) (i : Fin p) :
    v.z i * vddot.s i + v.s i * vddot.z i = -2 * vdot.z i * vdot.s i := by
  have hi := congr_fun h (Sum.inr (Sum.inr (Sum.inr i)))
  rw [kktJacobian_mulVec_z] at hi
  cases alg <;> simpa [secondOrderRHS, secondOrderRHSExact, secondOrderRHSApprox] using hi

/-- Minimum complementarity product `min_{i} (z_i s_i)` (requires `p ≥ 1`). -/
def minCompl {n m p : ℕ} [NeZero p] (v : State n m p) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i : Fin p ↦ v.z i * v.s i)

theorem minCompl_def {n m p : ℕ} [NeZero p] (v : State n m p) :
    minCompl v = Finset.univ.inf' Finset.univ_nonempty (fun i : Fin p ↦ v.z i * v.s i) := by rfl

theorem minCompl_le {n m p : ℕ} [NeZero p] (v : State n m p) (i : Fin p) :
    minCompl v ≤ v.z i * v.s i :=
  Finset.inf'_le (fun j ↦ v.z j * v.s j) (Finset.mem_univ i)

theorem le_minCompl_iff {n m p : ℕ} [NeZero p] {v : State n m p} {c : ℝ} :
    c ≤ minCompl v ↔ ∀ i : Fin p, c ≤ v.z i * v.s i := by
  simp [minCompl_def]

theorem minCompl_pos {n m p : ℕ} [NeZero p] {v : State n m p} (hv : IsStrictlyPositive v) :
    0 < minCompl v := by
  rw [minCompl_def, Finset.lt_inf'_iff]
  intro i _
  exact mul_pos (hv.2.2 i) (hv.2.1 i)

theorem minCompl_le_dualMeasure {n m p : ℕ} [NeZero p] (v : State n m p) :
    minCompl v ≤ dualMeasure v := by
  have hp : (0 : ℝ) < p := Nat.cast_pos.mpr (NeZero.pos p)
  rw [dualMeasure_def, le_div_iff₀ hp]
  have hsum : minCompl v * (p : ℝ) = ∑ _i : Fin p, minCompl v := by simp [mul_comm]
  rw [hsum]
  exact Finset.sum_le_sum fun i _ ↦ minCompl_le v i

/-- Wide-neighborhood set `Ω(ε)` of equation `(epsilonSet)` (with the `min (Z⁰ s⁰)` scaling
used throughout Section 4, e.g. equations `(inter1)`–`(inter3)`). -/
def omegaSet {n m p : ℕ} [NeZero p] (P : NLP n m p) (v₀ : State n m p) (ε : ℝ) :
    Set (State n m p) :=
  {v | IsStrictlyPositive v ∧ ε ≤ merit P v ∧ merit P v ≤ merit P v₀ ∧
    (1 / 2 : ℝ) * minCompl v₀ * (merit P v / merit P v₀) ≤ minCompl v}

theorem mem_omegaSet_iff {n m p : ℕ} [NeZero p] (P : NLP n m p) (v₀ : State n m p) (ε : ℝ)
    (v : State n m p) :
    v ∈ omegaSet P v₀ ε ↔
      IsStrictlyPositive v ∧ ε ≤ merit P v ∧ merit P v ≤ merit P v₀ ∧
      (1 / 2 : ℝ) * minCompl v₀ * (merit P v / merit P v₀) ≤ minCompl v := by rfl

/-- The initial point `v⁰` belongs to `Ω(ε)` whenever `(w⁰, s⁰, z⁰) > 0` and `0 < ε ≤ φ(v⁰)`. -/
theorem init_mem_omegaSet {n m p : ℕ} [NeZero p] (P : NLP n m p) {v₀ : State n m p} {ε : ℝ}
    (hv₀ : IsStrictlyPositive v₀) (hε : 0 < ε) (hφ : ε ≤ merit P v₀) :
    v₀ ∈ omegaSet P v₀ ε := by
  have hφ0 : 0 < merit P v₀ := lt_of_lt_of_le hε hφ
  have hmin0 : 0 < minCompl v₀ := minCompl_pos hv₀
  refine ⟨hv₀, hφ, le_rfl, ?_⟩
  rw [div_self (ne_of_gt hφ0), mul_one]
  linarith

end Papers.arxiv_2406_00436
