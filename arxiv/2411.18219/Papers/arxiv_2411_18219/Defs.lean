/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaap Eising, Florian Dörfler, "On analysis
   of open optimization algorithms", arXiv:2411.18219, https://arxiv.org/abs/2411.18219.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Tactic.Abel

/-!
# Core Definitions for Open Optimization Algorithms and Incremental Dissipativity

This module defines the quadratic forms, dynamical system models, closed-loop interconnections,
and incremental dissipativity and contraction predicates studied in Jaap Eising and Florian
Dörfler, *"On analysis of open optimization algorithms"* (`arXiv:2411.18219`). Oracle
properties reuse canonical predicates from Mathlib (`LipschitzWith`, `StrongConvexOn`, `ConvexOn`)
and `PaperLib` (`IsMonotoneOperator`, `IsStronglyMonotoneOperator`, `IsFirmlyNonexpansive`,
`TauCeti.proximalMap`, `Optimization.convexProj`).

## Main declarations

* **Quadratic forms & block vectors**: `quadForm`, `stackVec`, `quadStorage`, `quadSupply`.
* **Dynamical systems & interconnections**: `ClosedLinearSystem`, `OpenLinearSystem`,
  `NonlinearPlant`, `IsClosedLoopPlantAlg`, `closedLoopStateTraj`.
* **Incremental dissipativity & contraction**: `IsIncrementallyDissipative`,
  `IsStrictlyIncrementallyDissipative`, `IsExpIncrementallyDissipative`, `IsNonexpansive`,
  `IsContracting`, `IsExpContracting`.

## Source correspondence

Read against `onlineopt.tex` (`arXiv:2411.18219`):
* Section 2: `OpenLinearSystem`,
  `OpenLinearSystem.IsTrajectory`, `OpenLinearSystem.IsOpenAlgTrajectory`,
  `OpenLinearSystem.IsExtAlgTrajectory`, `OpenLinearSystem.IsNominalStateTraj`.
* Section 3.1: `NonlinearPlant`, `IsClosedLoopPlantAlg`,
  `closedLoopStateTraj`.
* Section 4.1: `quadSupply`.
* Section 4.2: `ClosedLinearSystem`, `quadStorage`,
  `IsIncrementallyDissipative`, `IsStrictlyIncrementallyDissipative`,
  `IsExpIncrementallyDissipative`, `IsNonexpansive`, `IsContracting`, `IsExpContracting`.
* Section 5: `OpenLinearSystem.IsNominalStationaryPoint`.

## Formalization Notes

None.
-/

public section

open Matrix

namespace Papers.arxiv_2411_18219

/-! ### Quadratic forms and stacked Euclidean vectors -/

section QuadraticForms

/-- Real quadratic form `vᵀ M v` on a finite-dimensional Euclidean space `EuclideanSpace ℝ ι`. -/
noncomputable def quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) : ℝ :=
  star v.ofLp ⬝ᵥ M *ᵥ v.ofLp

/-- Defining formula for `quadForm`. -/
theorem quadForm_def {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadForm M v = star v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by rfl

theorem quadForm_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadForm M v = v.ofLp ⬝ᵥ M *ᵥ v.ofLp := by
  simp [quadForm]

@[simp]
theorem quadForm_zero_vec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    quadForm M 0 = 0 := by
  simp [quadForm]

@[simp]
theorem quadForm_zero_mat {ι : Type*} [Fintype ι] (v : EuclideanSpace ℝ ι) :
    quadForm (0 : Matrix ι ι ℝ) v = 0 := by
  simp [quadForm]

@[simp]
theorem quadForm_one {ι : Type*} [Fintype ι] [DecidableEq ι] (v : EuclideanSpace ℝ ι) :
    quadForm (1 : Matrix ι ι ℝ) v = ‖v‖ ^ 2 := by
  rw [quadForm_apply, one_mulVec, EuclideanSpace.real_norm_sq_eq]
  simp [dotProduct, sq]

@[simp]
theorem quadForm_smul {ι : Type*} [Fintype ι] (c : ℝ) (M : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    quadForm (c • M) v = c * quadForm M v := by
  simp [quadForm_apply, smul_mulVec]

@[simp]
theorem quadForm_add {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    quadForm (M₁ + M₂) v = quadForm M₁ v + quadForm M₂ v := by
  simp [quadForm_apply, add_mulVec, dotProduct_add]

@[simp]
theorem quadForm_sub {ι : Type*} [Fintype ι] (M₁ M₂ : Matrix ι ι ℝ)
    (v : EuclideanSpace ℝ ι) :
    quadForm (M₁ - M₂) v = quadForm M₁ v - quadForm M₂ v := by
  simp [quadForm_apply, sub_mulVec, dotProduct_sub]

@[simp]
theorem quadForm_neg {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : EuclideanSpace ℝ ι) :
    quadForm (-M) v = -quadForm M v := by
  simp [quadForm_apply, neg_mulVec]

/-- Congruence identity `(M v)ᵀ S (M v) = vᵀ (Mᵀ S M) v`. -/
theorem quadForm_conj_mulVec {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : Matrix κ ι ℝ) (S : Matrix κ κ ℝ) (v : EuclideanSpace ℝ ι) :
    quadForm (Mᵀ * S * M) v = quadForm S (WithLp.toLp 2 (M *ᵥ v.ofLp)) := by
  rw [quadForm_apply, quadForm_apply, WithLp.ofLp_toLp]
  calc v.ofLp ⬝ᵥ (Mᵀ * S * M) *ᵥ v.ofLp
      = v.ofLp ⬝ᵥ (Mᵀ *ᵥ ((S * M) *ᵥ v.ofLp)) := by rw [Matrix.mul_assoc, Matrix.mulVec_mulVec]
    _ = (v.ofLp ᵥ* Mᵀ) ⬝ᵥ ((S * M) *ᵥ v.ofLp) := by rw [Matrix.dotProduct_mulVec]
    _ = (M *ᵥ v.ofLp) ⬝ᵥ S *ᵥ (M *ᵥ v.ofLp) := by
          rw [Matrix.vecMul_transpose, Matrix.mulVec_mulVec]

/-- A positive semidefinite matrix induces a nonnegative quadratic form. -/
theorem quadForm_nonneg_of_posSemidef {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.PosSemidef) (v : EuclideanSpace ℝ ι) : 0 ≤ quadForm P v := by
  simpa only [quadForm_def] using hP.dotProduct_mulVec_nonneg v.ofLp

/-- A positive definite matrix induces a strictly positive quadratic form off zero. -/
theorem quadForm_pos_of_posDef {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) {v : EuclideanSpace ℝ ι} (hv : v ≠ 0) : 0 < quadForm P v := by
  have hv' : v.ofLp ≠ 0 := fun h ↦ hv (WithLp.ofLp_injective 2 h)
  simpa only [quadForm_def] using hP.dotProduct_mulVec_pos hv'

/-- For `P.PosDef`, `quadForm P v = 0` holds if and only if `v = 0`. -/
theorem quadForm_eq_zero_iff_of_posDef {ι : Type*} [Fintype ι] {P : Matrix ι ι ℝ}
    (hP : P.PosDef) {v : EuclideanSpace ℝ ι} : quadForm P v = 0 ↔ v = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ quadForm_zero_vec P⟩
  by_contra hne
  exact (quadForm_pos_of_posDef hP hne).ne' h

/-- Stack two Euclidean vectors `x : EuclideanSpace ℝ α` and `y : EuclideanSpace ℝ β` into
`EuclideanSpace ℝ (α ⊕ β)`. -/
def stackVec {α β : Type*}
    (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β) : EuclideanSpace ℝ (α ⊕ β) :=
  WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp)

/-- Defining formula for `stackVec`. -/
theorem stackVec_def {α β : Type*}
    (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β) :
    stackVec x y = WithLp.toLp 2 (Sum.elim x.ofLp y.ofLp) := by rfl

@[simp]
theorem ofLp_stackVec {α β : Type*}
    (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β) :
    (stackVec x y).ofLp = Sum.elim x.ofLp y.ofLp := by rfl

@[simp]
theorem stackVec_zero {α β : Type*} :
    stackVec (0 : EuclideanSpace ℝ α) (0 : EuclideanSpace ℝ β) = 0 := by
  ext i; rcases i with i | j <;> simp [stackVec]

@[simp]
theorem stackVec_sub {α β : Type*}
    (x₁ x₂ : EuclideanSpace ℝ α) (y₁ y₂ : EuclideanSpace ℝ β) :
    stackVec (x₁ - x₂) (y₁ - y₂) = stackVec x₁ y₁ - stackVec x₂ y₂ := by
  ext i; rcases i with i | j <;> simp [stackVec]

@[simp]
theorem stackVec_eq_zero_iff {α β : Type*}
    {x : EuclideanSpace ℝ α} {y : EuclideanSpace ℝ β} :
    stackVec x y = 0 ↔ x = 0 ∧ y = 0 := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨hx, hy⟩ ↦ by subst hx hy; exact stackVec_zero⟩
  · ext i; simpa [stackVec] using congrFun (congrArg WithLp.ofLp h) (Sum.inl i)
  · ext j; simpa [stackVec] using congrFun (congrArg WithLp.ofLp h) (Sum.inr j)

/-- Block-matrix quadratic form evaluation on `stackVec x y`. -/
theorem quadForm_fromBlocks {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℝ) (B : Matrix α β ℝ) (C : Matrix β α ℝ) (D : Matrix β β ℝ)
    (x : EuclideanSpace ℝ α) (y : EuclideanSpace ℝ β) :
    quadForm (Matrix.fromBlocks A B C D) (stackVec x y) =
      x.ofLp ⬝ᵥ A *ᵥ x.ofLp + x.ofLp ⬝ᵥ B *ᵥ y.ofLp +
        y.ofLp ⬝ᵥ C *ᵥ x.ofLp + y.ofLp ⬝ᵥ D *ᵥ y.ofLp := by
  rw [quadForm_apply, ofLp_stackVec, Matrix.fromBlocks_mulVec, Matrix.dotProduct_block]
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, dotProduct_add]
  abel

/-- Quadratic storage function `V(Δx) = Δxᵀ P Δx` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def quadStorage {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Δx : EuclideanSpace ℝ (Fin n)) : ℝ :=
  quadForm P Δx

/-- Defining formula for `quadStorage`. -/
theorem quadStorage_def {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Δx : EuclideanSpace ℝ (Fin n)) :
    quadStorage P Δx = quadForm P Δx := by rfl

theorem quadStorage_apply {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (Δx : EuclideanSpace ℝ (Fin n)) :
    quadStorage P Δx = Δx.ofLp ⬝ᵥ P *ᵥ Δx.ofLp :=
  quadForm_apply P Δx

@[simp]
theorem quadStorage_zero {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    quadStorage P 0 = 0 :=
  quadForm_zero_vec P

/-- Nonnegativity of `quadStorage P` when `P.PosSemidef`. -/
theorem quadStorage_nonneg {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosSemidef) (Δx : EuclideanSpace ℝ (Fin n)) : 0 ≤ quadStorage P Δx :=
  quadForm_nonneg_of_posSemidef hP Δx

/-- Strict positivity of `quadStorage P` off `0` when `P.PosDef`. -/
theorem quadStorage_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hP : P.PosDef) {Δx : EuclideanSpace ℝ (Fin n)} (hΔx : Δx ≠ 0) :
    0 < quadStorage P Δx :=
  quadForm_pos_of_posDef hP hΔx

/-- Quadratic incremental supply rate `s(Δy, Δu) = [Δy; Δu]ᵀ S [Δy; Δu]`. -/
noncomputable def quadSupply {p m : ℕ} (S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)
    (Δy : EuclideanSpace ℝ (Fin p)) (Δu : EuclideanSpace ℝ (Fin m)) : ℝ :=
  quadForm S (stackVec Δy Δu)

/-- Defining formula for `quadSupply`. -/
theorem quadSupply_def {p m : ℕ} (S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)
    (Δy : EuclideanSpace ℝ (Fin p)) (Δu : EuclideanSpace ℝ (Fin m)) :
    quadSupply S Δy Δu = quadForm S (stackVec Δy Δu) := by rfl

theorem quadSupply_apply {p m : ℕ} (S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)
    (Δy : EuclideanSpace ℝ (Fin p)) (Δu : EuclideanSpace ℝ (Fin m)) :
    quadSupply S Δy Δu =
      (Sum.elim Δy.ofLp Δu.ofLp) ⬝ᵥ S *ᵥ (Sum.elim Δy.ofLp Δu.ofLp) := by
  simp [quadSupply, quadForm_apply]

@[simp]
theorem quadSupply_smul {p m : ℕ} (c : ℝ)
    (S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)
    (Δy : EuclideanSpace ℝ (Fin p)) (Δu : EuclideanSpace ℝ (Fin m)) :
    quadSupply (c • S) Δy Δu = c * quadSupply S Δy Δu :=
  quadForm_smul c S (stackVec Δy Δu)

@[simp]
theorem quadSupply_add {p m : ℕ}
    (S₁ S₂ : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)
    (Δy : EuclideanSpace ℝ (Fin p)) (Δu : EuclideanSpace ℝ (Fin m)) :
    quadSupply (S₁ + S₂) Δy Δu = quadSupply S₁ Δy Δu + quadSupply S₂ Δy Δu :=
  quadForm_add S₁ S₂ (stackVec Δy Δu)

@[simp]
theorem quadSupply_neg {p m : ℕ}
    (S : Matrix (Fin p ⊕ Fin m) (Fin p ⊕ Fin m) ℝ)
    (Δy : EuclideanSpace ℝ (Fin p)) (Δu : EuclideanSpace ℝ (Fin m)) :
    quadSupply (-S) Δy Δu = -quadSupply S Δy Δu :=
  quadForm_neg S (stackVec Δy Δu)

end QuadraticForms

/-! ### Dynamical system models and interconnections (Sections 2–5) -/

section DynamicalSystems

/-- A discrete-time linear input-state-output system `x_{k+1} = A x_k + B u_k`,
`y_k = C x_k + D u_k` used in Lemma `lem:LMI`. -/
@[ext]
structure ClosedLinearSystem (n m p : ℕ) where
  /-- State transition matrix. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Input-to-state matrix. -/
  B : Matrix (Fin n) (Fin m) ℝ
  /-- State-to-output matrix. -/
  C : Matrix (Fin p) (Fin n) ℝ
  /-- Direct feedthrough matrix. -/
  D : Matrix (Fin p) (Fin m) ℝ

/-- Trajectory predicate `(x, u, y)` for a `ClosedLinearSystem`. -/
def ClosedLinearSystem.IsTrajectory {n m p : ℕ} (sys : ClosedLinearSystem n m p)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (y : ℕ → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ k : ℕ,
    (x (k + 1)).ofLp = sys.A *ᵥ (x k).ofLp + sys.B *ᵥ (u k).ofLp ∧
    (y k).ofLp = sys.C *ᵥ (x k).ofLp + sys.D *ᵥ (u k).ofLp

/-- Defining formula for `ClosedLinearSystem.IsTrajectory`. -/
theorem ClosedLinearSystem.isTrajectory_def {n m p : ℕ} (sys : ClosedLinearSystem n m p)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (y : ℕ → EuclideanSpace ℝ (Fin p)) :
    sys.IsTrajectory x u y = ∀ k : ℕ,
      (x (k + 1)).ofLp = sys.A *ᵥ (x k).ofLp + sys.B *ᵥ (u k).ofLp ∧
      (y k).ofLp = sys.C *ᵥ (x k).ofLp + sys.D *ᵥ (u k).ofLp := by rfl

@[simp]
theorem ClosedLinearSystem.isTrajectory_iff {n m p : ℕ} (sys : ClosedLinearSystem n m p)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m))
    (y : ℕ → EuclideanSpace ℝ (Fin p)) :
    sys.IsTrajectory x u y ↔ ∀ k : ℕ,
      (x (k + 1)).ofLp = sys.A *ᵥ (x k).ofLp + sys.B *ᵥ (u k).ofLp ∧
      (y k).ofLp = sys.C *ᵥ (x k).ofLp + sys.D *ᵥ (u k).ofLp := by exact Iff.rfl

/-- Difference of two `ClosedLinearSystem` trajectories is again a trajectory. -/
theorem ClosedLinearSystem.IsTrajectory.sub {n m p : ℕ} {sys : ClosedLinearSystem n m p}
    {x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin n)} {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin m)}
    {y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin p)}
    (h₁ : sys.IsTrajectory x₁ u₁ y₁) (h₂ : sys.IsTrajectory x₂ u₂ y₂) :
    sys.IsTrajectory (x₁ - x₂) (u₁ - u₂) (y₁ - y₂) := by
  intro k
  obtain ⟨hx₁, hy₁⟩ := h₁ k
  obtain ⟨hx₂, hy₂⟩ := h₂ k
  simp only [Pi.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub]
  exact ⟨by rw [hx₁, hx₂]; abel, by rw [hy₁, hy₂]; abel⟩

/-- An open discrete-time linear system with oracle port `(y, u)` and external port `(z, d)`
as in equation `\eqref{eq:linear system}`. -/
@[ext]
structure OpenLinearSystem (n m_u p_y m_d p_z : ℕ) where
  /-- State transition matrix `A`. -/
  A : Matrix (Fin n) (Fin n) ℝ
  /-- Oracle input matrix `B_1`. -/
  B₁ : Matrix (Fin n) (Fin m_u) ℝ
  /-- External input matrix `B_2`. -/
  B₂ : Matrix (Fin n) (Fin m_d) ℝ
  /-- Oracle output state matrix `C_1`. -/
  C₁ : Matrix (Fin p_y) (Fin n) ℝ
  /-- Oracle feedthrough matrix `D_{11}`. -/
  D₁₁ : Matrix (Fin p_y) (Fin m_u) ℝ
  /-- External-to-oracle feedthrough matrix `D_{12}`. -/
  D₁₂ : Matrix (Fin p_y) (Fin m_d) ℝ
  /-- External output state matrix `C_2`. -/
  C₂ : Matrix (Fin p_z) (Fin n) ℝ
  /-- Oracle-to-external feedthrough matrix `D_{21}`. -/
  D₂₁ : Matrix (Fin p_z) (Fin m_u) ℝ
  /-- External feedthrough matrix `D_{22}`. -/
  D₂₂ : Matrix (Fin p_z) (Fin m_d) ℝ

/-- Trajectory predicate `(x, u, y, d, z)` for an `OpenLinearSystem`. -/
def OpenLinearSystem.IsTrajectory {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m_u))
    (y : ℕ → EuclideanSpace ℝ (Fin p_y)) (d : ℕ → EuclideanSpace ℝ (Fin m_d))
    (z : ℕ → EuclideanSpace ℝ (Fin p_z)) : Prop :=
  ∀ k : ℕ,
    (x (k + 1)).ofLp =
      sys.A *ᵥ (x k).ofLp + sys.B₁ *ᵥ (u k).ofLp + sys.B₂ *ᵥ (d k).ofLp ∧
    (y k).ofLp =
      sys.C₁ *ᵥ (x k).ofLp + sys.D₁₁ *ᵥ (u k).ofLp + sys.D₁₂ *ᵥ (d k).ofLp ∧
    (z k).ofLp =
      sys.C₂ *ᵥ (x k).ofLp + sys.D₂₁ *ᵥ (u k).ofLp + sys.D₂₂ *ᵥ (d k).ofLp

/-- Defining formula for `OpenLinearSystem.IsTrajectory`. -/
theorem OpenLinearSystem.isTrajectory_def {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m_u))
    (y : ℕ → EuclideanSpace ℝ (Fin p_y)) (d : ℕ → EuclideanSpace ℝ (Fin m_d))
    (z : ℕ → EuclideanSpace ℝ (Fin p_z)) :
    sys.IsTrajectory x u y d z = ∀ k : ℕ,
      (x (k + 1)).ofLp =
        sys.A *ᵥ (x k).ofLp + sys.B₁ *ᵥ (u k).ofLp + sys.B₂ *ᵥ (d k).ofLp ∧
      (y k).ofLp =
        sys.C₁ *ᵥ (x k).ofLp + sys.D₁₁ *ᵥ (u k).ofLp + sys.D₁₂ *ᵥ (d k).ofLp ∧
      (z k).ofLp =
        sys.C₂ *ᵥ (x k).ofLp + sys.D₂₁ *ᵥ (u k).ofLp + sys.D₂₂ *ᵥ (d k).ofLp := by rfl

@[simp]
theorem OpenLinearSystem.isTrajectory_iff {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m_u))
    (y : ℕ → EuclideanSpace ℝ (Fin p_y)) (d : ℕ → EuclideanSpace ℝ (Fin m_d))
    (z : ℕ → EuclideanSpace ℝ (Fin p_z)) :
    sys.IsTrajectory x u y d z ↔ ∀ k : ℕ,
      (x (k + 1)).ofLp =
        sys.A *ᵥ (x k).ofLp + sys.B₁ *ᵥ (u k).ofLp + sys.B₂ *ᵥ (d k).ofLp ∧
      (y k).ofLp =
        sys.C₁ *ᵥ (x k).ofLp + sys.D₁₁ *ᵥ (u k).ofLp + sys.D₁₂ *ᵥ (d k).ofLp ∧
      (z k).ofLp =
        sys.C₂ *ᵥ (x k).ofLp + sys.D₂₁ *ᵥ (u k).ofLp + sys.D₂₂ *ᵥ (d k).ofLp := by
  exact Iff.rfl

/-- Difference of two `OpenLinearSystem` trajectories is again a trajectory. -/
theorem OpenLinearSystem.IsTrajectory.sub {n m_u p_y m_d p_z : ℕ}
    {sys : OpenLinearSystem n m_u p_y m_d p_z}
    {x₁ x₂ : ℕ → EuclideanSpace ℝ (Fin n)} {u₁ u₂ : ℕ → EuclideanSpace ℝ (Fin m_u)}
    {y₁ y₂ : ℕ → EuclideanSpace ℝ (Fin p_y)} {d₁ d₂ : ℕ → EuclideanSpace ℝ (Fin m_d)}
    {z₁ z₂ : ℕ → EuclideanSpace ℝ (Fin p_z)}
    (h₁ : sys.IsTrajectory x₁ u₁ y₁ d₁ z₁)
    (h₂ : sys.IsTrajectory x₂ u₂ y₂ d₂ z₂) :
    sys.IsTrajectory (x₁ - x₂) (u₁ - u₂) (y₁ - y₂) (d₁ - d₂) (z₁ - z₂) := by
  intro k
  obtain ⟨hx₁, hy₁, hz₁⟩ := h₁ k
  obtain ⟨hx₂, hy₂, hz₂⟩ := h₂ k
  simp only [Pi.sub_apply, WithLp.ofLp_sub, Matrix.mulVec_sub]
  exact ⟨by rw [hx₁, hx₂]; abel, by rw [hy₁, hy₂]; abel, by rw [hz₁, hz₂]; abel⟩

/-- Trajectory of the open optimization algorithm formed by interconnecting `sys`
(`\eqref{eq:linear system}`) with the static oracle `u_k = φ(y_k)`
(`\eqref{eq:general oracles}`). -/
def OpenLinearSystem.IsOpenAlgTrajectory {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m_u))
    (y : ℕ → EuclideanSpace ℝ (Fin p_y)) (d : ℕ → EuclideanSpace ℝ (Fin m_d))
    (z : ℕ → EuclideanSpace ℝ (Fin p_z)) : Prop :=
  sys.IsTrajectory x u y d z ∧ ∀ k : ℕ, u k = φ (y k)

/-- Defining formula for `OpenLinearSystem.IsOpenAlgTrajectory`. -/
theorem OpenLinearSystem.isOpenAlgTrajectory_def {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m_u))
    (y : ℕ → EuclideanSpace ℝ (Fin p_y)) (d : ℕ → EuclideanSpace ℝ (Fin m_d))
    (z : ℕ → EuclideanSpace ℝ (Fin p_z)) :
    sys.IsOpenAlgTrajectory φ x u y d z =
      (sys.IsTrajectory x u y d z ∧ ∀ k : ℕ, u k = φ (y k)) := by rfl

@[simp]
theorem OpenLinearSystem.isOpenAlgTrajectory_iff {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (u : ℕ → EuclideanSpace ℝ (Fin m_u))
    (y : ℕ → EuclideanSpace ℝ (Fin p_y)) (d : ℕ → EuclideanSpace ℝ (Fin m_d))
    (z : ℕ → EuclideanSpace ℝ (Fin p_z)) :
    sys.IsOpenAlgTrajectory φ x u y d z ↔
      sys.IsTrajectory x u y d z ∧ ∀ k : ℕ, u k = φ (y k) := by exact Iff.rfl

/-- External-input-output trajectory predicate `(x, d, z)` for the open algorithm `(sys, φ)`
hiding the internal oracle loop signals `(u, y)`. -/
def OpenLinearSystem.IsExtAlgTrajectory {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (d : ℕ → EuclideanSpace ℝ (Fin m_d))
    (z : ℕ → EuclideanSpace ℝ (Fin p_z)) : Prop :=
  ∃ u y, sys.IsOpenAlgTrajectory φ x u y d z

/-- Defining formula for `OpenLinearSystem.IsExtAlgTrajectory`. -/
theorem OpenLinearSystem.isExtAlgTrajectory_def {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) (d : ℕ → EuclideanSpace ℝ (Fin m_d))
    (z : ℕ → EuclideanSpace ℝ (Fin p_z)) :
    sys.IsExtAlgTrajectory φ x d z =
      (∃ u y, sys.IsOpenAlgTrajectory φ x u y d z) := by rfl

/-- Nominal (`d = 0`) state trajectory predicate for the open algorithm `(sys, φ)`. -/
def OpenLinearSystem.IsNominalStateTraj {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) : Prop :=
  ∃ u y z, sys.IsOpenAlgTrajectory φ x u y 0 z

/-- Defining formula for `OpenLinearSystem.IsNominalStateTraj`. -/
theorem OpenLinearSystem.isNominalStateTraj_def {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (x : ℕ → EuclideanSpace ℝ (Fin n)) :
    sys.IsNominalStateTraj φ x = (∃ u y z, sys.IsOpenAlgTrajectory φ x u y 0 z) := by rfl

/-- Stationary point `(xStar, uStar, yStar, zStar)` of the nominal (`d_k = 0`) open
optimization algorithm as in Assumption `\ref{asmp:nominal}`. -/
def OpenLinearSystem.IsNominalStationaryPoint {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m_u))
    (yStar : EuclideanSpace ℝ (Fin p_y)) (zStar : EuclideanSpace ℝ (Fin p_z)) : Prop :=
  xStar.ofLp = sys.A *ᵥ xStar.ofLp + sys.B₁ *ᵥ uStar.ofLp ∧
  yStar.ofLp = sys.C₁ *ᵥ xStar.ofLp + sys.D₁₁ *ᵥ uStar.ofLp ∧
  zStar.ofLp = sys.C₂ *ᵥ xStar.ofLp + sys.D₂₁ *ᵥ uStar.ofLp ∧
  uStar = φ yStar

/-- Defining formula for `OpenLinearSystem.IsNominalStationaryPoint`. -/
theorem OpenLinearSystem.isNominalStationaryPoint_def {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m_u))
    (yStar : EuclideanSpace ℝ (Fin p_y)) (zStar : EuclideanSpace ℝ (Fin p_z)) :
    sys.IsNominalStationaryPoint φ xStar uStar yStar zStar =
      (xStar.ofLp = sys.A *ᵥ xStar.ofLp + sys.B₁ *ᵥ uStar.ofLp ∧
       yStar.ofLp = sys.C₁ *ᵥ xStar.ofLp + sys.D₁₁ *ᵥ uStar.ofLp ∧
       zStar.ofLp = sys.C₂ *ᵥ xStar.ofLp + sys.D₂₁ *ᵥ uStar.ofLp ∧
       uStar = φ yStar) := by rfl

@[simp]
theorem OpenLinearSystem.isNominalStationaryPoint_iff {n m_u p_y m_d p_z : ℕ}
    (sys : OpenLinearSystem n m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (xStar : EuclideanSpace ℝ (Fin n)) (uStar : EuclideanSpace ℝ (Fin m_u))
    (yStar : EuclideanSpace ℝ (Fin p_y)) (zStar : EuclideanSpace ℝ (Fin p_z)) :
    sys.IsNominalStationaryPoint φ xStar uStar yStar zStar ↔
      xStar.ofLp = sys.A *ᵥ xStar.ofLp + sys.B₁ *ᵥ uStar.ofLp ∧
      yStar.ofLp = sys.C₁ *ᵥ xStar.ofLp + sys.D₁₁ *ᵥ uStar.ofLp ∧
      zStar.ofLp = sys.C₂ *ᵥ xStar.ofLp + sys.D₂₁ *ᵥ uStar.ofLp ∧
      uStar = φ yStar := by exact Iff.rfl

/-- Constant trajectories at a nominal stationary point satisfy `IsOpenAlgTrajectory` for
`d = 0`. -/
theorem OpenLinearSystem.IsNominalStationaryPoint.isOpenAlgTrajectory_const
    {n m_u p_y m_d p_z : ℕ} {sys : OpenLinearSystem n m_u p_y m_d p_z}
    {φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u)}
    {xStar : EuclideanSpace ℝ (Fin n)} {uStar : EuclideanSpace ℝ (Fin m_u)}
    {yStar : EuclideanSpace ℝ (Fin p_y)} {zStar : EuclideanSpace ℝ (Fin p_z)}
    (h : sys.IsNominalStationaryPoint φ xStar uStar yStar zStar) :
    sys.IsOpenAlgTrajectory φ (fun _ ↦ xStar) (fun _ ↦ uStar)
      (fun _ ↦ yStar) 0 (fun _ ↦ zStar) := by
  refine ⟨fun _ ↦ ?_, fun _ ↦ h.2.2.2⟩
  simp only [Pi.zero_apply, WithLp.ofLp_zero, Matrix.mulVec_zero, add_zero]
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Nonlinear discrete-time plant `\xi_{k+1} = f(\xi_k, \nu_k)`, `\zeta_k = g(\xi_k, \nu_k)`
as in equation `\eqref{eq:plant}`. -/
@[ext]
structure NonlinearPlant (n_p m_p p_p : ℕ) where
  /-- State update map `f`. -/
  f : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin m_p) → EuclideanSpace ℝ (Fin n_p)
  /-- Output map `g`. -/
  g : EuclideanSpace ℝ (Fin n_p) → EuclideanSpace ℝ (Fin m_p) → EuclideanSpace ℝ (Fin p_p)

/-- Trajectory predicate `(ξ, ν, ζ)` for a `NonlinearPlant`. -/
def NonlinearPlant.IsTrajectory {n_p m_p p_p : ℕ} (plant : NonlinearPlant n_p m_p p_p)
    (ξ : ℕ → EuclideanSpace ℝ (Fin n_p)) (ν : ℕ → EuclideanSpace ℝ (Fin m_p))
    (ζ : ℕ → EuclideanSpace ℝ (Fin p_p)) : Prop :=
  ∀ k : ℕ, ξ (k + 1) = plant.f (ξ k) (ν k) ∧ ζ k = plant.g (ξ k) (ν k)

/-- Defining formula for `NonlinearPlant.IsTrajectory`. -/
theorem NonlinearPlant.isTrajectory_def {n_p m_p p_p : ℕ} (plant : NonlinearPlant n_p m_p p_p)
    (ξ : ℕ → EuclideanSpace ℝ (Fin n_p)) (ν : ℕ → EuclideanSpace ℝ (Fin m_p))
    (ζ : ℕ → EuclideanSpace ℝ (Fin p_p)) :
    plant.IsTrajectory ξ ν ζ =
      ∀ k : ℕ, ξ (k + 1) = plant.f (ξ k) (ν k) ∧ ζ k = plant.g (ξ k) (ν k) := by rfl

@[simp]
theorem NonlinearPlant.isTrajectory_iff {n_p m_p p_p : ℕ} (plant : NonlinearPlant n_p m_p p_p)
    (ξ : ℕ → EuclideanSpace ℝ (Fin n_p)) (ν : ℕ → EuclideanSpace ℝ (Fin m_p))
    (ζ : ℕ → EuclideanSpace ℝ (Fin p_p)) :
    plant.IsTrajectory ξ ν ζ ↔
      ∀ k : ℕ, ξ (k + 1) = plant.f (ξ k) (ν k) ∧ ζ k = plant.g (ξ k) (ν k) := by
  exact Iff.rfl

/-- Closed-loop interconnection of `plant` (`\eqref{eq:plant}`) and the open optimization
algorithm `(sys, φ)` (`\eqref{eq:linear system}`–`\eqref{eq:general oracles}`) via
`\zeta_k = d_k` and `\nu_k = z_k`. -/
def IsClosedLoopPlantAlg {n_p n_o m_u p_y m_d p_z : ℕ}
    (plant : NonlinearPlant n_p p_z m_d)
    (sys : OpenLinearSystem n_o m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (ξ : ℕ → EuclideanSpace ℝ (Fin n_p))
    (x : ℕ → EuclideanSpace ℝ (Fin n_o))
    (u : ℕ → EuclideanSpace ℝ (Fin m_u))
    (y : ℕ → EuclideanSpace ℝ (Fin p_y))
    (d : ℕ → EuclideanSpace ℝ (Fin m_d))
    (z : ℕ → EuclideanSpace ℝ (Fin p_z)) : Prop :=
  plant.IsTrajectory ξ z d ∧ sys.IsOpenAlgTrajectory φ x u y d z

/-- Defining formula for `IsClosedLoopPlantAlg`. -/
theorem isClosedLoopPlantAlg_def {n_p n_o m_u p_y m_d p_z : ℕ}
    (plant : NonlinearPlant n_p p_z m_d)
    (sys : OpenLinearSystem n_o m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (ξ : ℕ → EuclideanSpace ℝ (Fin n_p))
    (x : ℕ → EuclideanSpace ℝ (Fin n_o))
    (u : ℕ → EuclideanSpace ℝ (Fin m_u))
    (y : ℕ → EuclideanSpace ℝ (Fin p_y))
    (d : ℕ → EuclideanSpace ℝ (Fin m_d))
    (z : ℕ → EuclideanSpace ℝ (Fin p_z)) :
    IsClosedLoopPlantAlg plant sys φ ξ x u y d z =
      (plant.IsTrajectory ξ z d ∧ sys.IsOpenAlgTrajectory φ x u y d z) := by rfl

@[simp]
theorem isClosedLoopPlantAlg_iff {n_p n_o m_u p_y m_d p_z : ℕ}
    (plant : NonlinearPlant n_p p_z m_d)
    (sys : OpenLinearSystem n_o m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (ξ : ℕ → EuclideanSpace ℝ (Fin n_p))
    (x : ℕ → EuclideanSpace ℝ (Fin n_o))
    (u : ℕ → EuclideanSpace ℝ (Fin m_u))
    (y : ℕ → EuclideanSpace ℝ (Fin p_y))
    (d : ℕ → EuclideanSpace ℝ (Fin m_d))
    (z : ℕ → EuclideanSpace ℝ (Fin p_z)) :
    IsClosedLoopPlantAlg plant sys φ ξ x u y d z ↔
      plant.IsTrajectory ξ z d ∧ sys.IsOpenAlgTrajectory φ x u y d z := by exact Iff.rfl

/-- Combined state trajectory `(ξ, x)` of the closed-loop plant-algorithm interconnection. -/
def closedLoopStateTraj {n_p n_o m_u p_y m_d p_z : ℕ}
    (plant : NonlinearPlant n_p p_z m_d)
    (sys : OpenLinearSystem n_o m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (w : ℕ → EuclideanSpace ℝ (Fin n_p) × EuclideanSpace ℝ (Fin n_o)) : Prop :=
  ∃ u y d z, IsClosedLoopPlantAlg plant sys φ (fun k ↦ (w k).1) (fun k ↦ (w k).2) u y d z

/-- Defining formula for `closedLoopStateTraj`. -/
theorem closedLoopStateTraj_def {n_p n_o m_u p_y m_d p_z : ℕ}
    (plant : NonlinearPlant n_p p_z m_d)
    (sys : OpenLinearSystem n_o m_u p_y m_d p_z)
    (φ : EuclideanSpace ℝ (Fin p_y) → EuclideanSpace ℝ (Fin m_u))
    (w : ℕ → EuclideanSpace ℝ (Fin n_p) × EuclideanSpace ℝ (Fin n_o)) :
    closedLoopStateTraj plant sys φ w =
      (∃ u y d z, IsClosedLoopPlantAlg plant sys φ
        (fun k ↦ (w k).1) (fun k ↦ (w k).2) u y d z) := by rfl

end DynamicalSystems

/-! ### Incremental dissipativity and contraction predicates (Section 4.2) -/

section DissipativityDefs

/-- Incremental dissipativity (`\eqref{eq:dissipation}`) of a trajectory relation `IsTraj` with
respect to supply rate `s` and nonnegative storage function `V`. -/
def IsIncrementallyDissipative {X U Y : Type*} [Sub X] [Sub U] [Sub Y]
    (IsTraj : (ℕ → X) → (ℕ → U) → (ℕ → Y) → Prop)
    (s : Y → U → ℝ) (V : X → ℝ) : Prop :=
  (∀ Δx : X, 0 ≤ V Δx) ∧
  ∀ x₁ u₁ y₁ x₂ u₂ y₂, IsTraj x₁ u₁ y₁ → IsTraj x₂ u₂ y₂ →
    ∀ k : ℕ, V (x₁ (k + 1) - x₂ (k + 1)) - V (x₁ k - x₂ k) ≤ s (y₁ k - y₂ k) (u₁ k - u₂ k)

/-- Defining formula for `IsIncrementallyDissipative`. -/
theorem isIncrementallyDissipative_def {X U Y : Type*} [Sub X] [Sub U] [Sub Y]
    (IsTraj : (ℕ → X) → (ℕ → U) → (ℕ → Y) → Prop)
    (s : Y → U → ℝ) (V : X → ℝ) :
    IsIncrementallyDissipative IsTraj s V =
      ((∀ Δx : X, 0 ≤ V Δx) ∧
       ∀ x₁ u₁ y₁ x₂ u₂ y₂, IsTraj x₁ u₁ y₁ → IsTraj x₂ u₂ y₂ →
         ∀ k : ℕ, V (x₁ (k + 1) - x₂ (k + 1)) - V (x₁ k - x₂ k) ≤
           s (y₁ k - y₂ k) (u₁ k - u₂ k)) := by rfl

@[simp]
theorem isIncrementallyDissipative_iff {X U Y : Type*} [Sub X] [Sub U] [Sub Y]
    {IsTraj : (ℕ → X) → (ℕ → U) → (ℕ → Y) → Prop} {s : Y → U → ℝ} {V : X → ℝ} :
    IsIncrementallyDissipative IsTraj s V ↔
      (∀ Δx : X, 0 ≤ V Δx) ∧
      ∀ x₁ u₁ y₁ x₂ u₂ y₂, IsTraj x₁ u₁ y₁ → IsTraj x₂ u₂ y₂ →
        ∀ k : ℕ, V (x₁ (k + 1) - x₂ (k + 1)) - V (x₁ k - x₂ k) ≤
          s (y₁ k - y₂ k) (u₁ k - u₂ k) := by exact Iff.rfl

/-- Strict incremental dissipativity (`\eqref{eq:dissipation-strict}`): strict dissipation on
nonzero state increments `x₁ k ≠ x₂ k`. -/
def IsStrictlyIncrementallyDissipative {X U Y : Type*} [Sub X] [Sub U] [Sub Y]
    (IsTraj : (ℕ → X) → (ℕ → U) → (ℕ → Y) → Prop)
    (s : Y → U → ℝ) (V : X → ℝ) : Prop :=
  (∀ Δx : X, 0 ≤ V Δx) ∧
  ∀ x₁ u₁ y₁ x₂ u₂ y₂, IsTraj x₁ u₁ y₁ → IsTraj x₂ u₂ y₂ →
    ∀ k : ℕ, x₁ k ≠ x₂ k →
      V (x₁ (k + 1) - x₂ (k + 1)) - V (x₁ k - x₂ k) < s (y₁ k - y₂ k) (u₁ k - u₂ k)

/-- Defining formula for `IsStrictlyIncrementallyDissipative`. -/
theorem isStrictlyIncrementallyDissipative_def {X U Y : Type*} [Sub X] [Sub U] [Sub Y]
    (IsTraj : (ℕ → X) → (ℕ → U) → (ℕ → Y) → Prop)
    (s : Y → U → ℝ) (V : X → ℝ) :
    IsStrictlyIncrementallyDissipative IsTraj s V =
      ((∀ Δx : X, 0 ≤ V Δx) ∧
       ∀ x₁ u₁ y₁ x₂ u₂ y₂, IsTraj x₁ u₁ y₁ → IsTraj x₂ u₂ y₂ →
         ∀ k : ℕ, x₁ k ≠ x₂ k →
           V (x₁ (k + 1) - x₂ (k + 1)) - V (x₁ k - x₂ k) <
             s (y₁ k - y₂ k) (u₁ k - u₂ k)) := by rfl

/-- Exponential incremental dissipativity (`\eqref{eq:dissipation-exp}`) with rate `γ`. -/
def IsExpIncrementallyDissipative {X U Y : Type*} [Sub X] [Sub U] [Sub Y]
    (IsTraj : (ℕ → X) → (ℕ → U) → (ℕ → Y) → Prop)
    (s : Y → U → ℝ) (V : X → ℝ) (γ : ℝ) : Prop :=
  (∀ Δx : X, 0 ≤ V Δx) ∧
  ∀ x₁ u₁ y₁ x₂ u₂ y₂, IsTraj x₁ u₁ y₁ → IsTraj x₂ u₂ y₂ →
    ∀ k : ℕ, V (x₁ (k + 1) - x₂ (k + 1)) - γ * V (x₁ k - x₂ k) ≤
      s (y₁ k - y₂ k) (u₁ k - u₂ k)

/-- Defining formula for `IsExpIncrementallyDissipative`. -/
theorem isExpIncrementallyDissipative_def {X U Y : Type*} [Sub X] [Sub U] [Sub Y]
    (IsTraj : (ℕ → X) → (ℕ → U) → (ℕ → Y) → Prop)
    (s : Y → U → ℝ) (V : X → ℝ) (γ : ℝ) :
    IsExpIncrementallyDissipative IsTraj s V γ =
      ((∀ Δx : X, 0 ≤ V Δx) ∧
       ∀ x₁ u₁ y₁ x₂ u₂ y₂, IsTraj x₁ u₁ y₁ → IsTraj x₂ u₂ y₂ →
         ∀ k : ℕ, V (x₁ (k + 1) - x₂ (k + 1)) - γ * V (x₁ k - x₂ k) ≤
           s (y₁ k - y₂ k) (u₁ k - u₂ k)) := by rfl

@[simp]
theorem isExpIncrementallyDissipative_iff {X U Y : Type*} [Sub X] [Sub U] [Sub Y]
    {IsTraj : (ℕ → X) → (ℕ → U) → (ℕ → Y) → Prop}
    {s : Y → U → ℝ} {V : X → ℝ} {γ : ℝ} :
    IsExpIncrementallyDissipative IsTraj s V γ ↔
      (∀ Δx : X, 0 ≤ V Δx) ∧
      ∀ x₁ u₁ y₁ x₂ u₂ y₂, IsTraj x₁ u₁ y₁ → IsTraj x₂ u₂ y₂ →
        ∀ k : ℕ, V (x₁ (k + 1) - x₂ (k + 1)) - γ * V (x₁ k - x₂ k) ≤
          s (y₁ k - y₂ k) (u₁ k - u₂ k) := by exact Iff.rfl

/-- Non-expansiveness (`\eqref{eq: nonexp}`) of a state trajectory family with respect to a
positive definite metric `V`. -/
def IsNonexpansive {X : Type*} [Zero X] [Sub X]
    (IsStateTraj : (ℕ → X) → Prop) (V : X → ℝ) : Prop :=
  (∀ Δx : X, Δx ≠ 0 → 0 < V Δx) ∧ V 0 = 0 ∧
  ∀ x₁ x₂, IsStateTraj x₁ → IsStateTraj x₂ →
    ∀ k : ℕ, V (x₁ (k + 1) - x₂ (k + 1)) - V (x₁ k - x₂ k) ≤ 0

/-- Defining formula for `IsNonexpansive`. -/
theorem isNonexpansive_def {X : Type*} [Zero X] [Sub X]
    (IsStateTraj : (ℕ → X) → Prop) (V : X → ℝ) :
    IsNonexpansive IsStateTraj V =
      ((∀ Δx : X, Δx ≠ 0 → 0 < V Δx) ∧ V 0 = 0 ∧
       ∀ x₁ x₂, IsStateTraj x₁ → IsStateTraj x₂ →
         ∀ k : ℕ, V (x₁ (k + 1) - x₂ (k + 1)) - V (x₁ k - x₂ k) ≤ 0) := by rfl

/-- Strict contraction (`\eqref{eq: contr}`) of a state trajectory family with respect to a
positive definite metric `V`. -/
def IsContracting {X : Type*} [Zero X] [Sub X]
    (IsStateTraj : (ℕ → X) → Prop) (V : X → ℝ) : Prop :=
  (∀ Δx : X, Δx ≠ 0 → 0 < V Δx) ∧ V 0 = 0 ∧
  ∀ x₁ x₂, IsStateTraj x₁ → IsStateTraj x₂ →
    ∀ k : ℕ, x₁ k ≠ x₂ k → V (x₁ (k + 1) - x₂ (k + 1)) - V (x₁ k - x₂ k) < 0

/-- Defining formula for `IsContracting`. -/
theorem isContracting_def {X : Type*} [Zero X] [Sub X]
    (IsStateTraj : (ℕ → X) → Prop) (V : X → ℝ) :
    IsContracting IsStateTraj V =
      ((∀ Δx : X, Δx ≠ 0 → 0 < V Δx) ∧ V 0 = 0 ∧
       ∀ x₁ x₂, IsStateTraj x₁ → IsStateTraj x₂ →
         ∀ k : ℕ, x₁ k ≠ x₂ k →
           V (x₁ (k + 1) - x₂ (k + 1)) - V (x₁ k - x₂ k) < 0) := by rfl

/-- Exponential contraction (`\eqref{eq:stric contraction}`) with rate `γ ∈ (0, 1)` and
positive definite metric `V`. -/
def IsExpContracting {X : Type*} [Zero X] [Sub X]
    (IsStateTraj : (ℕ → X) → Prop) (V : X → ℝ) (γ : ℝ) : Prop :=
  0 < γ ∧ γ < 1 ∧ (∀ Δx : X, Δx ≠ 0 → 0 < V Δx) ∧ V 0 = 0 ∧
  ∀ x₁ x₂, IsStateTraj x₁ → IsStateTraj x₂ →
    ∀ k : ℕ, V (x₁ (k + 1) - x₂ (k + 1)) - γ * V (x₁ k - x₂ k) ≤ 0

/-- Defining formula for `IsExpContracting`. -/
theorem isExpContracting_def {X : Type*} [Zero X] [Sub X]
    (IsStateTraj : (ℕ → X) → Prop) (V : X → ℝ) (γ : ℝ) :
    IsExpContracting IsStateTraj V γ =
      (0 < γ ∧ γ < 1 ∧ (∀ Δx : X, Δx ≠ 0 → 0 < V Δx) ∧ V 0 = 0 ∧
       ∀ x₁ x₂, IsStateTraj x₁ → IsStateTraj x₂ →
         ∀ k : ℕ, V (x₁ (k + 1) - x₂ (k + 1)) - γ * V (x₁ k - x₂ k) ≤ 0) := by rfl

@[simp]
theorem isExpContracting_iff {X : Type*} [Zero X] [Sub X]
    {IsStateTraj : (ℕ → X) → Prop} {V : X → ℝ} {γ : ℝ} :
    IsExpContracting IsStateTraj V γ ↔
      0 < γ ∧ γ < 1 ∧ (∀ Δx : X, Δx ≠ 0 → 0 < V Δx) ∧ V 0 = 0 ∧
      ∀ x₁ x₂, IsStateTraj x₁ → IsStateTraj x₂ →
        ∀ k : ℕ, V (x₁ (k + 1) - x₂ (k + 1)) - γ * V (x₁ k - x₂ k) ≤ 0 := by exact Iff.rfl

end DissipativityDefs

end Papers.arxiv_2411_18219
