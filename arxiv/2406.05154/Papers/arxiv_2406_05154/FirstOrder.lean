module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tamas Nemeth, Kurt Nihei, Alex Loddoch,
   Anusha Sekar, Ken Bube, John Washbourne, Luke Decker, Sam Kaplan, Chunling Wu, Andrey
   Shabelansky, Milad Bader, Ovidiu Cristea, Ziyi Yin, "Superstep wavefield propagation",
   arXiv:2406.05154 (v1), https://arxiv.org/abs/2406.05154v1, DOI:
   https://doi.org/10.1016/j.wavemoti.2024.103489. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.TimeIntegration.OperatorSplitting
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Data.Matrix.Block

import Mathlib.Analysis.Calculus.Deriv.Mul
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# First-Order Superstep Propagators, Lie–Trotter Splitting, and Matrix Exponentials

Formalizes Section 2.1 (`eq:fun1`–`eq:fun9`) and Appendix A (`eq:alt1`–`eq:alt8`) of Nemeth et al.,
*Superstep wavefield propagation* (`arXiv:2406.05154v1`).

## Main declarations

* `Papers.arxiv_2406_05154.firstOrderGenerator`, `firstOrderUpperSplit`, `firstOrderLowerSplit`,
  `firstOrderStepMatrix`, `firstOrderInvStepMatrix`: the $2\times 2$ block generator
  `[[0, A], [B, 0]]`, Lie–Trotter split factors, symplectic-Euler step matrix
  `[[1, A], [B, 1 + B * A]]`, and its exact inverse.
* `Papers.arxiv_2406_05154.IsSymplecticEulerTraj`, `symplecticEulerStep`, `symplecticEulerTraj`,
  `firstOrderStepMatrix_pow_mulVec_eq_of_traj`: equivalence of symplectic Euler time stepping and
  powers of the first-order superstep propagator matrix (`eq:fun2`, `eq:fun8`, `eq:fun9`).
* `Papers.arxiv_2406_05154.firstOrderGenerator_pow_two_mul`,
  `firstOrderGenerator_pow_two_mul_add_one`: alternating block power series terms (`eq:alt5`).
* `Papers.arxiv_2406_05154.firstOrderSplitA`, `firstOrderSplitB`,
  `exp_smul_firstOrderSplitA`, `exp_smul_firstOrderSplitB`,
  `exp_firstOrderSplitB_mul_exp_firstOrderSplitA`,
  `exp_firstOrderSplitB_mul_exp_firstOrderSplitA_sub_taylor2`: nilpotent operator exponentials,
  Lie–Trotter product formula, and second-order Taylor discrepancy (`eq:alt6`–`eq:alt7`).
* `Papers.arxiv_2406_05154.firstOrderFlow`, `hasDerivAt_firstOrderFlow`,
  `firstOrderFlow_unique`, `norm_firstOrderStepMatrix_pow_sub_flow_le`: continuous ODE flow,
  uniqueness, and global $O(n\,\Delta t^2)$ Lie–Trotter error bound (`eq:alt1`–`eq:alt4`,
  `eq:alt8`).

## Source correspondence

* Section 2.1 (`Superstepping_main.tex`, lines 235–405, `eq:fun1`–`eq:fun9`).
* Appendix A (`Superstepping_main.tex`, lines 1331–1464, `eq:alt1`–`eq:alt8`).

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2406_05154

/-! ### 1. First-Order Block Operators, Split-Step Factorizations, and Symplectic Euler -/

section GeneratorDefs

variable {ι₁ ι₂ R : Type*} [Zero R]

/-- Block generator `[[0, A], [B, 0]]` of the first-order wave system (`eq:fun1`, `eq:alt1`). -/
def firstOrderGenerator (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks 0 A B 0

/-- Definitional expansion of `firstOrderGenerator`. -/
theorem firstOrderGenerator_def (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    firstOrderGenerator A B = Matrix.fromBlocks 0 A B 0 := by rfl

@[simp]
theorem toBlocks₁₁_firstOrderGenerator (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    (firstOrderGenerator A B).toBlocks₁₁ = 0 := by rfl

@[simp]
theorem toBlocks₁₂_firstOrderGenerator (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    (firstOrderGenerator A B).toBlocks₁₂ = A := by rfl

@[simp]
theorem toBlocks₂₁_firstOrderGenerator (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    (firstOrderGenerator A B).toBlocks₂₁ = B := by rfl

@[simp]
theorem toBlocks₂₂_firstOrderGenerator (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    (firstOrderGenerator A B).toBlocks₂₂ = 0 := by rfl

/-- The upper-right nilpotent split generator `H_A = [[0, A], [0, 0]]` (`eq:alt7`). -/
def firstOrderSplitA (A : Matrix ι₁ ι₂ R) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks 0 A 0 0

/-- Definitional expansion of `firstOrderSplitA`. -/
theorem firstOrderSplitA_def (A : Matrix ι₁ ι₂ R) :
    firstOrderSplitA A = Matrix.fromBlocks 0 A 0 0 := by rfl

/-- The lower-left nilpotent split generator `H_B = [[0, 0], [B, 0]]` (`eq:alt7`). -/
def firstOrderSplitB (B : Matrix ι₂ ι₁ R) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks 0 0 B 0

/-- Definitional expansion of `firstOrderSplitB`. -/
theorem firstOrderSplitB_def (B : Matrix ι₂ ι₁ R) :
    firstOrderSplitB B = Matrix.fromBlocks 0 0 B 0 := by rfl

end GeneratorDefs

section SplitAdd

variable {ι₁ ι₂ R : Type*} [AddZeroClass R]

/-- Additive splitting `H = H_A + H_B` (`eq:alt7`). -/
theorem firstOrderGenerator_eq_add_splits (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    firstOrderGenerator A B = firstOrderSplitA A + firstOrderSplitB B := by
  simp [firstOrderGenerator_def, firstOrderSplitA_def, firstOrderSplitB_def,
    Matrix.fromBlocks_add]

end SplitAdd

section SplitFactorDefs

variable {ι₁ ι₂ R : Type*} [DecidableEq ι₁] [DecidableEq ι₂] [Zero R] [One R]

/-- Upper triangular Lie–Trotter split-step matrix `[[1, A], [0, 1]]` (`eq:fun3`). -/
def firstOrderUpperSplit (A : Matrix ι₁ ι₂ R) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks 1 A 0 1

/-- Definitional expansion of `firstOrderUpperSplit`. -/
theorem firstOrderUpperSplit_def (A : Matrix ι₁ ι₂ R) :
    firstOrderUpperSplit A = Matrix.fromBlocks 1 A 0 1 := by rfl

/-- Lower triangular Lie–Trotter split-step matrix `[[1, 0], [B, 1]]` (`eq:fun3`). -/
def firstOrderLowerSplit (B : Matrix ι₂ ι₁ R) : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks 1 0 B 1

/-- Definitional expansion of `firstOrderLowerSplit`. -/
theorem firstOrderLowerSplit_def (B : Matrix ι₂ ι₁ R) :
    firstOrderLowerSplit B = Matrix.fromBlocks 1 0 B 1 := by rfl

end SplitFactorDefs

section StepMatrixDefs

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [DecidableEq ι₁] [DecidableEq ι₂] [NonAssocSemiring R]

/-- Single-step symplectic-Euler system matrix `[[1, A], [B, 1 + B * A]]` (`eq:fun3`). -/
def firstOrderStepMatrix (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks 1 A B (1 + B * A)

/-- Definitional expansion of `firstOrderStepMatrix`. -/
theorem firstOrderStepMatrix_def (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    firstOrderStepMatrix A B = Matrix.fromBlocks 1 A B (1 + B * A) := by rfl

@[simp]
theorem toBlocks₁₁_firstOrderStepMatrix (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    (firstOrderStepMatrix A B).toBlocks₁₁ = 1 := by
  rw [firstOrderStepMatrix_def, Matrix.toBlocks_fromBlocks₁₁]

@[simp]
theorem toBlocks₁₂_firstOrderStepMatrix (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    (firstOrderStepMatrix A B).toBlocks₁₂ = A := by
  rw [firstOrderStepMatrix_def, Matrix.toBlocks_fromBlocks₁₂]

@[simp]
theorem toBlocks₂₁_firstOrderStepMatrix (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    (firstOrderStepMatrix A B).toBlocks₂₁ = B := by
  rw [firstOrderStepMatrix_def, Matrix.toBlocks_fromBlocks₂₁]

@[simp]
theorem toBlocks₂₂_firstOrderStepMatrix (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    (firstOrderStepMatrix A B).toBlocks₂₂ = 1 + B * A := by
  rw [firstOrderStepMatrix_def, Matrix.toBlocks_fromBlocks₂₂]

end StepMatrixDefs

section InvStepMatrixDef

variable {ι₁ ι₂ R : Type*} [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [Ring R]

/-- Inverse of the single-step symplectic-Euler matrix `[[1 + A * B, -A], [-B, 1]]`. -/
def firstOrderInvStepMatrix (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) R :=
  Matrix.fromBlocks (1 + A * B) (-A) (-B) 1

/-- Definitional expansion of `firstOrderInvStepMatrix`. -/
theorem firstOrderInvStepMatrix_def (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    firstOrderInvStepMatrix A B = Matrix.fromBlocks (1 + A * B) (-A) (-B) 1 := by rfl

end InvStepMatrixDef

section RingOps

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [Ring R]

/-- Lie–Trotter split-step factorization `L(B) * U(A) = S(A, B)` (`eq:fun3`). -/
theorem firstOrderLowerSplit_mul_upperSplit (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    firstOrderLowerSplit B * firstOrderUpperSplit A = firstOrderStepMatrix A B := by
  simp [firstOrderLowerSplit_def, firstOrderUpperSplit_def, firstOrderStepMatrix_def,
    Matrix.fromBlocks_multiply, add_comm]

/-- Right inverse of the lower split-step factor (`[[1, 0], [B, 1]] * [[1, 0], [-B, 1]] = 1`). -/
@[simp]
theorem firstOrderLowerSplit_mul_neg (B : Matrix ι₂ ι₁ R) :
    firstOrderLowerSplit B * firstOrderLowerSplit (-B) = 1 := by
  simp [firstOrderLowerSplit_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- Left inverse of the lower split-step factor (`[[1, 0], [-B, 1]] * [[1, 0], [B, 1]] = 1`). -/
@[simp]
theorem firstOrderLowerSplit_neg_mul (B : Matrix ι₂ ι₁ R) :
    firstOrderLowerSplit (-B) * firstOrderLowerSplit B = 1 := by
  simpa using firstOrderLowerSplit_mul_neg (-B)

/-- Right inverse of the upper split-step factor (`[[1, A], [0, 1]] * [[1, -A], [0, 1]] = 1`). -/
@[simp]
theorem firstOrderUpperSplit_mul_neg (A : Matrix ι₁ ι₂ R) :
    firstOrderUpperSplit A * firstOrderUpperSplit (-A) = 1 := by
  simp [firstOrderUpperSplit_def, Matrix.fromBlocks_multiply, Matrix.fromBlocks_one]

/-- Left inverse of the upper split-step factor (`[[1, -A], [0, 1]] * [[1, A], [0, 1]] = 1`). -/
@[simp]
theorem firstOrderUpperSplit_neg_mul (A : Matrix ι₁ ι₂ R) :
    firstOrderUpperSplit (-A) * firstOrderUpperSplit A = 1 := by
  simpa using firstOrderUpperSplit_mul_neg (-A)

/-- Factorization of the inverse step matrix as `U(-A) * L(-B)`. -/
theorem firstOrderUpperSplit_neg_mul_lowerSplit_neg (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    firstOrderUpperSplit (-A) * firstOrderLowerSplit (-B) = firstOrderInvStepMatrix A B := by
  simp [firstOrderUpperSplit_def, firstOrderLowerSplit_def, firstOrderInvStepMatrix_def,
    Matrix.fromBlocks_multiply, Matrix.neg_mul, Matrix.mul_neg]

/-- Right inverse identity `S(A, B) * S_inv(A, B) = 1`. -/
@[simp]
theorem firstOrderStepMatrix_mul_inv (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    firstOrderStepMatrix A B * firstOrderInvStepMatrix A B = 1 := by
  rw [← firstOrderLowerSplit_mul_upperSplit, ← firstOrderUpperSplit_neg_mul_lowerSplit_neg,
    Matrix.mul_assoc, ← Matrix.mul_assoc (firstOrderUpperSplit A),
    firstOrderUpperSplit_mul_neg, Matrix.one_mul, firstOrderLowerSplit_mul_neg]

/-- Left inverse identity `S_inv(A, B) * S(A, B) = 1`. -/
@[simp]
theorem firstOrderInvStepMatrix_mul (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    firstOrderInvStepMatrix A B * firstOrderStepMatrix A B = 1 := by
  rw [← firstOrderLowerSplit_mul_upperSplit, ← firstOrderUpperSplit_neg_mul_lowerSplit_neg,
    Matrix.mul_assoc, ← Matrix.mul_assoc (firstOrderLowerSplit (-B)),
    firstOrderLowerSplit_neg_mul, Matrix.one_mul, firstOrderUpperSplit_neg_mul]

/-- Nilpotency of `H_A`: `H_A ^ 2 = 0`. -/
@[simp]
theorem firstOrderSplitA_sq (A : Matrix ι₁ ι₂ R) :
    firstOrderSplitA A ^ 2 = 0 := by
  rw [sq, firstOrderSplitA_def, Matrix.fromBlocks_multiply]
  simp

/-- Nilpotency of `H_B`: `H_B ^ 2 = 0`. -/
@[simp]
theorem firstOrderSplitB_sq (B : Matrix ι₂ ι₁ R) :
    firstOrderSplitB B ^ 2 = 0 := by
  rw [sq, firstOrderSplitB_def, Matrix.fromBlocks_multiply]
  simp

/-- Even powers of `H = [[0, A], [B, 0]]` are block diagonal (`eq:alt5`). -/
theorem firstOrderGenerator_pow_two_mul (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) (m : ℕ) :
    firstOrderGenerator A B ^ (2 * m) =
      Matrix.fromBlocks ((A * B) ^ m) 0 0 ((B * A) ^ m) := by
  induction m with
  | zero =>
    simp [Matrix.fromBlocks_one]
  | succ m ih =>
    have h2 : firstOrderGenerator A B ^ 2 = Matrix.fromBlocks (A * B) 0 0 (B * A) := by
      rw [sq, firstOrderGenerator_def, Matrix.fromBlocks_multiply]
      simp
    rw [show 2 * (m + 1) = 2 * m + 2 by omega, pow_add, ih, h2, Matrix.fromBlocks_multiply]
    simp [pow_succ]

/-- Odd powers of `H = [[0, A], [B, 0]]` are purely off-diagonal (`eq:alt5`). -/
theorem firstOrderGenerator_pow_two_mul_add_one (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R)
    (m : ℕ) :
    firstOrderGenerator A B ^ (2 * m + 1) =
      Matrix.fromBlocks 0 ((A * B) ^ m * A) ((B * A) ^ m * B) 0 := by
  rw [pow_succ, firstOrderGenerator_pow_two_mul, firstOrderGenerator_def,
    Matrix.fromBlocks_multiply]
  simp

end RingOps

section CommRingOps

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [CommRing R]

/-- Explicit matrix inverse `S(A, B)⁻¹ = firstOrderInvStepMatrix A B` over a commutative ring. -/
theorem inv_firstOrderStepMatrix (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    (firstOrderStepMatrix A B)⁻¹ = firstOrderInvStepMatrix A B := by
  apply Matrix.inv_eq_right_inv
  exact firstOrderStepMatrix_mul_inv A B

/-- Invertibility of `firstOrderStepMatrix A B` over any commutative ring. -/
theorem isUnit_firstOrderStepMatrix (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R) :
    IsUnit (firstOrderStepMatrix A B) :=
  ⟨⟨firstOrderStepMatrix A B, firstOrderInvStepMatrix A B,
    firstOrderStepMatrix_mul_inv A B, firstOrderInvStepMatrix_mul A B⟩, rfl⟩

end CommRingOps

section TrajectoryDefs

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [NonAssocSemiring R]

/-- Symplectic-Euler discrete trajectory relation `u_{n+1} = u_n + A v_n`,
`v_{n+1} = v_n + B u_{n+1}` (`eq:fun2`). -/
def IsSymplecticEulerTraj (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R)
    (u : ℕ → ι₁ → R) (v : ℕ → ι₂ → R) : Prop :=
  ∀ n : ℕ, u (n + 1) = u n + A *ᵥ v n ∧ v (n + 1) = v n + B *ᵥ u (n + 1)

/-- Definitional expansion of `IsSymplecticEulerTraj`. -/
theorem isSymplecticEulerTraj_def (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R)
    (u : ℕ → ι₁ → R) (v : ℕ → ι₂ → R) :
    IsSymplecticEulerTraj A B u v =
      ∀ n : ℕ, u (n + 1) = u n + A *ᵥ v n ∧ v (n + 1) = v n + B *ᵥ u (n + 1) := by rfl

/-- Characterization of `IsSymplecticEulerTraj`. -/
@[simp]
theorem isSymplecticEulerTraj_iff {A : Matrix ι₁ ι₂ R} {B : Matrix ι₂ ι₁ R}
    {u : ℕ → ι₁ → R} {v : ℕ → ι₂ → R} :
    IsSymplecticEulerTraj A B u v ↔
      ∀ n : ℕ, u (n + 1) = u n + A *ᵥ v n ∧ v (n + 1) = v n + B *ᵥ u (n + 1) := by rfl

/-- Explicit single-step symplectic Euler update of a state pair `(u, v)`. -/
def symplecticEulerStep (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R)
    (u : ι₁ → R) (v : ι₂ → R) : (ι₁ → R) × (ι₂ → R) :=
  let uNext := u + A *ᵥ v
  (uNext, v + B *ᵥ uNext)

/-- Definitional expansion of `symplecticEulerStep`. -/
theorem symplecticEulerStep_def (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R)
    (u : ι₁ → R) (v : ι₂ → R) :
    symplecticEulerStep A B u v = (u + A *ᵥ v, v + B *ᵥ (u + A *ᵥ v)) := by rfl

/-- Explicit trajectory generated by iterating `symplecticEulerStep` from `(u₀, v₀)`. -/
def symplecticEulerTraj (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R)
    (u₀ : ι₁ → R) (v₀ : ι₂ → R) : ℕ → (ι₁ → R) × (ι₂ → R)
  | 0 => (u₀, v₀)
  | n + 1 =>
    let cur := symplecticEulerTraj A B u₀ v₀ n
    symplecticEulerStep A B cur.1 cur.2

/-- At step `0`, `symplecticEulerTraj` equals `(u₀, v₀)`. -/
@[simp]
theorem symplecticEulerTraj_zero (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R)
    (u₀ : ι₁ → R) (v₀ : ι₂ → R) :
    symplecticEulerTraj A B u₀ v₀ 0 = (u₀, v₀) := by rfl

/-- Step recurrence for `symplecticEulerTraj`. -/
@[simp]
theorem symplecticEulerTraj_succ (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R)
    (u₀ : ι₁ → R) (v₀ : ι₂ → R) (n : ℕ) :
    symplecticEulerTraj A B u₀ v₀ (n + 1) =
      symplecticEulerStep A B (symplecticEulerTraj A B u₀ v₀ n).1
        (symplecticEulerTraj A B u₀ v₀ n).2 := by rfl

/-- The recursively generated trajectory satisfies `IsSymplecticEulerTraj`. -/
theorem isSymplecticEulerTraj_symplecticEulerTraj (A : Matrix ι₁ ι₂ R) (B : Matrix ι₂ ι₁ R)
    (u₀ : ι₁ → R) (v₀ : ι₂ → R) :
    IsSymplecticEulerTraj A B
      (fun n ↦ (symplecticEulerTraj A B u₀ v₀ n).1)
      (fun n ↦ (symplecticEulerTraj A B u₀ v₀ n).2) := by
  intro n
  exact ⟨rfl, rfl⟩

end TrajectoryDefs

section TrajectoryProofs

variable {ι₁ ι₂ R : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂] [Ring R]

/-- First half-step of symplectic Euler matches `firstOrderUpperSplit A *ᵥ (u_n, v_n)`
(`eq:fun8`). -/
theorem firstOrderUpperSplit_mulVec_eq {A : Matrix ι₁ ι₂ R} {B : Matrix ι₂ ι₁ R}
    {u : ℕ → ι₁ → R} {v : ℕ → ι₂ → R} (htraj : IsSymplecticEulerTraj A B u v) (n : ℕ) :
    firstOrderUpperSplit A *ᵥ Sum.elim (u n) (v n) = Sum.elim (u (n + 1)) (v n) := by
  rw [firstOrderUpperSplit_def, Matrix.fromBlocks_mulVec]
  ext x
  cases x with
  | inl i => simp [(htraj n).1]
  | inr j => simp

/-- Second half-step of symplectic Euler matches `firstOrderLowerSplit B *ᵥ (u_{n+1}, v_n)`
(`eq:fun8`). -/
theorem firstOrderLowerSplit_mulVec_eq {A : Matrix ι₁ ι₂ R} {B : Matrix ι₂ ι₁ R}
    {u : ℕ → ι₁ → R} {v : ℕ → ι₂ → R} (htraj : IsSymplecticEulerTraj A B u v) (n : ℕ) :
    firstOrderLowerSplit B *ᵥ Sum.elim (u (n + 1)) (v n) =
      Sum.elim (u (n + 1)) (v (n + 1)) := by
  rw [firstOrderLowerSplit_def, Matrix.fromBlocks_mulVec]
  ext x
  cases x with
  | inl i => simp
  | inr j => simp [(htraj n).2, add_comm]

/-- Single-step equivalence: `S(A, B) *ᵥ (u_n, v_n) = (u_{n+1}, v_{n+1})` (`eq:fun3`). -/
theorem firstOrderStepMatrix_mulVec_eq_of_traj {A : Matrix ι₁ ι₂ R} {B : Matrix ι₂ ι₁ R}
    {u : ℕ → ι₁ → R} {v : ℕ → ι₂ → R} (htraj : IsSymplecticEulerTraj A B u v) (n : ℕ) :
    firstOrderStepMatrix A B *ᵥ Sum.elim (u n) (v n) =
      Sum.elim (u (n + 1)) (v (n + 1)) := by
  rw [← firstOrderLowerSplit_mul_upperSplit, ← Matrix.mulVec_mulVec,
    firstOrderUpperSplit_mulVec_eq htraj n, firstOrderLowerSplit_mulVec_eq htraj n]

/-- Superstepping equivalence: `k` steps of symplectic Euler equal applying
`(firstOrderStepMatrix A B) ^ k` (`eq:fun9`). -/
theorem firstOrderStepMatrix_pow_mulVec_eq_of_traj {A : Matrix ι₁ ι₂ R} {B : Matrix ι₂ ι₁ R}
    {u : ℕ → ι₁ → R} {v : ℕ → ι₂ → R} (htraj : IsSymplecticEulerTraj A B u v) (n k : ℕ) :
    (firstOrderStepMatrix A B ^ k) *ᵥ Sum.elim (u n) (v n) =
      Sum.elim (u (n + k)) (v (n + k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, firstOrderStepMatrix_mulVec_eq_of_traj htraj (n + k),
      add_assoc]

/-- Reverse-time single step recovers `(u_n, v_n)` from `(u_{n+1}, v_{n+1})` (lines 344–346). -/
theorem firstOrderInvStepMatrix_mulVec_eq_of_traj {A : Matrix ι₁ ι₂ R} {B : Matrix ι₂ ι₁ R}
    {u : ℕ → ι₁ → R} {v : ℕ → ι₂ → R} (htraj : IsSymplecticEulerTraj A B u v) (n : ℕ) :
    firstOrderInvStepMatrix A B *ᵥ Sum.elim (u (n + 1)) (v (n + 1)) = Sum.elim (u n) (v n) := by
  rw [← firstOrderStepMatrix_mulVec_eq_of_traj htraj n, Matrix.mulVec_mulVec,
    firstOrderInvStepMatrix_mul, Matrix.one_mulVec]

/-- Reverse-time `k`-step superstepping recovers `(u_n, v_n)` from `(u_{n+k}, v_{n+k})`. -/
theorem firstOrderInvStepMatrix_pow_mulVec_eq_of_traj {A : Matrix ι₁ ι₂ R} {B : Matrix ι₂ ι₁ R}
    {u : ℕ → ι₁ → R} {v : ℕ → ι₂ → R} (htraj : IsSymplecticEulerTraj A B u v) (n k : ℕ) :
    (firstOrderInvStepMatrix A B ^ k) *ᵥ Sum.elim (u (n + k)) (v (n + k)) =
      Sum.elim (u n) (v n) := by
  rw [← firstOrderStepMatrix_pow_mulVec_eq_of_traj htraj n k, Matrix.mulVec_mulVec]
  have hmul : firstOrderInvStepMatrix A B ^ k * firstOrderStepMatrix A B ^ k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ', Matrix.mul_assoc,
        ← Matrix.mul_assoc (firstOrderInvStepMatrix A B), firstOrderInvStepMatrix_mul,
        Matrix.one_mul, ih]
  rw [hmul, Matrix.one_mulVec]

end TrajectoryProofs

/-! ### 2. Matrix Exponential, ODE Flow, and Global Lie–Trotter Splitting Error -/

section MatrixExponential

variable {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] [DecidableEq ι₁] [DecidableEq ι₂]

private lemma exp_eq_one_add_of_sq_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    {M : Matrix n n ℝ} (hpow : M ^ 2 = 0) :
    NormedSpace.exp M = 1 + M := by
  open scoped Matrix.Norms.Operator in
  exact (by
    have hsum : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • M ^ k) (NormedSpace.exp M) :=
      NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
    have hfin : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • M ^ k)
        (∑ k ∈ Finset.range 2, (k.factorial⁻¹ : ℝ) • M ^ k) := by
      refine hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_
      have hk2 : 2 ≤ k := by simp [Finset.mem_range] at hk; omega
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk2
      rw [add_comm, pow_add, hpow, mul_zero, smul_zero]
    rw [hsum.unique hfin, Finset.sum_range_succ, Finset.sum_range_one]
    simp)

/-- Matrix exponential of the nilpotent upper-right block `dt • H_A` (`eq:alt7`). -/
theorem exp_smul_firstOrderSplitA (dt : ℝ) (A : Matrix ι₁ ι₂ ℝ) :
    NormedSpace.exp (dt • firstOrderSplitA A) = firstOrderUpperSplit (dt • A) := by
  have hpow : (dt • firstOrderSplitA A) ^ 2 = 0 := by
    rw [smul_pow, firstOrderSplitA_sq, smul_zero]
  rw [exp_eq_one_add_of_sq_eq_zero hpow, firstOrderSplitA_def, firstOrderUpperSplit_def,
    Matrix.fromBlocks_smul, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  simp

/-- Matrix exponential of the nilpotent lower-left block `dt • H_B` (`eq:alt7`). -/
theorem exp_smul_firstOrderSplitB (dt : ℝ) (B : Matrix ι₂ ι₁ ℝ) :
    NormedSpace.exp (dt • firstOrderSplitB B) = firstOrderLowerSplit (dt • B) := by
  have hpow : (dt • firstOrderSplitB B) ^ 2 = 0 := by
    rw [smul_pow, firstOrderSplitB_sq, smul_zero]
  rw [exp_eq_one_add_of_sq_eq_zero hpow, firstOrderSplitB_def, firstOrderLowerSplit_def,
    Matrix.fromBlocks_smul, ← Matrix.fromBlocks_one, Matrix.fromBlocks_add]
  simp

/-- Exact Lie–Trotter product `exp (dt • H_B) * exp (dt • H_A)` equals the symplectic-Euler
step matrix `S(dt • A, dt • B)` (`eq:alt7`). -/
theorem exp_firstOrderSplitB_mul_exp_firstOrderSplitA (dt : ℝ) (A : Matrix ι₁ ι₂ ℝ)
    (B : Matrix ι₂ ι₁ ℝ) :
    NormedSpace.exp (dt • firstOrderSplitB B) * NormedSpace.exp (dt • firstOrderSplitA A) =
      firstOrderStepMatrix (dt • A) (dt • B) := by
  rw [exp_smul_firstOrderSplitB, exp_smul_firstOrderSplitA, firstOrderLowerSplit_mul_upperSplit]

omit [Fintype ι₁] [Fintype ι₂] in
/-- First-order truncated Taylor matrix `I + dt • H = [[I, dt A], [dt B, I]]` (`eq:alt6a`). -/
theorem taylor1_firstOrderGenerator (dt : ℝ) (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) :
    1 + dt • firstOrderGenerator A B = Matrix.fromBlocks 1 (dt • A) (dt • B) 1 := by
  rw [firstOrderGenerator_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_add]
  simp

/-- Action of `I + dt • H` yields the partitioned explicit Euler update (`eq:alt6b`). -/
theorem taylor1_firstOrderGenerator_mulVec (dt : ℝ) (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (u : ι₁ → ℝ) (v : ι₂ → ℝ) :
    (1 + dt • firstOrderGenerator A B) *ᵥ Sum.elim u v =
      Sum.elim (u + (dt • A) *ᵥ v) (v + (dt • B) *ᵥ u) := by
  rw [taylor1_firstOrderGenerator, Matrix.fromBlocks_mulVec]
  simp [add_comm]

/-- Exact second-order discrepancy between the Lie–Trotter product (`eq:alt7`) and the truncated
second-order Taylor series `I + dt • H + (dt^2 / 2) • H^2` (`eq:alt6`), justifying the block
adjustment `(AB, BA) ↦ (0, 2 BA)` in lines 1437–1440. -/
theorem exp_firstOrderSplitB_mul_exp_firstOrderSplitA_sub_taylor2 (dt : ℝ) (A : Matrix ι₁ ι₂ ℝ)
    (B : Matrix ι₂ ι₁ ℝ) :
    NormedSpace.exp (dt • firstOrderSplitB B) * NormedSpace.exp (dt • firstOrderSplitA A) -
        (1 + dt • firstOrderGenerator A B +
          (dt ^ 2 / 2 : ℝ) • firstOrderGenerator A B ^ 2) =
      (dt ^ 2 / 2 : ℝ) • Matrix.fromBlocks (-(A * B)) 0 0 (B * A) := by
  have hH2 : firstOrderGenerator A B ^ 2 = Matrix.fromBlocks (A * B) 0 0 (B * A) := by
    simpa using firstOrderGenerator_pow_two_mul A B 1
  rw [exp_firstOrderSplitB_mul_exp_firstOrderSplitA, firstOrderStepMatrix_def, hH2,
    firstOrderGenerator_def, ← Matrix.fromBlocks_one, Matrix.fromBlocks_smul,
    Matrix.fromBlocks_smul, Matrix.fromBlocks_smul, Matrix.fromBlocks_add,
    Matrix.fromBlocks_add, smul_zero, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq]
  ext x y
  cases x <;> cases y <;> simp ; ring

/-- Exact continuous matrix-exponential wavefield flow `w(t) = exp (t • H) *ᵥ w₀` (`eq:alt3`). -/
noncomputable def firstOrderFlow (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (w₀ : ι₁ ⊕ ι₂ → ℝ) (t : ℝ) : ι₁ ⊕ ι₂ → ℝ :=
  NormedSpace.exp (t • firstOrderGenerator A B) *ᵥ w₀

/-- Definitional expansion of `firstOrderFlow`. -/
theorem firstOrderFlow_def (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (w₀ : ι₁ ⊕ ι₂ → ℝ) (t : ℝ) :
    firstOrderFlow A B w₀ t = NormedSpace.exp (t • firstOrderGenerator A B) *ᵥ w₀ := by rfl

/-- At `t = 0`, `firstOrderFlow` returns the initial state `w₀`. -/
@[simp]
theorem firstOrderFlow_zero (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ) (w₀ : ι₁ ⊕ ι₂ → ℝ) :
    firstOrderFlow A B w₀ 0 = w₀ := by
  simp [firstOrderFlow_def]

private lemma toEuclideanCLM_exp (M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp M) =
      NormedSpace.exp (Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  have h1 : HasSum (fun k : ℕ ↦ (k.factorial⁻¹ : ℝ) • M ^ k) (NormedSpace.exp M) := by
    open scoped Matrix.Norms.Operator in
    exact NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) M
  have h2 := h1.map (Matrix.toEuclideanCLM (n := ι₁ ⊕ ι₂) (𝕜 := ℝ)).toAddMonoidHom
    (Matrix.continuous_toEuclideanCLM (ι := ι₁ ⊕ ι₂) (𝕜 := ℝ))
  refine (h2.congr_fun fun k ↦ ?_).unique (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) _)
  change (k.factorial⁻¹ : ℝ) • Matrix.toEuclideanCLM (𝕜 := ℝ) M ^ k =
    Matrix.toEuclideanCLM (𝕜 := ℝ) ((k.factorial⁻¹ : ℝ) • M ^ k)
  rw [map_smul, map_pow]

private lemma toEuclideanCLM_exp_smul (t : ℝ) (M : Matrix (ι₁ ⊕ ι₂) (ι₁ ⊕ ι₂) ℝ) :
    Matrix.toEuclideanCLM (𝕜 := ℝ) (NormedSpace.exp (t • M)) =
      NormedSpace.exp (t • Matrix.toEuclideanCLM (𝕜 := ℝ) M) := by
  rw [toEuclideanCLM_exp, map_smul]

/-- The matrix-exponential flow `firstOrderFlow A B w₀` solves the linear first-order ODE
`d/dt w(t) = H *ᵥ w(t)` (`eq:alt2`, `eq:alt3`) in `EuclideanSpace ℝ (ι₁ ⊕ ι₂)`. -/
theorem hasDerivAt_firstOrderFlow (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    (w₀ : ι₁ ⊕ ι₂ → ℝ) (t : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ WithLp.toLp 2 (firstOrderFlow A B w₀ s))
      (WithLp.toLp 2 (firstOrderGenerator A B *ᵥ firstOrderFlow A B w₀ t)) t := by
  let H := firstOrderGenerator A B
  let Hc := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  let x₀ : EuclideanSpace ℝ (ι₁ ⊕ ι₂) := WithLp.toLp 2 w₀
  have hfun : (fun s : ℝ ↦ WithLp.toLp 2 (firstOrderFlow A B w₀ s)) =
      fun s : ℝ ↦ NormedSpace.exp (s • Hc) x₀ := by
    ext s i
    have hclm := congrArg (fun T : EuclideanSpace ℝ (ι₁ ⊕ ι₂) →L[ℝ]
        EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ (T x₀).ofLp i) (toEuclideanCLM_exp_smul s H)
    simpa [firstOrderFlow_def, H, Hc, x₀] using hclm
  have hderiv : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • Hc) x₀)
      (Hc (NormedSpace.exp (t • Hc) x₀)) t := by
    simpa [ContinuousLinearMap.mul_def] using
      (hasDerivAt_exp_smul_const' Hc t).clm_apply (hasDerivAt_const t x₀)
  have hval : Hc (NormedSpace.exp (t • Hc) x₀) =
      WithLp.toLp 2 (H *ᵥ firstOrderFlow A B w₀ t) := by
    have hpt : NormedSpace.exp (t • Hc) x₀ = WithLp.toLp 2 (firstOrderFlow A B w₀ t) := by
      simpa using (congrFun hfun t).symm
    rw [hpt]
    exact Matrix.toEuclideanCLM_toLp H (firstOrderFlow A B w₀ t)
  rw [hfun, ← hval]
  exact hderiv

/-- Uniqueness of solutions to `d/dt (u, v) = H *ᵥ (u, v)` on `[0, ∞)` (`eq:alt1`–`eq:alt3`). -/
theorem firstOrderFlow_unique (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    {z : ℝ → ι₁ ⊕ ι₂ → ℝ}
    (hz_cont : ContinuousOn (fun t ↦ WithLp.toLp 2 (z t)) (Set.Ici 0))
    (hz_deriv : ∀ t ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun s ↦ WithLp.toLp 2 (z s))
        (WithLp.toLp 2 (firstOrderGenerator A B *ᵥ z t)) (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    z t = firstOrderFlow A B (z 0) t := by
  let H := firstOrderGenerator A B
  let Hc := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  have hz' : ∀ s ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt (fun r ↦ WithLp.toLp 2 (z r)) (Hc (WithLp.toLp 2 (z s))) (Set.Ici s) s :=
    fun s hs ↦ by
      simpa [Hc, Matrix.toEuclideanCLM_toLp] using hz_deriv s hs
  have heq := ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt
    (A := Hc) hz_cont hz' ht
  have hflow : NormedSpace.exp (t • Hc) (WithLp.toLp 2 (z 0)) =
      WithLp.toLp 2 (firstOrderFlow A B (z 0) t) := by
    ext i
    have hclm := congrArg (fun T : EuclideanSpace ℝ (ι₁ ⊕ ι₂) →L[ℝ]
        EuclideanSpace ℝ (ι₁ ⊕ ι₂) ↦ (T (WithLp.toLp 2 (z 0))).ofLp i)
      (toEuclideanCLM_exp_smul t H)
    simpa [firstOrderFlow_def, H, Hc] using hclm.symm
  rw [hflow] at heq
  exact congrArg WithLp.ofLp heq

/-- Global `O(n · dt²)` Lie–Trotter splitting convergence bound (`eq:alt8`), connecting
`firstOrderStepMatrix (dt • A) (dt • B) ^ n` to `firstOrderFlow A B w₀ (n * dt)` via
`TauCeti.Semigroups.StronglyContinuousSemigroup.norm_lieTrotterStep_ofBounded_pow_sub_le`. -/
theorem norm_firstOrderStepMatrix_pow_sub_flow_le (A : Matrix ι₁ ι₂ ℝ) (B : Matrix ι₂ ι₁ ℝ)
    {dt : ℝ} (hdt : 0 ≤ dt) (n : ℕ) (w₀ : ι₁ ⊕ ι₂ → ℝ) :
    let HA := Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderSplitA A)
    let HB := Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderSplitB B)
    ‖WithLp.toLp 2 ((firstOrderStepMatrix (dt • A) (dt • B) ^ n) *ᵥ w₀) -
        WithLp.toLp 2 (firstOrderFlow A B w₀ ((n : ℝ) * dt))‖ ≤
      (‖TauCeti.Semigroups.clmCommutator HB HA‖ / 2) * ((n : ℝ) * dt) * dt *
        Real.exp (2 * max (max ‖HB‖ ‖HA‖) (max ‖HB + HA‖ 0) * ((n : ℝ) * dt)) *
        ‖(WithLp.toLp 2 w₀ : EuclideanSpace ℝ (ι₁ ⊕ ι₂))‖ := by
  intro HA HB
  let H := firstOrderGenerator A B
  let Hc := Matrix.toEuclideanCLM (𝕜 := ℝ) H
  have hsum : HB + HA = Hc := by
    change Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderSplitB B) +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderSplitA A) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderGenerator A B)
    rw [← map_add, add_comm, ← firstOrderGenerator_eq_add_splits]
  have hSA := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound HA
  have hSB := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound HB
  have hSAB := TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_hasGrowthBound (HB + HA)
  have hbound :=
    TauCeti.Semigroups.StronglyContinuousSemigroup.norm_lieTrotterStep_ofBounded_pow_sub_le
      hSB hSA hSAB hdt (le_refl ((n : ℝ) * dt)) (WithLp.toLp 2 w₀)
  have hstep : Matrix.toEuclideanCLM (𝕜 := ℝ) (firstOrderStepMatrix (dt • A) (dt • B)) =
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded HB).lieTrotterStep
        (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded HA) dt := by
    rw [← exp_firstOrderSplitB_mul_exp_firstOrderSplitA, map_mul,
      toEuclideanCLM_exp_smul, toEuclideanCLM_exp_smul]
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.lieTrotterStep_def,
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg HB hdt,
      TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_of_nonneg HA hdt,
      ContinuousLinearMap.mul_def]
  have hlhs :
      (((TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded HB).lieTrotterStep
          (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded HA) dt ^ n)
        (WithLp.toLp 2 w₀)) =
      WithLp.toLp 2 ((firstOrderStepMatrix (dt • A) (dt • B) ^ n) *ᵥ w₀) := by
    rw [← hstep, ← map_pow, Matrix.toEuclideanCLM_toLp]
  have hrhs :
      (TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded (HB + HA)).realOperator
        ((n : ℝ) * dt) (WithLp.toLp 2 w₀) =
      WithLp.toLp 2 (firstOrderFlow A B w₀ ((n : ℝ) * dt)) := by
    have hnn : 0 ≤ (n : ℝ) * dt := mul_nonneg (Nat.cast_nonneg n) hdt
    rw [TauCeti.Semigroups.StronglyContinuousSemigroup.ofBounded_realOperator_apply_of_nonneg
        (HB + HA) hnn,
      hsum, ← toEuclideanCLM_exp_smul, Matrix.toEuclideanCLM_toLp, firstOrderFlow_def]
  simpa only [hlhs, hrhs] using hbound

end MatrixExponential

end Papers.arxiv_2406_05154
