module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. J. J. Heuts, M. C. F. Donkers, "A
   Modelling Framework for Energy-Management and Eco-Driving Problems using Convex Relaxations",
   arXiv:2405.00447 (v1), https://arxiv.org/abs/2405.00447v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2405_00447.Framework

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Constraint Qualification and Strong Lagrangian Duality for Relaxed Power-Network OCPs

This module formalizes, under standard Lean axioms, the constraint-qualification matrix algebra,
linear independence constraint qualification (LICQ) under strict box interiority, Karush–Kuhn–Tucker
sufficiency, and strong Lagrangian duality (`dCR = pCR`) for the convex-relaxed power-network
optimal control problem:

1. **Stacked horizon matrices and Schur reduction**: `gammaX`, `gammaU`, explicit rollout inverse
   `gammaXInv` (`isUnit_gammaX`, `gammaX_inv`), strict block lower-triangularity of
   `gammaX⁻¹ * gammaU`, the block lower-triangular Schur-complement matrix `schurMatrix` with full
   row rank `K * J` under `ReqFullRowRank`, and the stacked core Jacobian `stackedJacobian` together
   with its invertible block premultiplication identity and full row rank.
2. **LICQ under strict state/input box interiority**: `IsStrictBoxInterior` and
   `hasLICQ_toRelaxedNLP_of_strictBox` establishing `Optimization.NonlinearProgram.HasLICQ` on
   `toRelaxedNLP`.
3. **KKT sufficiency and strong duality**: `dCR_eq_pCR_of_isKKTPoint`,
   `dCR_eq_pCR_of_isLocalMinOn_strictBox`, and `dCR_eq_pCR_of_isMinOn_strictBox` establishing zero
   duality gap `dCR = pCR` and global optimality over `relaxedFeasibleSet`.

## Main declarations

- `Papers.arxiv_2405_00447.PowerNetworkOCP.gammaX`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.gammaU`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.gammaXInv`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.isUnit_gammaX`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.gammaX_inv_mul_gammaU_eq_zero_of_le`.
- `Papers.arxiv_2405_00447.PowerNetworkOCP.schurMatrix`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.linearIndependent_row_schurMatrix`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.rank_schurMatrix`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.stackedJacobian`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.premultMatrix`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.premultMatrix_mul_stackedJacobian`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.linearIndependent_row_stackedJacobian`.
- `Papers.arxiv_2405_00447.PowerNetworkOCP.IsStrictBoxInterior`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.hasLICQ_toRelaxedNLP_of_strictBox`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.dCR_eq_pCR_of_isKKTPoint`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.dCR_eq_pCR_of_isLocalMinOn_strictBox`,
  `Papers.arxiv_2405_00447.PowerNetworkOCP.dCR_eq_pCR_of_isMinOn_strictBox`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2405.00447v1`):
- Section III-A, LICQ Lemma and stacked Jacobian:
  `PowerNetworkOCP.gammaX`, `PowerNetworkOCP.gammaU`, `PowerNetworkOCP.gammaXInv`,
  `PowerNetworkOCP.schurMatrix`, `PowerNetworkOCP.stackedJacobian`,
  `PowerNetworkOCP.premultMatrix`, `PowerNetworkOCP.premultMatrix_mul_stackedJacobian`,
  `PowerNetworkOCP.linearIndependent_row_schurMatrix`,
  `PowerNetworkOCP.linearIndependent_row_stackedJacobian`,
  `PowerNetworkOCP.IsStrictBoxInterior`, `PowerNetworkOCP.hasLICQ_toRelaxedNLP_of_strictBox`.
- Section III-A, strong Lagrangian duality (`dCR = pCR`):
  `PowerNetworkOCP.dCR_eq_pCR_of_isKKTPoint`,
  `PowerNetworkOCP.dCR_eq_pCR_of_isLocalMinOn_strictBox`,
  `PowerNetworkOCP.dCR_eq_pCR_of_isMinOn_strictBox`.

## Formalization Notes

- In `arXiv:2405.00447v1`, Section III-A (lines 287–289 and 308), the LICQ Lemma excludes the
  state and input box constraints `\label{eq:NLLP_rel_e}` on the grounds that they are always
  linearly independent of the remaining active constraints. When a box bound is active at a
  feasible point, its gradient can be linearly dependent on active converter and network constraint
  gradients even when Requirements i–v hold (see `LICQCounterexample.lean`). Imposing strict state
  and input box interiority (`PowerNetworkOCP.IsStrictBoxInterior`) yields LICQ
  (`hasLICQ_toRelaxedNLP_of_strictBox`), while the premultiplication formula in lines 310–315 uses
  the sign `-(I ⊗ (E + G ∂y/∂x)) Γ_x⁻¹` matching `\label{eq:Psi}` on line 318.
-/

@[expose] public section

open Filter Set
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2405_00447

/-! ### 1. Stacked Horizon Matrices, Premultiplication Identity, and Schur Full Row Rank -/

/-- Row index `(Fin K × Fin M) ⊕ (Fin K × StateIdx nx) ⊕ (Fin K × Fin J)` for the stacked core
Jacobian covering converter, stage-state dynamics, and network balance rows over the horizon. -/
abbrev CoreRowIdx (M J K : ℕ) (nx : Fin M → ℕ) : Type :=
  (Fin K × Fin M) ⊕ (Fin K × StateIdx nx) ⊕ (Fin K × Fin J)

theorem coreRowIdx_def (M J K : ℕ) (nx : Fin M → ℕ) :
    CoreRowIdx M J K nx = ((Fin K × Fin M) ⊕ (Fin K × StateIdx nx) ⊕ (Fin K × Fin J)) := rfl

/-- Column index `(Fin K × StateIdx nx) ⊕ (Fin K × InputIdx nu) ⊕ (Fin K × Fin M)` for the stacked
core Jacobian with respect to stage states `x_0, ..., x_{K-1}`, inputs `u`, and outputs `y`. -/
abbrev CoreColIdx (M K : ℕ) (nx nu : Fin M → ℕ) : Type :=
  (Fin K × StateIdx nx) ⊕ (Fin K × InputIdx nu) ⊕ (Fin K × Fin M)

theorem coreColIdx_def (M K : ℕ) (nx nu : Fin M → ℕ) :
    CoreColIdx M K nx nu = ((Fin K × StateIdx nx) ⊕ (Fin K × InputIdx nu) ⊕ (Fin K × Fin M)) := rfl

/-- Assembles a `3 × 3` block matrix indexed by right-associated `Sum` row and column types. -/
def blockMatrix3 {R₁ R₂ R₃ C₁ C₂ C₃ : Type*}
    (M₁₁ : Matrix R₁ C₁ ℝ) (M₁₂ : Matrix R₁ C₂ ℝ) (M₁₃ : Matrix R₁ C₃ ℝ)
    (M₂₁ : Matrix R₂ C₁ ℝ) (M₂₂ : Matrix R₂ C₂ ℝ) (M₂₃ : Matrix R₂ C₃ ℝ)
    (M₃₁ : Matrix R₃ C₁ ℝ) (M₃₂ : Matrix R₃ C₂ ℝ) (M₃₃ : Matrix R₃ C₃ ℝ) :
    Matrix (R₁ ⊕ R₂ ⊕ R₃) (C₁ ⊕ C₂ ⊕ C₃) ℝ :=
  Matrix.of fun r c ↦ match r, c with
    | Sum.inl r₁, Sum.inl c₁ => M₁₁ r₁ c₁
    | Sum.inl r₁, Sum.inr (Sum.inl c₂) => M₁₂ r₁ c₂
    | Sum.inl r₁, Sum.inr (Sum.inr c₃) => M₁₃ r₁ c₃
    | Sum.inr (Sum.inl r₂), Sum.inl c₁ => M₂₁ r₂ c₁
    | Sum.inr (Sum.inl r₂), Sum.inr (Sum.inl c₂) => M₂₂ r₂ c₂
    | Sum.inr (Sum.inl r₂), Sum.inr (Sum.inr c₃) => M₂₃ r₂ c₃
    | Sum.inr (Sum.inr r₃), Sum.inl c₁ => M₃₁ r₃ c₁
    | Sum.inr (Sum.inr r₃), Sum.inr (Sum.inl c₂) => M₃₂ r₃ c₂
    | Sum.inr (Sum.inr r₃), Sum.inr (Sum.inr c₃) => M₃₃ r₃ c₃

section BlockMatrix3Simp
variable {R₁ R₂ R₃ C₁ C₂ C₃ : Type*}
  (M₁₁ : Matrix R₁ C₁ ℝ) (M₁₂ : Matrix R₁ C₂ ℝ) (M₁₃ : Matrix R₁ C₃ ℝ)
  (M₂₁ : Matrix R₂ C₁ ℝ) (M₂₂ : Matrix R₂ C₂ ℝ) (M₂₃ : Matrix R₂ C₃ ℝ)
  (M₃₁ : Matrix R₃ C₁ ℝ) (M₃₂ : Matrix R₃ C₂ ℝ) (M₃₃ : Matrix R₃ C₃ ℝ)

theorem blockMatrix3_def (r : R₁ ⊕ R₂ ⊕ R₃) (c : C₁ ⊕ C₂ ⊕ C₃) :
    blockMatrix3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ r c = match r, c with
      | Sum.inl r₁, Sum.inl c₁ => M₁₁ r₁ c₁
      | Sum.inl r₁, Sum.inr (Sum.inl c₂) => M₁₂ r₁ c₂
      | Sum.inl r₁, Sum.inr (Sum.inr c₃) => M₁₃ r₁ c₃
      | Sum.inr (Sum.inl r₂), Sum.inl c₁ => M₂₁ r₂ c₁
      | Sum.inr (Sum.inl r₂), Sum.inr (Sum.inl c₂) => M₂₂ r₂ c₂
      | Sum.inr (Sum.inl r₂), Sum.inr (Sum.inr c₃) => M₂₃ r₂ c₃
      | Sum.inr (Sum.inr r₃), Sum.inl c₁ => M₃₁ r₃ c₁
      | Sum.inr (Sum.inr r₃), Sum.inr (Sum.inl c₂) => M₃₂ r₃ c₂
      | Sum.inr (Sum.inr r₃), Sum.inr (Sum.inr c₃) => M₃₃ r₃ c₃ := rfl

@[simp, grind =] theorem blockMatrix3_apply_11 (r₁ : R₁) (c₁ : C₁) :
    blockMatrix3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ (Sum.inl r₁) (Sum.inl c₁) = M₁₁ r₁ c₁ := rfl
@[simp, grind =] theorem blockMatrix3_apply_12 (r₁ : R₁) (c₂ : C₂) :
    blockMatrix3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ (Sum.inl r₁) (Sum.inr (Sum.inl c₂)) =
      M₁₂ r₁ c₂ := rfl
@[simp, grind =] theorem blockMatrix3_apply_13 (r₁ : R₁) (c₃ : C₃) :
    blockMatrix3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ (Sum.inl r₁) (Sum.inr (Sum.inr c₃)) =
      M₁₃ r₁ c₃ := rfl
@[simp, grind =] theorem blockMatrix3_apply_21 (r₂ : R₂) (c₁ : C₁) :
    blockMatrix3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ (Sum.inr (Sum.inl r₂)) (Sum.inl c₁) =
      M₂₁ r₂ c₁ := rfl
@[simp, grind =] theorem blockMatrix3_apply_22 (r₂ : R₂) (c₂ : C₂) :
    blockMatrix3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ (Sum.inr (Sum.inl r₂))
      (Sum.inr (Sum.inl c₂)) = M₂₂ r₂ c₂ := rfl
@[simp, grind =] theorem blockMatrix3_apply_23 (r₂ : R₂) (c₃ : C₃) :
    blockMatrix3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ (Sum.inr (Sum.inl r₂))
      (Sum.inr (Sum.inr c₃)) = M₂₃ r₂ c₃ := rfl
@[simp, grind =] theorem blockMatrix3_apply_31 (r₃ : R₃) (c₁ : C₁) :
    blockMatrix3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ (Sum.inr (Sum.inr r₃)) (Sum.inl c₁) =
      M₃₁ r₃ c₁ := rfl
@[simp, grind =] theorem blockMatrix3_apply_32 (r₃ : R₃) (c₂ : C₂) :
    blockMatrix3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ (Sum.inr (Sum.inr r₃))
      (Sum.inr (Sum.inl c₂)) = M₃₂ r₃ c₂ := rfl
@[simp, grind =] theorem blockMatrix3_apply_33 (r₃ : R₃) (c₃ : C₃) :
    blockMatrix3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ (Sum.inr (Sum.inr r₃))
      (Sum.inr (Sum.inr c₃)) = M₃₃ r₃ c₃ := rfl
end BlockMatrix3Simp

private theorem blockMatrix3_one {R₁ R₂ R₃ : Type*} [DecidableEq R₁] [DecidableEq R₂]
    [DecidableEq R₃] :
    blockMatrix3 (1 : Matrix R₁ R₁ ℝ) 0 0 0 (1 : Matrix R₂ R₂ ℝ) 0 0 0 (1 : Matrix R₃ R₃ ℝ) =
      1 := by
  ext (r₁ | r₂ | r₃) (c₁ | c₂ | c₃) <;> simp [Matrix.one_apply]

private theorem blockMatrix3_mul {R₁ R₂ R₃ D₁ D₂ D₃ C₁ C₂ C₃ : Type*}
    [Fintype D₁] [Fintype D₂] [Fintype D₃]
    (M₁₁ : Matrix R₁ D₁ ℝ) (M₁₂ : Matrix R₁ D₂ ℝ) (M₁₃ : Matrix R₁ D₃ ℝ)
    (M₂₁ : Matrix R₂ D₁ ℝ) (M₂₂ : Matrix R₂ D₂ ℝ) (M₂₃ : Matrix R₂ D₃ ℝ)
    (M₃₁ : Matrix R₃ D₁ ℝ) (M₃₂ : Matrix R₃ D₂ ℝ) (M₃₃ : Matrix R₃ D₃ ℝ)
    (N₁₁ : Matrix D₁ C₁ ℝ) (N₁₂ : Matrix D₁ C₂ ℝ) (N₁₃ : Matrix D₁ C₃ ℝ)
    (N₂₁ : Matrix D₂ C₁ ℝ) (N₂₂ : Matrix D₂ C₂ ℝ) (N₂₃ : Matrix D₂ C₃ ℝ)
    (N₃₁ : Matrix D₃ C₁ ℝ) (N₃₂ : Matrix D₃ C₂ ℝ) (N₃₃ : Matrix D₃ C₃ ℝ) :
    blockMatrix3 M₁₁ M₁₂ M₁₃ M₂₁ M₂₂ M₂₃ M₃₁ M₃₂ M₃₃ *
      blockMatrix3 N₁₁ N₁₂ N₁₃ N₂₁ N₂₂ N₂₃ N₃₁ N₃₂ N₃₃ =
    blockMatrix3
      (M₁₁ * N₁₁ + M₁₂ * N₂₁ + M₁₃ * N₃₁) (M₁₁ * N₁₂ + M₁₂ * N₂₂ + M₁₃ * N₃₂)
        (M₁₁ * N₁₃ + M₁₂ * N₂₃ + M₁₃ * N₃₃)
      (M₂₁ * N₁₁ + M₂₂ * N₂₁ + M₂₃ * N₃₁) (M₂₁ * N₁₂ + M₂₂ * N₂₂ + M₂₃ * N₃₂)
        (M₂₁ * N₁₃ + M₂₂ * N₂₃ + M₂₃ * N₃₃)
      (M₃₁ * N₁₁ + M₃₂ * N₂₁ + M₃₃ * N₃₁) (M₃₁ * N₁₂ + M₃₂ * N₂₂ + M₃₃ * N₃₂)
        (M₃₁ * N₁₃ + M₃₂ * N₂₃ + M₃₃ * N₃₃) := by
  ext (r₁ | r₂ | r₃) (c₁ | c₂ | c₃) <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.add_apply, add_assoc]

/-- Stage-block-diagonal matrix over horizon `Fin K` placing `D k` on diagonal stage block `k` and
`0` off the stage diagonal. -/
def stageDiag {K : ℕ} {α β : Type*} (D : Fin K → Matrix α β ℝ) :
    Matrix (Fin K × α) (Fin K × β) ℝ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then D p.1 p.2 q.2 else 0

theorem stageDiag_def {K : ℕ} {α β : Type*} (D : Fin K → Matrix α β ℝ) :
    stageDiag D = Matrix.of fun p q ↦ if p.1 = q.1 then D p.1 p.2 q.2 else 0 := rfl

@[simp, grind =] theorem stageDiag_apply {K : ℕ} {α β : Type*} (D : Fin K → Matrix α β ℝ)
    (p : Fin K × α) (q : Fin K × β) :
    stageDiag D p q = if p.1 = q.1 then D p.1 p.2 q.2 else 0 := rfl

private theorem stageDiag_one {K : ℕ} {α : Type*} [DecidableEq α] :
    stageDiag (fun _ : Fin K ↦ (1 : Matrix α α ℝ)) = 1 := by
  ext ⟨k, a⟩ ⟨k', a'⟩
  by_cases hk : k = k'
  · subst k'; simp [Matrix.one_apply]
  · rw [stageDiag_apply, ite_eq_right hk, Matrix.one_apply]; simp [hk]

private theorem stageDiag_add {K : ℕ} {α β : Type*} (D₁ D₂ : Fin K → Matrix α β ℝ) :
    stageDiag (fun k ↦ D₁ k + D₂ k) = stageDiag D₁ + stageDiag D₂ := by
  ext ⟨k, a⟩ ⟨k', b⟩; by_cases hk : k = k' <;> simp [hk]

private theorem stageDiag_mul {K : ℕ} {α β γ : Type*} [Fintype β]
    (D₁ : Fin K → Matrix α β ℝ) (D₂ : Fin K → Matrix β γ ℝ) :
    stageDiag D₁ * stageDiag D₂ = stageDiag (fun k ↦ D₁ k * D₂ k) := by
  ext ⟨k, a⟩ ⟨k'', c⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type,
    Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hk'])
      (fun h ↦ absurd (Finset.mem_univ k) h)]
  by_cases hk'' : k = k''
  · subst k''; simp [Matrix.mul_apply]
  · simp [hk'']

private theorem stageDiag_mulVec_apply {K : ℕ} {α β : Type*} [Fintype β]
    (D : Fin K → Matrix α β ℝ) (v : Fin K → β → ℝ) (k : Fin K) (a : α) :
    (stageDiag D *ᵥ fun q ↦ v q.1 q.2) (k, a) = (D k *ᵥ v k) a := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, stageDiag_apply]
  rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Ne.symm hk'])
    (fun h ↦ absurd (Finset.mem_univ k) h)]
  simp

namespace PowerNetworkOCP

section StackedMatrices
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

/-- Block lower-bidiagonal stacked state transition matrix `\Gamma_x` over stages `0, ..., K - 1`,
with identity blocks on the diagonal and `-A` on the first block subdiagonal. -/
def gammaX (P : PowerNetworkOCP M J K nx nu) :
    Matrix (Fin K × StateIdx nx) (Fin K × StateIdx nx) ℝ :=
  Matrix.of fun p q ↦
    if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
    else if q.1.val + 1 = p.1.val then -P.A p.2 q.2 else 0

theorem gammaX_def (P : PowerNetworkOCP M J K nx nu) :
    P.gammaX = Matrix.of fun p q ↦
      if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
      else if q.1.val + 1 = p.1.val then -P.A p.2 q.2 else 0 := rfl

@[simp, grind =] theorem gammaX_apply (P : PowerNetworkOCP M J K nx nu)
    (p q : Fin K × StateIdx nx) :
    P.gammaX p q = if p.1 = q.1 then (if p.2 = q.2 then 1 else 0)
      else if q.1.val + 1 = p.1.val then -P.A p.2 q.2 else 0 := rfl

/-- Stacked input transition matrix `\Gamma_u` over stages `0, ..., K - 1`, with `-B` on the first
block subdiagonal (`q.1.val + 1 = p.1.val`) and `0` elsewhere. -/
def gammaU (P : PowerNetworkOCP M J K nx nu) :
    Matrix (Fin K × StateIdx nx) (Fin K × InputIdx nu) ℝ :=
  Matrix.of fun p q ↦ if q.1.val + 1 = p.1.val then -P.B p.2 q.2 else 0

theorem gammaU_def (P : PowerNetworkOCP M J K nx nu) :
    P.gammaU = Matrix.of fun p q ↦ if q.1.val + 1 = p.1.val then -P.B p.2 q.2 else 0 := rfl

@[simp, grind =] theorem gammaU_apply (P : PowerNetworkOCP M J K nx nu)
    (p : Fin K × StateIdx nx) (q : Fin K × InputIdx nu) :
    P.gammaU p q = if q.1.val + 1 = p.1.val then -P.B p.2 q.2 else 0 := rfl

/-- Explicit block lower-triangular state-rollout inverse of `P.gammaX`, with block `(k, k')` equal
to `P.A ^ (k - k')` for `k' ≤ k` and `0` for `k < k'`. -/
def gammaXInv (P : PowerNetworkOCP M J K nx nu) :
    Matrix (Fin K × StateIdx nx) (Fin K × StateIdx nx) ℝ :=
  Matrix.of fun p q ↦ if q.1 ≤ p.1 then (P.A ^ (p.1.val - q.1.val)) p.2 q.2 else 0

theorem gammaXInv_def (P : PowerNetworkOCP M J K nx nu) :
    P.gammaXInv =
      Matrix.of fun p q ↦ if q.1 ≤ p.1 then (P.A ^ (p.1.val - q.1.val)) p.2 q.2 else 0 := rfl

@[simp, grind =] theorem gammaXInv_apply (P : PowerNetworkOCP M J K nx nu)
    (p q : Fin K × StateIdx nx) :
    P.gammaXInv p q = if q.1 ≤ p.1 then (P.A ^ (p.1.val - q.1.val)) p.2 q.2 else 0 := rfl

/-- Right-inverse identity `P.gammaX * P.gammaXInv = 1`. -/
theorem gammaX_mul_gammaXInv (P : PowerNetworkOCP M J K nx nu) :
    P.gammaX * P.gammaXInv = 1 := by
  ext ⟨k, i⟩ ⟨k'', i''⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rcases Nat.eq_zero_or_pos k.val with hk0 | hkpos
  · rw [Finset.sum_eq_single k (fun k' _ hk' ↦ Finset.sum_eq_zero fun _ _ ↦ by
      have hne : k ≠ k' := Ne.symm hk'
      have hsub : ¬ (k'.val + 1 = k.val) := by omega
      simp [hne, hsub]) (fun h ↦ absurd (Finset.mem_univ k) h),
      Finset.sum_eq_single i (fun i' _ hi' ↦ by simp [Ne.symm hi'])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
    by_cases hk'' : k'' = k
    · subst k''; simp [Matrix.one_apply]
    · have hnotle : ¬ (k'' ≤ k) :=
        fun hle ↦ hk'' (Fin.ext (by have : k''.val ≤ k.val := hle; omega))
      rw [Matrix.one_apply]; simp [Ne.symm hk'', hnotle]
  · let kp : Fin K := ⟨k.val - 1, by omega⟩
    have hkp_ne : kp ≠ k := fun h ↦ by have := congr_arg Fin.val h; dsimp [kp] at this; omega
    have hkp_succ : kp.val + 1 = k.val := by dsimp [kp]; omega
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
      Finset.sum_eq_single kp (fun k' hk' hne_kp ↦ Finset.sum_eq_zero fun _ _ ↦ by
        have hk'_ne : k ≠ k' := Ne.symm (Finset.ne_of_mem_erase hk')
        have hsub : ¬ (k'.val + 1 = k.val) := fun hs ↦ hne_kp (Fin.ext (by dsimp [kp]; omega))
        simp [hk'_ne, hsub])
      (fun h ↦ absurd (Finset.mem_erase.2 ⟨hkp_ne, Finset.mem_univ kp⟩) h)]
    have hdiag : ∑ x : StateIdx nx, P.gammaX (k, i) (k, x) * P.gammaXInv (k, x) (k'', i'') =
        P.gammaXInv (k, i) (k'', i'') := by
      rw [Finset.sum_eq_single i (fun x _ hx ↦ by simp [Ne.symm hx])
        (fun h ↦ absurd (Finset.mem_univ i) h)]
      simp
    have hsub_term : ∑ x : StateIdx nx, P.gammaX (k, i) (kp, x) * P.gammaXInv (kp, x) (k'', i'') =
        if k'' ≤ kp then -((P.A * P.A ^ (kp.val - k''.val)) i i'') else 0 := by
      simp only [gammaX_apply, Ne.symm hkp_ne, ↓reduceIte, hkp_succ, gammaXInv_apply]
      by_cases hle : k'' ≤ kp <;> simp [hle, Matrix.mul_apply, neg_mul, Finset.sum_neg_distrib]
    rw [hdiag, hsub_term, gammaXInv_apply]
    by_cases hk''_eq : k'' = k
    · subst k''
      have hnotle : ¬ (k ≤ kp) :=
        fun hle ↦ by have : k.val ≤ kp.val := hle; dsimp [kp] at this; omega
      rw [ite_eq_right hnotle]; simp [Matrix.one_apply]
    · by_cases hle_k : k'' ≤ k
      · have hle_kp : k'' ≤ kp := by
          have hk_lt : k''.val < k.val := lt_of_le_of_ne hle_k (Fin.val_ne_of_ne hk''_eq)
          exact Fin.le_def.2 (by dsimp [kp]; omega)
        have hpow : k.val - k''.val = (kp.val - k''.val) + 1 := by
          have : k''.val ≤ kp.val := hle_kp; dsimp [kp] at this ⊢; omega
        rw [Matrix.one_apply]; simp [hle_k, hle_kp, Ne.symm hk''_eq, hpow, pow_succ']
      · have hnotle_kp : ¬ (k'' ≤ kp) := fun hle ↦
          hle_k (le_trans hle (Fin.le_def.2 (by dsimp [kp]; omega)))
        rw [Matrix.one_apply]; simp [hle_k, hnotle_kp, Ne.symm hk''_eq]

/-- The determinant of `P.gammaX` is a unit in `ℝ`. -/
theorem isUnit_det_gammaX (P : PowerNetworkOCP M J K nx nu) : IsUnit P.gammaX.det :=
  IsUnit.of_mul_eq_one P.gammaXInv.det
    (by rw [← Matrix.det_mul, P.gammaX_mul_gammaXInv, Matrix.det_one])

/-- The stacked horizon state matrix `P.gammaX` is a unit for every horizon `K` and matrix `P.A`. -/
theorem isUnit_gammaX (P : PowerNetworkOCP M J K nx nu) : IsUnit P.gammaX :=
  (Matrix.isUnit_iff_isUnit_det P.gammaX).2 P.isUnit_det_gammaX

/-- Nonsingular inverse identity `P.gammaX⁻¹ = P.gammaXInv`. -/
@[simp] theorem gammaX_inv (P : PowerNetworkOCP M J K nx nu) : P.gammaX⁻¹ = P.gammaXInv :=
  Matrix.inv_eq_right_inv P.gammaX_mul_gammaXInv

/-- Left-inverse identity `P.gammaXInv * P.gammaX = 1`. -/
theorem gammaXInv_mul_gammaX (P : PowerNetworkOCP M J K nx nu) : P.gammaXInv * P.gammaX = 1 := by
  rw [← P.gammaX_inv]; exact P.gammaX.nonsing_inv_mul P.isUnit_det_gammaX

/-- Strict block lower-triangularity of `P.gammaX⁻¹ * P.gammaU` in the time index: every block
`(k, k')` with `k ≤ k'` vanishes. -/
theorem gammaX_inv_mul_gammaU_eq_zero_of_le (P : PowerNetworkOCP M J K nx nu)
    {k k' : Fin K} (hle : k ≤ k') (i : StateIdx nx) (i' : InputIdx nu) :
    (P.gammaX⁻¹ * P.gammaU) (k, i) (k', i') = 0 := by
  rw [P.gammaX_inv, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨q, j⟩ _ ↦ ?_
  by_cases hqk : q ≤ k
  · have hsub : ¬ (k'.val + 1 = q.val) := by have : q.val ≤ k'.val := le_trans hqk hle; omega
    simp [hqk, hsub]
  · simp [hqk]

/-- Stage-`k` block-diagonal converter state Jacobian `\partial h / \partial x_k` along `w`. -/
noncomputable def convStateJac (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (k : Fin K) : Matrix (Fin M) (StateIdx nx) ℝ :=
  Matrix.of fun m idx ↦ if m = idx.1 then
    P.statePartial idx.1 (subsysState (w.x k.castSucc) idx.1) (subsysInput (w.u k) idx.1)
      (w.y k idx.1) idx.2 else 0

theorem convStateJac_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (k : Fin K) : P.convStateJac w k = Matrix.of fun m idx ↦ if m = idx.1 then
      P.statePartial idx.1 (subsysState (w.x k.castSucc) idx.1) (subsysInput (w.u k) idx.1)
        (w.y k idx.1) idx.2 else 0 := rfl

@[simp, grind =] theorem convStateJac_apply (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) (k : Fin K) (m : Fin M) (idx : StateIdx nx) :
    P.convStateJac w k m idx = if m = idx.1 then
      P.statePartial idx.1 (subsysState (w.x k.castSucc) idx.1) (subsysInput (w.u k) idx.1)
        (w.y k idx.1) idx.2 else 0 := rfl

/-- Stage-`k` block-diagonal converter input Jacobian `\partial h / \partial u_k` along `w`. -/
noncomputable def convInputJac (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (k : Fin K) : Matrix (Fin M) (InputIdx nu) ℝ :=
  Matrix.of fun m idx ↦ if m = idx.1 then
    P.inputPartial idx.1 (subsysState (w.x k.castSucc) idx.1) (subsysInput (w.u k) idx.1)
      (w.y k idx.1) idx.2 else 0

theorem convInputJac_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (k : Fin K) : P.convInputJac w k = Matrix.of fun m idx ↦ if m = idx.1 then
      P.inputPartial idx.1 (subsysState (w.x k.castSucc) idx.1) (subsysInput (w.u k) idx.1)
        (w.y k idx.1) idx.2 else 0 := rfl

@[simp, grind =] theorem convInputJac_apply (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) (k : Fin K) (m : Fin M) (idx : InputIdx nu) :
    P.convInputJac w k m idx = if m = idx.1 then
      P.inputPartial idx.1 (subsysState (w.x k.castSucc) idx.1) (subsysInput (w.u k) idx.1)
        (w.y k idx.1) idx.2 else 0 := rfl

/-- Stage-`k` diagonal converter output Jacobian `\partial h / \partial y_k` along `w`. -/
noncomputable def convOutputJac (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (k : Fin K) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun m ↦
    P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m)

theorem convOutputJac_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (k : Fin K) : P.convOutputJac w k = Matrix.diagonal fun m ↦
      P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m) := rfl

@[simp, grind =] theorem convOutputJac_apply (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) (k : Fin K) (m m' : Fin M) :
    P.convOutputJac w k m m' = if m = m' then
      P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m)
      else 0 := Matrix.diagonal_apply _ m m'

/-- Stage-`k` diagonal inverse converter output Jacobian `(\partial h / \partial y_k)^{-1}`. -/
noncomputable def convOutputInvJac (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (k : Fin K) : Matrix (Fin M) (Fin M) ℝ :=
  Matrix.diagonal fun m ↦
    (P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m))⁻¹

theorem convOutputInvJac_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    (k : Fin K) : P.convOutputInvJac w k = Matrix.diagonal fun m ↦
      (P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m))⁻¹ :=
  rfl

@[simp, grind =] theorem convOutputInvJac_apply (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) (k : Fin K) (m m' : Fin M) :
    P.convOutputInvJac w k m m' = if m = m' then
      (P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m))⁻¹
      else 0 := Matrix.diagonal_apply _ m m'

private theorem convOutputInvJac_mul_convStateJac (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) (k : Fin K) :
    P.convOutputInvJac w k * P.convStateJac w k =
      -P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k) := by
  ext m idx; rw [convOutputInvJac_def, Matrix.diagonal_mul]
  by_cases hm : m = idx.1 <;> [subst hm; skip] <;> simp [*]

private theorem convOutputInvJac_mul_convInputJac (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) (k : Fin K) :
    P.convOutputInvJac w k * P.convInputJac w k =
      -P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k) := by
  ext m idx; rw [convOutputInvJac_def, Matrix.diagonal_mul]
  by_cases hm : m = idx.1 <;> [subst hm; skip] <;> simp [*]

private theorem convOutputInvJac_mul_convOutputJac (P : PowerNetworkOCP M J K nx nu)
    {w : Trajectory M J K nx nu} (hdec : P.ReqStrictDecOutput) (hbox : P.IsBoxFeasible w)
    (k : Fin K) : P.convOutputInvJac w k * P.convOutputJac w k = 1 := by
  rw [convOutputInvJac_def, convOutputJac_def, Matrix.diagonal_mul_diagonal]
  have h1 : (fun m : Fin M ↦
      (P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m))⁻¹ *
        P.outputPartial m (subsysState (w.x k.castSucc) m) (subsysInput (w.u k) m) (w.y k m)) =
      fun _ ↦ 1 := funext fun m ↦ inv_mul_cancel₀ (by
    rw [outputPartial_apply]
    exact ne_of_lt ((hdec k m _ _ (w.y k m) (P.mem_subsysBox_of_isBoxFeasible hbox k m)).2))
  rw [h1, Matrix.diagonal_one]

/-- Horizon Schur-complement matrix `\Psi(w)` coupling stage inputs to network node balances after
eliminating converter outputs and stage buffer states. -/
noncomputable def schurMatrix (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    Matrix (Fin K × Fin J) (Fin K × InputIdx nu) ℝ :=
  stageDiag (fun k ↦ P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)) -
    stageDiag (fun k ↦ P.E + P.G * P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k)) *
      (P.gammaX⁻¹ * P.gammaU)

theorem schurMatrix_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.schurMatrix w =
      stageDiag (fun k ↦ P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)) -
        stageDiag (fun k ↦ P.E + P.G * P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k)) *
          (P.gammaX⁻¹ * P.gammaU) := rfl

@[simp, grind =] theorem schurMatrix_apply (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) (p : Fin K × Fin J) (q : Fin K × InputIdx nu) :
    P.schurMatrix w p q =
      stageDiag (fun k ↦ P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)) p q -
        (stageDiag (fun k ↦ P.E + P.G * P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k)) *
          (P.gammaX⁻¹ * P.gammaU)) p q := rfl

private theorem stageDiag_mul_gammaX_inv_mul_gammaU_eq_zero_of_le {α : Type*}
    (P : PowerNetworkOCP M J K nx nu) (D : Fin K → Matrix α (StateIdx nx) ℝ)
    {k k' : Fin K} (hle : k ≤ k') (a : α) (idx : InputIdx nu) :
    (stageDiag D * (P.gammaX⁻¹ * P.gammaU)) (k, a) (k', idx) = 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hkq : k = q
  · subst hkq
    rw [stageDiag_apply, ite_eq_left rfl, P.gammaX_inv_mul_gammaU_eq_zero_of_le hle i idx,
      mul_zero]
  · simp [hkq]

/-- Block lower-triangularity of `P.schurMatrix w`: every block `(k, k')` with `k < k'` vanishes. -/
theorem schurMatrix_eq_zero_of_lt (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu)
    {k k' : Fin K} (hlt : k < k') (j : Fin J) (idx : InputIdx nu) :
    P.schurMatrix w (k, j) (k', idx) = 0 := by
  rw [schurMatrix_apply,
    stageDiag_mul_gammaX_inv_mul_gammaU_eq_zero_of_le P _ (le_of_lt hlt) j idx]
  simp [ne_of_lt hlt]

/-- Stage-`k` diagonal block of `P.schurMatrix w` equals
`P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)`. -/
theorem schurMatrix_diag_apply (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) (k : Fin K) (j : Fin J) (idx : InputIdx nu) :
    P.schurMatrix w (k, j) (k, idx) =
      (P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)) j idx := by
  rw [schurMatrix_apply, stageDiag_mul_gammaX_inv_mul_gammaU_eq_zero_of_le P _ le_rfl j idx]
  simp

/-- Under `P.ReqFullRowRank`, the rows of `P.schurMatrix w` are linearly independent along every
relaxed-feasible trajectory `w`. -/
theorem linearIndependent_row_schurMatrix (P : PowerNetworkOCP M J K nx nu)
    (hrank : P.ReqFullRowRank) {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet) :
    LinearIndependent ℝ (P.schurMatrix w).row := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hcol : ∀ (k' : Fin K) (idx : InputIdx nu),
      ∑ k : Fin K, ∑ j : Fin J, c (k, j) * P.schurMatrix w (k, j) (k', idx) = 0 := fun k' idx ↦ by
    simpa [Finset.sum_apply, Fintype.sum_prod_type, Matrix.row_apply] using
      congr_fun hc (k', idx)
  suffices hstep : ∀ n : ℕ, ∀ k' : Fin K, K - k'.val = n → ∀ j : Fin J, c (k', j) = 0 by
    rintro ⟨k', j⟩; exact hstep (K - k'.val) k' rfl j
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro k' hkn j₀
    let D := P.F + P.G * P.implicitInputJac (w.x k'.castSucc) (w.u k') (w.y k')
    have hdiag_zero : ∀ idx : InputIdx nu, ∑ j : Fin J, c (k', j) * D j idx = 0 := fun idx ↦ by
      have h1 := hcol k' idx
      rw [Finset.sum_eq_single k' (fun k _ hk_ne ↦ Finset.sum_eq_zero fun j _ ↦ by
        rcases lt_or_gt_of_ne hk_ne with hlt | hgt
        · rw [P.schurMatrix_eq_zero_of_lt w hlt j idx, mul_zero]
        · have hlt_n : K - k.val < n := by have : k'.val < k.val := hgt; have := k.isLt; omega
          rw [ih (K - k.val) hlt_n k rfl j, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ k') h)] at h1
      rwa [Finset.sum_congr rfl fun j _ ↦ by rw [P.schurMatrix_diag_apply w k']] at h1
    have hrankD : D.rank = Fintype.card (Fin J) := by
      rw [Fintype.card_fin]; exact hrank w hw k'
    obtain ⟨du, hdu⟩ :=
      (Matrix.mulVec_surjective_iff_rank_eq_card (M := D)).2 hrankD (Pi.single j₀ 1)
    have hvec : Matrix.vecMul (fun j ↦ c (k', j)) D = 0 := funext hdiag_zero
    have hdot : dotProduct (fun j ↦ c (k', j)) (D *ᵥ du) = 0 := by
      rw [Matrix.dotProduct_mulVec, hvec, zero_dotProduct]
    rw [hdu] at hdot; simpa [dotProduct, Pi.single_apply] using hdot

/-- Under `P.ReqFullRowRank`, `P.schurMatrix w` has full row rank `K * J` along every
relaxed-feasible trajectory `w`. -/
theorem rank_schurMatrix (P : PowerNetworkOCP M J K nx nu) (hrank : P.ReqFullRowRank)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet) :
    (P.schurMatrix w).rank = K * J := by
  simpa using (P.linearIndependent_row_schurMatrix hrank hw).rank_matrix

/-- Full stacked core Jacobian `\Xi(w)` of the converter, stage-state dynamics, and network
constraints with respect to `(x_0, ..., x_{K-1}, u, y)`. -/
noncomputable def stackedJacobian (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : Matrix (CoreRowIdx M J K nx) (CoreColIdx M K nx nu) ℝ :=
  blockMatrix3
    (stageDiag (P.convStateJac w)) (stageDiag (P.convInputJac w)) (stageDiag (P.convOutputJac w))
    P.gammaX P.gammaU 0
    (stageDiag fun _ ↦ P.E) (stageDiag fun _ ↦ P.F) (stageDiag fun _ ↦ P.G)

theorem stackedJacobian_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.stackedJacobian w = blockMatrix3
      (stageDiag (P.convStateJac w)) (stageDiag (P.convInputJac w)) (stageDiag (P.convOutputJac w))
      P.gammaX P.gammaU 0
      (stageDiag fun _ ↦ P.E) (stageDiag fun _ ↦ P.F) (stageDiag fun _ ↦ P.G) := rfl

/-- Invertible block premultiplication matrix reducing `P.stackedJacobian w` to block-triangular
Schur form. -/
noncomputable def premultMatrix (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : Matrix (CoreRowIdx M J K nx) (CoreRowIdx M J K nx) ℝ :=
  blockMatrix3
    (stageDiag (P.convOutputInvJac w)) 0 0
    0 P.gammaX⁻¹ 0
    (stageDiag fun k ↦ -(P.G * P.convOutputInvJac w k))
      (-stageDiag (fun k ↦ P.E + P.G * P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k)) *
        P.gammaX⁻¹)
      1

theorem premultMatrix_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.premultMatrix w = blockMatrix3
      (stageDiag (P.convOutputInvJac w)) 0 0
      0 P.gammaX⁻¹ 0
      (stageDiag fun k ↦ -(P.G * P.convOutputInvJac w k))
        (-stageDiag (fun k ↦ P.E + P.G * P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k)) *
          P.gammaX⁻¹)
        1 := rfl

/-- Block-reduced core Jacobian obtained after premultiplying `P.stackedJacobian w` by
`P.premultMatrix w`. -/
noncomputable def reducedJacobian (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) : Matrix (CoreRowIdx M J K nx) (CoreColIdx M K nx nu) ℝ :=
  blockMatrix3
    (stageDiag fun k ↦ -P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k))
      (stageDiag fun k ↦ -P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)) 1
    1 (P.gammaX⁻¹ * P.gammaU) 0
    0 (P.schurMatrix w) 0

theorem reducedJacobian_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.reducedJacobian w = blockMatrix3
      (stageDiag fun k ↦ -P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k))
        (stageDiag fun k ↦ -P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)) 1
      1 (P.gammaX⁻¹ * P.gammaU) 0
      0 (P.schurMatrix w) 0 := rfl

/-- Under `P.ReqStrictDecOutput` and box feasibility of `w`, `P.premultMatrix w` is a unit. -/
theorem isUnit_premultMatrix (P : PowerNetworkOCP M J K nx nu) (hdec : P.ReqStrictDecOutput)
    {w : Trajectory M J K nx nu} (hbox : P.IsBoxFeasible w) :
    IsUnit (P.premultMatrix w) := by
  let invM : Matrix (CoreRowIdx M J K nx) (CoreRowIdx M J K nx) ℝ :=
    blockMatrix3
      (stageDiag (P.convOutputJac w)) 0 0
      0 P.gammaX 0
      (stageDiag fun _ ↦ P.G)
        (stageDiag fun k ↦ P.E + P.G * P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k)) 1
  have hmul : P.premultMatrix w * invM = 1 := by
    rw [premultMatrix_def, blockMatrix3_mul]
    have h11 : stageDiag (P.convOutputInvJac w) * stageDiag (P.convOutputJac w) = 1 := by
      rw [stageDiag_mul, funext (P.convOutputInvJac_mul_convOutputJac hdec hbox), stageDiag_one]
    have h22 : P.gammaX⁻¹ * P.gammaX = 1 := P.gammaX.nonsing_inv_mul P.isUnit_det_gammaX
    have h31 : stageDiag (fun k ↦ -(P.G * P.convOutputInvJac w k)) *
        stageDiag (P.convOutputJac w) + stageDiag (fun _ ↦ P.G) = 0 := by
      rw [stageDiag_mul, ← stageDiag_add]
      have heq : (fun k ↦ -(P.G * P.convOutputInvJac w k) * P.convOutputJac w k + P.G) =
          fun _ ↦ 0 := funext fun k ↦ by
        rw [Matrix.neg_mul, Matrix.mul_assoc, P.convOutputInvJac_mul_convOutputJac hdec hbox k,
          Matrix.mul_one, neg_add_cancel]
      rw [heq]; ext ⟨_, _⟩ ⟨_, _⟩; simp
    have h32 : (-stageDiag (fun k ↦
          P.E + P.G * P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k)) * P.gammaX⁻¹) *
        P.gammaX +
        stageDiag (fun k ↦ P.E + P.G * P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k)) =
        0 := by rw [Matrix.mul_assoc, h22, Matrix.mul_one, neg_add_cancel]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add, Matrix.one_mul, h11, h22, h31,
      h32, blockMatrix3_one]
  exact (Matrix.isUnit_iff_isUnit_det _).2
    (IsUnit.of_mul_eq_one invM.det (by rw [← Matrix.det_mul, hmul, Matrix.det_one]))

/-- Explicit block premultiplication identity reducing `P.stackedJacobian w` to
`P.reducedJacobian w` whenever `P.ReqStrictDecOutput` and `P.IsBoxFeasible w` hold. -/
theorem premultMatrix_mul_stackedJacobian (P : PowerNetworkOCP M J K nx nu)
    (hdec : P.ReqStrictDecOutput) {w : Trajectory M J K nx nu} (hbox : P.IsBoxFeasible w) :
    P.premultMatrix w * P.stackedJacobian w = P.reducedJacobian w := by
  rw [premultMatrix_def, stackedJacobian_def, reducedJacobian_def, blockMatrix3_mul]
  have h11 : stageDiag (P.convOutputInvJac w) * stageDiag (P.convStateJac w) =
      stageDiag fun k ↦ -P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k) := by
    rw [stageDiag_mul]; congr 1; ext k; rw [P.convOutputInvJac_mul_convStateJac w k]
  have h12 : stageDiag (P.convOutputInvJac w) * stageDiag (P.convInputJac w) =
      stageDiag fun k ↦ -P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k) := by
    rw [stageDiag_mul]; congr 1; ext k; rw [P.convOutputInvJac_mul_convInputJac w k]
  have h13 : stageDiag (P.convOutputInvJac w) * stageDiag (P.convOutputJac w) = 1 := by
    rw [stageDiag_mul, funext (P.convOutputInvJac_mul_convOutputJac hdec hbox), stageDiag_one]
  have h21 : P.gammaX⁻¹ * P.gammaX = 1 := P.gammaX.nonsing_inv_mul P.isUnit_det_gammaX
  have h31 : stageDiag (fun k ↦ -(P.G * P.convOutputInvJac w k)) * stageDiag (P.convStateJac w) +
      (-stageDiag (fun k ↦ P.E + P.G * P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k)) *
        P.gammaX⁻¹) * P.gammaX + stageDiag (fun _ ↦ P.E) = 0 := by
    rw [Matrix.mul_assoc, h21, Matrix.mul_one, stageDiag_mul]
    have hgs : (fun k ↦ -(P.G * P.convOutputInvJac w k) * P.convStateJac w k) =
        fun k ↦ P.G * P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k) := funext fun k ↦ by
      rw [Matrix.neg_mul, Matrix.mul_assoc, P.convOutputInvJac_mul_convStateJac w k,
        Matrix.mul_neg, neg_neg]
    rw [hgs, stageDiag_add]; abel
  have h32 : stageDiag (fun k ↦ -(P.G * P.convOutputInvJac w k)) * stageDiag (P.convInputJac w) +
      (-stageDiag (fun k ↦ P.E + P.G * P.implicitStateJac (w.x k.castSucc) (w.u k) (w.y k)) *
        P.gammaX⁻¹) * P.gammaU + stageDiag (fun _ ↦ P.F) = P.schurMatrix w := by
    rw [stageDiag_mul, schurMatrix_def]
    have hgi : (fun k ↦ -(P.G * P.convOutputInvJac w k) * P.convInputJac w k) =
        fun k ↦ P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k) := funext fun k ↦ by
      rw [Matrix.neg_mul, Matrix.mul_assoc, P.convOutputInvJac_mul_convInputJac w k,
        Matrix.mul_neg, neg_neg]
    have hPF : stageDiag (fun k ↦ P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)) +
        stageDiag (fun _ ↦ P.F) =
        stageDiag (fun k ↦ P.F + P.G * P.implicitInputJac (w.x k.castSucc) (w.u k) (w.y k)) := by
      rw [← stageDiag_add]; congr 1; ext k; simp [add_comm]
    rw [hgi, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_assoc,
      add_right_comm _ _ (stageDiag (fun _ : Fin K ↦ P.F)), hPF, sub_eq_add_neg]
  have h33 : stageDiag (fun k ↦ -(P.G * P.convOutputInvJac w k)) * stageDiag (P.convOutputJac w) +
      stageDiag (fun _ ↦ P.G) = 0 := by
    rw [stageDiag_mul, ← stageDiag_add]
    have heq : (fun k ↦ -(P.G * P.convOutputInvJac w k) * P.convOutputJac w k + P.G) =
        fun _ ↦ 0 := funext fun k ↦ by
      rw [Matrix.neg_mul, Matrix.mul_assoc, P.convOutputInvJac_mul_convOutputJac hdec hbox k,
        Matrix.mul_one, neg_add_cancel]
    rw [heq]; ext ⟨_, _⟩ ⟨_, _⟩; simp
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.one_mul, add_zero, zero_add]
  rw [h11, h12, h13, h21, h31, h32, h33]

/-- Under `P.ReqStrictDecOutput` and `P.ReqFullRowRank`, the rows of `P.stackedJacobian w` are
linearly independent along every relaxed-feasible trajectory `w`. -/
theorem linearIndependent_row_stackedJacobian (P : PowerNetworkOCP M J K nx nu)
    (hdec : P.ReqStrictDecOutput) (hrank : P.ReqFullRowRank)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet) :
    LinearIndependent ℝ (P.stackedJacobian w).row := by
  have hred : LinearIndependent ℝ (P.reducedJacobian w).row := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    have hvec : ∀ col : CoreColIdx M K nx nu,
        ∑ r : CoreRowIdx M J K nx, c r * P.reducedJacobian w r col = 0 := fun col ↦ by
      simpa [Finset.sum_apply, Matrix.row_apply] using congr_fun hc col
    have hc1 : ∀ p : Fin K × Fin M, c (Sum.inl p) = 0 := fun p ↦ by
      have h := hvec (Sum.inr (Sum.inr p))
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, reducedJacobian_def] at h
      simpa [Matrix.one_apply] using h
    have hc2 : ∀ p : Fin K × StateIdx nx, c (Sum.inr (Sum.inl p)) = 0 := fun p ↦ by
      have h := hvec (Sum.inl p)
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, reducedJacobian_def] at h
      simpa [hc1, Matrix.one_apply] using h
    have hc3_sum : ∑ p : Fin K × Fin J, c (Sum.inr (Sum.inr p)) • (P.schurMatrix w).row p = 0 := by
      ext col; have h := hvec (Sum.inr (Sum.inl col))
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, reducedJacobian_def] at h
      simpa [hc1, hc2, Finset.sum_apply, Matrix.row_apply] using h
    have hc3 := Fintype.linearIndependent_iff.1
      (P.linearIndependent_row_schurMatrix hrank hw) (fun p ↦ c (Sum.inr (Sum.inr p))) hc3_sum
    rintro (p | p | p) <;> [exact hc1 p; exact hc2 p; exact hc3 p]
  obtain ⟨u, hu⟩ := P.isUnit_premultMatrix hdec hw.1.2.1
  rw [Fintype.linearIndependent_iff]; intro d hd
  have hd_vec : Matrix.vecMul d (P.stackedJacobian w) = 0 := funext fun col ↦ by
    simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row_apply] using congr_fun hd col
  let c : CoreRowIdx M J K nx → ℝ := Matrix.vecMul d (↑u⁻¹ : Matrix _ _ ℝ)
  have hc_red : Matrix.vecMul c (P.reducedJacobian w) = 0 := by
    dsimp [c]; rw [← P.premultMatrix_mul_stackedJacobian hdec hw.1.2.1, ← hu, Matrix.vecMul_vecMul,
      ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul, hd_vec]
  have hc0 : c = 0 := funext (Fintype.linearIndependent_iff.1 hred c (by
    ext col; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row_apply] using
      congr_fun hc_red col))
  have hd_eq : d = Matrix.vecMul c (u : Matrix _ _ ℝ) := by simp [c, Matrix.vecMul_vecMul]
  rw [hd_eq, hc0, Matrix.zero_vecMul]; intro; rfl

/-- Full row rank of `P.stackedJacobian w` along every relaxed-feasible trajectory `w` under
`P.ReqStrictDecOutput` and `P.ReqFullRowRank`. -/
theorem rank_stackedJacobian (P : PowerNetworkOCP M J K nx nu)
    (hdec : P.ReqStrictDecOutput) (hrank : P.ReqFullRowRank)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet) :
    (P.stackedJacobian w).rank = Fintype.card (CoreRowIdx M J K nx) :=
  (P.linearIndependent_row_stackedJacobian hdec hrank hw).rank_matrix

end StackedMatrices

/-! ### 2. Repaired LICQ Theorem under Strict State and Input Box Interiority -/

section StrictBoxLICQ
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

/-- Strict interiority of a trajectory `w` with respect to all state and input box bounds over the
horizon. -/
def IsStrictBoxInterior (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) : Prop :=
  (∀ (k : Fin (K + 1)) (i : StateIdx nx), P.xLower k i < w.x k i ∧ w.x k i < P.xUpper k i) ∧
    (∀ (k : Fin K) (i : InputIdx nu), P.uLower k i < w.u k i ∧ w.u k i < P.uUpper k i)

theorem isStrictBoxInterior_def (P : PowerNetworkOCP M J K nx nu) (w : Trajectory M J K nx nu) :
    P.IsStrictBoxInterior w =
      ((∀ (k : Fin (K + 1)) (i : StateIdx nx), P.xLower k i < w.x k i ∧ w.x k i < P.xUpper k i) ∧
        (∀ (k : Fin K) (i : InputIdx nu), P.uLower k i < w.u k i ∧ w.u k i < P.uUpper k i)) := rfl

@[simp, grind =] theorem isStrictBoxInterior_iff (P : PowerNetworkOCP M J K nx nu)
    (w : Trajectory M J K nx nu) :
    P.IsStrictBoxInterior w ↔
      (∀ (k : Fin (K + 1)) (i : StateIdx nx), P.xLower k i < w.x k i ∧ w.x k i < P.xUpper k i) ∧
        (∀ (k : Fin K) (i : InputIdx nu), P.uLower k i < w.u k i ∧ w.u k i < P.uUpper k i) :=
  Iff.rfl

/-- Strict box interiority implies weak box feasibility `P.IsBoxFeasible w`. -/
theorem IsStrictBoxInterior.isBoxFeasible {P : PowerNetworkOCP M J K nx nu}
    {w : Trajectory M J K nx nu} (h : P.IsStrictBoxInterior w) : P.IsBoxFeasible w :=
  ⟨fun k i ↦ ⟨(h.1 k i).1.le, (h.1 k i).2.le⟩, fun k i ↦ ⟨(h.2 k i).1.le, (h.2 k i).2.le⟩⟩

private lemma strictBox_elim_boxIneq {M J K : ℕ} {nx nu : Fin M → ℕ}
    (P : PowerNetworkOCP M J K nx nu) {w : Trajectory M J K nx nu}
    (hbox : P.IsStrictBoxInterior w) {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hact : ∀ i ∉ P.toRelaxedNLP.activeSet (Trajectory.equivEuclidean w), lamIneq i = 0) :
    (∀ p : Fin (K + 1) × StateIdx nx, lamIneq (Sum.inr (Sum.inl p)) = 0) ∧
      (∀ p : Fin (K + 1) × StateIdx nx, lamIneq (Sum.inr (Sum.inr (Sum.inl p))) = 0) ∧
      (∀ p : Fin K × InputIdx nu, lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) = 0) ∧
      (∀ p : Fin K × InputIdx nu,
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) = 0) := by
  refine ⟨fun ⟨k, i⟩ ↦ hact _ ?_, fun ⟨k, i⟩ ↦ hact _ ?_, fun ⟨k, i⟩ ↦ hact _ ?_,
      fun ⟨k, i⟩ ↦ hact _ ?_⟩ <;>
    rw [Optimization.NonlinearProgram.mem_activeSet_iff]
  · simp only [P.toRelaxedNLP_ineqCon_xLower, Trajectory.equivEuclidean_apply_x]
    linarith [(hbox.1 k i).1]
  · simp only [P.toRelaxedNLP_ineqCon_xUpper, Trajectory.equivEuclidean_apply_x]
    linarith [(hbox.1 k i).2]
  · simp only [P.toRelaxedNLP_ineqCon_uLower, Trajectory.equivEuclidean_apply_u]
    linarith [(hbox.2 k i).1]
  · simp only [P.toRelaxedNLP_ineqCon_uUpper, Trajectory.equivEuclidean_apply_u]
    linarith [(hbox.2 k i).2]

private lemma strictBox_stationarity_eval {M J K : ℕ} {nx nu : Fin M → ℕ}
    (P : PowerNetworkOCP M J K nx nu) {w : Trajectory M J K nx nu}
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hxL : ∀ p, lamIneq (Sum.inr (Sum.inl p)) = 0)
    (hxU : ∀ p, lamIneq (Sum.inr (Sum.inr (Sum.inl p))) = 0)
    (huL : ∀ p, lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) = 0)
    (huU : ∀ p, lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) = 0)
    (hsum :
      (∑ i : P.RelaxedEqIdx,
          μEq i • fderiv ℝ (P.toRelaxedNLP.eqCon i) (Trajectory.equivEuclidean w)) +
        ∑ j : P.RelaxedIneqIdx,
          lamIneq j • fderiv ℝ (P.toRelaxedNLP.ineqCon j) (Trajectory.equivEuclidean w) = 0)
    (dw : Trajectory M J K nx nu) :
    (∑ i : StateIdx nx, μEq (Sum.inl i) * dw.x 0 i) +
      (∑ p : Fin K × StateIdx nx, μEq (Sum.inr (Sum.inl p)) *
        (dw.x p.1.succ p.2 - (P.A *ᵥ dw.x p.1.castSucc + P.B *ᵥ dw.u p.1) p.2)) +
      (∑ p : Fin K × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) *
        (P.E *ᵥ dw.x p.1.castSucc + P.F *ᵥ dw.u p.1 + P.G *ᵥ dw.y p.1 + dw.s p.1) p.2) +
      (∑ p : Fin K × {j : Fin J // P.isDissipative j = false},
        μEq (Sum.inr (Sum.inr (Sum.inr p))) * dw.s p.1 p.2.1) +
      (∑ p : Fin K × Fin M, lamIneq (Sum.inl p) *
        fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p)) (Trajectory.equivEuclidean w)
          (Trajectory.equivEuclidean dw)) +
      (∑ p : Fin K × {j : Fin J // P.isDissipative j = true},
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) * dw.s p.1 p.2.1) = 0 := by
  have h0 := congr_arg (fun L ↦ L (Trajectory.equivEuclidean dw)) hsum
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
    zero_apply] at h0
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
    Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type] at h0
  simp only [P.fderiv_toRelaxedNLP_eqCon_init_apply, P.fderiv_toRelaxedNLP_eqCon_dyn_apply,
    P.fderiv_toRelaxedNLP_eqCon_net_apply, P.fderiv_toRelaxedNLP_eqCon_slack_apply,
    P.fderiv_toRelaxedNLP_ineqCon_slack_apply, hxL, hxU, huL, huU, zero_mul,
    Finset.sum_const_zero, zero_add] at h0
  linarith

private lemma strictBox_muEq_last_eq_zero {M J K' : ℕ} {nx nu : Fin M → ℕ}
    (P : PowerNetworkOCP M J (K' + 1) nx nu) (hdec : P.ReqStrictDecOutput)
    {w : Trajectory M J (K' + 1) nx nu} (hw : w ∈ P.relaxedFeasibleSet)
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (heval : ∀ dw : Trajectory M J (K' + 1) nx nu,
      (∑ i : StateIdx nx, μEq (Sum.inl i) * dw.x 0 i) +
      (∑ p : Fin (K' + 1) × StateIdx nx, μEq (Sum.inr (Sum.inl p)) *
        (dw.x p.1.succ p.2 - (P.A *ᵥ dw.x p.1.castSucc + P.B *ᵥ dw.u p.1) p.2)) +
      (∑ p : Fin (K' + 1) × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) *
        (P.E *ᵥ dw.x p.1.castSucc + P.F *ᵥ dw.u p.1 + P.G *ᵥ dw.y p.1 + dw.s p.1) p.2) +
      (∑ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = false},
        μEq (Sum.inr (Sum.inr (Sum.inr p))) * dw.s p.1 p.2.1) +
      (∑ p : Fin (K' + 1) × Fin M, lamIneq (Sum.inl p) *
        fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p)) (Trajectory.equivEuclidean w)
          (Trajectory.equivEuclidean dw)) +
      (∑ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = true},
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) * dw.s p.1 p.2.1) = 0)
    (i₀ : StateIdx nx) :
    μEq (Sum.inr (Sum.inl (Fin.last K', i₀))) = 0 := by
  let dw : Trajectory M J (K' + 1) nx nu :=
    ⟨fun k i ↦ if k = Fin.last (K' + 1) ∧ i = i₀ then 1 else 0, 0, 0, 0⟩
  have h0_x : dw.x 0 = 0 := by
    ext i; change (if (0 : Fin (K' + 2)) = Fin.last (K' + 1) ∧ i = i₀ then (1 : ℝ) else 0) = 0
    have hne : (0 : Fin (K' + 2)) ≠ Fin.last (K' + 1) := by
      intro he; have := congr_arg Fin.val he; simp at this
    simp [hne]
  have hcast_x : ∀ k : Fin (K' + 1), dw.x k.castSucc = 0 := fun k ↦ by
    ext i; change (if k.castSucc = Fin.last (K' + 1) ∧ i = i₀ then (1 : ℝ) else 0) = 0
    simp [ne_of_lt (Fin.castSucc_lt_last k)]
  have hconv_dw : ∀ p : Fin (K' + 1) × Fin M,
      fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p)) (Trajectory.equivEuclidean w)
        (Trajectory.equivEuclidean dw) = 0 := by
    rintro ⟨k, m⟩
    have hd := (hdec k m _ _ (w.y k m) (P.mem_subsysBox_of_isBoxFeasible hw.1.2.1 k m)).1
    rw [P.fderiv_toRelaxedNLP_ineqCon_conv_apply k m w dw hd, hcast_x k]; simp [dw]
  have h := heval dw
  have hdu : dw.u = 0 := rfl
  have hdy : dw.y = 0 := rfl
  have hds : dw.s = 0 := rfl
  simp only [h0_x, hcast_x, hdu, hdy, hds, hconv_dw, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, zero_add, add_zero, Matrix.mulVec_zero, sub_zero] at h
  have hsucc : ∑ p : Fin (K' + 1) × StateIdx nx,
      μEq (Sum.inr (Sum.inl p)) * dw.x p.1.succ p.2 =
      μEq (Sum.inr (Sum.inl (Fin.last K', i₀))) := by
    rw [Fintype.sum_prod_type,
      Finset.sum_eq_single (Fin.last K') (fun k _ hk ↦ Finset.sum_eq_zero fun i _ ↦ by
        have hne : k.succ ≠ Fin.last (K' + 1) := fun hs ↦
          hk (Fin.ext (by have := congr_arg Fin.val hs; simpa using this))
        simp [dw, hne]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    have hlast : (Fin.last K').succ = Fin.last (K' + 1) := by ext; simp
    simp [dw, hlast]
  simpa [hsucc] using h

private lemma strictBox_dyn_part {M J K' : ℕ} {nx nu : Fin M → ℕ}
    (P : PowerNetworkOCP M J (K' + 1) nx nu) {μEq : P.RelaxedEqIdx → ℝ}
    (hμ_last : ∀ i₀ : StateIdx nx, μEq (Sum.inr (Sum.inl (Fin.last K', i₀))) = 0)
    (dx : Fin (K' + 1) → StateIdx nx → ℝ) (du : Fin (K' + 1) → InputIdx nu → ℝ)
    (dw : Trajectory M J (K' + 1) nx nu)
    (hdw0 : dw.x 0 = dx 0) (hdw_cast : ∀ k : Fin (K' + 1), dw.x k.castSucc = dx k)
    (hdw_succ : ∀ k : Fin K', dw.x k.castSucc.succ = dx k.succ)
    (hdu : dw.u = du) :
    let cDyn : Fin (K' + 1) × StateIdx nx → ℝ := fun (q, i) ↦
      Fin.cases (fun i' ↦ μEq (Sum.inl i'))
        (fun k i' ↦ μEq (Sum.inr (Sum.inl (k.castSucc, i')))) q i
    (∑ i : StateIdx nx, μEq (Sum.inl i) * dw.x 0 i) +
      (∑ p : Fin (K' + 1) × StateIdx nx, μEq (Sum.inr (Sum.inl p)) *
        (dw.x p.1.succ p.2 - (P.A *ᵥ dw.x p.1.castSucc + P.B *ᵥ dw.u p.1) p.2)) =
      ∑ p : Fin (K' + 1) × StateIdx nx, cDyn p *
        ((P.gammaX *ᵥ fun q ↦ dx q.1 q.2) p + (P.gammaU *ᵥ fun q ↦ du q.1 q.2) p) := by
  intro cDyn
  rw [Fintype.sum_prod_type, Fin.sum_univ_castSucc]
  have hlast_zero : ∑ x : StateIdx nx, μEq (Sum.inr (Sum.inl (Fin.last K', x))) *
      (dw.x (Fin.last K').succ x -
        (P.A *ᵥ dw.x (Fin.last K').castSucc + P.B *ᵥ dw.u (Fin.last K')) x) = 0 := by
    simp [hμ_last]
  rw [hlast_zero, add_zero, Fintype.sum_prod_type, Fin.sum_univ_succ]
  congr 1
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hg0x : (P.gammaX *ᵥ fun q ↦ dx q.1 q.2) (0, i) = dx 0 i := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single 0 (fun k' _ hk' ↦ Finset.sum_eq_zero fun i' _ ↦ by
          have hne : (0 : Fin (K' + 1)) ≠ k' := Ne.symm hk'
          have hsub : ¬ (k'.val + 1 = (0 : Fin (K' + 1)).val) := by simp
          rw [gammaX_apply, ite_eq_right hne, ite_eq_right hsub, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      simp [gammaX_apply]
    have hg0u : (P.gammaU *ᵥ fun q ↦ du q.1 q.2) (0, i) = 0 := by
      simp [Matrix.mulVec, dotProduct, gammaU_apply]
    rw [hg0x, hg0u, add_zero, hdw0]; rfl
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    have hgx : (P.gammaX *ᵥ fun q ↦ dx q.1 q.2) (k.succ, i) =
        dx k.succ i - (P.A *ᵥ dx k.castSucc) i := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      have hne_ck : k.castSucc ≠ k.succ := by
        intro he; have := congr_arg Fin.val he; simp at this
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.succ),
        Finset.sum_eq_single k.castSucc (fun k' hk' hne ↦ Finset.sum_eq_zero fun i' _ ↦ by
          have hne1 : k.succ ≠ k' := Ne.symm (Finset.ne_of_mem_erase hk')
          have hsub : ¬ (k'.val + 1 = k.succ.val) := fun hs ↦
            hne (Fin.ext (by simpa using hs))
          rw [gammaX_apply, ite_eq_right hne1, ite_eq_right hsub, zero_mul])
        (fun h ↦ absurd (Finset.mem_erase.2 ⟨hne_ck, Finset.mem_univ _⟩) h)]
      have hd1 : ∑ x : StateIdx nx, P.gammaX (k.succ, i) (k.succ, x) * dx k.succ x =
          dx k.succ i := by simp [gammaX_apply]
      have hd2 : ∑ x : StateIdx nx, P.gammaX (k.succ, i) (k.castSucc, x) * dx k.castSucc x =
          -(P.A *ᵥ dx k.castSucc) i := by
        have hsucc_eq : k.castSucc.val + 1 = k.succ.val := by simp
        simp only [gammaX_apply, Ne.symm hne_ck, ↓reduceIte, hsucc_eq, neg_mul,
          Finset.sum_neg_distrib, Matrix.mulVec, dotProduct]
      rw [hd1, hd2]; simp [Matrix.mulVec, dotProduct, sub_eq_add_neg]
    have hgu : (P.gammaU *ᵥ fun q ↦ du q.1 q.2) (k.succ, i) = -(P.B *ᵥ du k.castSucc) i := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single k.castSucc (fun k' _ hne ↦ Finset.sum_eq_zero fun i' _ ↦ by
          have hsub : ¬ (k'.val + 1 = k.succ.val) := fun hs ↦
            hne (Fin.ext (by simpa using hs))
          rw [gammaU_apply, ite_eq_right hsub, zero_mul])
        (fun h ↦ absurd (Finset.mem_univ _) h)]
      have hsucc_eq : k.castSucc.val + 1 = k.succ.val := by simp
      simp only [gammaU_apply, hsucc_eq, ↓reduceIte, neg_mul, Finset.sum_neg_distrib]
    rw [hgx, hgu, hdw_succ k, hdw_cast k.castSucc, hdu]
    dsimp [cDyn]; ring

private lemma strictBox_vecMul_stackedJacobian {M J K' : ℕ} {nx nu : Fin M → ℕ}
    (P : PowerNetworkOCP M J (K' + 1) nx nu) (hdec : P.ReqStrictDecOutput)
    {w : Trajectory M J (K' + 1) nx nu} (hw : w ∈ P.relaxedFeasibleSet)
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (heval : ∀ dw : Trajectory M J (K' + 1) nx nu,
      (∑ i : StateIdx nx, μEq (Sum.inl i) * dw.x 0 i) +
      (∑ p : Fin (K' + 1) × StateIdx nx, μEq (Sum.inr (Sum.inl p)) *
        (dw.x p.1.succ p.2 - (P.A *ᵥ dw.x p.1.castSucc + P.B *ᵥ dw.u p.1) p.2)) +
      (∑ p : Fin (K' + 1) × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) *
        (P.E *ᵥ dw.x p.1.castSucc + P.F *ᵥ dw.u p.1 + P.G *ᵥ dw.y p.1 + dw.s p.1) p.2) +
      (∑ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = false},
        μEq (Sum.inr (Sum.inr (Sum.inr p))) * dw.s p.1 p.2.1) +
      (∑ p : Fin (K' + 1) × Fin M, lamIneq (Sum.inl p) *
        fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p)) (Trajectory.equivEuclidean w)
          (Trajectory.equivEuclidean dw)) +
      (∑ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = true},
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) * dw.s p.1 p.2.1) = 0)
    (hμ_last : ∀ i₀ : StateIdx nx, μEq (Sum.inr (Sum.inl (Fin.last K', i₀))) = 0) :
    Matrix.vecMul
      (Sum.elim (fun p ↦ -lamIneq (Sum.inl p))
        (Sum.elim (fun p ↦ Fin.cases (fun i' ↦ μEq (Sum.inl i'))
            (fun k i' ↦ μEq (Sum.inr (Sum.inl (k.castSucc, i')))) p.1 p.2)
          (fun p ↦ μEq (Sum.inr (Sum.inr (Sum.inl p))))))
      (P.stackedJacobian w) = 0 := by
  ext v_idx
  let v : CoreColIdx M (K' + 1) nx nu → ℝ := Pi.single v_idx 1
  let dx : Fin (K' + 1) → StateIdx nx → ℝ := fun k i ↦ v (Sum.inl (k, i))
  let du : Fin (K' + 1) → InputIdx nu → ℝ := fun k i ↦ v (Sum.inr (Sum.inl (k, i)))
  let dy : Fin (K' + 1) → Fin M → ℝ := fun k m ↦ v (Sum.inr (Sum.inr (k, m)))
  let dw : Trajectory M J (K' + 1) nx nu :=
    ⟨fun k ↦ if hk : k.val < K' + 1 then dx ⟨k.val, hk⟩ else 0, du, dy, 0⟩
  have hdw0 : dw.x 0 = dx 0 := by simp [dw, Nat.succ_pos K']
  have hdw_cast : ∀ k : Fin (K' + 1), dw.x k.castSucc = dx k := fun k ↦ by simp [dw, k.isLt]
  have hdw_succ : ∀ k : Fin K', dw.x k.castSucc.succ = dx k.succ := fun k ↦ by
    simp [dw, Nat.succ_lt_succ k.isLt]; congr 1
  have hconv_part :
      ∑ p : Fin (K' + 1) × Fin M, lamIneq (Sum.inl p) *
        fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p)) (Trajectory.equivEuclidean w)
          (Trajectory.equivEuclidean dw) =
      ∑ p : Fin (K' + 1) × Fin M, -lamIneq (Sum.inl p) *
        ((stageDiag (P.convStateJac w) *ᵥ fun q ↦ dx q.1 q.2) p +
          (stageDiag (P.convInputJac w) *ᵥ fun q ↦ du q.1 q.2) p +
          (stageDiag (P.convOutputJac w) *ᵥ fun q ↦ dy q.1 q.2) p) := by
    refine Finset.sum_congr rfl fun ⟨k, m⟩ _ ↦ ?_
    have hd := (hdec k m _ _ (w.y k m) (P.mem_subsysBox_of_isBoxFeasible hw.1.2.1 k m)).1
    rw [P.fderiv_toRelaxedNLP_ineqCon_conv_apply k m w dw hd,
      stageDiag_mulVec_apply, stageDiag_mulVec_apply, stageDiag_mulVec_apply]
    have hsx : (P.convStateJac w k *ᵥ dx k) m =
        dotProduct (P.statePartial m (subsysState (w.x k.castSucc) m)
          (subsysInput (w.u k) m) (w.y k m)) (subsysState (dx k) m) := by
      simp only [Matrix.mulVec, dotProduct, convStateJac_apply, Fintype.sum_sigma]
      rw [Finset.sum_eq_single m (fun m' _ hm' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Ne.symm hm']) (fun h ↦ absurd (Finset.mem_univ m) h)]
      simp [subsysState_apply]
    have hsu : (P.convInputJac w k *ᵥ du k) m =
        dotProduct (P.inputPartial m (subsysState (w.x k.castSucc) m)
          (subsysInput (w.u k) m) (w.y k m)) (subsysInput (du k) m) := by
      simp only [Matrix.mulVec, dotProduct, convInputJac_apply, Fintype.sum_sigma]
      rw [Finset.sum_eq_single m (fun m' _ hm' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          simp [Ne.symm hm']) (fun h ↦ absurd (Finset.mem_univ m) h)]
      simp [subsysInput_apply]
    have hsy : (P.convOutputJac w k *ᵥ dy k) m =
        P.outputPartial m (subsysState (w.x k.castSucc) m)
          (subsysInput (w.u k) m) (w.y k m) * dy k m := by
      simp [Matrix.mulVec, dotProduct, convOutputJac_apply]
    rw [hsx, hsu, hsy, hdw_cast k]; dsimp [dw]; ring
  have hdyn_part := strictBox_dyn_part P hμ_last dx du dw hdw0 hdw_cast hdw_succ rfl
  have hnet_part :
      ∑ p : Fin (K' + 1) × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) *
        (P.E *ᵥ dw.x p.1.castSucc + P.F *ᵥ dw.u p.1 + P.G *ᵥ dw.y p.1 + dw.s p.1) p.2 =
      ∑ p : Fin (K' + 1) × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) *
        ((stageDiag (fun _ ↦ P.E) *ᵥ fun q ↦ dx q.1 q.2) p +
          (stageDiag (fun _ ↦ P.F) *ᵥ fun q ↦ du q.1 q.2) p +
          (stageDiag (fun _ ↦ P.G) *ᵥ fun q ↦ dy q.1 q.2) p) := by
    refine Finset.sum_congr rfl fun ⟨k, j⟩ _ ↦ ?_
    rw [stageDiag_mulVec_apply, stageDiag_mulVec_apply, stageDiag_mulVec_apply, hdw_cast k]
    dsimp [dw]; simp
  have hev := heval dw
  have hs0a : (∑ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = false},
      μEq (Sum.inr (Sum.inr (Sum.inr p))) * dw.s p.1 p.2.1) = 0 := by simp [dw]
  have hs0b : (∑ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = true},
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) * dw.s p.1 p.2.1) = 0 := by
    simp [dw]
  rw [hs0a, hs0b, add_zero, add_zero, hdyn_part, hnet_part, hconv_part] at hev
  have hdot : dotProduct
      (Sum.elim (fun p ↦ -lamIneq (Sum.inl p))
        (Sum.elim (fun p ↦ Fin.cases (fun i' ↦ μEq (Sum.inl i'))
            (fun k i' ↦ μEq (Sum.inr (Sum.inl (k.castSucc, i')))) p.1 p.2)
          (fun p ↦ μEq (Sum.inr (Sum.inr (Sum.inl p))))))
      (P.stackedJacobian w *ᵥ v) = 0 := by
    have hv_eq : v = Sum.elim (fun q ↦ dx q.1 q.2)
        (Sum.elim (fun q ↦ du q.1 q.2) (fun q ↦ dy q.1 q.2)) := by ext (q | q | q) <;> rfl
    rw [hv_eq, dotProduct, Fintype.sum_sum_type, Fintype.sum_sum_type]
    have hr1 : ∀ p, (P.stackedJacobian w *ᵥ Sum.elim (fun q ↦ dx q.1 q.2)
        (Sum.elim (fun q ↦ du q.1 q.2) (fun q ↦ dy q.1 q.2))) (Sum.inl p) =
        (stageDiag (P.convStateJac w) *ᵥ fun q ↦ dx q.1 q.2) p +
          (stageDiag (P.convInputJac w) *ᵥ fun q ↦ du q.1 q.2) p +
          (stageDiag (P.convOutputJac w) *ᵥ fun q ↦ dy q.1 q.2) p := fun p ↦ by
      simp [stackedJacobian_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]
    have hr2 : ∀ p, (P.stackedJacobian w *ᵥ Sum.elim (fun q ↦ dx q.1 q.2)
        (Sum.elim (fun q ↦ du q.1 q.2) (fun q ↦ dy q.1 q.2))) (Sum.inr (Sum.inl p)) =
        (P.gammaX *ᵥ fun q ↦ dx q.1 q.2) p + (P.gammaU *ᵥ fun q ↦ du q.1 q.2) p := fun p ↦ by
      simp [stackedJacobian_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]
    have hr3 : ∀ p, (P.stackedJacobian w *ᵥ Sum.elim (fun q ↦ dx q.1 q.2)
        (Sum.elim (fun q ↦ du q.1 q.2) (fun q ↦ dy q.1 q.2))) (Sum.inr (Sum.inr p)) =
        (stageDiag (fun _ ↦ P.E) *ᵥ fun q ↦ dx q.1 q.2) p +
          (stageDiag (fun _ ↦ P.F) *ᵥ fun q ↦ du q.1 q.2) p +
          (stageDiag (fun _ ↦ P.G) *ᵥ fun q ↦ dy q.1 q.2) p := fun p ↦ by
      simp [stackedJacobian_def, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, add_assoc]
    simp only [hr1, hr2, hr3, Sum.elim_inl, Sum.elim_inr]; linarith
  rw [Matrix.dotProduct_mulVec] at hdot
  simpa [v, dotProduct, Pi.single_apply] using hdot

private lemma strictBox_elim_slack {M J K' : ℕ} {nx nu : Fin M → ℕ}
    (P : PowerNetworkOCP M J (K' + 1) nx nu) {w : Trajectory M J (K' + 1) nx nu}
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hlam_conv : ∀ p : Fin (K' + 1) × Fin M, lamIneq (Sum.inl p) = 0)
    (hμ_init : ∀ i : StateIdx nx, μEq (Sum.inl i) = 0)
    (hμ_dyn : ∀ p : Fin (K' + 1) × StateIdx nx, μEq (Sum.inr (Sum.inl p)) = 0)
    (hμ_net : ∀ p : Fin (K' + 1) × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) = 0)
    (heval : ∀ dw : Trajectory M J (K' + 1) nx nu,
      (∑ i : StateIdx nx, μEq (Sum.inl i) * dw.x 0 i) +
      (∑ p : Fin (K' + 1) × StateIdx nx, μEq (Sum.inr (Sum.inl p)) *
        (dw.x p.1.succ p.2 - (P.A *ᵥ dw.x p.1.castSucc + P.B *ᵥ dw.u p.1) p.2)) +
      (∑ p : Fin (K' + 1) × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) *
        (P.E *ᵥ dw.x p.1.castSucc + P.F *ᵥ dw.u p.1 + P.G *ᵥ dw.y p.1 + dw.s p.1) p.2) +
      (∑ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = false},
        μEq (Sum.inr (Sum.inr (Sum.inr p))) * dw.s p.1 p.2.1) +
      (∑ p : Fin (K' + 1) × Fin M, lamIneq (Sum.inl p) *
        fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p)) (Trajectory.equivEuclidean w)
          (Trajectory.equivEuclidean dw)) +
      (∑ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = true},
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) * dw.s p.1 p.2.1) = 0) :
    (∀ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = false},
        μEq (Sum.inr (Sum.inr (Sum.inr p))) = 0) ∧
      (∀ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = true},
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) = 0) := by
  have hslack : ∀ (k₀ : Fin (K' + 1)) (j₀ : Fin J),
      (∑ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = false},
        μEq (Sum.inr (Sum.inr (Sum.inr p))) *
          (Pi.single k₀ (Pi.single j₀ (1 : ℝ)) : Fin (K' + 1) → Fin J → ℝ) p.1 p.2.1) +
      (∑ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = true},
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) *
          (Pi.single k₀ (Pi.single j₀ (1 : ℝ)) : Fin (K' + 1) → Fin J → ℝ) p.1 p.2.1) = 0 :=
    fun k₀ j₀ ↦ by
      simpa [hμ_init, hμ_dyn, hμ_net, hlam_conv] using
        heval ⟨0, 0, 0, Pi.single k₀ (Pi.single j₀ 1)⟩
  have hμ_slack : ∀ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = false},
      μEq (Sum.inr (Sum.inr (Sum.inr p))) = 0 := by
    rintro ⟨k₀, j₀, hj₀⟩
    have h := hslack k₀ j₀
    have hdiss0 : ∑ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = true},
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) *
          (Pi.single k₀ (Pi.single j₀ (1 : ℝ)) : Fin (K' + 1) → Fin J → ℝ) p.1 p.2.1 = 0 :=
      Finset.sum_eq_zero fun ⟨k, j, hj⟩ _ ↦ by
        have hne : j ≠ j₀ := fun he ↦ by subst he; rw [hj₀] at hj; exact Bool.false_ne_true hj
        by_cases hk : k = k₀ <;> simp [hk, hne]
    rw [hdiss0, add_zero, Fintype.sum_prod_type,
      Finset.sum_eq_single k₀ (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Pi.single_eq_of_ne hk]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single ⟨j₀, hj₀⟩ (fun j _ hj ↦ by
        simp [show j.1 ≠ j₀ from fun he ↦ hj (Subtype.ext he)])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at h
    simpa using h
  have hlam_slack : ∀ p : Fin (K' + 1) × {j : Fin J // P.isDissipative j = true},
      lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) = 0 := by
    rintro ⟨k₀, j₀, hj₀⟩
    have h := hslack k₀ j₀
    simp only [hμ_slack, zero_mul, Finset.sum_const_zero, zero_add] at h
    rw [Fintype.sum_prod_type,
      Finset.sum_eq_single k₀ (fun k _ hk ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Pi.single_eq_of_ne hk]) (fun h ↦ absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single ⟨j₀, hj₀⟩ (fun j _ hj ↦ by
        simp [show j.1 ≠ j₀ from fun he ↦ hj (Subtype.ext he)])
        (fun h ↦ absurd (Finset.mem_univ _) h)] at h
    simpa using h
  exact ⟨hμ_slack, hlam_slack⟩

/-- **Repaired LICQ theorem for the convex-relaxed power-network NLP**: under
`P.ReqStrictDecOutput` and `P.ReqFullRowRank`, every relaxed-feasible trajectory `w` lying strictly
inside the state and input box bounds satisfies `Optimization.NonlinearProgram.HasLICQ` on
`P.toRelaxedNLP`. -/
theorem hasLICQ_toRelaxedNLP_of_strictBox (P : PowerNetworkOCP M J K nx nu)
    (hdec : P.ReqStrictDecOutput) (hrank : P.ReqFullRowRank)
    {w : Trajectory M J K nx nu} (hw : w ∈ P.relaxedFeasibleSet)
    (hbox : P.IsStrictBoxInterior w) :
    P.toRelaxedNLP.HasLICQ (Trajectory.equivEuclidean w) := by
  let z := Trajectory.equivEuclidean w
  rw [P.toRelaxedNLP.hasLICQ_iff_forall_sum_eq_zero z]
  intro μEq lamIneq hact hsum
  obtain ⟨hxL, hxU, huL, huU⟩ := strictBox_elim_boxIneq P hbox fun i hi ↦ hact i (by exact hi)
  have heval : ∀ dw : Trajectory M J K nx nu,
      (∑ i : StateIdx nx, μEq (Sum.inl i) * dw.x 0 i) +
      (∑ p : Fin K × StateIdx nx, μEq (Sum.inr (Sum.inl p)) *
        (dw.x p.1.succ p.2 - (P.A *ᵥ dw.x p.1.castSucc + P.B *ᵥ dw.u p.1) p.2)) +
      (∑ p : Fin K × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) *
        (P.E *ᵥ dw.x p.1.castSucc + P.F *ᵥ dw.u p.1 + P.G *ᵥ dw.y p.1 + dw.s p.1) p.2) +
      (∑ p : Fin K × {j : Fin J // P.isDissipative j = false},
        μEq (Sum.inr (Sum.inr (Sum.inr p))) * dw.s p.1 p.2.1) +
      (∑ p : Fin K × Fin M, lamIneq (Sum.inl p) *
        fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p)) z (Trajectory.equivEuclidean dw)) +
      (∑ p : Fin K × {j : Fin J // P.isDissipative j = true},
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) * dw.s p.1 p.2.1) = 0 :=
    strictBox_stationarity_eval P hxL hxU huL huU hsum
  obtain _ | K' := K
  · have hμ_init : ∀ i₀ : StateIdx nx, μEq (Sum.inl i₀) = 0 := fun i₀ ↦ by
      simpa [Fintype.sum_prod_type, Pi.single_apply] using
        heval ⟨fun _ ↦ Pi.single i₀ 1, 0, 0, 0⟩
    refine ⟨funext ?_, funext ?_⟩
    · rintro (i | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩) <;> [exact hμ_init i; exact k.elim0; exact k.elim0;
        exact k.elim0]
    · rintro (⟨k, _⟩ | p | p | ⟨k, _⟩ | ⟨k, _⟩ | ⟨k, _⟩) <;>
        [exact k.elim0; exact hxL p; exact hxU p; exact k.elim0; exact k.elim0; exact k.elim0]
  · have hμ_last : ∀ i₀ : StateIdx nx, μEq (Sum.inr (Sum.inl (Fin.last K', i₀))) = 0 :=
      strictBox_muEq_last_eq_zero P hdec hw heval
    let c : CoreRowIdx M J (K' + 1) nx → ℝ :=
      Sum.elim (fun p ↦ -lamIneq (Sum.inl p))
        (Sum.elim (fun p ↦ Fin.cases (fun i' ↦ μEq (Sum.inl i'))
            (fun k i' ↦ μEq (Sum.inr (Sum.inl (k.castSucc, i')))) p.1 p.2)
          (fun p ↦ μEq (Sum.inr (Sum.inr (Sum.inl p)))))
    have hc_vec : Matrix.vecMul c (P.stackedJacobian w) = 0 :=
      strictBox_vecMul_stackedJacobian P hdec hw heval hμ_last
    have hc0 : c = 0 := funext (Fintype.linearIndependent_iff.1
      (P.linearIndependent_row_stackedJacobian hdec hrank hw) c (by
        ext col; simpa [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row_apply] using
          congr_fun hc_vec col))
    have hlam_conv : ∀ p : Fin (K' + 1) × Fin M, lamIneq (Sum.inl p) = 0 := fun p ↦
      neg_eq_zero.1 (congr_fun hc0 (Sum.inl p))
    have hμ_init : ∀ i : StateIdx nx, μEq (Sum.inl i) = 0 := fun i ↦ by
      simpa [c] using congr_fun hc0 (Sum.inr (Sum.inl (0, i)))
    have hμ_dyn : ∀ p : Fin (K' + 1) × StateIdx nx, μEq (Sum.inr (Sum.inl p)) = 0 := by
      rintro ⟨k, i⟩
      refine Fin.lastCases (hμ_last i) (fun k₀ ↦ ?_) k
      simpa [c] using congr_fun hc0 (Sum.inr (Sum.inl (k₀.succ, i)))
    have hμ_net : ∀ p : Fin (K' + 1) × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) = 0 := fun p ↦ by
      simpa [c] using congr_fun hc0 (Sum.inr (Sum.inr p))
    obtain ⟨hμ_slack, hlam_slack⟩ :=
      strictBox_elim_slack P hlam_conv hμ_init hμ_dyn hμ_net heval
    refine ⟨funext ?_, funext ?_⟩
    · rintro (i | p | p | p) <;> [exact hμ_init i; exact hμ_dyn p; exact hμ_net p; exact hμ_slack p]
    · rintro (p | p | p | p | p | p) <;>
        [exact hlam_conv p; exact hxL p; exact hxU p; exact huL p; exact huU p; exact hlam_slack p]

end StrictBoxLICQ

/-! ### 3. KKT Sufficiency and Strong Lagrangian Duality (`dCR = pCR`) -/

section StrongDuality
variable {M J K : ℕ} {nx nu : Fin M → ℕ}

private theorem convexOn_fderiv_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} {g : E → ℝ} (hg : ConvexOn ℝ S g) {x y : E} (hx : x ∈ S) (hy : y ∈ S)
    (hd : DifferentiableAt ℝ g x) :
    fderiv ℝ g x (y - x) ≤ g y - g x := by
  have hderiv : HasDerivAt (fun t : ℝ ↦ g (x + t • (y - x))) (fderiv ℝ g x (y - x)) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • (y - x)) (y - x) 0 := by
      simpa [one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (y - x)).const_add x
    have hgx : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • (y - x)) := by
      simpa using hd.hasFDerivAt
    exact HasFDerivAt.comp_hasDerivAt 0 hgx hline
  have hslope : Tendsto (fun t : ℝ ↦ (g (x + t • (y - x)) - g x) / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ g x (y - x))) := by
    refine ((hasDerivAt_iff_tendsto_slope.1 hderiv).mono_left
      (nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht : Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ))).congr' ?_
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t _
    simp [slope_def_field]
  refine le_of_tendsto hslope ?_
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht0 ht1
  have hcomb : x + t • (y - x) = (1 - t) • x + t • y := by
    rw [sub_smul, one_smul, smul_sub]; abel
  have hle := hg.2 hx hy (sub_nonneg.2 (le_of_lt ht1)) ht0.le (sub_add_cancel 1 t)
  rw [← hcomb] at hle; simp only [smul_eq_mul] at hle
  rw [div_le_iff₀ ht0]; linarith

/-- **KKT sufficiency and strong Lagrangian duality**: at any relaxed-feasible KKT point `w` of
`P.toRelaxedNLP` under `P.ReqConvex` and `P.ReqStrictDecOutput`, the extracted converter and
network multipliers minimize `P.partialLagrangian` over `Ω`, yielding `P.dCR = P.pCR`,
`P.pCR = (P.objective w : EReal)`, and global optimality of `w` on `P.relaxedFeasibleSet`. -/
theorem dCR_eq_pCR_of_isKKTPoint (P : PowerNetworkOCP M J K nx nu)
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput)
    {w : Trajectory M J K nx nu} (hw : P.IsRelaxedFeasible w)
    {μEq : P.RelaxedEqIdx → ℝ} {lamIneq : P.RelaxedIneqIdx → ℝ}
    (hkkt : P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) μEq lamIneq) :
    P.dCR = P.pCR ∧ P.pCR = (P.objective w : EReal) ∧
      IsMinOn P.objective P.relaxedFeasibleSet w := by
  let z := Trajectory.equivEuclidean w
  let μ : Fin K → Fin M → ℝ := fun k m ↦ lamIneq (Sum.inl (k, m))
  let lam : Fin K → Fin J → ℝ := fun k j ↦ -μEq (Sum.inr (Sum.inr (Sum.inl (k, j))))
  have hμ_nonneg : ∀ k m, 0 ≤ μ k m := fun k m ↦ hkkt.2.1 (Sum.inl (k, m))
  have hcs_conv : ∀ k m, μ k m * P.evalConverter w k m = 0 := fun k m ↦ by
    have h := hkkt.compl_slackness (Sum.inl (k, m))
    rw [P.toRelaxedNLP_ineqCon_conv] at h
    have h' : lamIneq (Sum.inl (k, m)) * (-P.evalConverter w k m) = 0 := by simpa using h
    linarith
  have hcs_ge : ∀ {l gz gz' d : ℝ}, 0 ≤ l → 0 ≤ gz' → l * gz = 0 → d = gz' - gz → 0 ≤ l * d :=
    fun hl hgz' h0 hd ↦ by rw [hd, mul_sub, h0, sub_zero]; exact mul_nonneg hl hgz'
  have hmin_omega : ∀ w' : Trajectory M J K nx nu, P.IsOmegaFeasible w' →
      P.partialLagrangian w μ lam ≤ P.partialLagrangian w' μ lam := by
    intro w' hw'
    let dw := w' - w
    have hstat := congr_arg (fun L ↦ L (Trajectory.equivEuclidean dw)) hkkt.stationarity
    simp only [sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply, smul_eq_mul,
      zero_apply] at hstat
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
      at hstat
    simp only [P.fderiv_toRelaxedNLP_obj_apply, P.fderiv_toRelaxedNLP_eqCon_init_apply,
      P.fderiv_toRelaxedNLP_eqCon_dyn_apply, P.fderiv_toRelaxedNLP_eqCon_net_apply,
      P.fderiv_toRelaxedNLP_eqCon_slack_apply, P.fderiv_toRelaxedNLP_ineqCon_xLower_apply,
      P.fderiv_toRelaxedNLP_ineqCon_xUpper_apply, P.fderiv_toRelaxedNLP_ineqCon_uLower_apply,
      P.fderiv_toRelaxedNLP_ineqCon_uUpper_apply, P.fderiv_toRelaxedNLP_ineqCon_slack_apply]
      at hstat
    have hinit0 : ∑ i : StateIdx nx, μEq (Sum.inl i) * dw.x 0 i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [dw, congr_fun hw'.1.1 i, congr_fun hw.1.1.1 i]
    have hdyn0 : ∑ p : Fin K × StateIdx nx, μEq (Sum.inr (Sum.inl p)) *
        (dw.x p.1.succ p.2 - (P.A *ᵥ dw.x p.1.castSucc + P.B *ᵥ dw.u p.1) p.2) = 0 :=
      Finset.sum_eq_zero fun ⟨k, i⟩ _ ↦ by
        have h1 := congr_fun (hw'.1.2 k) i; have h2 := congr_fun (hw.1.1.2 k) i
        simp only [Pi.add_apply] at h1 h2
        simp only [dw, Trajectory.sub_x, Trajectory.sub_u, Pi.sub_apply, Pi.add_apply,
          Matrix.mulVec_sub]
        have hzero : w'.x k.succ i - w.x k.succ i -
            ((P.A *ᵥ w'.x k.castSucc) i - (P.A *ᵥ w.x k.castSucc) i +
              ((P.B *ᵥ w'.u k) i - (P.B *ᵥ w.u k) i)) = 0 := by linarith
        rw [hzero, mul_zero]
    have hslack_eq0 : ∑ p : Fin K × {j : Fin J // P.isDissipative j = false},
        μEq (Sum.inr (Sum.inr (Sum.inr p))) * dw.s p.1 p.2.1 = 0 :=
      Finset.sum_eq_zero fun ⟨k, j, hj⟩ _ ↦ by simp [dw, hw'.2.2.2 k j hj, hw.1.2.2.2 k j hj]
    have hxL_ge : 0 ≤ ∑ p : Fin (K + 1) × StateIdx nx,
        lamIneq (Sum.inr (Sum.inl p)) * dw.x p.1 p.2 :=
      Finset.sum_nonneg fun ⟨k, i⟩ _ ↦ hcs_ge (hkkt.2.1 _) (sub_nonneg.2 (hw'.2.1.1 k i).1)
        (by simpa using hkkt.compl_slackness (Sum.inr (Sum.inl (k, i)))) (by simp [dw])
    have hxU_ge : 0 ≤ ∑ p : Fin (K + 1) × StateIdx nx,
        lamIneq (Sum.inr (Sum.inr (Sum.inl p))) * (-dw.x p.1 p.2) :=
      Finset.sum_nonneg fun ⟨k, i⟩ _ ↦ hcs_ge (hkkt.2.1 _) (sub_nonneg.2 (hw'.2.1.1 k i).2)
        (by simpa using hkkt.compl_slackness (Sum.inr (Sum.inr (Sum.inl (k, i)))))
        (by simp [dw])
    have huL_ge : 0 ≤ ∑ p : Fin K × InputIdx nu,
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inl p)))) * dw.u p.1 p.2 :=
      Finset.sum_nonneg fun ⟨k, i⟩ _ ↦ hcs_ge (hkkt.2.1 _) (sub_nonneg.2 (hw'.2.1.2 k i).1)
        (by simpa using hkkt.compl_slackness (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i))))))
        (by simp [dw])
    have huU_ge : 0 ≤ ∑ p : Fin K × InputIdx nu,
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl p))))) * (-dw.u p.1 p.2) :=
      Finset.sum_nonneg fun ⟨k, i⟩ _ ↦ hcs_ge (hkkt.2.1 _) (sub_nonneg.2 (hw'.2.1.2 k i).2)
        (by simpa using
          hkkt.compl_slackness (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (k, i)))))))
        (by simp [dw])
    have hslack_ge : 0 ≤ ∑ p : Fin K × {j : Fin J // P.isDissipative j = true},
        lamIneq (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr p))))) * dw.s p.1 p.2.1 :=
      Finset.sum_nonneg fun ⟨k, j, hj⟩ _ ↦ hcs_ge (hkkt.2.1 _) (hw'.2.2.1 k j)
        (by simpa using
          hkkt.compl_slackness (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (k, ⟨j, hj⟩)))))))
        rfl
    have hconv_ge : ∑ k : Fin K, dotProduct (μ k)
          (fun m ↦ P.evalConverter w k m - P.evalConverter w' k m) ≤
        ∑ p : Fin K × Fin M, lamIneq (Sum.inl p) *
          fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl p)) z (Trajectory.equivEuclidean dw) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun m _ ↦ ?_
      let ζ := (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m)
      let ζ' := (subsysState (w'.x k.castSucc) m, subsysInput (w'.u k) m, w'.y k m)
      have hζ : ζ ∈ P.subsysCyl k m := P.mem_subsysBox_of_isBoxFeasible hw.1.2.1 k m
      have hζ' : ζ' ∈ P.subsysCyl k m := P.mem_subsysBox_of_isBoxFeasible hw'.2.1 k m
      have hd := (hdec k m _ _ (w.y k m) (P.mem_subsysBox_of_isBoxFeasible hw.1.2.1 k m)).1
      have hfo := convexOn_fderiv_le (hconv k m) hζ hζ' hd
      have hfd_eq : fderiv ℝ (P.toRelaxedNLP.ineqCon (Sum.inl (k, m))) z
          (Trajectory.equivEuclidean dw) = -fderiv ℝ (P.hTuple m) ζ (ζ' - ζ) := by
        dsimp only [z]
        rw [P.fderiv_toRelaxedNLP_ineqCon_conv_apply k m w dw hd,
          show ζ' - ζ = (subsysState (dw.x k.castSucc) m, subsysInput (dw.u k) m, dw.y k m) from
            rfl,
          P.fderiv_hTuple_apply _ _ _ _ _ _ _ hd]
      rw [hfd_eq]
      have heval_eq : P.hTuple m ζ' - P.hTuple m ζ =
          P.evalConverter w' k m - P.evalConverter w k m := rfl
      rw [heval_eq] at hfo
      simpa [μ] using mul_le_mul_of_nonneg_left (neg_le_neg hfo) (hμ_nonneg k m)
    have hnet_eq : ∑ p : Fin K × Fin J, μEq (Sum.inr (Sum.inr (Sum.inl p))) *
        (P.E *ᵥ dw.x p.1.castSucc + P.F *ᵥ dw.u p.1 + P.G *ᵥ dw.y p.1 + dw.s p.1) p.2 =
        ∑ k : Fin K, (dotProduct (lam k)
          (P.E *ᵥ w.x k.castSucc + P.F *ᵥ w.u k + P.G *ᵥ w.y k + w.s k - P.v k) -
          dotProduct (lam k)
            (P.E *ᵥ w'.x k.castSucc + P.F *ᵥ w'.u k + P.G *ᵥ w'.y k + w'.s k - P.v k)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [dotProduct, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [dw, lam, Trajectory.sub_x, Trajectory.sub_u, Trajectory.sub_y, Trajectory.sub_s,
        Pi.sub_apply, Pi.add_apply, Matrix.mulVec_sub]; ring
    have hobj_sub : P.objective dw = P.objective w' - P.objective w := by
      rw [← P.objectiveLinearMap_apply, map_sub, P.objectiveLinearMap_apply,
        P.objectiveLinearMap_apply]
    have hconv_split : ∀ k : Fin K, dotProduct (μ k)
        (fun m ↦ P.evalConverter w k m - P.evalConverter w' k m) =
        dotProduct (μ k) (fun m ↦ P.evalConverter w k m) -
          dotProduct (μ k) (fun m ↦ P.evalConverter w' k m) := fun k ↦ by
      simp only [dotProduct, ← Finset.sum_sub_distrib, mul_sub]
    simp only [hconv_split, Finset.sum_sub_distrib] at hconv_ge
    rw [Finset.sum_sub_distrib] at hnet_eq
    rw [hobj_sub, hinit0, hdyn0, hslack_eq0, hnet_eq] at hstat
    rw [P.partialLagrangian_apply, P.partialLagrangian_apply, Finset.sum_add_distrib,
      Finset.sum_add_distrib]
    linarith
  obtain ⟨hd, hp⟩ := P.dCR_eq_pCR_of_omega_min hw hμ_nonneg hcs_conv hmin_omega
  exact ⟨hd, hp, P.isMinOn_relaxed_of_pCR_eq_coe hp⟩

/-- **Unique KKT multipliers and strong duality at a strict-box-interior local minimizer**:
under `P.ReqConvex`, `P.ReqStrictDecOutput`, `P.ReqFullRowRank`, and strict Fréchet
differentiability of the converter models along `w`, any relaxed-feasible local minimizer of
`P.toRelaxedNLP` satisfying `P.IsStrictBoxInterior w` admits unique KKT multipliers and satisfies
`P.dCR = P.pCR`. -/
theorem dCR_eq_pCR_of_isLocalMinOn_strictBox (P : PowerNetworkOCP M J K nx nu)
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput) (hrank : P.ReqFullRowRank)
    {w : Trajectory M J K nx nu}
    (hstrict : ∀ (k : Fin K) (m : Fin M), HasStrictFDerivAt (P.hTuple m)
      (fderiv ℝ (P.hTuple m) (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m))
      (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m))
    (hw : w ∈ P.relaxedFeasibleSet) (hbox : P.IsStrictBoxInterior w)
    (hmin : IsLocalMinOn P.toRelaxedNLP.obj P.toRelaxedNLP.feasibleSet
      (Trajectory.equivEuclidean w)) :
    (∃! p : (P.RelaxedEqIdx → ℝ) × (P.RelaxedIneqIdx → ℝ),
      P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) p.1 p.2) ∧
      P.dCR = P.pCR ∧ P.pCR = (P.objective w : EReal) ∧
      IsMinOn P.objective P.relaxedFeasibleSet w := by
  let z := Trajectory.equivEuclidean w
  have hexu := P.toRelaxedNLP.existsUnique_isKKTPoint_of_isLocalMinOn_hasLICQ
    ((P.toRelaxedNLP_isFeasible_iff w).2 hw) hmin
    (P.hasStrictFDerivAt_toRelaxedNLP_obj z).differentiableAt
    (P.hasStrictFDerivAt_toRelaxedNLP_eqCon z)
    (P.hasStrictFDerivAt_toRelaxedNLP_ineqCon w hstrict)
    (P.hasLICQ_toRelaxedNLP_of_strictBox hdec hrank hw hbox)
  have ⟨⟨μEq, lamIneq⟩, hkkt, _⟩ := hexu
  exact ⟨hexu, P.dCR_eq_pCR_of_isKKTPoint hconv hdec hw hkkt⟩

/-- Specialization of `dCR_eq_pCR_of_isLocalMinOn_strictBox` to a global minimizer `w` of
`P.objective` on `P.relaxedFeasibleSet`. -/
theorem dCR_eq_pCR_of_isMinOn_strictBox (P : PowerNetworkOCP M J K nx nu)
    (hconv : P.ReqConvex) (hdec : P.ReqStrictDecOutput) (hrank : P.ReqFullRowRank)
    {w : Trajectory M J K nx nu}
    (hstrict : ∀ (k : Fin K) (m : Fin M), HasStrictFDerivAt (P.hTuple m)
      (fderiv ℝ (P.hTuple m) (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m))
      (subsysState (w.x k.castSucc) m, subsysInput (w.u k) m, w.y k m))
    (hw : w ∈ P.relaxedFeasibleSet) (hbox : P.IsStrictBoxInterior w)
    (hmin : IsMinOn P.objective P.relaxedFeasibleSet w) :
    (∃! p : (P.RelaxedEqIdx → ℝ) × (P.RelaxedIneqIdx → ℝ),
      P.toRelaxedNLP.IsKKTPoint (Trajectory.equivEuclidean w) p.1 p.2) ∧
      P.dCR = P.pCR ∧ P.pCR = (P.objective w : EReal) := by
  have hmin_nlp : IsMinOn P.toRelaxedNLP.obj P.toRelaxedNLP.feasibleSet
      (Trajectory.equivEuclidean w) := fun z' hz' ↦ by
    have hw' : Trajectory.equivEuclidean.symm z' ∈ P.relaxedFeasibleSet := by
      rw [mem_relaxedFeasibleSet_iff, ← P.toRelaxedNLP_isFeasible_iff]
      simpa [Optimization.NonlinearProgram.mem_feasibleSet_iff] using hz'
    simpa using hmin hw'
  obtain ⟨hexu, hd, hp, _⟩ := P.dCR_eq_pCR_of_isLocalMinOn_strictBox hconv hdec hrank hstrict hw
    hbox hmin_nlp.isLocalMinOn
  exact ⟨hexu, hd, hp⟩

end StrongDuality

end PowerNetworkOCP

end Papers.arxiv_2405_00447
