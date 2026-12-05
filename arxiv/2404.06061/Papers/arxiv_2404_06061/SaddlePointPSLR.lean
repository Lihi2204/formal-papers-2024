module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Zhang, Yiyi Luo, "A preconditioned
   iteration method for solving saddle point problems", arXiv:2404.06061,
   https://arxiv.org/abs/2404.06061. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Normed.NeumannExpansion
public import PaperLib.LinearAlgebra.Matrix.SchurComplement
public import PaperLib.LinearAlgebra.Matrix.Woodbury
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
public import TauCeti.Analysis.Matrix.Normed

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# PSLR Preconditioning, Schur Complement Low-Rank Approximation, and the Pinv Method

This module formalizes Section 2 (`\label{solveSchur}` through `\label{A=I-Fmethod}`) of Juan Zhang
and Yiyi Luo, *"A preconditioned iteration method for solving saddle point problems"*
(`arXiv:2404.06061`), under standard Lean axioms.

## Main declarations

- **Saddle point matrices (Definition 2.1)**:
  `posSaddleMatrix`, `negSaddleMatrix`, and `not_isUnit_transpose_mul_self_of_card_lt`.
- **Block congruence & linear system equivalence**:
  `pslrLeftShear`, `pslrRightShear`, `negSchurComplement`, `pslrCongruentMatrix`,
  `pslrLeftShear_mul_posSaddleMatrix_mul_pslrRightShear`, `det_posSaddleMatrix`,
  `isUnit_posSaddleMatrix_iff`, `posSaddleMatrix_mulVec_iff`, and `posSaddleMatrix_solution_eq`,
  together with the corresponding identities for `negSaddleMatrix`.
- **Schur complement splitting & remainder identity**:
  `schurIterMatrix`, `negSchurComplement_eq_mul_one_sub`, `pslrApproxSum`, `pslrError`,
  `one_sub_negSchurComplement_mul_pslrApproxSum`, and
  `negSchurComplement_inv_eq_pslrApproxSum_mul`.
- **Low-rank Woodbury correction**:
  `pslrWoodburyCap`, `pslrLowRankFactor`, `pslrApproxSchurInv`,
  `isUnit_one_sub_mul_mul_transpose_iff`, `one_sub_mul_mul_transpose_inv_eq`, and
  `pslrApproxSchurInv_eq_woodbury`.
- **Perturbation accuracy bound (Theorem 2.2)**:
  `pslrErrDiff`, `pslrApproxFilter`, `negSchurComplement_inv_sub_pslrApproxSchurInv`,
  `ringNorm_negSchurComplement_inv_sub_pslrApprox_le`,
  `ringNorm_negSchurComplement_inv_sub_pslrApprox_div_le`,
  `l2OpNorm_negSchurComplement_inv_sub_pslrApprox_div_le`,
  `operatorNorm_negSchurComplement_inv_sub_pslrApprox_div_le`, and
  `frobeniusNorm_negSchurComplement_inv_sub_pslrApprox_div_le`.
- **Neumann series error analysis (Section 2.2)**:
  `operatorNorm_pslr_convergence_and_error_bound`, `l2OpNorm_pslr_convergence_and_error_bound`,
  and `frobeniusNorm_pslr_convergence_and_error_bound`.
- **Pinv method (Theorem 2.3)**:
  `pinvApproxInv`, `pinv_isUnit_of_pow_eq_woodbury`, `pinv_inv_eq_approxInv`, and
  `pinv_mulVec_eq_solve`.
- **Non-degenerate witnesses & source discrepancy counterexamples**:
  `exists_posSaddle_pslr_witness`, `exists_pinv_high_norm_witness`,
  `exists_literal_eq10_rhs_counterexample`, `exists_lowrank_intermediate_counterexample`,
  `exists_error_bound_inv_norm_counterexample`, `exists_pinv_proof_omitted_factor_counterexample`,
  and `exists_isUnit_schur_not_isUnit_one_sub_err`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{solveSchur}`):
- Definition 2.1 & eq. (1.1): `posSaddleMatrix`, `negSaddleMatrix`.
- Congruence & eqs. (2.1)–(2.5), `\eqref{eq10}`, `\eqref{PSLRflow}`, `\eqref{eq12}`:
  `pslrLeftShear_mul_posSaddleMatrix_mul_pslrRightShear`, `posSaddleMatrix_mulVec_iff`,
  `posSaddleMatrix_solution_eq`.
- Splitting & `\eqref{eq004}`, `\eqref{eq003}`:
  `one_sub_negSchurComplement_mul_pslrApproxSum`, `negSchurComplement_inv_eq_pslrApproxSum_mul`.
- Subsection `\label{lowrank}`, `\eqref{002}`:
  `one_sub_mul_mul_transpose_inv_eq`, `pslrApproxSchurInv_eq_woodbury`.
- Theorem 2.2: `ringNorm_negSchurComplement_inv_sub_pslrApprox_le`,
  `ringNorm_negSchurComplement_inv_sub_pslrApprox_div_le`.
- Section 2.2 error bound: `operatorNorm_pslr_convergence_and_error_bound`,
  `l2OpNorm_pslr_convergence_and_error_bound`, `frobeniusNorm_pslr_convergence_and_error_bound`.
- Subsection `\label{A=I-Fmethod}`, Theorem 2.3 (`\label{approximate inverse formula}`):
  `pinv_inv_eq_approxInv`, `pinv_mulVec_eq_solve`.

## Formalization notes

1. **Row/column dimension in Section 1 & Definition 2.1 (`arXiv:2404.06061`, lines 102, 142)**:
   the text writes `A \in \mathbb{R}^{m \times n}` with `m \le n` while requiring `A^T A` to be
   nonsingular, which is impossible whenever `m < n` (`not_isUnit_transpose_mul_self_of_card_lt`);
   we allow an independent row index type `p` for `A : Matrix p n R` with `IsUnit (Aᵀ * A)`.
   Line 142 also describes `C` as a "singular matrix" although `C` is symmetric definite in
   Section 1 and inverted as `C^{-1}` throughout Section 2; we require `IsUnit C` wherever `C⁻¹`
   is used.
2. **Preconditioned RHS in `\eqref{eq10}`, `\eqref{PSLRflow}`, `\eqref{eq12}`, and `\eqref{eq11}`
   (lines 173, 179, 183, 195–198)**: `\mathcal{P} [f; g]` equals `[f; g + B (A^T A)^{-1} f]`,
   not `[f; B (A^T A)^{-1} g]`. We formalize the repaired system and provide a `2 × 2`
   counterexample (`exists_literal_eq10_rhs_counterexample`).
3. **Intermediate low-rank equality in `\eqref{002}` and Theorem 2.3 (lines 228–229, 357–358)**:
   for `r_k < n` and column-orthogonal `V_{r_k} \in \mathbb{R}^{n \times r_k}`, the intermediate
   identities `I = V_{r_k} V_{r_k}^T` and `(I - V_{r_k} H_{r_k} V_{r_k}^T)^{-1} =
   V_{r_k} (I - H_{r_k})^{-1} V_{r_k}^T` are false (`exists_lowrank_intermediate_counterexample`),
   although the final Sherman–Morrison–Woodbury expression `I + V_{r_k} ((I - H_{r_k})^{-1} - I)
   V_{r_k}^T` is valid and proved directly (`one_sub_mul_mul_transpose_inv_eq`).
4. **Error bound in Section 2.2 (line 302)**: the display replaces `\|C^{-1}\|` by `\|C\|^{-1}`,
   which reverses `\|C\|^{-1} \le \|C^{-1}\|` in operator norms and fails on `2 × 2` positive
   definite matrices (`exists_error_bound_inv_norm_counterexample`). The repaired bound uses
   `\|C^{-1}\|` (`operatorNorm_pslr_convergence_and_error_bound`,
   `l2OpNorm_pslr_convergence_and_error_bound`, `frobeniusNorm_pslr_convergence_and_error_bound`).
5. **Theorem 2.3 hypotheses and line 352**: the proof of Theorem 2.3 states `V_{r_k}^T V_{r_k} = I`
   only inside the proof (line 354), omits invertibility of `I - H_{r_k}`, and drops
   `(I - F^{m+1})^{-1}` in `x = \sum_{i=0}^m F^i b` at line 352
   (`exists_pinv_proof_omitted_factor_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2404_06061

noncomputable section

open scoped Matrix

/-! ### 1. Saddle Point Matrices (Definition 2.1) -/

section SaddlePointDefs

variable {p m n R : Type*}

/-- The positive saddle point block matrix `[[Aᵀ * A, Bᵀ], [-B, C]]` in `Matrix (n ⊕ m) (n ⊕ m) R`
associated with `A : Matrix p n R`, `B : Matrix m n R`, and `C : Matrix m m R`. -/
def posSaddleMatrix [Fintype p] [Mul R] [AddCommMonoid R] [Neg R]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.fromBlocks (Aᵀ * A) Bᵀ (-B) C

/-- Definitional equation for `posSaddleMatrix`. -/
theorem posSaddleMatrix_def [Fintype p] [Mul R] [AddCommMonoid R] [Neg R]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    posSaddleMatrix A B C = Matrix.fromBlocks (Aᵀ * A) Bᵀ (-B) C :=
  rfl

/-- Top-left block of `posSaddleMatrix A B C`. -/
@[simp, grind =]
theorem posSaddleMatrix_toBlocks₁₁ [Fintype p] [Mul R] [AddCommMonoid R] [Neg R]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    (posSaddleMatrix A B C).toBlocks₁₁ = Aᵀ * A :=
  rfl

/-- Top-right block of `posSaddleMatrix A B C`. -/
@[simp, grind =]
theorem posSaddleMatrix_toBlocks₁₂ [Fintype p] [Mul R] [AddCommMonoid R] [Neg R]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    (posSaddleMatrix A B C).toBlocks₁₂ = Bᵀ :=
  rfl

/-- Bottom-left block of `posSaddleMatrix A B C`. -/
@[simp, grind =]
theorem posSaddleMatrix_toBlocks₂₁ [Fintype p] [Mul R] [AddCommMonoid R] [Neg R]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    (posSaddleMatrix A B C).toBlocks₂₁ = -B :=
  rfl

/-- Bottom-right block of `posSaddleMatrix A B C`. -/
@[simp, grind =]
theorem posSaddleMatrix_toBlocks₂₂ [Fintype p] [Mul R] [AddCommMonoid R] [Neg R]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    (posSaddleMatrix A B C).toBlocks₂₂ = C :=
  rfl

/-- The negative saddle point block matrix `[[Aᵀ * A, Bᵀ], [B, -C]]` in `Matrix (n ⊕ m) (n ⊕ m) R`
associated with `A : Matrix p n R`, `B : Matrix m n R`, and `C : Matrix m m R`. -/
def negSaddleMatrix [Fintype p] [Mul R] [AddCommMonoid R] [Neg R]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.fromBlocks (Aᵀ * A) Bᵀ B (-C)

/-- Definitional equation for `negSaddleMatrix`. -/
theorem negSaddleMatrix_def [Fintype p] [Mul R] [AddCommMonoid R] [Neg R]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    negSaddleMatrix A B C = Matrix.fromBlocks (Aᵀ * A) Bᵀ B (-C) :=
  rfl

/-- Over any field `K`, if `A : Matrix p n K` has fewer rows than columns (`card p < card n`),
then `Aᵀ * A` cannot be invertible. -/
theorem not_isUnit_transpose_mul_self_of_card_lt {K : Type*} [Field K]
    [Fintype p] [Fintype n] [DecidableEq n] (hcard : Fintype.card p < Fintype.card n)
    (A : Matrix p n K) : ¬ IsUnit (Aᵀ * A) := by
  intro hunit
  have hr1 : (Aᵀ * A).rank = Fintype.card n := Matrix.rank_of_isUnit _ hunit
  have hr2 : (Aᵀ * A).rank ≤ A.rank := Matrix.rank_mul_le_right Aᵀ A
  have hr3 : A.rank ≤ Fintype.card p := Matrix.rank_le_card_height A
  omega

end SaddlePointDefs

/-! ### 2. Block Congruence and Linear System Equivalence -/

section BlockCongruence

variable {p m n R : Type*} [CommRing R] [Fintype p] [Fintype n] [DecidableEq n]

/-- Lower block elimination shear `P = [[1, 0], [B * (Aᵀ * A)⁻¹, 1]]` for `posSaddleMatrix`. -/
def pslrLeftShear [DecidableEq m] (A : Matrix p n R) (B : Matrix m n R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.blockLowerShear (B * (Aᵀ * A)⁻¹)

/-- Definitional equation for `pslrLeftShear`. -/
theorem pslrLeftShear_def [DecidableEq m] (A : Matrix p n R) (B : Matrix m n R) :
    pslrLeftShear A B = Matrix.blockLowerShear (B * (Aᵀ * A)⁻¹) :=
  rfl

/-- Lower block elimination shear `[[1, 0], [-B * (Aᵀ * A)⁻¹, 1]]` for `negSaddleMatrix`. -/
def negSaddleLeftShear [DecidableEq m] (A : Matrix p n R) (B : Matrix m n R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.blockLowerShear (-(B * (Aᵀ * A)⁻¹))

/-- Definitional equation for `negSaddleLeftShear`. -/
theorem negSaddleLeftShear_def [DecidableEq m] (A : Matrix p n R) (B : Matrix m n R) :
    negSaddleLeftShear A B = Matrix.blockLowerShear (-(B * (Aᵀ * A)⁻¹)) :=
  rfl

/-- Upper block elimination shear `Q = [[1, -(Aᵀ * A)⁻¹ * Bᵀ], [0, 1]]`. -/
def pslrRightShear [DecidableEq m] (A : Matrix p n R) (B : Matrix m n R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.blockUpperShear (-((Aᵀ * A)⁻¹ * Bᵀ))

/-- Definitional equation for `pslrRightShear`. -/
theorem pslrRightShear_def [DecidableEq m] (A : Matrix p n R) (B : Matrix m n R) :
    pslrRightShear A B = Matrix.blockUpperShear (-((Aᵀ * A)⁻¹ * Bᵀ)) :=
  rfl

/-- Negative Schur complement `S = C + B * (Aᵀ * A)⁻¹ * Bᵀ` of `posSaddleMatrix A B C`. -/
def negSchurComplement (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    Matrix m m R :=
  C + B * (Aᵀ * A)⁻¹ * Bᵀ

/-- Definitional equation for `negSchurComplement`. -/
theorem negSchurComplement_def (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    negSchurComplement A B C = C + B * (Aᵀ * A)⁻¹ * Bᵀ :=
  rfl

/-- Entrywise formula for `negSchurComplement`. -/
@[simp, grind =]
theorem negSchurComplement_apply (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R)
    (i j : m) :
    negSchurComplement A B C i j = C i j + (B * (Aᵀ * A)⁻¹ * Bᵀ) i j :=
  rfl

/-- Block-diagonal congruent matrix `H = [[Aᵀ * A, 0], [0, S]]` from PSLR block elimination. -/
def pslrCongruentMatrix (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    Matrix (n ⊕ m) (n ⊕ m) R :=
  Matrix.fromBlocks (Aᵀ * A) 0 0 (negSchurComplement A B C)

/-- Definitional equation for `pslrCongruentMatrix`. -/
theorem pslrCongruentMatrix_def (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    pslrCongruentMatrix A B C = Matrix.fromBlocks (Aᵀ * A) 0 0 (negSchurComplement A B C) :=
  rfl

section BlockElimination

variable [Fintype m] [DecidableEq m]

/-- `pslrLeftShear A B` is always a unit. -/
theorem isUnit_pslrLeftShear (A : Matrix p n R) (B : Matrix m n R) :
    IsUnit (pslrLeftShear A B) :=
  (Matrix.blockLowerShearUnit (B * (Aᵀ * A)⁻¹)).isUnit

/-- `pslrRightShear A B` is always a unit. -/
theorem isUnit_pslrRightShear (A : Matrix p n R) (B : Matrix m n R) :
    IsUnit (pslrRightShear A B) :=
  (Matrix.blockUpperShearUnit (-((Aᵀ * A)⁻¹ * Bᵀ))).isUnit

/-- Determinant of `pslrLeftShear A B` equals `1`. -/
@[simp, grind =]
theorem det_pslrLeftShear (A : Matrix p n R) (B : Matrix m n R) :
    (pslrLeftShear A B).det = 1 :=
  Matrix.det_blockLowerShear _

/-- Determinant of `pslrRightShear A B` equals `1`. -/
@[simp, grind =]
theorem det_pslrRightShear (A : Matrix p n R) (B : Matrix m n R) :
    (pslrRightShear A B).det = 1 :=
  Matrix.det_blockUpperShear _

/-- Explicit inverse of `pslrLeftShear A B`. -/
@[simp, grind =]
theorem pslrLeftShear_inv (A : Matrix p n R) (B : Matrix m n R) :
    (pslrLeftShear A B)⁻¹ = Matrix.blockLowerShear (-(B * (Aᵀ * A)⁻¹)) := by
  apply Matrix.inv_eq_right_inv
  rw [pslrLeftShear_def, ← Matrix.blockLowerShear_add, add_neg_cancel, Matrix.blockLowerShear_zero]

/-- Explicit inverse of `pslrRightShear A B`. -/
@[simp, grind =]
theorem pslrRightShear_inv (A : Matrix p n R) (B : Matrix m n R) :
    (pslrRightShear A B)⁻¹ = Matrix.blockUpperShear ((Aᵀ * A)⁻¹ * Bᵀ) := by
  apply Matrix.inv_eq_right_inv
  rw [pslrRightShear_def, ← Matrix.blockUpperShear_add, neg_add_cancel, Matrix.blockUpperShear_zero]

/-- Block congruence diagonalizing `posSaddleMatrix`: `P * A_sad * Q = [[Aᵀ * A, 0], [0, S]]`. -/
theorem pslrLeftShear_mul_posSaddleMatrix_mul_pslrRightShear {A : Matrix p n R}
    (B : Matrix m n R) (C : Matrix m m R) (hATA : IsUnit (Aᵀ * A)) :
    pslrLeftShear A B * posSaddleMatrix A B C * pslrRightShear A B =
      pslrCongruentMatrix A B C := by
  have hAdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hATA
  have hC : (-B) * (Aᵀ * A)⁻¹ * (Aᵀ * A) = -B := by
    rw [Matrix.nonsing_inv_mul_cancel_right (Aᵀ * A) (-B) hAdet]
  have hB : (Aᵀ * A) * (Aᵀ * A)⁻¹ * Bᵀ = Bᵀ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left (Aᵀ * A) Bᵀ hAdet]
  have hdiag := Matrix.blockLowerShear_mul_fromBlocks_mul_blockUpperShear C hC hB
  simpa only [pslrLeftShear_def, posSaddleMatrix_def, pslrRightShear_def,
    pslrCongruentMatrix_def, negSchurComplement_def, Matrix.neg_mul, neg_neg,
    Matrix.genSchurComplement₁₁_def, sub_neg_eq_add] using hdiag

/-- Block congruence diagonalizing `negSaddleMatrix`:
`negSaddleLeftShear A B * negSaddleMatrix A B C * pslrRightShear A B =
  fromBlocks (Aᵀ * A) 0 0 (-negSchurComplement A B C)`. -/
theorem negSaddleLeftShear_mul_negSaddleMatrix_mul_pslrRightShear {A : Matrix p n R}
    (B : Matrix m n R) (C : Matrix m m R) (hATA : IsUnit (Aᵀ * A)) :
    negSaddleLeftShear A B * negSaddleMatrix A B C * pslrRightShear A B =
      Matrix.fromBlocks (Aᵀ * A) 0 0 (-negSchurComplement A B C) := by
  have hAdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hATA
  have hC : B * (Aᵀ * A)⁻¹ * (Aᵀ * A) = B :=
    Matrix.nonsing_inv_mul_cancel_right (Aᵀ * A) B hAdet
  have hB : (Aᵀ * A) * (Aᵀ * A)⁻¹ * Bᵀ = Bᵀ := by
    rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left (Aᵀ * A) Bᵀ hAdet]
  have hdiag := Matrix.blockLowerShear_mul_fromBlocks_mul_blockUpperShear (-C) hC hB
  simpa only [Matrix.genSchurComplement₁₁_def, negSaddleLeftShear_def, negSaddleMatrix_def,
    pslrRightShear_def, negSchurComplement_def, neg_add_rev, sub_eq_add_neg, add_comm] using hdiag

/-- Determinant factorization for `posSaddleMatrix`: `(posSaddleMatrix A B C).det =
(Aᵀ * A).det * (negSchurComplement A B C).det`. -/
theorem det_posSaddleMatrix {A : Matrix p n R} (B : Matrix m n R) (C : Matrix m m R)
    (hATA : IsUnit (Aᵀ * A)) :
    (posSaddleMatrix A B C).det = (Aᵀ * A).det * (negSchurComplement A B C).det := by
  have h := congrArg Matrix.det (pslrLeftShear_mul_posSaddleMatrix_mul_pslrRightShear B C hATA)
  rw [Matrix.det_mul, Matrix.det_mul, det_pslrLeftShear, det_pslrRightShear, one_mul, mul_one,
    pslrCongruentMatrix_def, Matrix.det_fromBlocks_zero₂₁] at h
  exact h

/-- `posSaddleMatrix A B C` is a unit if and only if `negSchurComplement A B C` is a unit
(assuming `IsUnit (Aᵀ * A)`). -/
theorem isUnit_posSaddleMatrix_iff {A : Matrix p n R} (B : Matrix m n R) (C : Matrix m m R)
    (hATA : IsUnit (Aᵀ * A)) :
    IsUnit (posSaddleMatrix A B C) ↔ IsUnit (negSchurComplement A B C) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_posSaddleMatrix B C hATA, IsUnit.mul_iff,
    Matrix.isUnit_iff_isUnit_det, ← Matrix.isUnit_iff_isUnit_det]
  exact and_iff_right hATA

/-- Action of `pslrLeftShear A B` on a partitioned vector `Sum.elim f g`. -/
theorem pslrLeftShear_mulVec (A : Matrix p n R) (B : Matrix m n R) (f : n → R) (g : m → R) :
    pslrLeftShear A B *ᵥ Sum.elim f g = Sum.elim f (g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)) := by
  rw [pslrLeftShear_def, Matrix.blockLowerShear_def, Matrix.fromBlocks_mulVec]
  ext (i | j)
  · simp
  · simp [Matrix.mulVec_mulVec, add_comm]

/-- Action of `(pslrRightShear A B)⁻¹` on a partitioned vector `Sum.elim x y`. -/
theorem pslrRightShear_inv_mulVec (A : Matrix p n R) (B : Matrix m n R) (x : n → R) (y : m → R) :
    (pslrRightShear A B)⁻¹ *ᵥ Sum.elim x y = Sum.elim (x + (Aᵀ * A)⁻¹ *ᵥ (Bᵀ *ᵥ y)) y := by
  rw [pslrRightShear_inv, Matrix.blockUpperShear_def, Matrix.fromBlocks_mulVec]
  ext (i | j)
  · simp [Matrix.mulVec_mulVec]
  · simp

end BlockElimination

section SystemEquivalence

variable [Fintype m]

/-- Action of `pslrCongruentMatrix A B C` on `(pslrRightShear A B)⁻¹ *ᵥ Sum.elim x y`. -/
theorem pslrCongruentMatrix_mulVec_pslrRightShear_inv [DecidableEq m] {A : Matrix p n R}
    (B : Matrix m n R) (C : Matrix m m R) (hATA : IsUnit (Aᵀ * A)) (x : n → R) (y : m → R) :
    pslrCongruentMatrix A B C *ᵥ ((pslrRightShear A B)⁻¹ *ᵥ Sum.elim x y) =
      Sum.elim ((Aᵀ * A) *ᵥ x + Bᵀ *ᵥ y) (negSchurComplement A B C *ᵥ y) := by
  have hAdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hATA
  rw [pslrRightShear_inv_mulVec, pslrCongruentMatrix_def, Matrix.fromBlocks_mulVec]
  ext (i | j)
  · simp [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv_cancel_left _ _ hAdet]
  · simp

/-- Block-eliminated linear-system equivalence for
`posSaddleMatrix A B C *ᵥ Sum.elim x y = Sum.elim f g` when `IsUnit (Aᵀ * A)`. -/
theorem posSaddleMatrix_mulVec_iff {A : Matrix p n R} (B : Matrix m n R) (C : Matrix m m R)
    (hATA : IsUnit (Aᵀ * A)) (x : n → R) (y : m → R) (f : n → R) (g : m → R) :
    posSaddleMatrix A B C *ᵥ Sum.elim x y = Sum.elim f g ↔
      (Aᵀ * A) *ᵥ x + Bᵀ *ᵥ y = f ∧
        negSchurComplement A B C *ᵥ y = g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f) := by
  have hAdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hATA
  have hSy : negSchurComplement A B C *ᵥ y = C *ᵥ y + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Bᵀ *ᵥ y)) := by
    simp [negSchurComplement_def, Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  constructor
  · intro h
    have h1 : (Aᵀ * A) *ᵥ x + Bᵀ *ᵥ y = f := by
      ext i
      simpa [posSaddleMatrix_def, Matrix.fromBlocks_mulVec] using congrFun h (Sum.inl i)
    have h2 : (-B) *ᵥ x + C *ᵥ y = g := by
      ext j
      simpa [posSaddleMatrix_def, Matrix.fromBlocks_mulVec] using congrFun h (Sum.inr j)
    refine ⟨h1, ?_⟩
    calc
      negSchurComplement A B C *ᵥ y
          = C *ᵥ y + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Bᵀ *ᵥ y)) := hSy
      _ = C *ᵥ y + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (f - (Aᵀ * A) *ᵥ x)) := by
              rw [← h1, add_sub_cancel_left]
      _ = C *ᵥ y + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f - x) := by
              rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAdet,
                Matrix.one_mulVec]
      _ = ((-B) *ᵥ x + C *ᵥ y) + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f) := by
              rw [Matrix.mulVec_sub, Matrix.neg_mulVec]; abel
      _ = g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f) := by rw [h2]
  · rintro ⟨h1, h2⟩
    rw [posSaddleMatrix_def, Matrix.fromBlocks_mulVec]
    ext (i | j)
    · simpa using congrFun h1 i
    · have hstep : B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Bᵀ *ᵥ y)) = B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f) - B *ᵥ x := by
        have hx : Bᵀ *ᵥ y = f - (Aᵀ * A) *ᵥ x := eq_sub_of_add_eq' h1
        have hcancel : (Aᵀ * A)⁻¹ *ᵥ ((Aᵀ * A) *ᵥ x) = x := by
          rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAdet, Matrix.one_mulVec]
        rw [hx, Matrix.mulVec_sub, Matrix.mulVec_sub, hcancel]
      have hS : C *ᵥ y - B *ᵥ x + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f) = g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f) := by
        calc
          C *ᵥ y - B *ᵥ x + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)
              = C *ᵥ y + (B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f) - B *ᵥ x) := by abel
          _ = C *ᵥ y + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ (Bᵀ *ᵥ y)) := by rw [← hstep]
          _ = negSchurComplement A B C *ᵥ y := hSy.symm
          _ = g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f) := h2
      have hrow : (-B) *ᵥ x + C *ᵥ y = g := by
        have hsub := add_right_cancel hS
        rw [Matrix.neg_mulVec, neg_add_eq_sub]
        exact hsub
      simpa using congrFun hrow j

/-- Closed-form unique solution of `posSaddleMatrix A B C *ᵥ Sum.elim x y = Sum.elim f g`
via Schur complement inversion and back-substitution when both `Aᵀ * A` and `S` are units. -/
theorem posSaddleMatrix_solution_eq [DecidableEq m] {A : Matrix p n R} (B : Matrix m n R)
    (C : Matrix m m R) (hATA : IsUnit (Aᵀ * A)) (hS : IsUnit (negSchurComplement A B C))
    (x : n → R) (y : m → R) (f : n → R) (g : m → R) :
    posSaddleMatrix A B C *ᵥ Sum.elim x y = Sum.elim f g ↔
      y = (negSchurComplement A B C)⁻¹ *ᵥ (g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)) ∧
        x = (Aᵀ * A)⁻¹ *ᵥ (f - Bᵀ *ᵥ y) := by
  have hAdet : IsUnit (Aᵀ * A).det := (Matrix.isUnit_iff_isUnit_det _).mp hATA
  have hSdet : IsUnit (negSchurComplement A B C).det := (Matrix.isUnit_iff_isUnit_det _).mp hS
  rw [posSaddleMatrix_mulVec_iff B C hATA]
  constructor
  · rintro ⟨h1, h2⟩
    have hy : y = (negSchurComplement A B C)⁻¹ *ᵥ (g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)) := by
      rw [← h2, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mulVec]
    have hx : x = (Aᵀ * A)⁻¹ *ᵥ (f - Bᵀ *ᵥ y) := by
      rw [← h1, add_sub_cancel_right, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hAdet,
        Matrix.one_mulVec]
    exact ⟨hy, hx⟩
  · rintro ⟨hy, hx⟩
    refine ⟨?_, ?_⟩
    · rw [hx, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAdet, Matrix.one_mulVec,
        sub_add_cancel]
    · rw [hy, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hSdet, Matrix.one_mulVec]

end SystemEquivalence

end BlockCongruence

/-! ### 3. Schur Complement Power Series Splitting and Remainder Formula -/

section SchurSplitting

variable {p m n R : Type*} [CommRing R] [Fintype p] [Fintype m] [Fintype n]
variable [DecidableEq m] [DecidableEq n]

/-- Iteration matrix `M = -C⁻¹ * B * (Aᵀ * A)⁻¹ * Bᵀ` in the Schur complement splitting
`S = C * (1 - M)`. -/
def schurIterMatrix (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) : Matrix m m R :=
  -C⁻¹ * B * (Aᵀ * A)⁻¹ * Bᵀ

/-- Definitional equation for `schurIterMatrix`. -/
theorem schurIterMatrix_def (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) :
    schurIterMatrix A B C = -C⁻¹ * B * (Aᵀ * A)⁻¹ * Bᵀ :=
  rfl

/-- Splitting `negSchurComplement A B C = C * (1 - schurIterMatrix A B C)` when `IsUnit C`. -/
theorem negSchurComplement_eq_mul_one_sub {A : Matrix p n R} (B : Matrix m n R)
    {C : Matrix m m R} (hC : IsUnit C) :
    negSchurComplement A B C = C * (1 - schurIterMatrix A B C) := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC
  rw [negSchurComplement_def, schurIterMatrix_def, Matrix.mul_sub, Matrix.mul_one]
  simp only [Matrix.neg_mul, Matrix.mul_neg, sub_neg_eq_add, Matrix.mul_assoc,
    ← Matrix.mul_assoc C C⁻¹ (B * _), Matrix.mul_nonsing_inv _ hCdet, Matrix.one_mul]

/-- Truncated power series approximation `∑ i ∈ range (k + 1), M ^ i * C⁻¹` of `S⁻¹`. -/
def pslrApproxSum (M C : Matrix m m R) (k : ℕ) : Matrix m m R :=
  ∑ i ∈ Finset.range (k + 1), M ^ i * C⁻¹

/-- Definitional equation for `pslrApproxSum`. -/
theorem pslrApproxSum_def (M C : Matrix m m R) (k : ℕ) :
    pslrApproxSum M C k = ∑ i ∈ Finset.range (k + 1), M ^ i * C⁻¹ :=
  rfl

/-- Exact truncation error operator `E_rr(k) = C * M ^ (k + 1) * C⁻¹`. -/
def pslrError (M C : Matrix m m R) (k : ℕ) : Matrix m m R :=
  C * M ^ (k + 1) * C⁻¹

/-- Definitional equation for `pslrError`. -/
theorem pslrError_def (M C : Matrix m m R) (k : ℕ) :
    pslrError M C k = C * M ^ (k + 1) * C⁻¹ :=
  rfl

/-- Finite telescoping identity `(1 - M) * ∑ i ∈ range (k + 1), M ^ i = 1 - M ^ (k + 1)` over any
matrix ring. -/
theorem one_sub_mul_sum_range (M : Matrix m m R) (k : ℕ) :
    (1 - M) * (∑ i ∈ Finset.range (k + 1), M ^ i) = 1 - M ^ (k + 1) := by
  induction k with
  | zero => simp [pow_one]
  | succ k ih =>
    rw [Finset.sum_range_succ, Matrix.mul_add, ih, Matrix.sub_mul, Matrix.one_mul, ← pow_succ']
    abel

/-- Exact remainder identity `1 - S * pslrApproxSum M C k = pslrError M C k` when `IsUnit C`. -/
theorem one_sub_negSchurComplement_mul_pslrApproxSum {A : Matrix p n R} (B : Matrix m n R)
    {C : Matrix m m R} (hC : IsUnit C) (k : ℕ) :
    1 - negSchurComplement A B C * pslrApproxSum (schurIterMatrix A B C) C k =
      pslrError (schurIterMatrix A B C) C k := by
  have hCdet : IsUnit C.det := (Matrix.isUnit_iff_isUnit_det _).mp hC
  let M := schurIterMatrix A B C
  have hsum : pslrApproxSum M C k = (∑ i ∈ Finset.range (k + 1), M ^ i) * C⁻¹ := by
    rw [pslrApproxSum_def, Finset.sum_mul]
  rw [negSchurComplement_eq_mul_one_sub B hC, hsum, Matrix.mul_assoc C (1 - M),
    ← Matrix.mul_assoc (1 - M) (∑ i ∈ Finset.range (k + 1), M ^ i) C⁻¹,
    one_sub_mul_sum_range, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub,
    Matrix.mul_nonsing_inv _ hCdet, pslrError_def]
  simp only [Matrix.mul_assoc]
  abel

/-- Equivalent product form of the remainder identity:
`S * pslrApproxSum M C k = 1 - pslrError M C k`. -/
theorem negSchurComplement_mul_pslrApproxSum {A : Matrix p n R} (B : Matrix m n R)
    {C : Matrix m m R} (hC : IsUnit C) (k : ℕ) :
    negSchurComplement A B C * pslrApproxSum (schurIterMatrix A B C) C k =
      1 - pslrError (schurIterMatrix A B C) C k := by
  have h := one_sub_negSchurComplement_mul_pslrApproxSum (A := A) B hC k
  rw [← h]
  abel

/-- Unconditional finite factorization: assuming `IsUnit C` and
`IsUnit (1 - pslrError M C k)`, `negSchurComplement A B C` is automatically a unit and
`S⁻¹ = pslrApproxSum M C k * (1 - pslrError M C k)⁻¹`. -/
theorem negSchurComplement_inv_eq_pslrApproxSum_mul {A : Matrix p n R} (B : Matrix m n R)
    {C : Matrix m m R} (hC : IsUnit C) {k : ℕ}
    (hE : IsUnit (1 - pslrError (schurIterMatrix A B C) C k)) :
    IsUnit (negSchurComplement A B C) ∧
      (negSchurComplement A B C)⁻¹ =
        pslrApproxSum (schurIterMatrix A B C) C k *
          (1 - pslrError (schurIterMatrix A B C) C k)⁻¹ := by
  have hEdet : IsUnit (1 - pslrError (schurIterMatrix A B C) C k).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hE
  have hmul : negSchurComplement A B C *
      (pslrApproxSum (schurIterMatrix A B C) C k *
        (1 - pslrError (schurIterMatrix A B C) C k)⁻¹) = 1 := by
    rw [← Matrix.mul_assoc, negSchurComplement_mul_pslrApproxSum B hC k,
      Matrix.mul_nonsing_inv _ hEdet]
  have hunitS : IsUnit (negSchurComplement A B C) := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact ⟨⟨_, _, hdet, by rw [mul_comm, hdet]⟩, rfl⟩
  exact ⟨hunitS, Matrix.inv_eq_right_inv hmul⟩

end SchurSplitting

/-! ### 4. Low-Rank Woodbury Correction -/

section LowRankWoodbury

variable {p m n rk R : Type*} [CommRing R]

/-- Low-rank capacitance correction `G_{r_k} = (1 - H)⁻¹ - 1`. -/
def pslrWoodburyCap [Fintype rk] [DecidableEq rk] (H : Matrix rk rk R) : Matrix rk rk R :=
  (1 - H)⁻¹ - 1

/-- Definitional equation for `pslrWoodburyCap`. -/
theorem pslrWoodburyCap_def [Fintype rk] [DecidableEq rk] (H : Matrix rk rk R) :
    pslrWoodburyCap H = (1 - H)⁻¹ - 1 :=
  rfl

/-- Woodbury correction factor `1 + V * pslrWoodburyCap H * Vᵀ`. -/
def pslrLowRankFactor [Fintype rk] [DecidableEq m] [DecidableEq rk]
    (V : Matrix m rk R) (H : Matrix rk rk R) : Matrix m m R :=
  1 + V * pslrWoodburyCap H * Vᵀ

/-- Definitional equation for `pslrLowRankFactor`. -/
theorem pslrLowRankFactor_def [Fintype rk] [DecidableEq m] [DecidableEq rk]
    (V : Matrix m rk R) (H : Matrix rk rk R) :
    pslrLowRankFactor V H = 1 + V * pslrWoodburyCap H * Vᵀ :=
  rfl

/-- Approximate inverse `S_{app}⁻¹ = pslrApproxSum M C k * (1 - V * H * Vᵀ)⁻¹`. -/
def pslrApproxSchurInv [Fintype p] [Fintype m] [Fintype n] [Fintype rk]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) (k : ℕ)
    (V : Matrix m rk R) (H : Matrix rk rk R) : Matrix m m R :=
  pslrApproxSum (schurIterMatrix A B C) C k * (1 - V * H * Vᵀ)⁻¹

/-- Definitional equation for `pslrApproxSchurInv`. -/
theorem pslrApproxSchurInv_def [Fintype p] [Fintype m] [Fintype n] [Fintype rk]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) (k : ℕ)
    (V : Matrix m rk R) (H : Matrix rk rk R) :
    pslrApproxSchurInv A B C k V H =
      pslrApproxSum (schurIterMatrix A B C) C k * (1 - V * H * Vᵀ)⁻¹ :=
  rfl

variable [Fintype m] [Fintype rk] [DecidableEq m] [DecidableEq rk]

/-- Bidirectional invertibility for `1 - V * H * Vᵀ` when `Vᵀ * V = 1`:
`IsUnit (1 - V * H * Vᵀ) ↔ IsUnit (1 - H)`. -/
theorem isUnit_one_sub_mul_mul_transpose_iff {V : Matrix m rk R} (H : Matrix rk rk R)
    (hV : Vᵀ * V = 1) :
    IsUnit ((1 : Matrix m m R) - V * H * Vᵀ) ↔ IsUnit ((1 : Matrix rk rk R) - H) := by
  have h1 : (1 : Matrix m m R) - V * H * Vᵀ = 1 + V * (-H * Vᵀ) := by
    simp [sub_eq_add_neg, Matrix.mul_assoc]
  have h2 : (1 : Matrix rk rk R) + (-H * Vᵀ) * (1 : Matrix m m R)⁻¹ * V = 1 - H := by
    simp [inv_one, Matrix.mul_assoc, hV, sub_eq_add_neg]
  rw [h1, Matrix.isUnit_add_mul_iff V (-H * Vᵀ) isUnit_one, h2]

/-- Exact Woodbury inverse formula when `Vᵀ * V = 1` and `IsUnit (1 - H)`:
`(1 - V * H * Vᵀ)⁻¹ = 1 + V * ((1 - H)⁻¹ - 1) * Vᵀ`. -/
theorem one_sub_mul_mul_transpose_inv_eq {V : Matrix m rk R} {H : Matrix rk rk R}
    (hV : Vᵀ * V = 1) (hH : IsUnit ((1 : Matrix rk rk R) - H)) :
    ((1 : Matrix m m R) - V * H * Vᵀ)⁻¹ = pslrLowRankFactor V H := by
  have h1 : (1 : Matrix m m R) - V * H * Vᵀ = 1 + V * (-H * Vᵀ) := by
    simp [sub_eq_add_neg, Matrix.mul_assoc]
  have hC : (1 : Matrix rk rk R) + (-H * Vᵀ) * (1 : Matrix m m R)⁻¹ * V = 1 - H := by
    simp [inv_one, Matrix.mul_assoc, hV, sub_eq_add_neg]
  have hHdet : IsUnit ((1 : Matrix rk rk R) - H).det := (Matrix.isUnit_iff_isUnit_det _).mp hH
  have hcap : -((1 - H)⁻¹ * (-H)) = pslrWoodburyCap H := by
    rw [pslrWoodburyCap_def, Matrix.mul_neg, neg_neg]
    calc
      (1 - H)⁻¹ * H = (1 - H)⁻¹ * (1 - (1 - H)) := by simp
      _ = (1 - H)⁻¹ * 1 - (1 - H)⁻¹ * (1 - H) := Matrix.mul_sub _ _ _
      _ = (1 - H)⁻¹ - 1 := by rw [Matrix.mul_one, Matrix.nonsing_inv_mul _ hHdet]
  have hw := Matrix.woodbury_inv_add_mul (A₁ := (1 : Matrix m m R)) (A₂ := V)
    (A₄ := -H * Vᵀ) isUnit_one (by rwa [hC])
  simp only [inv_one, Matrix.one_mul, Matrix.mul_one] at hw hC
  rw [← h1, hC] at hw
  rw [hw, pslrLowRankFactor_def]
  calc
    1 - V * (1 - H)⁻¹ * (-H * Vᵀ)
        = 1 + V * (-((1 - H)⁻¹ * (-H))) * Vᵀ := by
          simp only [sub_eq_add_neg, Matrix.mul_assoc, Matrix.neg_mul, Matrix.mul_neg]
    _ = 1 + V * pslrWoodburyCap H * Vᵀ := by rw [hcap]

/-- Full Woodbury expression for `pslrApproxSchurInv`. -/
theorem pslrApproxSchurInv_eq_woodbury [Fintype p] [Fintype n] [DecidableEq n]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R) (k : ℕ)
    {V : Matrix m rk R} {H : Matrix rk rk R} (hV : Vᵀ * V = 1)
    (hH : IsUnit ((1 : Matrix rk rk R) - H)) :
    pslrApproxSchurInv A B C k V H =
      pslrApproxSum (schurIterMatrix A B C) C k * pslrLowRankFactor V H := by
  rw [pslrApproxSchurInv_def, one_sub_mul_mul_transpose_inv_eq hV hH]

end LowRankWoodbury

/-! ### 5. Perturbation Accuracy Bound (Theorem 2.2) -/

section Theorem22

variable {p m n rk R : Type*}

/-- Approximation residual `X(k, r_k) = E_rr(k) - V * H * Vᵀ`. -/
def pslrErrDiff [CommRing R] [Fintype p] [Fintype m] [Fintype n] [Fintype rk]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R)
    (k : ℕ) (V : Matrix m rk R) (H : Matrix rk rk R) : Matrix m m R :=
  pslrError (schurIterMatrix A B C) C k - V * H * Vᵀ

/-- Definitional equation for `pslrErrDiff`. -/
theorem pslrErrDiff_def [CommRing R] [Fintype p] [Fintype m] [Fintype n] [Fintype rk]
    [DecidableEq m] [DecidableEq n]
    (A : Matrix p n R) (B : Matrix m n R) (C : Matrix m m R)
    (k : ℕ) (V : Matrix m rk R) (H : Matrix rk rk R) :
    pslrErrDiff A B C k V H = pslrError (schurIterMatrix A B C) C k - V * H * Vᵀ :=
  rfl

/-- Low-rank perturbed identity matrix `Z(r_k) = 1 - V * H * Vᵀ`. -/
def pslrApproxFilter [CommRing R] [Fintype rk] [DecidableEq m]
    (V : Matrix m rk R) (H : Matrix rk rk R) : Matrix m m R :=
  1 - V * H * Vᵀ

/-- Definitional equation for `pslrApproxFilter`. -/
theorem pslrApproxFilter_def [CommRing R] [Fintype rk] [DecidableEq m]
    (V : Matrix m rk R) (H : Matrix rk rk R) :
    pslrApproxFilter V H = 1 - V * H * Vᵀ :=
  rfl

variable [Fintype p] [Fintype m] [Fintype n] [Fintype rk] [DecidableEq m] [DecidableEq n]

/-- Algebraic perturbation identity: `S⁻¹ - S_{app}⁻¹ = S⁻¹ * X(k, r_k) * Z(r_k)⁻¹`. -/
theorem negSchurComplement_inv_sub_pslrApproxSchurInv [CommRing R]
    {A : Matrix p n R} {B : Matrix m n R} {C : Matrix m m R} (hC : IsUnit C) {k : ℕ}
    {V : Matrix m rk R} {H : Matrix rk rk R}
    (hE : IsUnit (1 - pslrError (schurIterMatrix A B C) C k))
    (hZ : IsUnit (pslrApproxFilter V H)) :
    (negSchurComplement A B C)⁻¹ - pslrApproxSchurInv A B C k V H =
      (negSchurComplement A B C)⁻¹ * pslrErrDiff A B C k V H * (pslrApproxFilter V H)⁻¹ := by
  have hS := (negSchurComplement_inv_eq_pslrApproxSum_mul B hC hE).2
  have hdiff : pslrApproxFilter V H - (1 - pslrError (schurIterMatrix A B C) C k) =
      pslrErrDiff A B C k V H := by
    rw [pslrApproxFilter_def, pslrErrDiff_def]
    abel
  calc
    (negSchurComplement A B C)⁻¹ - pslrApproxSchurInv A B C k V H
        = pslrApproxSum (schurIterMatrix A B C) C k *
            ((1 - pslrError (schurIterMatrix A B C) C k)⁻¹ - (pslrApproxFilter V H)⁻¹) := by
          rw [hS, pslrApproxSchurInv_def, pslrApproxFilter_def, Matrix.mul_sub]
    _ = pslrApproxSum (schurIterMatrix A B C) C k *
          ((1 - pslrError (schurIterMatrix A B C) C k)⁻¹ *
            (pslrApproxFilter V H - (1 - pslrError (schurIterMatrix A B C) C k)) *
            (pslrApproxFilter V H)⁻¹) := by
          rw [Matrix.inv_sub_inv (iff_of_true hE hZ)]
    _ = (negSchurComplement A B C)⁻¹ * pslrErrDiff A B C k V H * (pslrApproxFilter V H)⁻¹ := by
          rw [hdiff, hS]
          simp only [Matrix.mul_assoc]

/-- Multiplicative perturbation accuracy bound for any submultiplicative matrix norm
`N : RingNorm (Matrix m m ℝ)`:
`N (S⁻¹ - S_{app}⁻¹) ≤ N S⁻¹ * N X(k, r_k) * N (Z(r_k)⁻¹)`. -/
theorem ringNorm_negSchurComplement_inv_sub_pslrApprox_le
    (N : RingNorm (Matrix m m ℝ)) {A : Matrix p n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hC : IsUnit C) {k : ℕ} {V : Matrix m rk ℝ} {H : Matrix rk rk ℝ}
    (hE : IsUnit (1 - pslrError (schurIterMatrix A B C) C k))
    (hZ : IsUnit (pslrApproxFilter V H)) :
    N ((negSchurComplement A B C)⁻¹ - pslrApproxSchurInv A B C k V H) ≤
      N (negSchurComplement A B C)⁻¹ * N (pslrErrDiff A B C k V H) *
        N (pslrApproxFilter V H)⁻¹ := by
  rw [negSchurComplement_inv_sub_pslrApproxSchurInv hC hE hZ]
  calc
    N ((negSchurComplement A B C)⁻¹ * pslrErrDiff A B C k V H * (pslrApproxFilter V H)⁻¹)
        ≤ N ((negSchurComplement A B C)⁻¹ * pslrErrDiff A B C k V H) *
            N (pslrApproxFilter V H)⁻¹ := map_mul_le_mul N _ _
    _ ≤ (N (negSchurComplement A B C)⁻¹ * N (pslrErrDiff A B C k V H)) *
          N (pslrApproxFilter V H)⁻¹ :=
        mul_le_mul_of_nonneg_right (map_mul_le_mul N _ _) (apply_nonneg N _)

/-- Relative perturbation accuracy bound for `S⁻¹`: for any nonempty index type `m` and any
submultiplicative matrix norm `N : RingNorm (Matrix m m ℝ)`,
`N (S⁻¹ - S_{app}⁻¹) / N S⁻¹ ≤ N X(k, r_k) * N (Z(r_k)⁻¹)`. -/
theorem ringNorm_negSchurComplement_inv_sub_pslrApprox_div_le [Nonempty m]
    (N : RingNorm (Matrix m m ℝ)) {A : Matrix p n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hC : IsUnit C) {k : ℕ} {V : Matrix m rk ℝ} {H : Matrix rk rk ℝ}
    (hE : IsUnit (1 - pslrError (schurIterMatrix A B C) C k))
    (hZ : IsUnit (pslrApproxFilter V H)) :
    N ((negSchurComplement A B C)⁻¹ - pslrApproxSchurInv A B C k V H) /
        N (negSchurComplement A B C)⁻¹ ≤
      N (pslrErrDiff A B C k V H) * N (pslrApproxFilter V H)⁻¹ := by
  have hS : IsUnit (negSchurComplement A B C) :=
    (negSchurComplement_inv_eq_pslrApproxSum_mul B hC hE).1
  have hSinv_ne : (negSchurComplement A B C)⁻¹ ≠ 0 := by
    intro h0
    have h1 : (negSchurComplement A B C)⁻¹ * negSchurComplement A B C = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hS)
    rw [h0, Matrix.zero_mul] at h1
    have h00 := congrFun₂ h1 (Classical.arbitrary m) (Classical.arbitrary m)
    simp at h00
  have hpos : 0 < N (negSchurComplement A B C)⁻¹ :=
    lt_of_le_of_ne (apply_nonneg N _) (Ne.symm (mt (map_eq_zero_iff_eq_zero N).mp hSinv_ne))
  rw [div_le_iff₀ hpos]
  calc
    N ((negSchurComplement A B C)⁻¹ - pslrApproxSchurInv A B C k V H)
        ≤ N (negSchurComplement A B C)⁻¹ * N (pslrErrDiff A B C k V H) *
            N (pslrApproxFilter V H)⁻¹ :=
          ringNorm_negSchurComplement_inv_sub_pslrApprox_le N hC hE hZ
    _ = N (pslrErrDiff A B C k V H) * N (pslrApproxFilter V H)⁻¹ *
          N (negSchurComplement A B C)⁻¹ := by ring

private noncomputable def matrixRingNorm (instNorm : Norm (Matrix m m ℝ))
    (h0 : @norm (Matrix m m ℝ) instNorm 0 = 0)
    (hadd : ∀ A B : Matrix m m ℝ,
      @norm (Matrix m m ℝ) instNorm (A + B) ≤
        @norm (Matrix m m ℝ) instNorm A + @norm (Matrix m m ℝ) instNorm B)
    (hneg : ∀ A : Matrix m m ℝ,
      @norm (Matrix m m ℝ) instNorm (-A) = @norm (Matrix m m ℝ) instNorm A)
    (hmul : ∀ A B : Matrix m m ℝ,
      @norm (Matrix m m ℝ) instNorm (A * B) ≤
        @norm (Matrix m m ℝ) instNorm A * @norm (Matrix m m ℝ) instNorm B)
    (heq0 : ∀ A : Matrix m m ℝ, @norm (Matrix m m ℝ) instNorm A = 0 → A = 0) :
    RingNorm (Matrix m m ℝ) where
  toFun := @norm (Matrix m m ℝ) instNorm
  map_zero' := h0
  add_le' := hadd
  neg' := hneg
  mul_le' := hmul
  eq_zero_of_map_eq_zero' := heq0

open scoped Matrix.Norms.L2Operator in
/-- Relative perturbation accuracy bound specialized to the `ℓ²` operator norm
(`Matrix.Norms.L2Operator`). -/
theorem l2OpNorm_negSchurComplement_inv_sub_pslrApprox_div_le [Nonempty m]
    {A : Matrix p n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hC : IsUnit C) {k : ℕ} {V : Matrix m rk ℝ} {H : Matrix rk rk ℝ}
    (hE : IsUnit (1 - pslrError (schurIterMatrix A B C) C k))
    (hZ : IsUnit (pslrApproxFilter V H)) :
    ‖(negSchurComplement A B C)⁻¹ - pslrApproxSchurInv A B C k V H‖ /
        ‖(negSchurComplement A B C)⁻¹‖ ≤
      ‖pslrErrDiff A B C k V H‖ * ‖(pslrApproxFilter V H)⁻¹‖ :=
  ringNorm_negSchurComplement_inv_sub_pslrApprox_div_le
    (matrixRingNorm inferInstance norm_zero norm_add_le norm_neg
      Matrix.l2_opNorm_mul fun _ h ↦ norm_eq_zero.mp h)
    hC hE hZ

open scoped Matrix.Norms.Operator in
/-- Relative perturbation accuracy bound specialized to the `L∞` operator norm
(`Matrix.Norms.Operator`). -/
theorem operatorNorm_negSchurComplement_inv_sub_pslrApprox_div_le [Nonempty m]
    {A : Matrix p n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hC : IsUnit C) {k : ℕ} {V : Matrix m rk ℝ} {H : Matrix rk rk ℝ}
    (hE : IsUnit (1 - pslrError (schurIterMatrix A B C) C k))
    (hZ : IsUnit (pslrApproxFilter V H)) :
    ‖(negSchurComplement A B C)⁻¹ - pslrApproxSchurInv A B C k V H‖ /
        ‖(negSchurComplement A B C)⁻¹‖ ≤
      ‖pslrErrDiff A B C k V H‖ * ‖(pslrApproxFilter V H)⁻¹‖ :=
  ringNorm_negSchurComplement_inv_sub_pslrApprox_div_le
    (matrixRingNorm inferInstance norm_zero norm_add_le norm_neg
      Matrix.linfty_opNorm_mul fun _ h ↦ norm_eq_zero.mp h)
    hC hE hZ

open scoped Matrix.Norms.Frobenius in
/-- Relative perturbation accuracy bound specialized to the Frobenius norm
(`Matrix.Norms.Frobenius`). -/
theorem frobeniusNorm_negSchurComplement_inv_sub_pslrApprox_div_le [Nonempty m]
    {A : Matrix p n ℝ} {B : Matrix m n ℝ} {C : Matrix m m ℝ}
    (hC : IsUnit C) {k : ℕ} {V : Matrix m rk ℝ} {H : Matrix rk rk ℝ}
    (hE : IsUnit (1 - pslrError (schurIterMatrix A B C) C k))
    (hZ : IsUnit (pslrApproxFilter V H)) :
    ‖(negSchurComplement A B C)⁻¹ - pslrApproxSchurInv A B C k V H‖ /
        ‖(negSchurComplement A B C)⁻¹‖ ≤
      ‖pslrErrDiff A B C k V H‖ * ‖(pslrApproxFilter V H)⁻¹‖ :=
  ringNorm_negSchurComplement_inv_sub_pslrApprox_div_le
    (matrixRingNorm inferInstance norm_zero norm_add_le norm_neg
      Matrix.frobenius_norm_mul fun _ h ↦ norm_eq_zero.mp h)
    hC hE hZ

end Theorem22

/-! ### 6. Neumann Series Convergence and Error Analysis (Section 2.2) -/

section ErrorAnalysis

private theorem pslr_ringInverse_convergence_and_error_bound {R : Type*} [NormedRing R]
    [HasSummableGeomSeries R] {M C : R} (hC : IsUnit C) (hM : ‖M‖ < 1) (k : ℕ) :
    IsUnit (C * (1 - M)) ∧
      HasSum (fun i : ℕ ↦ M ^ i * Ring.inverse C) (Ring.inverse (C * (1 - M))) ∧
      Ring.inverse (C * (1 - M)) =
        (∑ i ∈ Finset.range (k + 1), M ^ i * Ring.inverse C) +
          ∑' i : ℕ, M ^ (k + 1 + i) * Ring.inverse C ∧
      ‖Ring.inverse (C * (1 - M)) - ∑ i ∈ Finset.range (k + 1), M ^ i * Ring.inverse C‖ ≤
        ‖M‖ ^ (k + 1) * ‖Ring.inverse C‖ / (1 - ‖M‖) := by
  have h1M : IsUnit (1 - M) := IsUnit.one_sub_of_norm_lt_one hM
  obtain ⟨uC, rfl⟩ := hC
  obtain ⟨uM, huM⟩ := h1M
  have hS : IsUnit ((uC : R) * (1 - M)) := by
    rw [← huM]
    exact (uC * uM).isUnit
  have hinv : Ring.inverse (1 - M) * Ring.inverse (uC : R) =
      Ring.inverse ((uC : R) * (1 - M)) := by
    rw [← huM, Ring.inverse_unit, Ring.inverse_unit, ← Units.val_mul, ← mul_inv_rev]
    exact (Ring.inverse_unit (uC * uM)).symm
  have hhs : HasSum (fun i : ℕ ↦ M ^ i * Ring.inverse (uC : R))
      (Ring.inverse ((uC : R) * (1 - M))) := by
    simpa only [hinv] using (hasSum_geom_series_inverse M hM).mul_right (Ring.inverse (uC : R))
  have hsplit : Ring.inverse ((uC : R) * (1 - M)) =
      (∑ i ∈ Finset.range (k + 1), M ^ i * Ring.inverse (uC : R)) +
        ∑' i : ℕ, M ^ (k + 1 + i) * Ring.inverse (uC : R) := by
    have hsum := (hhs.summable.sum_add_tsum_nat_add (k + 1)).symm
    rw [hhs.tsum_eq] at hsum
    simpa only [add_comm _ (k + 1)] using hsum
  have hsub : Ring.inverse ((uC : R) * (1 - M)) -
      ∑ i ∈ Finset.range (k + 1), M ^ i * Ring.inverse (uC : R) =
      ∑' i : ℕ, M ^ (k + 1 + i) * Ring.inverse (uC : R) := sub_eq_of_eq_add' hsplit
  have hbound : ∀ i : ℕ, ‖M ^ (k + 1 + i) * Ring.inverse (uC : R)‖ ≤
      ‖M‖ ^ (k + 1 + i) * ‖Ring.inverse (uC : R)‖ := fun i ↦ by
    calc
      ‖M ^ (k + 1 + i) * Ring.inverse (uC : R)‖
          ≤ ‖M ^ (k + 1 + i)‖ * ‖Ring.inverse (uC : R)‖ := norm_mul_le _ _
      _ ≤ ‖M‖ ^ (k + 1 + i) * ‖Ring.inverse (uC : R)‖ := by
          gcongr
          exact norm_pow_le' M (by omega : 0 < k + 1 + i)
  have hgeo : HasSum (fun i : ℕ ↦ ‖M‖ ^ (k + 1 + i) * ‖Ring.inverse (uC : R)‖)
      (‖M‖ ^ (k + 1) * ‖Ring.inverse (uC : R)‖ / (1 - ‖M‖)) := by
    have hg := (hasSum_geometric_of_lt_one (norm_nonneg M) hM).mul_right
      (‖M‖ ^ (k + 1) * ‖Ring.inverse (uC : R)‖)
    convert hg.congr_fun (fun i ↦ ?_) using 1
    · rw [div_eq_inv_mul]
    · rw [pow_add]
      ring
  refine ⟨hS, hhs, hsplit, ?_⟩
  rw [hsub]
  exact tsum_of_norm_bounded hgeo hbound

section OperatorNormAnalysis

open scoped Matrix.Norms.Operator

variable {p m n : Type*} [Fintype p] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Under the `L∞` operator norm, `‖schurIterMatrix A B C‖ < 1` and `IsUnit C` imply that
`negSchurComplement A B C` is a unit, the Neumann series `∑' i, M ^ i * C⁻¹` sums to `S⁻¹`,
`S⁻¹` splits into the `(k + 1)`-term sum plus tail, and
`‖S⁻¹ - pslrApproxSum M C k‖ ≤ ‖M‖ ^ (k + 1) * ‖C⁻¹‖ / (1 - ‖M‖)`. -/
theorem operatorNorm_pslr_convergence_and_error_bound {A : Matrix p n ℝ} {B : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hC : IsUnit C) (hM : ‖schurIterMatrix A B C‖ < 1) (k : ℕ) :
    IsUnit (negSchurComplement A B C) ∧
      HasSum (fun i : ℕ ↦ schurIterMatrix A B C ^ i * C⁻¹) (negSchurComplement A B C)⁻¹ ∧
      (negSchurComplement A B C)⁻¹ = pslrApproxSum (schurIterMatrix A B C) C k +
        ∑' i : ℕ, schurIterMatrix A B C ^ (k + 1 + i) * C⁻¹ ∧
      ‖(negSchurComplement A B C)⁻¹ - pslrApproxSum (schurIterMatrix A B C) C k‖ ≤
        ‖schurIterMatrix A B C‖ ^ (k + 1) * ‖C⁻¹‖ / (1 - ‖schurIterMatrix A B C‖) := by
  have h := pslr_ringInverse_convergence_and_error_bound hC hM k
  simp only [← negSchurComplement_eq_mul_one_sub B hC, ← Matrix.nonsing_inv_eq_ringInverse,
    ← pslrApproxSum_def] at h
  exact h

end OperatorNormAnalysis

section L2OpNormAnalysis

open scoped Matrix.Norms.L2Operator

variable {p m n : Type*} [Fintype p] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Under the `ℓ²` operator norm, `‖schurIterMatrix A B C‖ < 1` and `IsUnit C` imply
convergence of the Neumann series and the truncated remainder bound
`‖S⁻¹ - pslrApproxSum M C k‖ ≤ ‖M‖ ^ (k + 1) * ‖C⁻¹‖ / (1 - ‖M‖)`. -/
theorem l2OpNorm_pslr_convergence_and_error_bound {A : Matrix p n ℝ} {B : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hC : IsUnit C) (hM : ‖schurIterMatrix A B C‖ < 1) (k : ℕ) :
    IsUnit (negSchurComplement A B C) ∧
      HasSum (fun i : ℕ ↦ schurIterMatrix A B C ^ i * C⁻¹) (negSchurComplement A B C)⁻¹ ∧
      (negSchurComplement A B C)⁻¹ = pslrApproxSum (schurIterMatrix A B C) C k +
        ∑' i : ℕ, schurIterMatrix A B C ^ (k + 1 + i) * C⁻¹ ∧
      ‖(negSchurComplement A B C)⁻¹ - pslrApproxSum (schurIterMatrix A B C) C k‖ ≤
        ‖schurIterMatrix A B C‖ ^ (k + 1) * ‖C⁻¹‖ / (1 - ‖schurIterMatrix A B C‖) := by
  have := FiniteDimensional.completeSpace ℝ (Matrix m m ℝ)
  have h := pslr_ringInverse_convergence_and_error_bound hC hM k
  simp only [← negSchurComplement_eq_mul_one_sub B hC,
    ← Matrix.nonsing_inv_eq_ringInverse, ← pslrApproxSum_def] at h
  exact h

end L2OpNormAnalysis

section FrobeniusNormAnalysis

open scoped Matrix.Norms.Frobenius

variable {p m n : Type*} [Fintype p] [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]

/-- Under the Frobenius norm (even though `‖1‖ = √(card m)` when `m` is nonempty),
`‖schurIterMatrix A B C‖ < 1` and `IsUnit C` imply convergence of the Neumann series and the
truncated remainder bound `‖S⁻¹ - pslrApproxSum M C k‖ ≤ ‖M‖ ^ (k + 1) * ‖C⁻¹‖ / (1 - ‖M‖)`. -/
theorem frobeniusNorm_pslr_convergence_and_error_bound {A : Matrix p n ℝ} {B : Matrix m n ℝ}
    {C : Matrix m m ℝ} (hC : IsUnit C) (hM : ‖schurIterMatrix A B C‖ < 1) (k : ℕ) :
    IsUnit (negSchurComplement A B C) ∧
      HasSum (fun i : ℕ ↦ schurIterMatrix A B C ^ i * C⁻¹) (negSchurComplement A B C)⁻¹ ∧
      (negSchurComplement A B C)⁻¹ = pslrApproxSum (schurIterMatrix A B C) C k +
        ∑' i : ℕ, schurIterMatrix A B C ^ (k + 1 + i) * C⁻¹ ∧
      ‖(negSchurComplement A B C)⁻¹ - pslrApproxSum (schurIterMatrix A B C) C k‖ ≤
        ‖schurIterMatrix A B C‖ ^ (k + 1) * ‖C⁻¹‖ / (1 - ‖schurIterMatrix A B C‖) := by
  have := FiniteDimensional.completeSpace ℝ (Matrix m m ℝ)
  have h := pslr_ringInverse_convergence_and_error_bound hC hM k
  simp only [← negSchurComplement_eq_mul_one_sub B hC,
    ← Matrix.nonsing_inv_eq_ringInverse, ← pslrApproxSum_def] at h
  exact h

end FrobeniusNormAnalysis

end ErrorAnalysis

/-! ### 7. The Pinv Method (Section 2.3 / Theorem 2.3) -/

section PinvMethod

variable {n rk R : Type*} [CommRing R]

/-- Pinv low-rank inverse approximation `(∑ i ∈ range (k + 1), F ^ i) * pslrLowRankFactor V H`. -/
def pinvApproxInv [Fintype n] [Fintype rk] [DecidableEq n] [DecidableEq rk]
    (F : Matrix n n R) (k : ℕ) (V : Matrix n rk R) (H : Matrix rk rk R) : Matrix n n R :=
  (∑ i ∈ Finset.range (k + 1), F ^ i) * pslrLowRankFactor V H

/-- Definitional equation for `pinvApproxInv`. -/
theorem pinvApproxInv_def [Fintype n] [Fintype rk] [DecidableEq n] [DecidableEq rk]
    (F : Matrix n n R) (k : ℕ) (V : Matrix n rk R) (H : Matrix rk rk R) :
    pinvApproxInv F k V H = (∑ i ∈ Finset.range (k + 1), F ^ i) * pslrLowRankFactor V H :=
  rfl

variable [Fintype n] [Fintype rk] [DecidableEq n] [DecidableEq rk]

/-- Invertibility and remainder factorization of `A = 1 - F`: if `F ^ (k + 1) = V * H * Vᵀ` with
`Vᵀ * V = 1` and `IsUnit (1 - H)`, then `1 - F ^ (k + 1)` and `A` are automatically units (with
no spectral-radius bound on `F`) and `A⁻¹ = (∑ i ∈ range (k + 1), F ^ i) * (1 - F ^ (k + 1))⁻¹`. -/
theorem pinv_isUnit_of_pow_eq_woodbury {A F : Matrix n n R} (hAF : A = 1 - F) (k : ℕ)
    {V : Matrix n rk R} {H : Matrix rk rk R} (hFpow : F ^ (k + 1) = V * H * Vᵀ)
    (hV : Vᵀ * V = 1) (hH : IsUnit ((1 : Matrix rk rk R) - H)) :
    IsUnit (1 - F ^ (k + 1)) ∧ IsUnit A ∧
      A⁻¹ = (∑ i ∈ Finset.range (k + 1), F ^ i) * (1 - F ^ (k + 1))⁻¹ := by
  have hunitPow : IsUnit (1 - F ^ (k + 1)) := by
    rw [hFpow]
    exact (isUnit_one_sub_mul_mul_transpose_iff H hV).mpr hH
  have hdetPow : IsUnit (1 - F ^ (k + 1)).det := (Matrix.isUnit_iff_isUnit_det _).mp hunitPow
  have hmul : A * ((∑ i ∈ Finset.range (k + 1), F ^ i) * (1 - F ^ (k + 1))⁻¹) = 1 := by
    rw [hAF, ← Matrix.mul_assoc, one_sub_mul_sum_range, Matrix.mul_nonsing_inv _ hdetPow]
  have hunitA : IsUnit A := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact ⟨⟨_, _, hdet, by rw [mul_comm, hdet]⟩, rfl⟩
  exact ⟨hunitPow, hunitA, Matrix.inv_eq_right_inv hmul⟩

/-- Woodbury closed-form inverse for `A = 1 - F`: under `F ^ (k + 1) = V * H * Vᵀ`,
`Vᵀ * V = 1`, and `IsUnit (1 - H)`,
`A⁻¹ = (∑ i ∈ range (k + 1), F ^ i) * (1 + V * ((1 - H)⁻¹ - 1) * Vᵀ)`. -/
theorem pinv_inv_eq_approxInv {A F : Matrix n n R} (hAF : A = 1 - F) (k : ℕ)
    {V : Matrix n rk R} {H : Matrix rk rk R} (hFpow : F ^ (k + 1) = V * H * Vᵀ)
    (hV : Vᵀ * V = 1) (hH : IsUnit ((1 : Matrix rk rk R) - H)) :
    A⁻¹ = pinvApproxInv F k V H := by
  have hbase := (pinv_isUnit_of_pow_eq_woodbury hAF k hFpow hV hH).2.2
  rw [hbase, hFpow, one_sub_mul_mul_transpose_inv_eq hV hH, pinvApproxInv_def]

/-- Linear-system solver form of the Woodbury inverse formula: under the hypotheses of
`pinv_inv_eq_approxInv`, every solution to `A *ᵥ x = b` equals `pinvApproxInv F k V H *ᵥ b`. -/
theorem pinv_mulVec_eq_solve {A F : Matrix n n R} (hAF : A = 1 - F) (k : ℕ)
    {V : Matrix n rk R} {H : Matrix rk rk R} (hFpow : F ^ (k + 1) = V * H * Vᵀ)
    (hV : Vᵀ * V = 1) (hH : IsUnit ((1 : Matrix rk rk R) - H))
    {x b : n → R} (hx : A *ᵥ x = b) :
    x = pinvApproxInv F k V H *ᵥ b := by
  have hunit : IsUnit A := (pinv_isUnit_of_pow_eq_woodbury hAF k hFpow hV hH).2.1
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [← pinv_inv_eq_approxInv hAF k hFpow hV hH, ← hx, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end PinvMethod

/-! ### 8. Non-Degenerate Witnesses and Compiled-Source Discrepancy Counterexamples -/

section Witnesses

open scoped ComplexOrder

private theorem saddle_det_fin2_ne_zero {M : Matrix (Fin 2) (Fin 2) ℝ}
    (h : M 0 0 * M 1 1 - M 0 1 * M 1 0 ≠ 0) : IsUnit M := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
  exact isUnit_iff_ne_zero.mpr h

open scoped Matrix.Norms.Operator in
/-- Non-degenerate `2 × 2` positive saddle point PSLR witness on `Fin 2`: with non-diagonal `A`
and `B`, `C = 2 • 1`, and rank-`1` column-orthogonal `V`, all standing hypotheses
(`IsUnit (Aᵀ * A)`, `IsUnit C`, `IsUnit (posSaddleMatrix A B C)`, `‖M‖ < 1`, `Vᵀ * V = 1`,
`IsUnit (1 - H)`) hold jointly, together with the solution and truncated series error bound. -/
theorem exists_posSaddle_pslr_witness :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 2]]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 0], ![1 / 4, 1 / 2]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := (2 : ℝ) • 1
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![3 / 5], ![4 / 5]]
    let H : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1 / 4]]
    let f : Fin 2 → ℝ := ![1, 0]
    let g : Fin 2 → ℝ := ![0, 1]
    IsUnit (Aᵀ * A) ∧ IsUnit C ∧ IsUnit (posSaddleMatrix A B C) ∧
      ‖schurIterMatrix A B C‖ < 1 ∧ Vᵀ * V = 1 ∧ IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - H) ∧
      (∃ x y : Fin 2 → ℝ, posSaddleMatrix A B C *ᵥ Sum.elim x y = Sum.elim f g) ∧
        ‖(negSchurComplement A B C)⁻¹ - pslrApproxSum (schurIterMatrix A B C) C 1‖ ≤
          ‖schurIterMatrix A B C‖ ^ 2 * ‖C⁻¹‖ / (1 - ‖schurIterMatrix A B C‖) := by
  intro A B C V H f g
  have hATA : IsUnit (Aᵀ * A) := by
    apply saddle_det_fin2_ne_zero
    simp only [A, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Fin.sum_univ_two,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hC : IsUnit C := by
    apply saddle_det_fin2_ne_zero
    simp [C]
  have hATA_inv : (Aᵀ * A)⁻¹ = (1 / 16 : ℝ) • Matrix.of ![![5, -2], ![-2, 4]] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hC_inv : C⁻¹ = (1 / 2 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply]
  have hM_norm : ‖schurIterMatrix A B C‖ < 1 := by
    have hB : ‖B‖ ≤ 3 / 4 := by
      rw [Matrix.linfty_opNorm_def, show (3 / 4 : ℝ) = ((3 / 4 : NNReal) : ℝ) by norm_num,
        NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      simp only [coe_nnNorm]
      fin_cases i <;> simp [B, Fin.sum_univ_two] <;> norm_num
    have hBT : ‖Bᵀ‖ ≤ 3 / 4 := by
      rw [Matrix.linfty_opNorm_def, show (3 / 4 : ℝ) = ((3 / 4 : NNReal) : ℝ) by norm_num,
        NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      simp only [coe_nnNorm]
      fin_cases i <;> simp [B, Fin.sum_univ_two] <;> norm_num
    have hCi : ‖C⁻¹‖ ≤ 1 / 2 := by
      rw [hC_inv, Matrix.linfty_opNorm_def,
        show (1 / 2 : ℝ) = ((1 / 2 : NNReal) : ℝ) by norm_num, NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      simp only [coe_nnNorm]
      fin_cases i <;> simp [Fin.sum_univ_two]
    have hAi : ‖(Aᵀ * A)⁻¹‖ ≤ 7 / 16 := by
      rw [hATA_inv, Matrix.linfty_opNorm_def,
        show (7 / 16 : ℝ) = ((7 / 16 : NNReal) : ℝ) by norm_num, NNReal.coe_le_coe]
      refine Finset.sup_le fun i _ ↦ ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum]
      simp only [coe_nnNorm]
      fin_cases i <;> simp [Fin.sum_univ_two] <;> norm_num
    have hbound : ‖schurIterMatrix A B C‖ ≤ (1 / 2) * (3 / 4) * (7 / 16) * (3 / 4) := by
      rw [schurIterMatrix_def]
      calc
        ‖-C⁻¹ * B * (Aᵀ * A)⁻¹ * Bᵀ‖
            ≤ ‖-C⁻¹ * B * (Aᵀ * A)⁻¹‖ * ‖Bᵀ‖ := Matrix.linfty_opNorm_mul _ _
        _ ≤ (‖-C⁻¹ * B‖ * ‖(Aᵀ * A)⁻¹‖) * ‖Bᵀ‖ :=
            mul_le_mul_of_nonneg_right (Matrix.linfty_opNorm_mul _ _) (norm_nonneg _)
        _ ≤ ((‖-C⁻¹‖ * ‖B‖) * ‖(Aᵀ * A)⁻¹‖) * ‖Bᵀ‖ := by
            gcongr
            exact Matrix.linfty_opNorm_mul _ _
        _ = ‖C⁻¹‖ * ‖B‖ * ‖(Aᵀ * A)⁻¹‖ * ‖Bᵀ‖ := by rw [norm_neg]
        _ ≤ (1 / 2) * (3 / 4) * (7 / 16) * (3 / 4) := by gcongr
    linarith
  obtain ⟨hS, _, _, herr⟩ := operatorNorm_pslr_convergence_and_error_bound hC hM_norm 1
  have hV : Vᵀ * V = 1 := by
    ext i j
    fin_cases i
    fin_cases j
    simp [V, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hH : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - H) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_unique]
    simp only [Matrix.sub_apply, Matrix.one_apply_eq, H, Matrix.of_apply, Fin.default_eq_zero,
      Matrix.cons_val_zero]
    norm_num
  let y : Fin 2 → ℝ := (negSchurComplement A B C)⁻¹ *ᵥ (g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f))
  let x : Fin 2 → ℝ := (Aᵀ * A)⁻¹ *ᵥ (f - Bᵀ *ᵥ y)
  have hsol : posSaddleMatrix A B C *ᵥ Sum.elim x y = Sum.elim f g :=
    (posSaddleMatrix_solution_eq B C hATA hS x y f g).mpr ⟨rfl, rfl⟩
  refine ⟨hATA, hC, (isUnit_posSaddleMatrix_iff B C hATA).mpr hS, hM_norm, hV, hH, ⟨x, y, hsol⟩,
    ?_⟩
  simpa only [Nat.reduceAdd] using herr

open scoped Matrix.Norms.Operator in
/-- **Non-degenerate `3 × 3` Pinv witness with `‖F‖ ≥ 1`**: on `Fin 3` with rank-`2`
column-orthogonal `V` and non-diagonal `H_root` having eigenvalues `2` and `3`, `‖F‖ > 1` (so the
classical Neumann series diverges), yet `F ^ 2 = V * H * Vᵀ` with `IsUnit (1 - H)`, so `A = 1 - F`
is invertible and `A⁻¹ = pinvApproxInv F 1 V H`. -/
theorem exists_pinv_high_norm_witness :
    let V : Matrix (Fin 3) (Fin 2) ℝ :=
      Matrix.of ![![3 / 5, 0], ![4 / 5, 0], ![0, 1]]
    let Hroot : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, 1], ![0, 3]]
    let F : Matrix (Fin 3) (Fin 3) ℝ := V * Hroot * Vᵀ
    let H : Matrix (Fin 2) (Fin 2) ℝ := Hroot ^ 2
    let A : Matrix (Fin 3) (Fin 3) ℝ := 1 - F
    let b : Fin 3 → ℝ := ![1, 2, 3]
    1 < ‖F‖ ∧ Vᵀ * V = 1 ∧ F ^ 2 = V * H * Vᵀ ∧
      IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - H) ∧
      IsUnit A ∧ A⁻¹ = pinvApproxInv F 1 V H ∧
      A *ᵥ (pinvApproxInv F 1 V H *ᵥ b) = b := by
  intro V Hroot F H A b
  have hV : Vᵀ * V = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have hF2 : F ^ 2 = V * H * Vᵀ := by
    dsimp only [H]
    calc
      F ^ 2 = (V * Hroot * Vᵀ) * (V * Hroot * Vᵀ) := pow_two F
      _ = V * Hroot * (Vᵀ * V) * Hroot * Vᵀ := by simp only [Matrix.mul_assoc]
      _ = V * (Hroot * Hroot) * Vᵀ := by rw [hV, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = V * Hroot ^ 2 * Vᵀ := by rw [pow_two]
  have hH : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - H) := by
    apply saddle_det_fin2_ne_zero
    simp only [H, pow_two, Matrix.sub_apply, Matrix.one_apply_eq, Matrix.one_apply_ne,
      ne_eq, zero_ne_one, not_false_eq_true, one_ne_zero, Hroot, Matrix.mul_apply,
      Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  have hFnorm : 1 < ‖F‖ := by
    have h22 : F 2 2 = 3 := by
      dsimp only [F]
      simp only [Matrix.mul_apply, Matrix.transpose_apply, V, Hroot, Matrix.of_apply,
        Fin.sum_univ_two]
      norm_num
    have hle := Matrix.norm_apply_le_linfty_opNorm F 2 2
    rw [h22] at hle
    linarith [abs_of_pos (by norm_num : (0 : ℝ) < 3), Real.norm_eq_abs 3]
  have hunit : IsUnit A := (pinv_isUnit_of_pow_eq_woodbury rfl 1 hF2 hV hH).2.1
  have hinv : A⁻¹ = pinvApproxInv F 1 V H := pinv_inv_eq_approxInv rfl 1 hF2 hV hH
  have hdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  refine ⟨hFnorm, hV, hF2, hH, hunit, hinv, ?_⟩
  rw [← hinv, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Counterexample showing that for `A = B = C = 1` and `f = ![1, 0]`, `g = 0`,
`(x, y) = (![1 / 2, 0], ![1 / 2, 0])` solves `posSaddleMatrix A B C *ᵥ Sum.elim x y = Sum.elim f g`,
whereas `negSchurComplement A B C *ᵥ y ≠ B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ g)` (distinguishing the true Schur
right-hand side `g + B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ f)` from `B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ g)`). -/
theorem exists_literal_eq10_rhs_counterexample :
    ∃ (A B C : Matrix (Fin 2) (Fin 2) ℝ) (x y f g : Fin 2 → ℝ),
      IsUnit (Aᵀ * A) ∧ IsUnit C ∧
      posSaddleMatrix A B C *ᵥ Sum.elim x y = Sum.elim f g ∧
      negSchurComplement A B C *ᵥ y ≠ B *ᵥ ((Aᵀ * A)⁻¹ *ᵥ g) := by
  refine ⟨1, 1, 1, ![1 / 2, 0], ![1 / 2, 0], ![1, 0], 0, ?_, isUnit_one, ?_, ?_⟩
  · simp
  · rw [posSaddleMatrix_def, Matrix.fromBlocks_mulVec]
    ext z
    rcases z with i | j
    · fin_cases i <;> simp
      norm_num
    · fin_cases j <;> simp [Matrix.neg_mulVec]
  · intro heq
    have h0 := congrFun heq 0
    simp [negSchurComplement_def] at h0
    norm_num at h0

/-- Counterexample showing that for a strict-rank column-orthogonal matrix `V : Matrix (Fin 2)
(Fin 1) ℝ` (`Vᵀ * V = 1`) and `H = 0`, `1 - V * H * Vᵀ ≠ V * Vᵀ - V * H * Vᵀ` and
`(1 - V * H * Vᵀ)⁻¹ ≠ V * (1 - H)⁻¹ * Vᵀ` (in contrast to the Woodbury identity
`1 + V * ((1 - H)⁻¹ - 1) * Vᵀ`). -/
theorem exists_lowrank_intermediate_counterexample :
    let V : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let H : Matrix (Fin 1) (Fin 1) ℝ := 0
    Vᵀ * V = 1 ∧ IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - H) ∧
      (1 : Matrix (Fin 2) (Fin 2) ℝ) - V * H * Vᵀ ≠ V * Vᵀ - V * H * Vᵀ ∧
      ((1 : Matrix (Fin 2) (Fin 2) ℝ) - V * H * Vᵀ)⁻¹ ≠ V * (1 - H)⁻¹ * Vᵀ := by
  intro V H
  have hV : Vᵀ * V = 1 := by
    ext i j; fin_cases i; fin_cases j; simp [V, Matrix.mul_apply]
  have hH : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) - H) := by simp [H]
  refine ⟨hV, hH, ?_, ?_⟩
  · intro heq
    have h11 := congrFun₂ heq 1 1
    simp only [H, Matrix.mul_zero, Matrix.zero_mul, sub_zero, Matrix.one_apply_eq,
      Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_zero] at h11
    exact one_ne_zero h11
  · intro heq
    have h11 := congrFun₂ heq 1 1
    simp only [H, Matrix.mul_zero, Matrix.zero_mul, sub_zero, inv_one, Matrix.one_apply_eq,
      Matrix.mul_apply, Matrix.transpose_apply, V, Matrix.of_apply, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_zero] at h11
    exact one_ne_zero h11

open scoped Matrix.Norms.Operator in
/-- Counterexample on `Fin 2` under the `L∞` operator norm showing that `‖C‖⁻¹` cannot replace
`‖C⁻¹‖` in the truncated Neumann remainder bound: `A = 1`, `B = ![![0, 0], ![0, 1 / 2]]`, and
`C = diagonal ![2, 1 / 2]` satisfy `C.PosDef`, `IsUnit (Aᵀ * A)`, and `‖M‖ = 1 / 2 < 1`, yet for
every `k : ℕ`, `‖M‖ ^ (k + 1) * ‖C‖⁻¹ / (1 - ‖M‖) < ‖S⁻¹ - pslrApproxSum M C k‖`. -/
theorem exists_error_bound_inv_norm_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, 0], ![0, 1 / 2]]
    let C : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![2, 1 / 2]
    IsUnit (Aᵀ * A) ∧ C.PosDef ∧ ‖schurIterMatrix A B C‖ < 1 ∧
      ∀ k : ℕ,
        ‖schurIterMatrix A B C‖ ^ (k + 1) * ‖C‖⁻¹ / (1 - ‖schurIterMatrix A B C‖) <
          ‖(negSchurComplement A B C)⁻¹ - pslrApproxSum (schurIterMatrix A B C) C k‖ := by
  intro A B C
  have hATA : IsUnit (Aᵀ * A) := by simp [A]
  have hCpd : C.PosDef := Matrix.PosDef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hCinv : C⁻¹ = Matrix.diagonal ![1 / 2, 2] := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply]
  have hM : schurIterMatrix A B C = Matrix.diagonal ![0, -(1 / 2)] := by
    rw [schurIterMatrix_def, hCinv]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]
  have hMnorm : ‖schurIterMatrix A B C‖ = 1 / 2 := by
    rw [hM, Matrix.linfty_opNorm_diagonal, Pi.norm_def,
      show (1 / 2 : ℝ) = ((1 / 2 : NNReal) : ℝ) by norm_num, NNReal.coe_inj]
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp
    · refine le_trans (by norm_num) (Finset.le_sup (f := fun i ↦ ‖(![0, -(1 / 2 : ℝ)]) i‖₊)
        (Finset.mem_univ (1 : Fin 2)))
  have hCnorm : ‖C‖ = 2 := by
    rw [Matrix.linfty_opNorm_diagonal, Pi.norm_def,
      show (2 : ℝ) = ((2 : NNReal) : ℝ) by norm_num, NNReal.coe_inj]
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) ?_
    · fin_cases i <;> simp
    · refine le_trans (by norm_num) (Finset.le_sup (f := fun i ↦ ‖(![(2 : ℝ), 1 / 2]) i‖₊)
        (Finset.mem_univ (0 : Fin 2)))
  have hS : negSchurComplement A B C = Matrix.diagonal ![2, 3 / 4] := by
    rw [negSchurComplement_def]
    ext i j
    rw [Matrix.add_apply, Matrix.mul_apply]
    fin_cases i <;> fin_cases j <;>
      simp [A, B, C, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  have hSinv : (negSchurComplement A B C)⁻¹ = Matrix.diagonal ![1 / 2, 4 / 3] := by
    rw [hS]
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply]
  have hpow : ∀ n : ℕ, schurIterMatrix A B C ^ (n + 1) =
      Matrix.diagonal ![0, (-(1 / 2 : ℝ)) ^ (n + 1)] := by
    intro n
    induction n with
    | zero => simp [hM]
    | succ n ih =>
      rw [pow_succ, ih, hM]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  refine ⟨hATA, hCpd, by linarith, fun k ↦ ?_⟩
  have hdiff : (negSchurComplement A B C)⁻¹ - pslrApproxSum (schurIterMatrix A B C) C k =
      Matrix.diagonal ![0, (4 / 3 : ℝ) * (-(1 / 2 : ℝ)) ^ (k + 1)] := by
    have hSunit : IsUnit (negSchurComplement A B C) := by
      rw [hS, Matrix.isUnit_diagonal, Pi.isUnit_iff]
      intro i
      fin_cases i <;> norm_num
    have hSdet : IsUnit (negSchurComplement A B C).det :=
      (Matrix.isUnit_iff_isUnit_det _).mp hSunit
    have hmul : negSchurComplement A B C *
        ((negSchurComplement A B C)⁻¹ - pslrApproxSum (schurIterMatrix A B C) C k) =
        pslrError (schurIterMatrix A B C) C k := by
      rw [Matrix.mul_sub, Matrix.mul_nonsing_inv _ hSdet,
        one_sub_negSchurComplement_mul_pslrApproxSum B hCpd.isUnit k]
    have hmul' : (negSchurComplement A B C)⁻¹ - pslrApproxSum (schurIterMatrix A B C) C k =
        (negSchurComplement A B C)⁻¹ * pslrError (schurIterMatrix A B C) C k := by
      rw [← hmul, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hSdet, Matrix.one_mul]
    rw [hmul', pslrError_def, hpow k, hSinv, hCinv]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [C, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  rw [hMnorm, hCnorm, hdiff, Matrix.linfty_opNorm_diagonal]
  have hvec : ‖(![0, (4 / 3 : ℝ) * (-(1 / 2 : ℝ)) ^ (k + 1)] : Fin 2 → ℝ)‖ =
      (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ (k + 1) := by
    refine le_antisymm ?_ ?_
    · rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro i
      fin_cases i
      · simp
      · simp [norm_mul, norm_pow]
    · calc
        (4 / 3 : ℝ) * (1 / 2 : ℝ) ^ (k + 1)
            = ‖(![0, (4 / 3 : ℝ) * (-(1 / 2 : ℝ)) ^ (k + 1)] : Fin 2 → ℝ) 1‖ := by
              simp [norm_mul, norm_pow]
        _ ≤ ‖(![0, (4 / 3 : ℝ) * (-(1 / 2 : ℝ)) ^ (k + 1)] : Fin 2 → ℝ)‖ :=
            norm_le_pi_norm _ 1
  rw [hvec, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
  have hpos : (0 : ℝ) < (1 / 2) ^ (k + 1) := by positivity
  linarith

/-- Counterexample showing that the factor `(1 - F ^ (k + 1))⁻¹` cannot be omitted when solving
`(1 - F) *ᵥ x = b` via the truncated Neumann sum `∑ i ∈ range (k + 1), F ^ i`. -/
theorem exists_pinv_proof_omitted_factor_counterexample :
    let F : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • 1
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1 - F
    let b : Fin 2 → ℝ := ![1, 0]
    A⁻¹ *ᵥ b ≠ (∑ i ∈ Finset.range 1, F ^ i) *ᵥ b := by
  intro F A b
  have hAinv : A⁻¹ = (2 : ℝ) • 1 := by
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, F, Matrix.mul_apply] <;> norm_num
  intro heq
  have h0 := congrFun heq 0
  simp only [hAinv, b, Finset.range_one, Finset.sum_singleton, pow_zero, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] at h0
  norm_num at h0

/-- Sharpness witness showing that `IsUnit (negSchurComplement A B C)` does not imply
`IsUnit (1 - pslrError (schurIterMatrix A B C) C k)` in general. -/
theorem exists_isUnit_schur_not_isUnit_one_sub_err :
    let A : Matrix (Fin 2) (Fin 2) ℝ := 1
    let B : Matrix (Fin 2) (Fin 2) ℝ := 1
    let C : Matrix (Fin 2) (Fin 2) ℝ := 1
    IsUnit (negSchurComplement A B C) ∧
      ¬ IsUnit (1 - pslrError (schurIterMatrix A B C) C 1) := by
  intro A B C
  have hS : negSchurComplement A B C = (2 : ℝ) • 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, C] <;> norm_num
  have hE : 1 - pslrError (schurIterMatrix A B C) C 1 = 0 := by
    have hM : schurIterMatrix A B C = -1 := by
      simp [schurIterMatrix_def, A, B, C]
    rw [pslrError_def, hM]
    simp [C]
  refine ⟨?_, ?_⟩
  · rw [hS]
    apply saddle_det_fin2_ne_zero
    simp
  · rw [hE]
    exact not_isUnit_zero

end Witnesses

end

end Papers.arxiv_2404_06061
