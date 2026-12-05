module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Jonas Schulze, Jens Saak,
"A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences", arXiv:2406.13477 (v1), https://arxiv.org/abs/2406.13477.
Original paper copyright (c) 2024 Jonas Schulze, Jens Saak, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ODE.Observability
public import Papers.arxiv_2406_13477.WoodburyAndCompression

import PaperLib.Analysis.Matrix.HurwitzLyapunov
import PaperLib.Analysis.ODE.RouthHurwitz

/-!
# Low-Rank ADI for Algebraic and Differential Riccati Equations

Formalization of Sections 5.1 and 5.2 (lines 1006–1635) of Jonas Schulze and Jens Saak,
*A unifying framework for ADI-like methods for linear matrix equations and beneficial
consequences*, `arXiv:2406.13477v1`, under standard Lean axioms.

## Main declarations

- ARE & Newton–Kleinman (Section 5.1, `\label{eq:are}`–`\label{ex:are}`): `areResidual`,
  `areFrechetDeriv`, `newtonStepA`/`G`/`S`, `newtonLyapResidual`, `areNaiveResidualR`/`T`,
  `newtonLyapNaiveResidualR`/`T`, `newtonLyapResidual_self_factored_compressed`,
  `card_compressed_newton_lt_naive`, `newtonConverged`, `newtonClassicalRelTol`,
  `newtonInexactAbsTol`, `newtonHybridAbsTol`, `quadraticForcingTerm`, `needsArmijoLineSearch`,
  `normalizedRiccatiResidual`, `normalizedNewtonLyapResidual_self`.
- DRE, Rosenbrock & solvability (Section 5.2, `\label{eq:dre}`–`\label{ex:dre}`):
  `rosenbrockStepA`/`G`/`S`, `rosenbrockLyapResidual`, `rosenbrockLyapResidual_eq_zero_iff`,
  `rosenbrockLyapResidual_self`, `rosenbrockNaiveResidualR`/`T`,
  `rosenbrockCompressedResidualR`/`T`, `card_compressed_rosenbrock_lt_naive`,
  `existsUnique_generalizedLyap_of_isUnit_of_isHurwitzStable`,
  `existsUnique_isSymm_generalizedLyap_of_isUnit_of_isHurwitzStable`,
  `existsUnique_newtonStep_of_isUnit_of_isHurwitzStable`,
  `existsUnique_rosenbrockStep_of_isUnit_of_isHurwitzStable`.
- Witness: `riccatiWitnessE`/`A`/`B`/`C`/`Z`/`Y`, `riccatiWitness_joint_verification`.

## Source correspondence & errata

`content.tex`, `\label{sec:applications}` (lines 1006–1635).
Source discrepancies: None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2406_13477

open Matrix
open scoped Matrix.Norms.Frobenius

/-! ### 1. Algebraic Riccati Equation and Newton–Kleinman Iteration -/

section RiccatiNewton
variable {n m q z : Type*}
section BasicARE
variable [Fintype n] [Fintype m]

/-- Continuous-time generalized ARE residual
`Cᵀ * C + Aᵀ * X * E + Eᵀ * X * A - Eᵀ * X * B * Bᵀ * X * E`. -/
def areResidual [Fintype q] (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (X : Matrix n n ℝ) : Matrix n n ℝ :=
  Cᵀ * C + Aᵀ * X * E + Eᵀ * X * A - Eᵀ * X * B * Bᵀ * X * E
theorem areResidual_def [Fintype q] (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (X : Matrix n n ℝ) :
    areResidual E A B C X = Cᵀ * C + Aᵀ * X * E + Eᵀ * X * A - Eᵀ * X * B * Bᵀ * X * E := rfl
@[simp, grind =] theorem areResidual_zero [Fintype q] (E A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix q n ℝ) : areResidual E A B C 0 = Cᵀ * C := by simp [areResidual_def]

/-- Fréchet derivative of `areResidual` at `X` in direction `Δ`. -/
def areFrechetDeriv (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (X Δ : Matrix n n ℝ) : Matrix n n ℝ :=
  (A - B * Bᵀ * X * E)ᵀ * Δ * E + Eᵀ * Δ * (A - B * Bᵀ * X * E)
theorem areFrechetDeriv_def (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (X Δ : Matrix n n ℝ) :
    areFrechetDeriv E A B X Δ = (A - B * Bᵀ * X * E)ᵀ * Δ * E + Eᵀ * Δ * (A - B * Bᵀ * X * E) := rfl
@[simp, grind =] theorem areFrechetDeriv_zero_right (E A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (X : Matrix n n ℝ) : areFrechetDeriv E A B X 0 = 0 := by simp [areFrechetDeriv_def]

/-- Symmetry of `areResidual` when `X` is symmetric. -/
theorem isSymm_areResidual [Fintype q] (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) : (areResidual E A B C X).IsSymm := by
  rw [areResidual_def, IsSymm, transpose_sub, transpose_add, transpose_add]
  simp only [transpose_mul, transpose_transpose, hX.eq, Matrix.mul_assoc]; abel

/-- Exact Taylor expansion of `areResidual` at symmetric `X`. -/
theorem areResidual_add_eq [Fintype q] (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    {X : Matrix n n ℝ} (hX : X.IsSymm) (Δ : Matrix n n ℝ) :
    areResidual E A B C (X + Δ) =
      areResidual E A B C X + areFrechetDeriv E A B X Δ - Eᵀ * Δ * B * Bᵀ * Δ * E := by
  rw [areResidual_def, areResidual_def, areFrechetDeriv_def]
  simp only [Matrix.add_mul, Matrix.mul_add, transpose_sub, transpose_mul, transpose_transpose,
    hX.eq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]; abel

/-- Closed-loop Newton–Kleinman operator `A_l = A - B * Bᵀ * X_l * E`. -/
def newtonStepA (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (X_l : Matrix n n ℝ) : Matrix n n ℝ :=
  A - B * Bᵀ * X_l * E
theorem newtonStepA_def (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (X_l : Matrix n n ℝ) :
    newtonStepA E A B X_l = A - B * Bᵀ * X_l * E := rfl
@[simp, grind =] theorem newtonStepA_zero (E A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    newtonStepA E A B 0 = A := by simp [newtonStepA_def]

/-- Low-rank update structure `A_l = A - B * (Bᵀ * X_l * E)`. -/
theorem newtonStepA_eq_sub (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (X_l : Matrix n n ℝ) :
    newtonStepA E A B X_l = A - B * (Bᵀ * X_l * E) := by
  simp only [newtonStepA_def, Matrix.mul_assoc]

/-- Shifted Newton–Kleinman pencil as `lowRankUpdatedPencil A E α (-B) (Eᵀ * X_lᵀ * B)`. -/
theorem newtonStepA_add_smul_eq_lowRankUpdatedPencil
    (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (α : ℝ) (X_l : Matrix n n ℝ) :
    newtonStepA E A B X_l + α • E = lowRankUpdatedPencil A E α (-B) (Eᵀ * X_lᵀ * B) := by
  rw [newtonStepA_def, lowRankUpdatedPencil_def, Matrix.neg_mul]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]; abel

end BasicARE

/-- Right-hand outer factor `G_l = [Cᵀ | Eᵀ * X_l * B]` in the Newton–Kleinman step. -/
def newtonStepG [Fintype n] (E : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (X_l : Matrix n n ℝ) : Matrix n (q ⊕ m) ℝ := fromCols Cᵀ (Eᵀ * X_l * B)
theorem newtonStepG_def [Fintype n] (E : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (X_l : Matrix n n ℝ) : newtonStepG E B C X_l = fromCols Cᵀ (Eᵀ * X_l * B) := rfl
@[simp, grind =] theorem toCols₁_newtonStepG [Fintype n] (E : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix q n ℝ) (X_l : Matrix n n ℝ) : toCols₁ (newtonStepG E B C X_l) = Cᵀ := rfl
@[simp, grind =] theorem toCols₂_newtonStepG [Fintype n] (E : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix q n ℝ) (X_l : Matrix n n ℝ) : toCols₂ (newtonStepG E B C X_l) = Eᵀ * X_l * B := rfl

/-- Identity inner factor `S_l = 1` in the Newton–Kleinman Lyapunov step. -/
def newtonStepS (q m : Type*) [DecidableEq q] [DecidableEq m] : Matrix (q ⊕ m) (q ⊕ m) ℝ := 1
theorem newtonStepS_def (q m : Type*) [DecidableEq q] [DecidableEq m] :
    newtonStepS q m = (1 : Matrix (q ⊕ m) (q ⊕ m) ℝ) := rfl
theorem isSymm_newtonStepS (q m : Type*) [DecidableEq q] [DecidableEq m] :
    (newtonStepS q m).IsSymm := isSymm_one

section NewtonStep

variable [Fintype n] [Fintype m] [Fintype q] [DecidableEq m] [DecidableEq q]
variable (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)

/-- Newton–Kleinman Lyapunov step residual
`G_l * S_l * G_lᵀ + A_lᵀ * X_next * E + Eᵀ * X_next * A_l`. -/
def newtonLyapResidual (X_l X_next : Matrix n n ℝ) : Matrix n n ℝ :=
  newtonStepG E B C X_l * newtonStepS q m * (newtonStepG E B C X_l)ᵀ +
    (newtonStepA E A B X_l)ᵀ * X_next * E + Eᵀ * X_next * newtonStepA E A B X_l
theorem newtonLyapResidual_def (X_l X_next : Matrix n n ℝ) : newtonLyapResidual E A B C X_l X_next =
    newtonStepG E B C X_l * newtonStepS q m * (newtonStepG E B C X_l)ᵀ +
      (newtonStepA E A B X_l)ᵀ * X_next * E + Eᵀ * X_next * newtonStepA E A B X_l := rfl
private lemma newtonStepG_mul_S_mul_transpose (X_l : Matrix n n ℝ) :
    newtonStepG E B C X_l * newtonStepS q m * (newtonStepG E B C X_l)ᵀ =
      Cᵀ * C + Eᵀ * X_l * B * Bᵀ * X_lᵀ * E := by
  rw [newtonStepG_def, newtonStepS_def, Matrix.mul_one, transpose_fromCols, fromCols_mul_fromRows]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
/-- Symmetry of `newtonLyapResidual` when `X_next` is symmetric. -/
theorem isSymm_newtonLyapResidual (X_l : Matrix n n ℝ) {X_next : Matrix n n ℝ}
    (hXn : X_next.IsSymm) : (newtonLyapResidual E A B C X_l X_next).IsSymm := by
  rw [newtonLyapResidual_def, IsSymm, transpose_add, transpose_add]
  simp only [transpose_mul, (isSymm_newtonStepS q m).eq, transpose_transpose, hXn.eq,
    Matrix.mul_assoc]; abel
/-- Cold-start initial Newton–Lyapunov residual identity. -/
@[simp, grind =] theorem newtonLyapResidual_zero (X_l : Matrix n n ℝ) :
    newtonLyapResidual E A B C X_l 0 = Cᵀ * C + Eᵀ * X_l * B * Bᵀ * X_lᵀ * E := by
  rw [newtonLyapResidual_def, newtonStepG_mul_S_mul_transpose]; simp
/-- Warm-start initial Newton–Lyapunov residual identity for symmetric `X_l`. -/
theorem newtonLyapResidual_self {X_l : Matrix n n ℝ} (hX : X_l.IsSymm) :
    newtonLyapResidual E A B C X_l X_l = areResidual E A B C X_l := by
  rw [newtonLyapResidual_def, newtonStepG_mul_S_mul_transpose, newtonStepA_def, areResidual_def]
  simp only [transpose_sub, transpose_mul, transpose_transpose, hX.eq, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]; abel
/-- Exact quadratic Newton–Kleinman residual identity for symmetric `X_l`. -/
theorem areResidual_eq_newtonLyapResidual_sub {X_l : Matrix n n ℝ} (hXl : X_l.IsSymm)
    (X_next : Matrix n n ℝ) :
    areResidual E A B C X_next = newtonLyapResidual E A B C X_l X_next -
      Eᵀ * (X_next - X_l) * B * Bᵀ * (X_next - X_l) * E := by
  rw [areResidual_def, newtonLyapResidual_def, newtonStepG_mul_S_mul_transpose, newtonStepA_def]
  simp only [transpose_sub, transpose_mul, transpose_transpose, hXl.eq, Matrix.sub_mul,
    Matrix.mul_sub, Matrix.mul_assoc]; abel
variable {E A B C} in
/-- At an exact Newton step, `areResidual` equals the negative quadratic increment term. -/
theorem areResidual_of_newtonLyapResidual_eq_zero {X_l : Matrix n n ℝ} (hXl : X_l.IsSymm)
    {X_next : Matrix n n ℝ} (hstep : newtonLyapResidual E A B C X_l X_next = 0) :
    areResidual E A B C X_next = -(Eᵀ * (X_next - X_l) * B * Bᵀ * (X_next - X_l) * E) := by
  rw [areResidual_eq_newtonLyapResidual_sub E A B C hXl X_next, hstep, zero_sub]

end NewtonStep

section NaiveNewtonFactors

variable [Fintype n] [Fintype m]

/-- Outer factor `[Cᵀ | Aᵀ * Z | Eᵀ * Z]` of the naive factored ARE residual. -/
def areNaiveResidualR (E A : Matrix n n ℝ) (C : Matrix q n ℝ) (Z : Matrix n z ℝ) :
    Matrix n (q ⊕ (z ⊕ z)) ℝ := fromCols Cᵀ (fromCols (Aᵀ * Z) (Eᵀ * Z))
theorem areNaiveResidualR_def (E A : Matrix n n ℝ) (C : Matrix q n ℝ) (Z : Matrix n z ℝ) :
    areNaiveResidualR E A C Z = fromCols Cᵀ (fromCols (Aᵀ * Z) (Eᵀ * Z)) := rfl
/-- Inner center matrix of the naive factored ARE residual. -/
def areNaiveResidualT [Fintype z] [DecidableEq q] (B : Matrix n m ℝ) (Z : Matrix n z ℝ)
    (Y : Matrix z z ℝ) : Matrix (q ⊕ (z ⊕ z)) (q ⊕ (z ⊕ z)) ℝ :=
  fromBlocks (1 : Matrix q q ℝ) 0 0 (fromBlocks 0 Y Y (-(Y * Zᵀ * B * Bᵀ * Z * Y)))
theorem areNaiveResidualT_def [Fintype z] [DecidableEq q] (B : Matrix n m ℝ) (Z : Matrix n z ℝ)
    (Y : Matrix z z ℝ) : areNaiveResidualT (q := q) B Z Y =
      fromBlocks (1 : Matrix q q ℝ) 0 0 (fromBlocks 0 Y Y (-(Y * Zᵀ * B * Bᵀ * Z * Y))) := rfl
/-- Symmetry of `areNaiveResidualT` when `Y` is symmetric. -/
theorem isSymm_areNaiveResidualT [Fintype z] [DecidableEq q] (B : Matrix n m ℝ) (Z : Matrix n z ℝ)
    {Y : Matrix z z ℝ} (hY : Y.IsSymm) : (areNaiveResidualT (q := q) B Z Y).IsSymm := by
  rw [areNaiveResidualT_def]
  refine IsSymm.fromBlocks isSymm_one transpose_zero (IsSymm.fromBlocks isSymm_zero hY.eq ?_)
  rw [IsSymm, transpose_neg]; congr 1
  simp only [transpose_mul, transpose_transpose, hY.eq, Matrix.mul_assoc]
/-- Naive factored ARE residual identity. -/
theorem areNaiveResidualR_mul_areNaiveResidualT_mul_transpose [Fintype z] [Fintype q]
    [DecidableEq q] (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Z : Matrix n z ℝ) (Y : Matrix z z ℝ) :
    areNaiveResidualR E A C Z * areNaiveResidualT (q := q) B Z Y * (areNaiveResidualR E A C Z)ᵀ =
      areResidual E A B C (Z * Y * Zᵀ) := by
  rw [areNaiveResidualR_def, areNaiveResidualT_def, areResidual_def]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, add_zero, zero_add, Matrix.mul_one,
    transpose_fromCols, fromCols_mul_fromRows, transpose_mul, transpose_transpose,
    Matrix.add_mul, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]; abel
/-- Rank bound `(areResidual E A B C (Z * Y * Zᵀ)).rank ≤ card q + 2 * card z`. -/
theorem rank_areResidual_factored_le [Fintype z] [Fintype q] (E A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix q n ℝ) (Z : Matrix n z ℝ) (Y : Matrix z z ℝ) :
    (areResidual E A B C (Z * Y * Zᵀ)).rank ≤ Fintype.card q + 2 * Fintype.card z := by
  classical
  rw [← areNaiveResidualR_mul_areNaiveResidualT_mul_transpose]
  simpa [Fintype.card_sum, two_mul, add_assoc] using
    rank_mul_mul_transpose_le (areNaiveResidualR E A C Z) (areNaiveResidualT B Z Y)
/-- Outer factor `[G_l | Eᵀ * Z | A_lᵀ * Z]` of the naive `(q + m) + 2z` Newton–Lyapunov residual.
-/
def newtonLyapNaiveResidualR [Fintype z] (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Z : Matrix n z ℝ) (Y : Matrix z z ℝ) : Matrix n ((q ⊕ m) ⊕ (z ⊕ z)) ℝ :=
  fromCols (newtonStepG E B C (Z * Y * Zᵀ))
    (fromCols (Eᵀ * Z) ((newtonStepA E A B (Z * Y * Zᵀ))ᵀ * Z))
/-- Center factor of the naive `(q + m) + 2z` warm-start Newton–Lyapunov factorization. -/
def newtonLyapNaiveResidualT (q m : Type*) [DecidableEq q] [DecidableEq m] (Y : Matrix z z ℝ) :
    Matrix ((q ⊕ m) ⊕ (z ⊕ z)) ((q ⊕ m) ⊕ (z ⊕ z)) ℝ :=
  fromBlocks (newtonStepS q m) 0 0 (fromBlocks 0 Y Y 0)
theorem newtonLyapNaiveResidualR_def [Fintype z] (E A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix q n ℝ) (Z : Matrix n z ℝ) (Y : Matrix z z ℝ) :
    newtonLyapNaiveResidualR E A B C Z Y = fromCols (newtonStepG E B C (Z * Y * Zᵀ))
      (fromCols (Eᵀ * Z) ((newtonStepA E A B (Z * Y * Zᵀ))ᵀ * Z)) := rfl
theorem newtonLyapNaiveResidualT_def (q m : Type*) [DecidableEq q] [DecidableEq m]
    (Y : Matrix z z ℝ) : newtonLyapNaiveResidualT q m Y =
      fromBlocks (newtonStepS q m) 0 0 (fromBlocks 0 Y Y 0) := rfl
/-- Reconstruction of `newtonLyapResidual E A B C (Z * Y * Zᵀ) (Z * Y * Zᵀ)` from the naive
`(q + m) + 2z` factorization. -/
theorem newtonLyapNaiveResidualR_mul_T_mul_transpose [Fintype z] [Fintype q] [DecidableEq m]
    [DecidableEq q] (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Z : Matrix n z ℝ) (Y : Matrix z z ℝ) :
    newtonLyapNaiveResidualR E A B C Z Y * newtonLyapNaiveResidualT q m Y *
        (newtonLyapNaiveResidualR E A B C Z Y)ᵀ =
      newtonLyapResidual E A B C (Z * Y * Zᵀ) (Z * Y * Zᵀ) := by
  rw [newtonLyapNaiveResidualR_def, newtonLyapNaiveResidualT_def, newtonLyapResidual_def]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, zero_add, add_zero, transpose_fromCols,
    fromCols_mul_fromRows, transpose_mul, transpose_transpose, Matrix.mul_assoc]; abel
/-- Compressed `(q + 2z)` warm-start Newton–Lyapunov residual factorization exploiting the shared
`Eᵀ * Z` block. -/
theorem newtonLyapResidual_self_factored_compressed [Fintype z] [Fintype q] [DecidableEq m]
    [DecidableEq q] (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Z : Matrix n z ℝ) {Y : Matrix z z ℝ} (hY : Y.IsSymm) :
    newtonLyapResidual E A B C (Z * Y * Zᵀ) (Z * Y * Zᵀ) =
      areNaiveResidualR E A C Z * areNaiveResidualT (q := q) B Z Y *
        (areNaiveResidualR E A C Z)ᵀ := by
  rw [newtonLyapResidual_self E A B C (isSymm_mul_mul_transpose Z hY),
    areNaiveResidualR_mul_areNaiveResidualT_mul_transpose]
omit [Fintype n] in
/-- Strictly fewer columns in `(q + 2z)` than in `(q + m) + 2z` when `m` is nonempty. -/
theorem card_compressed_newton_lt_naive [Fintype z] [Fintype q] [Nonempty m] :
    Fintype.card (q ⊕ (z ⊕ z)) < Fintype.card ((q ⊕ m) ⊕ (z ⊕ z)) := by
  simp only [Fintype.card_sum]; have hm : 0 < Fintype.card m := Fintype.card_pos; omega
/-- Improved rank bound `≤ card q + 2 * card z` for the warm-start Newton–Lyapunov residual. -/
theorem rank_newtonLyapResidual_self_factored_le [Fintype z] [Fintype q] [DecidableEq m]
    [DecidableEq q] (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (Z : Matrix n z ℝ) {Y : Matrix z z ℝ} (hY : Y.IsSymm) :
    (newtonLyapResidual E A B C (Z * Y * Zᵀ) (Z * Y * Zᵀ)).rank ≤
      Fintype.card q + 2 * Fintype.card z := by
  rw [newtonLyapResidual_self E A B C (isSymm_mul_mul_transpose Z hY)]
  exact rank_areResidual_factored_le E A B C Z Y

end NaiveNewtonFactors

section NewtonTolerances

/-- Classical Newton–ADI inner relative stopping tolerance `reltolNewton / 10`. -/
def newtonClassicalRelTol (reltolNewton : ℝ) : ℝ := reltolNewton / 10
theorem newtonClassicalRelTol_def (reltolNewton : ℝ) :
    newtonClassicalRelTol reltolNewton = reltolNewton / 10 := rfl

variable [Fintype n] [Fintype m] [Fintype q]
variable (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ)

/-- Outer Newton convergence criterion `‖areResidual E A B C X‖ < reltolNewton * ‖Cᵀ * C‖`. -/
def newtonConverged (X : Matrix n n ℝ) (reltolNewton : ℝ) : Prop :=
  ‖areResidual E A B C X‖ < reltolNewton * ‖Cᵀ * C‖
theorem newtonConverged_def (X : Matrix n n ℝ) (reltolNewton : ℝ) :
    newtonConverged E A B C X reltolNewton =
      (‖areResidual E A B C X‖ < reltolNewton * ‖Cᵀ * C‖) := rfl
@[simp, grind =] theorem newtonConverged_iff (X : Matrix n n ℝ) (reltolNewton : ℝ) :
    newtonConverged E A B C X reltolNewton ↔
      ‖areResidual E A B C X‖ < reltolNewton * ‖Cᵀ * C‖ := Iff.rfl
/-- Inexact Newton–ADI inner absolute stopping tolerance `η * ‖areResidual E A B C X_l‖`. -/
def newtonInexactAbsTol (X_l : Matrix n n ℝ) (η : ℝ) : ℝ := η * ‖areResidual E A B C X_l‖
theorem newtonInexactAbsTol_def (X_l : Matrix n n ℝ) (η : ℝ) :
    newtonInexactAbsTol E A B C X_l η = η * ‖areResidual E A B C X_l‖ := rfl
/-- Hybrid Newton–ADI inner absolute stopping tolerance. -/
def newtonHybridAbsTol [DecidableEq m] [DecidableEq q] (X_l : Matrix n n ℝ)
    (η reltolNewton : ℝ) : ℝ :=
  max (η * ‖areResidual E A B C X_l‖)
    ((1 / 10 : ℝ) * reltolNewton * ‖newtonLyapResidual E A B C X_l 0‖)
theorem newtonHybridAbsTol_def [DecidableEq m] [DecidableEq q] (X_l : Matrix n n ℝ)
    (η reltolNewton : ℝ) : newtonHybridAbsTol E A B C X_l η reltolNewton =
      max (η * ‖areResidual E A B C X_l‖)
        ((1 / 10 : ℝ) * reltolNewton * ‖newtonLyapResidual E A B C X_l 0‖) := rfl
/-- Characterization of `newtonHybridAbsTol` as `max` of inexact and classical bounds. -/
theorem newtonHybridAbsTol_eq_max [DecidableEq m] [DecidableEq q]
    (X_l : Matrix n n ℝ) (η reltolNewton : ℝ) :
    newtonHybridAbsTol E A B C X_l η reltolNewton = max (newtonInexactAbsTol E A B C X_l η)
      (newtonClassicalRelTol reltolNewton * ‖newtonLyapResidual E A B C X_l 0‖) := by
  rw [newtonHybridAbsTol_def, newtonInexactAbsTol_def, newtonClassicalRelTol_def]; ring_nf
/-- Equivalence for satisfying the hybrid Newton–ADI stopping criterion. -/
theorem le_newtonHybridAbsTol_iff [DecidableEq m] [DecidableEq q]
    (X_l : Matrix n n ℝ) (η reltolNewton r : ℝ) :
    r ≤ newtonHybridAbsTol E A B C X_l η reltolNewton ↔ r ≤ newtonInexactAbsTol E A B C X_l η ∨
      r ≤ newtonClassicalRelTol reltolNewton * ‖newtonLyapResidual E A B C X_l 0‖ := by
  rw [newtonHybridAbsTol_eq_max, le_max_iff]
/-- Quadratic forcing term `min (0.1) (0.9 * ‖areResidual E A B C X_l‖)`. -/
def quadraticForcingTerm (X_l : Matrix n n ℝ) : ℝ := min (0.1 : ℝ) (0.9 * ‖areResidual E A B C X_l‖)
theorem quadraticForcingTerm_def (X_l : Matrix n n ℝ) :
    quadraticForcingTerm E A B C X_l = min (0.1 : ℝ) (0.9 * ‖areResidual E A B C X_l‖) := rfl
/-- Nonnegativity and upper bounds on `quadraticForcingTerm`. -/
theorem quadraticForcingTerm_bounds (X_l : Matrix n n ℝ) :
    0 ≤ quadraticForcingTerm E A B C X_l ∧ quadraticForcingTerm E A B C X_l ≤ 0.1 ∧
      quadraticForcingTerm E A B C X_l ≤ 0.9 * ‖areResidual E A B C X_l‖ := ⟨le_min (by norm_num)
  (mul_nonneg (by norm_num) (norm_nonneg _)), min_le_left _ _, min_le_right _ _⟩
/-- Armijo line-search trigger `0.9 * ‖areResidual ... X_l‖ < ‖areResidual ... X_hat‖`. -/
def needsArmijoLineSearch (X_l X_hat : Matrix n n ℝ) : Prop :=
  (0.9 : ℝ) * ‖areResidual E A B C X_l‖ < ‖areResidual E A B C X_hat‖
theorem needsArmijoLineSearch_def (X_l X_hat : Matrix n n ℝ) :
    needsArmijoLineSearch E A B C X_l X_hat =
      ((0.9 : ℝ) * ‖areResidual E A B C X_l‖ < ‖areResidual E A B C X_hat‖) := rfl
@[simp, grind =] theorem needsArmijoLineSearch_iff (X_l X_hat : Matrix n n ℝ) :
    needsArmijoLineSearch E A B C X_l X_hat ↔
      (0.9 : ℝ) * ‖areResidual E A B C X_l‖ < ‖areResidual E A B C X_hat‖ := Iff.rfl
/-- Normalized ARE residual `‖areResidual E A B C X‖ / ‖areResidual E A B C 0‖`. -/
def normalizedRiccatiResidual (X : Matrix n n ℝ) : ℝ :=
  ‖areResidual E A B C X‖ / ‖areResidual E A B C 0‖
theorem normalizedRiccatiResidual_def (X : Matrix n n ℝ) :
    normalizedRiccatiResidual E A B C X = ‖areResidual E A B C X‖ / ‖areResidual E A B C 0‖ := rfl
/-- Whenever `C ≠ 0`, `areResidual E A B C 0 = Cᵀ * C` is nonzero. -/
theorem areResidual_zero_ne_zero_of_ne_zero {C : Matrix q n ℝ} (hC : C ≠ 0) :
    areResidual E A B C 0 ≠ 0 := by
  intro h0; rw [areResidual_zero] at h0
  have hsq : ‖C‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq C, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, h0, trace_zero]
  exact hC (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq))
/-- For `C ≠ 0`, the cold-start normalized ARE residual at `X = 0` equals `1`. -/
theorem normalizedRiccatiResidual_zero {C : Matrix q n ℝ} (hC : C ≠ 0) :
    normalizedRiccatiResidual E A B C 0 = 1 :=
  div_self (norm_ne_zero_iff.mpr (areResidual_zero_ne_zero_of_ne_zero E A B hC))
/-- For `C ≠ 0`, the cold-start normalized Newton–Lyapunov residual at `X = 0` equals `1`. -/
theorem normalizedNewtonLyapResidual_zero [DecidableEq m] [DecidableEq q]
    {C : Matrix q n ℝ} (hC : C ≠ 0) (X_l : Matrix n n ℝ) :
    ‖newtonLyapResidual E A B C X_l 0‖ / ‖newtonLyapResidual E A B C X_l 0‖ = 1 := by
  refine div_self (norm_ne_zero_iff.mpr fun h0 ↦ ?_); rw [newtonLyapResidual_zero] at h0
  have htr : (Cᵀ * C + Eᵀ * X_l * B * Bᵀ * X_lᵀ * E).trace = 0 := by rw [h0, trace_zero]
  have hnormC : ‖C‖ ^ 2 = (Cᵀ * C).trace := by
    rw [← real_inner_self_eq_norm_sq C, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial]
  let M : Matrix n m ℝ := Eᵀ * X_l * B
  have hMt : M * Mᵀ = Eᵀ * X_l * B * Bᵀ * X_lᵀ * E := by
    simp only [M, transpose_mul, transpose_transpose, Matrix.mul_assoc]
  have hnormM : ‖M‖ ^ 2 = (M * Mᵀ).trace := by
    rw [← real_inner_self_eq_norm_sq M, frobenius_inner_eq_trace_conjTranspose_mul,
      conjTranspose_eq_transpose_of_trivial, trace_mul_comm]
  rw [trace_add, ← hMt, ← hnormC, ← hnormM] at htr
  exact hC (norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖C‖, sq_nonneg ‖M‖])))
/-- Warm-start normalized Newton–Lyapunov residual equals `normalizedRiccatiResidual`. -/
theorem normalizedNewtonLyapResidual_self [DecidableEq m] [DecidableEq q]
    {X_l : Matrix n n ℝ} (hX : X_l.IsSymm) :
    ‖newtonLyapResidual E A B C X_l X_l‖ / ‖areResidual E A B C 0‖ =
      normalizedRiccatiResidual E A B C X_l := by
  rw [newtonLyapResidual_self E A B C hX, normalizedRiccatiResidual_def]

end NewtonTolerances

end RiccatiNewton

/-! ### 2. Differential Riccati Equation and First-Order Rosenbrock Scheme -/

section DifferentialRiccati

variable {n m q z : Type*}

section RosenbrockMatrices

variable [Fintype n]

/-- Rosenbrock closed-loop operator `A_l = A - (1 / (2 * τ)) • E - B * Bᵀ * X_l * E`. -/
def rosenbrockStepA [Fintype m] (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (τ : ℝ)
    (X_l : Matrix n n ℝ) : Matrix n n ℝ := A - (1 / (2 * τ)) • E - B * Bᵀ * X_l * E
theorem rosenbrockStepA_def [Fintype m] (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (τ : ℝ)
    (X_l : Matrix n n ℝ) : rosenbrockStepA E A B τ X_l = A - (1 / (2 * τ)) • E - B * Bᵀ * X_l * E :=
  rfl
/-- Low-rank shifted-pencil structure of `rosenbrockStepA E A B τ X_l + α • E`. -/
theorem rosenbrockStepA_add_smul_eq_lowRankUpdatedPencil [Fintype m] (E A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (τ α : ℝ) (X_l : Matrix n n ℝ) :
    rosenbrockStepA E A B τ X_l + α • E =
      lowRankUpdatedPencil A E (α - 1 / (2 * τ)) (-B) (Eᵀ * X_lᵀ * B) := by
  rw [rosenbrockStepA_def, lowRankUpdatedPencil_def, sub_smul, Matrix.neg_mul]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]; abel
/-- Outer factor `G_l = [Cᵀ | Eᵀ * Z_l]` in the first-order Rosenbrock Lyapunov step. -/
def rosenbrockStepG (E : Matrix n n ℝ) (C : Matrix q n ℝ) (Z_l : Matrix n z ℝ) :
    Matrix n (q ⊕ z) ℝ := fromCols Cᵀ (Eᵀ * Z_l)
theorem rosenbrockStepG_def (E : Matrix n n ℝ) (C : Matrix q n ℝ) (Z_l : Matrix n z ℝ) :
    rosenbrockStepG E C Z_l = fromCols Cᵀ (Eᵀ * Z_l) := rfl
@[simp, grind =] theorem toCols₁_rosenbrockStepG (E : Matrix n n ℝ) (C : Matrix q n ℝ)
    (Z_l : Matrix n z ℝ) : toCols₁ (rosenbrockStepG E C Z_l) = Cᵀ := rfl
@[simp, grind =] theorem toCols₂_rosenbrockStepG (E : Matrix n n ℝ) (C : Matrix q n ℝ)
    (Z_l : Matrix n z ℝ) : toCols₂ (rosenbrockStepG E C Z_l) = Eᵀ * Z_l := rfl
/-- Inner matrix `S_l = blockdiag(I_q, Y_l * Z_lᵀ * B * Bᵀ * Z_l * Y_l + (1 / τ) • Y_l)`. -/
def rosenbrockStepS [Fintype m] [Fintype z] [DecidableEq q] (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) : Matrix (q ⊕ z) (q ⊕ z) ℝ :=
  fromBlocks (1 : Matrix q q ℝ) 0 0 (Y_l * Z_lᵀ * B * Bᵀ * Z_l * Y_l + (1 / τ) • Y_l)
theorem rosenbrockStepS_def [Fintype m] [Fintype z] [DecidableEq q] (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) : rosenbrockStepS (q := q) B τ Z_l Y_l =
      fromBlocks (1 : Matrix q q ℝ) 0 0 (Y_l * Z_lᵀ * B * Bᵀ * Z_l * Y_l + (1 / τ) • Y_l) := rfl
/-- Symmetry of `rosenbrockStepS` when `Y_l` is symmetric. -/
theorem isSymm_rosenbrockStepS [Fintype m] [Fintype z] [DecidableEq q] (B : Matrix n m ℝ)
    (τ : ℝ) (Z_l : Matrix n z ℝ) {Y_l : Matrix z z ℝ} (hY : Y_l.IsSymm) :
    (rosenbrockStepS (q := q) B τ Z_l Y_l).IsSymm := by
  rw [rosenbrockStepS_def]; refine IsSymm.fromBlocks isSymm_one transpose_zero ?_
  rw [IsSymm, transpose_add, transpose_smul, hY.eq]; congr 1
  simp only [transpose_mul, transpose_transpose, hY.eq, Matrix.mul_assoc]

end RosenbrockMatrices

section RosenbrockStep

variable [Fintype n] [Fintype m] [Fintype z]

/-- First-order Rosenbrock Lyapunov residual
`G_l * S_l * G_lᵀ + A_lᵀ * X_next * E + Eᵀ * X_next * A_l`. -/
def rosenbrockLyapResidual [Fintype q] [DecidableEq q] (E A : Matrix n n ℝ) (B : Matrix n m ℝ)
    (C : Matrix q n ℝ) (τ : ℝ) (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ)
    (X_next : Matrix n n ℝ) : Matrix n n ℝ :=
  rosenbrockStepG E C Z_l * rosenbrockStepS (q := q) B τ Z_l Y_l * (rosenbrockStepG E C Z_l)ᵀ +
    (rosenbrockStepA E A B τ (Z_l * Y_l * Z_lᵀ))ᵀ * X_next * E +
    Eᵀ * X_next * rosenbrockStepA E A B τ (Z_l * Y_l * Z_lᵀ)
theorem rosenbrockLyapResidual_def [Fintype q] [DecidableEq q] (E A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix q n ℝ) (τ : ℝ) (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ)
    (X_next : Matrix n n ℝ) : rosenbrockLyapResidual E A B C τ Z_l Y_l X_next =
      rosenbrockStepG E C Z_l * rosenbrockStepS (q := q) B τ Z_l Y_l * (rosenbrockStepG E C Z_l)ᵀ +
        (rosenbrockStepA E A B τ (Z_l * Y_l * Z_lᵀ))ᵀ * X_next * E +
        Eᵀ * X_next * rosenbrockStepA E A B τ (Z_l * Y_l * Z_lᵀ) := rfl
private lemma rosenbrockStepG_mul_S_mul_transpose [Fintype q] [DecidableEq q] (E : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix q n ℝ) (τ : ℝ) (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) :
    rosenbrockStepG E C Z_l * rosenbrockStepS (q := q) B τ Z_l Y_l * (rosenbrockStepG E C Z_l)ᵀ =
      Cᵀ * C + Eᵀ * (Z_l * Y_l * Z_lᵀ) * B * Bᵀ * (Z_l * Y_l * Z_lᵀ) * E +
        (1 / τ) • (Eᵀ * (Z_l * Y_l * Z_lᵀ) * E) := by
  rw [rosenbrockStepG_def, rosenbrockStepS_def, fromCols_mul_fromBlocks, Matrix.mul_zero,
    add_zero, Matrix.mul_zero, zero_add, Matrix.mul_one, transpose_fromCols, fromCols_mul_fromRows]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_assoc]; abel
/-- Symmetry of `rosenbrockLyapResidual` when `Y_l` and `X_next` are symmetric. -/
theorem isSymm_rosenbrockLyapResidual [Fintype q] [DecidableEq q] (E A : Matrix n n ℝ)
    (B : Matrix n m ℝ) (C : Matrix q n ℝ) (τ : ℝ) (Z_l : Matrix n z ℝ) {Y_l : Matrix z z ℝ}
    (hY : Y_l.IsSymm) {X_next : Matrix n n ℝ} (hXn : X_next.IsSymm) :
    (rosenbrockLyapResidual E A B C τ Z_l Y_l X_next).IsSymm := by
  rw [rosenbrockLyapResidual_def, IsSymm, transpose_add, transpose_add]
  simp only [transpose_mul, (isSymm_rosenbrockStepS B τ Z_l hY).eq, transpose_transpose, hXn.eq,
    Matrix.mul_assoc]; abel
/-- Exact 1-stage Rosenbrock / linearized implicit-Euler identity for symmetric `Y_l`. -/
theorem rosenbrockLyapResidual_eq_areResidual_add_frechet_sub [Fintype q] [DecidableEq q]
    (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) {Y_l : Matrix z z ℝ} (hY : Y_l.IsSymm) (X_next : Matrix n n ℝ) :
    rosenbrockLyapResidual E A B C τ Z_l Y_l X_next =
      areResidual E A B C (Z_l * Y_l * Z_lᵀ) +
        areFrechetDeriv E A B (Z_l * Y_l * Z_lᵀ) (X_next - Z_l * Y_l * Z_lᵀ) -
        (1 / τ) • (Eᵀ * (X_next - Z_l * Y_l * Z_lᵀ) * E) := by
  have h2 : (1 / τ) • (Eᵀ * (X_next * E)) =
      (1 / (2 * τ)) • (Eᵀ * (X_next * E)) + (1 / (2 * τ)) • (Eᵀ * (X_next * E)) := by
    rw [← add_smul]; congr 1; ring
  rw [rosenbrockLyapResidual_def, rosenbrockStepG_mul_S_mul_transpose, rosenbrockStepA_def,
    areResidual_def, areFrechetDeriv_def]
  simp only [transpose_sub, transpose_smul, transpose_mul, transpose_transpose, hY.eq,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_sub, Matrix.mul_assoc]
  rw [h2]; abel
/-- Divided-step linearized implicit-Euler equivalence for the 1-stage Rosenbrock equation. -/
theorem rosenbrockLyapResidual_eq_zero_iff_div [Fintype q] [DecidableEq q]
    (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) {Y_l : Matrix z z ℝ} (hY : Y_l.IsSymm) (X_next : Matrix n n ℝ) :
    rosenbrockLyapResidual E A B C τ Z_l Y_l X_next = 0 ↔
      (1 / τ) • (Eᵀ * (X_next - Z_l * Y_l * Z_lᵀ) * E) =
        areResidual E A B C (Z_l * Y_l * Z_lᵀ) +
          areFrechetDeriv E A B (Z_l * Y_l * Z_lᵀ) (X_next - Z_l * Y_l * Z_lᵀ) := by
  rw [rosenbrockLyapResidual_eq_areResidual_add_frechet_sub E A B C τ Z_l hY X_next, sub_eq_zero,
    eq_comm]
/-- Exact 1-stage Rosenbrock / linearized implicit-Euler equivalence for `τ ≠ 0`. -/
theorem rosenbrockLyapResidual_eq_zero_iff [Fintype q] [DecidableEq q]
    (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) {τ : ℝ} (hτ : τ ≠ 0)
    (Z_l : Matrix n z ℝ) {Y_l : Matrix z z ℝ} (hY : Y_l.IsSymm) (X_next : Matrix n n ℝ) :
    rosenbrockLyapResidual E A B C τ Z_l Y_l X_next = 0 ↔
      Eᵀ * (X_next - Z_l * Y_l * Z_lᵀ) * E =
        τ • (areResidual E A B C (Z_l * Y_l * Z_lᵀ) +
          areFrechetDeriv E A B (Z_l * Y_l * Z_lᵀ) (X_next - Z_l * Y_l * Z_lᵀ)) := by
  rw [rosenbrockLyapResidual_eq_zero_iff_div E A B C τ Z_l hY X_next]
  exact ⟨fun h ↦ by rw [← h, smul_smul, mul_one_div_cancel hτ, one_smul],
    fun h ↦ by rw [h, smul_smul, one_div_mul_cancel hτ, one_smul]⟩
/-- Warm-start Rosenbrock Lyapunov residual identity at `X_next = Z_l * Y_l * Z_lᵀ`. -/
theorem rosenbrockLyapResidual_self [Fintype q] [DecidableEq q]
    (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) {Y_l : Matrix z z ℝ} (hY : Y_l.IsSymm) :
    rosenbrockLyapResidual E A B C τ Z_l Y_l (Z_l * Y_l * Z_lᵀ) =
      areResidual E A B C (Z_l * Y_l * Z_lᵀ) := by
  rw [rosenbrockLyapResidual_eq_areResidual_add_frechet_sub E A B C τ Z_l hY]; simp
/-- Outer factor of the naive `q + 3z` warm-start Rosenbrock residual. -/
def rosenbrockNaiveResidualR (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) (C : Matrix q n ℝ) :
    Matrix n ((q ⊕ z) ⊕ (z ⊕ z)) ℝ :=
  fromCols (rosenbrockStepG E C Z_l)
    (fromCols (Eᵀ * Z_l) ((rosenbrockStepA E A B τ (Z_l * Y_l * Z_lᵀ))ᵀ * Z_l))
/-- Inner matrix of the naive `q + 3z` warm-start Rosenbrock residual. -/
def rosenbrockNaiveResidualT [DecidableEq q] (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) :
    Matrix ((q ⊕ z) ⊕ (z ⊕ z)) ((q ⊕ z) ⊕ (z ⊕ z)) ℝ :=
  fromBlocks (rosenbrockStepS (q := q) B τ Z_l Y_l) 0 0 (fromBlocks 0 Y_l Y_l 0)
theorem rosenbrockNaiveResidualR_def (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) (C : Matrix q n ℝ) :
    rosenbrockNaiveResidualR E A B τ Z_l Y_l C = fromCols (rosenbrockStepG E C Z_l)
      (fromCols (Eᵀ * Z_l) ((rosenbrockStepA E A B τ (Z_l * Y_l * Z_lᵀ))ᵀ * Z_l)) := rfl
theorem rosenbrockNaiveResidualT_def [DecidableEq q] (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) : rosenbrockNaiveResidualT (q := q) B τ Z_l Y_l =
      fromBlocks (rosenbrockStepS (q := q) B τ Z_l Y_l) 0 0 (fromBlocks 0 Y_l Y_l 0) := rfl
/-- Symmetry of `rosenbrockNaiveResidualT` when `Y_l` is symmetric. -/
theorem isSymm_rosenbrockNaiveResidualT [DecidableEq q] (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) {Y_l : Matrix z z ℝ} (hY : Y_l.IsSymm) :
    (rosenbrockNaiveResidualT (q := q) B τ Z_l Y_l).IsSymm :=
  IsSymm.fromBlocks (isSymm_rosenbrockStepS B τ Z_l hY) transpose_zero
    (IsSymm.fromBlocks isSymm_zero hY.eq isSymm_zero)
/-- Exact reconstruction of the warm-start Rosenbrock Lyapunov residual from `q + 3z`. -/
theorem rosenbrockNaiveResidualR_mul_T_mul_transpose [Fintype q] [DecidableEq q]
    (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) :
    rosenbrockNaiveResidualR E A B τ Z_l Y_l C * rosenbrockNaiveResidualT (q := q) B τ Z_l Y_l *
        (rosenbrockNaiveResidualR E A B τ Z_l Y_l C)ᵀ =
      rosenbrockLyapResidual E A B C τ Z_l Y_l (Z_l * Y_l * Z_lᵀ) := by
  rw [rosenbrockNaiveResidualR_def, rosenbrockNaiveResidualT_def, rosenbrockLyapResidual_def]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, zero_add, add_zero, transpose_fromCols,
    fromCols_mul_fromRows, transpose_mul, transpose_transpose, Matrix.mul_assoc]; abel
/-- Naive `(q + 3z)` rank bound for the warm-start Rosenbrock Lyapunov residual. -/
theorem rank_rosenbrockLyapResidual_self_naive_le [Fintype q] [DecidableEq q]
    (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) :
    (rosenbrockLyapResidual E A B C τ Z_l Y_l (Z_l * Y_l * Z_lᵀ)).rank ≤
      Fintype.card q + 3 * Fintype.card z := by
  rw [← rosenbrockNaiveResidualR_mul_T_mul_transpose E A B C τ Z_l Y_l]
  have h := rank_mul_mul_transpose_le (rosenbrockNaiveResidualR E A B τ Z_l Y_l C)
    (rosenbrockNaiveResidualT (q := q) B τ Z_l Y_l)
  simp only [Fintype.card_sum] at h; omega
/-- Outer factor `[Cᵀ | A_lᵀ * Z_l | Eᵀ * Z_l]` of the compressed `(q + 2z)` Rosenbrock residual.
-/
def rosenbrockCompressedResidualR (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) (C : Matrix q n ℝ) : Matrix n (q ⊕ (z ⊕ z)) ℝ :=
  fromCols Cᵀ (fromCols ((rosenbrockStepA E A B τ (Z_l * Y_l * Z_lᵀ))ᵀ * Z_l) (Eᵀ * Z_l))
/-- Inner matrix of the compressed `(q + 2z)` warm-start Rosenbrock residual. -/
def rosenbrockCompressedResidualT [DecidableEq q] (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) : Matrix (q ⊕ (z ⊕ z)) (q ⊕ (z ⊕ z)) ℝ :=
  fromBlocks (1 : Matrix q q ℝ) 0 0
    (fromBlocks 0 Y_l Y_l (Y_l * Z_lᵀ * B * Bᵀ * Z_l * Y_l + (1 / τ) • Y_l))
theorem rosenbrockCompressedResidualR_def (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) (C : Matrix q n ℝ) :
    rosenbrockCompressedResidualR E A B τ Z_l Y_l C = fromCols Cᵀ
      (fromCols ((rosenbrockStepA E A B τ (Z_l * Y_l * Z_lᵀ))ᵀ * Z_l) (Eᵀ * Z_l)) := rfl
theorem rosenbrockCompressedResidualT_def [DecidableEq q] (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) :
    rosenbrockCompressedResidualT (q := q) B τ Z_l Y_l = fromBlocks (1 : Matrix q q ℝ) 0 0
      (fromBlocks 0 Y_l Y_l (Y_l * Z_lᵀ * B * Bᵀ * Z_l * Y_l + (1 / τ) • Y_l)) := rfl
/-- Symmetry of `rosenbrockCompressedResidualT` when `Y_l` is symmetric. -/
theorem isSymm_rosenbrockCompressedResidualT [DecidableEq q] (B : Matrix n m ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) {Y_l : Matrix z z ℝ} (hY : Y_l.IsSymm) :
    (rosenbrockCompressedResidualT (q := q) B τ Z_l Y_l).IsSymm := by
  rw [rosenbrockCompressedResidualT_def]
  refine IsSymm.fromBlocks isSymm_one transpose_zero (IsSymm.fromBlocks isSymm_zero hY.eq ?_)
  rw [IsSymm, transpose_add, transpose_smul, hY.eq]; congr 1
  simp only [transpose_mul, transpose_transpose, hY.eq, Matrix.mul_assoc]
/-- Compressed `(q + 2z)` warm-start Rosenbrock residual identity exploiting `Eᵀ * Z_l`. -/
theorem rosenbrockCompressedResidualR_mul_T_mul_transpose [Fintype q] [DecidableEq q]
    (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) (Y_l : Matrix z z ℝ) :
    rosenbrockCompressedResidualR E A B τ Z_l Y_l C *
        rosenbrockCompressedResidualT (q := q) B τ Z_l Y_l *
        (rosenbrockCompressedResidualR E A B τ Z_l Y_l C)ᵀ =
      rosenbrockLyapResidual E A B C τ Z_l Y_l (Z_l * Y_l * Z_lᵀ) := by
  rw [rosenbrockCompressedResidualR_def, rosenbrockCompressedResidualT_def,
    rosenbrockLyapResidual_def, rosenbrockStepG_mul_S_mul_transpose]
  simp only [fromCols_mul_fromBlocks, Matrix.mul_zero, zero_add, add_zero, Matrix.mul_one,
    transpose_fromCols, fromCols_mul_fromRows, transpose_mul, transpose_transpose,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]; abel
omit [Fintype n] [Fintype m] in
/-- Strictly fewer columns in `(q + 2z)` than in `(q + 3z)` when `z` is nonempty. -/
theorem card_compressed_rosenbrock_lt_naive [Fintype q] [Nonempty z] :
    Fintype.card (q ⊕ (z ⊕ z)) < Fintype.card ((q ⊕ z) ⊕ (z ⊕ z)) := by
  simp only [Fintype.card_sum]; have hz : 0 < Fintype.card z := Fintype.card_pos; omega
/-- Improved rank bound `≤ card q + 2 * card z` for the warm-start Rosenbrock residual. -/
theorem rank_rosenbrockLyapResidual_self_le [Fintype q] [DecidableEq q]
    (E A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix q n ℝ) (τ : ℝ)
    (Z_l : Matrix n z ℝ) {Y_l : Matrix z z ℝ} (hY : Y_l.IsSymm) :
    (rosenbrockLyapResidual E A B C τ Z_l Y_l (Z_l * Y_l * Z_lᵀ)).rank ≤
      Fintype.card q + 2 * Fintype.card z := by
  rw [rosenbrockLyapResidual_self E A B C τ Z_l hY]
  exact rank_areResidual_factored_le E A B C Z_l Y_l

end RosenbrockStep

section GeneralizedLyapunovSolvability

variable [Fintype n] [DecidableEq n]

/-- Unique solvability of generalized continuous Lyapunov equations when `IsUnit E` and
`(E⁻¹ * A_l).IsHurwitzStable`. -/
theorem existsUnique_generalizedLyap_of_isUnit_of_isHurwitzStable
    {E A_l : Matrix n n ℝ} (hE : IsUnit E) (hH : (E⁻¹ * A_l).IsHurwitzStable)
    (W : Matrix n n ℝ) : ∃! X : Matrix n n ℝ, W + A_lᵀ * X * E + Eᵀ * X * A_l = 0 := by
  have hEE : E * E⁻¹ = 1 := mul_nonsing_inv E ((isUnit_iff_isUnit_det E).mp hE)
  have hEt : (E⁻¹)ᵀ * Eᵀ = 1 := by rw [← transpose_mul, hEE, transpose_one]
  let L : Matrix n n ℝ →ₗ[ℝ] Matrix n n ℝ :=
    { toFun := fun X ↦ A_lᵀ * X * E + Eᵀ * X * A_l
      map_add' := fun X Y ↦ by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_add, Matrix.add_mul]; abel
      map_smul' := fun c X ↦ by
        simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add, RingHom.id_apply] }
  have hinj : Function.Injective L := by
    rw [injective_iff_map_eq_zero]; intro X hX
    have h1 : (E⁻¹ * A_l)ᵀ * (Eᵀ * X * E) = A_lᵀ * X * E := by
      rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc]; nth_rw 2 [← Matrix.mul_assoc]
      rw [hEt, Matrix.one_mul, ← Matrix.mul_assoc]
    have h2 : (Eᵀ * X * E) * ((E⁻¹ * A_l)ᵀ)ᵀ = Eᵀ * X * A_l := by
      rw [transpose_transpose]; calc (Eᵀ * X * E) * (E⁻¹ * A_l)
          = Eᵀ * X * (E * E⁻¹) * A_l := by simp only [Matrix.mul_assoc]
        _ = Eᵀ * X * A_l := by rw [hEE, Matrix.mul_one]
    have hZ : Eᵀ * X * E = 0 :=
      hH.transpose.eq_zero_of_mul_add_mul_transpose_eq_zero (by rw [h1, h2]; exact hX)
    calc X = ((E⁻¹)ᵀ * Eᵀ) * X * (E * E⁻¹) := by rw [hEt, hEE, Matrix.one_mul, Matrix.mul_one]
      _ = (E⁻¹)ᵀ * (Eᵀ * X * E) * E⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hZ, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨X, hX⟩ := (LinearMap.injective_iff_surjective.mp hinj) (-W)
  refine ⟨X, ?_, fun Y hY ↦ hinj ?_⟩
  · change W + A_lᵀ * X * E + Eᵀ * X * A_l = 0
    rw [add_assoc, show A_lᵀ * X * E + Eᵀ * X * A_l = -W from hX, add_neg_cancel]
  · refine (eq_neg_of_add_eq_zero_right ?_).trans hX.symm
    change W + (A_lᵀ * Y * E + Eᵀ * Y * A_l) = 0; rw [← add_assoc]; exact hY

/-- Symmetric unique solvability of `W + A_lᵀ * X * E + Eᵀ * X * A_l = 0` when `W.IsSymm`. -/
theorem existsUnique_isSymm_generalizedLyap_of_isUnit_of_isHurwitzStable
    {E A_l W : Matrix n n ℝ} (hE : IsUnit E) (hH : (E⁻¹ * A_l).IsHurwitzStable) (hW : W.IsSymm) :
    ∃! X : Matrix n n ℝ, X.IsSymm ∧ W + A_lᵀ * X * E + Eᵀ * X * A_l = 0 := by
  obtain ⟨X, hX, huniq⟩ := existsUnique_generalizedLyap_of_isUnit_of_isHurwitzStable hE hH W
  have hXt : W + A_lᵀ * Xᵀ * E + Eᵀ * Xᵀ * A_l = 0 := by
    have ht : (W + A_lᵀ * X * E + Eᵀ * X * A_l)ᵀ = 0 := by rw [hX, transpose_zero]
    rw [transpose_add, transpose_add, hW.eq] at ht
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc] at ht
    rw [add_assoc, add_comm (Eᵀ * (Xᵀ * A_l)), ← add_assoc] at ht
    simpa only [Matrix.mul_assoc] using ht
  exact ⟨X, ⟨huniq Xᵀ hXt, hX⟩, fun Y ⟨_, hY⟩ ↦ huniq Y hY⟩

/-- Unique symmetric solvability of the Newton–Kleinman Lyapunov step. -/
theorem existsUnique_newtonStep_of_isUnit_of_isHurwitzStable [Fintype m] [Fintype q]
    [DecidableEq m] [DecidableEq q] {E A : Matrix n n ℝ} (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (X_l : Matrix n n ℝ) (hE : IsUnit E) (hH : (E⁻¹ * newtonStepA E A B X_l).IsHurwitzStable) :
    ∃! X_next : Matrix n n ℝ, X_next.IsSymm ∧ newtonLyapResidual E A B C X_l X_next = 0 := by
  have hW := isSymm_mul_mul_transpose (newtonStepG E B C X_l) (isSymm_newtonStepS q m)
  simpa only [newtonLyapResidual_def] using
    existsUnique_isSymm_generalizedLyap_of_isUnit_of_isHurwitzStable hE hH hW

/-- Unique symmetric solvability of the first-order Rosenbrock Lyapunov step. -/
theorem existsUnique_rosenbrockStep_of_isUnit_of_isHurwitzStable [Fintype m] [Fintype q]
    [Fintype z] [DecidableEq q] {E A : Matrix n n ℝ} (B : Matrix n m ℝ) (C : Matrix q n ℝ)
    (τ : ℝ) (Z_l : Matrix n z ℝ) {Y_l : Matrix z z ℝ} (hY : Y_l.IsSymm) (hE : IsUnit E)
    (hH : (E⁻¹ * rosenbrockStepA E A B τ (Z_l * Y_l * Z_lᵀ)).IsHurwitzStable) :
    ∃! X_next : Matrix n n ℝ,
      X_next.IsSymm ∧ rosenbrockLyapResidual E A B C τ Z_l Y_l X_next = 0 := by
  have hW := isSymm_mul_mul_transpose (rosenbrockStepG E C Z_l) (isSymm_rosenbrockStepS B τ Z_l hY)
  simpa only [rosenbrockLyapResidual_def] using
    existsUnique_isSymm_generalizedLyap_of_isUnit_of_isHurwitzStable hE hH hW

end GeneralizedLyapunovSolvability
end DifferentialRiccati

/-! ### 3. Concrete Non-Degenerate `Fin 2` Riccati Witness -/

section FinTwoWitnesses

/-- Non-diagonal symmetric positive-definite `2 × 2` mass matrix `E = [[2, 1], [1, 2]]`. -/
def riccatiWitnessE : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then 2 else 1
/-- Coupled non-diagonal Hurwitz `2 × 2` state matrix `A = [[-4, 1], [2, -5]]`. -/
def riccatiWitnessA : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with | 0, 0 => -4 | 0, 1 => 1 | 1, 0 => 2 | 1, 1 => -5
/-- Coupled `2 × 1` input matrix `B = [[1], [1]]`. -/
def riccatiWitnessB : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
/-- Coupled `1 × 2` output matrix `C = [[1, 1]]`. -/
def riccatiWitnessC : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ 1
/-- Rank-one non-diagonal outer factor `Z_l = [[1], [1]]`. -/
def riccatiWitnessZ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1
/-- Inner symmetric factor `Y_l = [[1]]`. -/
def riccatiWitnessY : Matrix (Fin 1) (Fin 1) ℝ := 1

private lemma isUnit_and_inv_eq_of_fin_two {M Minv : Matrix (Fin 2) (Fin 2) ℝ}
    (hR : ∀ i j, (M * Minv) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j)
    (hL : ∀ i j, (Minv * M) i j = (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) : IsUnit M ∧ M⁻¹ = Minv :=
  ⟨⟨⟨M, Minv, Matrix.ext hR, Matrix.ext hL⟩, rfl⟩, inv_eq_right_inv (Matrix.ext hR)⟩
private lemma isHurwitzStable_of_fin_two {M : Matrix (Fin 2) (Fin 2) ℝ}
    (htr : M 0 0 + M 1 1 < 0) (hdet : 0 < M 0 0 * M 1 1 - M 0 1 * M 1 0) : M.IsHurwitzStable := by
  rw [isHurwitzStable_fin_two_iff, trace_fin_two, det_fin_two]; exact ⟨htr, hdet⟩

/-- Joint `Fin 2` witness verifying nonsingular `(E, A, B, C)`, symmetric `X_l = Z_l * Y_l * Z_lᵀ`,
Woodbury invertibility at `α = 2`, Newton–Kleinman and Rosenbrock (`τ = 10`) unique solvability,
and naive ARE residual factorization. -/
theorem riccatiWitness_joint_verification :
    let E := riccatiWitnessE; let A := riccatiWitnessA; let B := riccatiWitnessB
    let C := riccatiWitnessC; let Z_l := riccatiWitnessZ; let Y_l := riccatiWitnessY
    let X_l := Z_l * Y_l * Z_lᵀ; let U := -B; let V := Eᵀ * X_lᵀ * B
    IsUnit E ∧ E.IsSymm ∧ E 0 1 ≠ 0 ∧ A.IsHurwitzStable ∧ (E⁻¹ * A).IsHurwitzStable ∧
      A 0 1 ≠ 0 ∧ B ≠ 0 ∧ C ≠ 0 ∧ X_l.IsSymm ∧ X_l ≠ 0 ∧ X_l 0 1 ≠ 0 ∧
      IsUnit (A + (2 : ℝ) • E) ∧
      IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Vᵀ * (A + (2 : ℝ) • E)⁻¹ * U) ∧
      IsUnit (newtonStepA E A B X_l + (2 : ℝ) • E) ∧
      (newtonStepA E A B X_l + (2 : ℝ) • E)⁻¹ =
        (A + (2 : ℝ) • E)⁻¹ - (A + (2 : ℝ) • E)⁻¹ * U *
          ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Vᵀ * (A + (2 : ℝ) • E)⁻¹ * U)⁻¹ * Vᵀ *
            (A + (2 : ℝ) • E)⁻¹ ∧
      (E⁻¹ * newtonStepA E A B X_l).IsHurwitzStable ∧
      (∃! X_next : Matrix (Fin 2) (Fin 2) ℝ,
        X_next.IsSymm ∧ newtonLyapResidual E A B C X_l X_next = 0) ∧
      areNaiveResidualR E A C Z_l * areNaiveResidualT B Z_l Y_l *
          (areNaiveResidualR E A C Z_l)ᵀ = areResidual E A B C X_l ∧
      (E⁻¹ * rosenbrockStepA E A B 10 X_l).IsHurwitzStable ∧
      (∃! X_next : Matrix (Fin 2) (Fin 2) ℝ,
        X_next.IsSymm ∧ rosenbrockLyapResidual E A B C 10 Z_l Y_l X_next = 0) := by
  intro E A B C Z_l Y_l X_l U V
  let Einv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if i = j then (2 / 3 : ℝ) else -(1 / 3)
  have hE_pair := isUnit_and_inv_eq_of_fin_two (M := E) (Minv := Einv)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [E, riccatiWitnessE, Einv, Matrix.mul_apply] <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [E, riccatiWitnessE, Einv, Matrix.mul_apply] <;> norm_num)
  have hE_symm : E.IsSymm := by ext i j; fin_cases i <;> fin_cases j <;> simp [E, riccatiWitnessE]
  have hA_hurw : A.IsHurwitzStable := isHurwitzStable_of_fin_two
    (by simp [A, riccatiWitnessA]; norm_num) (by simp [A, riccatiWitnessA]; norm_num)
  have hEA_hurw : (E⁻¹ * A).IsHurwitzStable := by
    rw [hE_pair.2]; refine isHurwitzStable_of_fin_two ?_ ?_ <;>
      simp [A, Einv, riccatiWitnessA, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hX_symm : X_l.IsSymm := isSymm_mul_mul_transpose Z_l (isSymm_one (n := Fin 1) (α := ℝ))
  have hX_entry : ∀ i j, X_l i j = 1 := fun i j ↦ by fin_cases i <;> fin_cases j <;>
    simp [X_l, Z_l, Y_l, riccatiWitnessZ, riccatiWitnessY, Matrix.mul_apply]
  let P := A + (2 : ℝ) • E
  let Pinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦
    match i, j with | 0, 0 => 1 / 12 | 0, 1 => 1 / 4 | 1, 0 => 1 / 3 | 1, 1 => 0
  have hP_pair := isUnit_and_inv_eq_of_fin_two (M := P) (Minv := Pinv)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [P, A, E, riccatiWitnessA, riccatiWitnessE, Pinv, Matrix.mul_apply] <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;>
      simp [P, A, E, riccatiWitnessA, riccatiWitnessE, Pinv, Matrix.mul_apply] <;> norm_num)
  have hCap_eq : (1 : Matrix (Fin 1) (Fin 1) ℝ) + Vᵀ * P⁻¹ * U = (-3 : ℝ) • 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [V, U, B, E, Pinv, hP_pair.2, hX_symm.eq, riccatiWitnessE, riccatiWitnessB, hX_entry,
      Matrix.mul_apply, Fin.sum_univ_two]; norm_num
  have hCap_unit : IsUnit ((1 : Matrix (Fin 1) (Fin 1) ℝ) + Vᵀ * P⁻¹ * U) := by
    rw [hCap_eq]; refine ⟨⟨(-3 : ℝ) • 1, (-(1 / 3) : ℝ) • 1, ?_, ?_⟩, rfl⟩ <;>
      (rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul]; norm_num)
  have hPencil_eq := newtonStepA_add_smul_eq_lowRankUpdatedPencil E A B 2 X_l
  have hNewt_hurw : (E⁻¹ * newtonStepA E A B X_l).IsHurwitzStable := by
    rw [hE_pair.2]; refine isHurwitzStable_of_fin_two ?_ ?_ <;>
      simp [Einv, newtonStepA_def, A, E, B, riccatiWitnessA, riccatiWitnessE, riccatiWitnessB,
        hX_entry, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hRos_hurw : (E⁻¹ * rosenbrockStepA E A B 10 X_l).IsHurwitzStable := by
    rw [hE_pair.2]; refine isHurwitzStable_of_fin_two ?_ ?_ <;>
      simp [Einv, rosenbrockStepA_def, A, E, B, riccatiWitnessA, riccatiWitnessE, riccatiWitnessB,
        hX_entry, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  refine ⟨hE_pair.1, hE_symm, by simp [E, riccatiWitnessE], hA_hurw, hEA_hurw,
    by simp [A, riccatiWitnessA],
    fun h ↦ by simpa [B, riccatiWitnessB] using congrFun (congrFun h 0) 0,
    fun h ↦ by simpa [C, riccatiWitnessC] using congrFun (congrFun h 0) 0,
    hX_symm, fun h ↦ by simpa [hX_entry] using congrFun (congrFun h 0) 0,
    by rw [hX_entry]; exact one_ne_zero, hP_pair.1, hCap_unit,
    hPencil_eq ▸ (isUnit_lowRankUpdatedPencil_iff _ _ 2 _ _ hP_pair.1).mpr hCap_unit,
    hPencil_eq ▸ inv_lowRankUpdatedPencil hP_pair.1 hCap_unit,
    hNewt_hurw, existsUnique_newtonStep_of_isUnit_of_isHurwitzStable _ _ _ hE_pair.1 hNewt_hurw,
    areNaiveResidualR_mul_areNaiveResidualT_mul_transpose _ _ _ _ _ _, hRos_hurw,
    existsUnique_rosenbrockStep_of_isUnit_of_isHurwitzStable _ _ 10 _
      isSymm_one hE_pair.1 hRos_hurw⟩

end FinTwoWitnesses
end Papers.arxiv_2406_13477
