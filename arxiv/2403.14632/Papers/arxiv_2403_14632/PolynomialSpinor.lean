module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Selime Beyza Özçevik and Abdullah Dertli, "Hyperbolic Jacobsthal Spinor Sequences and Their
Mathematical Properties", arXiv:2403.14632v1, https://arxiv.org/abs/2403.14632v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2403_14632.JacobsthalSpinor

/-!
# Hyperbolic Jacobsthal Polynomial Spinor Sequence

This module formalizes Section 4 (lines 502--554) of *Hyperbolic Jacobsthal Spinor Sequences and
Their Mathematical Properties* (`arXiv:2403.14632`), defining the Jacobsthal polynomial sequence
`jacobsthalPoly R : ℕ → R[X]` via `LinearRecurrence.lucasU 1 (-2 * Polynomial.X)`, its evaluation
`jacobsthalPolyAt x`, and the hyperbolic Jacobsthal polynomial spinor sequences `hsjPoly R` and
`hsjPolyAt x` via `quatToSpinor`, establishing specialization at `x = 1` to `hsj R`, the repaired
algebraic, field, and real Binet formulas (Theorem 4.1), and the repaired formal power-series and
real-analytic generating functions (Theorem 4.2).

## Main declarations

- `HyperbolicSpinor.jacobsthalPoly`, `HyperbolicSpinor.jacobsthalPolyAt`,
  `HyperbolicSpinor.eval_jacobsthalPoly`, `HyperbolicSpinor.jacobsthalPolyAt_one`: Jacobsthal
  polynomials $J_n(X) \in R[X]$, scalar evaluations $J_n(x) \in R$, and $J_n(1) = J_n$.
- `HyperbolicSpinor.hsjPoly`, `HyperbolicSpinor.hsjPolyAt`, `HyperbolicSpinor.eval_hsjPoly`,
  `HyperbolicSpinor.hsjPolyAt_one`: hyperbolic Jacobsthal polynomial spinors $HSJ_n(X)$ and
  $HSJ_n(x)$, second-order recurrences, and specialization $HSJ_n(1) = HSJ_n$.
- `HyperbolicSpinor.polySpinorA`, `HyperbolicSpinor.polySpinorB`,
  `HyperbolicSpinor.two_mul_sub_smul_hsjPolyAt`, `HyperbolicSpinor.hsjPolyAt_binet_field`,
  `HyperbolicSpinor.hsjPolyAt_binet_real`: algebraic, field, and real Binet formulas for
  `hsjPolyAt x n` (Theorem 4.1, repaired).
- `HyperbolicSpinor.hsjPoly_powerSeries_mul`, `HyperbolicSpinor.hsjPolyAt_powerSeries_mul`,
  `HyperbolicSpinor.hsjPolyAt_powerSeries_eq_mul_inv`,
  `HyperbolicSpinor.hsjPolyAt_summable_real`, `HyperbolicSpinor.hsjPolyAt_tsum_real`: formal power
  series and convergent real-analytic generating functions (Theorem 4.2, repaired).

## Source correspondence

- `main.tex`, Section 4 (lines 502--554): definitions of $J_n(x)$
  and $HSJ_n(x)$, recurrence $HSJ_n(x) = HSJ_{n-1}(x) + 2x HSJ_{n-2}(x)$, Theorem 4.1, and
  Theorem 4.2.
-/

@[expose] public section

open scoped PowerSeries
open Polynomial

namespace Papers.arxiv_2403_14632

namespace HyperbolicSpinor

/-! ### 1. Jacobsthal polynomials and hyperbolic Jacobsthal polynomial spinors -/

section PolyDef

/-- The $n$-th Jacobsthal polynomial $J_n(X) \in R[X]$ defined by $J_0(X) = 0$, $J_1(X) = 1$,
and $J_{n+2}(X) = J_{n+1}(X) + 2X J_n(X)$, realized as `LinearRecurrence.lucasU 1 (-2 * X)`. -/
noncomputable def jacobsthalPoly (R : Type*) [CommRing R] (n : ℕ) : R[X] :=
  LinearRecurrence.lucasU (1 : R[X]) (-2 * Polynomial.X) n

/-- Evaluated Jacobsthal polynomial sequence $J_n(x) \in R$ defined by $J_0(x) = 0$, $J_1(x) = 1$,
and $J_{n+2}(x) = J_{n+1}(x) + 2x J_n(x)$, realized as `LinearRecurrence.lucasU 1 (-2 * x)`. -/
def jacobsthalPolyAt {R : Type*} [CommRing R] (x : R) (n : ℕ) : R :=
  LinearRecurrence.lucasU (1 : R) (-2 * x) n

section PolyLemmas

variable {R : Type*} [CommRing R]

/-- Definitional relation linking `HyperbolicSpinor.jacobsthalPoly` to
`LinearRecurrence.lucasU`. -/
theorem jacobsthalPoly_def (n : ℕ) :
    jacobsthalPoly R n = LinearRecurrence.lucasU (1 : R[X]) (-2 * Polynomial.X) n := rfl

/-- Definitional relation linking `HyperbolicSpinor.jacobsthalPolyAt` to
`LinearRecurrence.lucasU`. -/
theorem jacobsthalPolyAt_def (x : R) (n : ℕ) :
    jacobsthalPolyAt x n = LinearRecurrence.lucasU (1 : R) (-2 * x) n := rfl

@[simp, grind =]
theorem jacobsthalPoly_zero : jacobsthalPoly R 0 = 0 :=
  LinearRecurrence.lucasU_zero _ _

@[simp, grind =]
theorem jacobsthalPoly_one : jacobsthalPoly R 1 = 1 :=
  LinearRecurrence.lucasU_one _ _

/-- Second-order linear recurrence for Jacobsthal polynomials:
$J_{n+2}(X) = J_{n+1}(X) + 2X \cdot J_n(X)$. -/
theorem jacobsthalPoly_add_two (n : ℕ) :
    jacobsthalPoly R (n + 2) =
      jacobsthalPoly R (n + 1) + 2 * Polynomial.X * jacobsthalPoly R n := by
  rw [jacobsthalPoly_def, jacobsthalPoly_def, jacobsthalPoly_def, LinearRecurrence.lucasU_add_two]
  ring

@[simp, grind =]
theorem jacobsthalPoly_two : jacobsthalPoly R 2 = 1 := by
  rw [jacobsthalPoly_add_two 0, jacobsthalPoly_one, jacobsthalPoly_zero]
  ring

@[simp, grind =]
theorem jacobsthalPolyAt_zero (x : R) : jacobsthalPolyAt x 0 = 0 :=
  LinearRecurrence.lucasU_zero _ _

@[simp, grind =]
theorem jacobsthalPolyAt_one_idx (x : R) : jacobsthalPolyAt x 1 = 1 :=
  LinearRecurrence.lucasU_one _ _

/-- Second-order linear recurrence for evaluated Jacobsthal polynomials:
$J_{n+2}(x) = J_{n+1}(x) + 2x \cdot J_n(x)$. -/
theorem jacobsthalPolyAt_add_two (x : R) (n : ℕ) :
    jacobsthalPolyAt x (n + 2) = jacobsthalPolyAt x (n + 1) + 2 * x * jacobsthalPolyAt x n := by
  rw [jacobsthalPolyAt_def, jacobsthalPolyAt_def, jacobsthalPolyAt_def,
    LinearRecurrence.lucasU_add_two]
  ring

@[simp, grind =]
theorem jacobsthalPolyAt_two (x : R) : jacobsthalPolyAt x 2 = 1 := by
  rw [jacobsthalPolyAt_add_two x 0, jacobsthalPolyAt_one_idx, jacobsthalPolyAt_zero]
  ring

private lemma jacobsthalPolyAt_three (x : R) : jacobsthalPolyAt x 3 = 2 * x + 1 := by
  rw [show (3 : ℕ) = 1 + 2 by omega, jacobsthalPolyAt_add_two, jacobsthalPolyAt_two,
    jacobsthalPolyAt_one_idx]
  ring

private lemma jacobsthalPolyAt_four (x : R) : jacobsthalPolyAt x 4 = 4 * x + 1 := by
  change jacobsthalPolyAt x (2 + 2) = 4 * x + 1
  rw [jacobsthalPolyAt_add_two, jacobsthalPolyAt_three, jacobsthalPolyAt_two]
  ring

private lemma jacobsthalPolyAt_five (x : R) :
    jacobsthalPolyAt x 5 = 4 * x ^ 2 + 6 * x + 1 := by
  change jacobsthalPolyAt x (3 + 2) = 4 * x ^ 2 + 6 * x + 1
  rw [jacobsthalPolyAt_add_two, jacobsthalPolyAt_four, jacobsthalPolyAt_three]
  ring

/-- Functoriality of `jacobsthalPolyAt` under ring homomorphisms. -/
theorem jacobsthalPolyAt_map {S : Type*} [CommRing S] (f : R →+* S) (x : R) (n : ℕ) :
    f (jacobsthalPolyAt x n) = jacobsthalPolyAt (f x) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [jacobsthalPolyAt_add_two, jacobsthalPolyAt_add_two, map_add, map_mul, map_mul,
      map_ofNat, ih0, ih1]

/-- Evaluating the Jacobsthal polynomial `jacobsthalPoly R n` at `x : R` gives
`jacobsthalPolyAt x n`. -/
@[simp, grind =]
theorem eval_jacobsthalPoly (x : R) (n : ℕ) :
    (jacobsthalPoly R n).eval x = jacobsthalPolyAt x n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [jacobsthalPoly_add_two, jacobsthalPolyAt_add_two, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
      ih0, ih1]

/-- At `x = 1`, `jacobsthalPolyAt 1 n` recovers the Jacobsthal number `jacobsthal R n`. -/
@[simp, grind =]
theorem jacobsthalPolyAt_one (n : ℕ) : jacobsthalPolyAt (1 : R) n = jacobsthal R n := by
  rw [jacobsthalPolyAt_def, jacobsthal_def, mul_one]

end PolyLemmas

/-- The $n$-th hyperbolic Jacobsthal polynomial spinor
$HSJ_n(X) = [J_n(X) + j J_{n+3}(X), -J_{n+1}(X) + j J_{n+2}(X)]^T$ over $R[X]$. -/
noncomputable def hsjPoly (R : Type*) [CommRing R] (n : ℕ) : HyperbolicSpinor R[X] :=
  quatToSpinor R[X]
    ⟨jacobsthalPoly R n, jacobsthalPoly R (n + 1),
      jacobsthalPoly R (n + 2), jacobsthalPoly R (n + 3)⟩

/-- Evaluated hyperbolic Jacobsthal polynomial spinor $HSJ_n(x)$ at $x \in R$. -/
def hsjPolyAt {R : Type*} [CommRing R] (x : R) (n : ℕ) : HyperbolicSpinor R :=
  quatToSpinor R
    ⟨jacobsthalPolyAt x n, jacobsthalPolyAt x (n + 1),
      jacobsthalPolyAt x (n + 2), jacobsthalPolyAt x (n + 3)⟩

section HSJPolyLemmas

variable {R : Type*} [CommRing R]

/-- Definitional unfolding of `HyperbolicSpinor.hsjPoly`. -/
theorem hsjPoly_def (n : ℕ) :
    hsjPoly R n =
      quatToSpinor R[X]
        ⟨jacobsthalPoly R n, jacobsthalPoly R (n + 1),
          jacobsthalPoly R (n + 2), jacobsthalPoly R (n + 3)⟩ := rfl

/-- Explicit coordinate presentation of `hsjPoly R n`. -/
theorem hsjPoly_eq (n : ℕ) :
    hsjPoly R n =
      ![⟨jacobsthalPoly R n, jacobsthalPoly R (n + 3)⟩,
        ⟨-jacobsthalPoly R (n + 1), jacobsthalPoly R (n + 2)⟩] := by
  rw [hsjPoly_def, quatToSpinor_apply]

@[simp, grind =]
theorem hsjPoly_zero_coord (n : ℕ) :
    hsjPoly R n 0 = ⟨jacobsthalPoly R n, jacobsthalPoly R (n + 3)⟩ := by
  rw [hsjPoly_eq]; rfl

@[simp, grind =]
theorem hsjPoly_one_coord (n : ℕ) :
    hsjPoly R n 1 = ⟨-jacobsthalPoly R (n + 1), jacobsthalPoly R (n + 2)⟩ := by
  rw [hsjPoly_eq]; rfl

/-- Definitional unfolding of `HyperbolicSpinor.hsjPolyAt`. -/
theorem hsjPolyAt_def (x : R) (n : ℕ) :
    hsjPolyAt x n =
      quatToSpinor R
        ⟨jacobsthalPolyAt x n, jacobsthalPolyAt x (n + 1),
          jacobsthalPolyAt x (n + 2), jacobsthalPolyAt x (n + 3)⟩ := rfl

/-- Explicit coordinate presentation of `hsjPolyAt x n`. -/
theorem hsjPolyAt_eq (x : R) (n : ℕ) :
    hsjPolyAt x n =
      ![⟨jacobsthalPolyAt x n, jacobsthalPolyAt x (n + 3)⟩,
        ⟨-jacobsthalPolyAt x (n + 1), jacobsthalPolyAt x (n + 2)⟩] := by
  rw [hsjPolyAt_def, quatToSpinor_apply]

@[simp, grind =]
theorem hsjPolyAt_zero_coord (x : R) (n : ℕ) :
    hsjPolyAt x n 0 = ⟨jacobsthalPolyAt x n, jacobsthalPolyAt x (n + 3)⟩ := by
  rw [hsjPolyAt_eq]; rfl

@[simp, grind =]
theorem hsjPolyAt_one_coord (x : R) (n : ℕ) :
    hsjPolyAt x n 1 = ⟨-jacobsthalPolyAt x (n + 1), jacobsthalPolyAt x (n + 2)⟩ := by
  rw [hsjPolyAt_eq]; rfl

/-- Initial term $HSJ_0(x) = [(2x+1)j, -1+j]^T$. -/
theorem hsjPolyAt_zero (x : R) : hsjPolyAt x 0 = ![⟨0, 2 * x + 1⟩, ⟨-1, 1⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjPolyAt x 0 0 = ⟨0, 2 * x + 1⟩
    rw [hsjPolyAt_zero_coord, jacobsthalPolyAt_zero, jacobsthalPolyAt_three]
  · change hsjPolyAt x 0 1 = ⟨-1, 1⟩
    rw [hsjPolyAt_one_coord, jacobsthalPolyAt_one_idx, jacobsthalPolyAt_two]

/-- Second term $HSJ_1(x) = [1 + (4x+1)j, -1 + (2x+1)j]^T$. -/
theorem hsjPolyAt_one_idx (x : R) :
    hsjPolyAt x 1 = ![⟨1, 4 * x + 1⟩, ⟨-1, 2 * x + 1⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjPolyAt x 1 0 = ⟨1, 4 * x + 1⟩
    rw [hsjPolyAt_zero_coord, jacobsthalPolyAt_one_idx, jacobsthalPolyAt_four]
  · change hsjPolyAt x 1 1 = ⟨-1, 2 * x + 1⟩
    rw [hsjPolyAt_one_coord, jacobsthalPolyAt_two, jacobsthalPolyAt_three]

/-- Third term $HSJ_2(x) = [1 + (4x^2 + 6x + 1)j, -(2x+1) + (4x+1)j]^T$. -/
theorem hsjPolyAt_two (x : R) :
    hsjPolyAt x 2 = ![⟨1, 4 * x ^ 2 + 6 * x + 1⟩, ⟨-(2 * x + 1), 4 * x + 1⟩] := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjPolyAt x 2 0 = ⟨1, 4 * x ^ 2 + 6 * x + 1⟩
    rw [hsjPolyAt_zero_coord, jacobsthalPolyAt_two, jacobsthalPolyAt_five]
  · change hsjPolyAt x 2 1 = ⟨-(2 * x + 1), 4 * x + 1⟩
    rw [hsjPolyAt_one_coord, jacobsthalPolyAt_three, jacobsthalPolyAt_four]

/-- Second-order linear recurrence for `hsjPoly R`:
$HSJ_{n+2}(X) = HSJ_{n+1}(X) + 2X \cdot HSJ_n(X)$. -/
theorem hsjPoly_add_two (n : ℕ) :
    hsjPoly R (n + 2) =
      hsjPoly R (n + 1) + (2 * (Polynomial.X : R[X])) • hsjPoly R n := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjPoly R (n + 2) 0 =
        (hsjPoly R (n + 1) + (2 * (Polynomial.X : R[X])) • hsjPoly R n) 0
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjPoly_zero_coord, Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_smul, smul_eq_mul]
      rw [jacobsthalPoly_add_two]
    · simp only [hsjPoly_zero_coord, Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_smul, smul_eq_mul]
      rw [show n + 2 + 3 = (n + 3) + 2 by omega, jacobsthalPoly_add_two]
  · change hsjPoly R (n + 2) 1 =
        (hsjPoly R (n + 1) + (2 * (Polynomial.X : R[X])) • hsjPoly R n) 1
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjPoly_one_coord, Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_smul, smul_eq_mul]
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, jacobsthalPoly_add_two]
      ring
    · simp only [hsjPoly_one_coord, Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_smul, smul_eq_mul]
      rw [show n + 2 + 2 = (n + 2) + 2 by omega, jacobsthalPoly_add_two]

/-- Second-order linear recurrence for `hsjPolyAt x`:
$HSJ_{n+2}(x) = HSJ_{n+1}(x) + 2x \cdot HSJ_n(x)$. -/
theorem hsjPolyAt_add_two (x : R) (n : ℕ) :
    hsjPolyAt x (n + 2) = hsjPolyAt x (n + 1) + (2 * x) • hsjPolyAt x n := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjPolyAt x (n + 2) 0 = (hsjPolyAt x (n + 1) + (2 * x) • hsjPolyAt x n) 0
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjPolyAt_zero_coord, Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_smul, smul_eq_mul]
      rw [jacobsthalPolyAt_add_two]
    · simp only [hsjPolyAt_zero_coord, Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_smul, smul_eq_mul]
      rw [show n + 2 + 3 = (n + 3) + 2 by omega, jacobsthalPolyAt_add_two]
  · change hsjPolyAt x (n + 2) 1 = (hsjPolyAt x (n + 1) + (2 * x) • hsjPolyAt x n) 1
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [hsjPolyAt_one_coord, Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.re_add,
        QuadraticAlgebra.re_smul, smul_eq_mul]
      rw [show n + 2 + 1 = (n + 1) + 2 by omega, jacobsthalPolyAt_add_two]
      ring
    · simp only [hsjPolyAt_one_coord, Pi.add_apply, Pi.smul_apply, QuadraticAlgebra.im_add,
        QuadraticAlgebra.im_smul, smul_eq_mul]
      rw [show n + 2 + 2 = (n + 2) + 2 by omega, jacobsthalPolyAt_add_two]

/-- `hsjPoly R` solves `LinearRecurrence.orderTwo 1 (-algebraMap R[X] _ (2 * Polynomial.X))`. -/
theorem isSolution_orderTwo_hsjPoly :
    (LinearRecurrence.orderTwo (algebraMap R[X] (HyperbolicSpinor R[X]) 1)
      (algebraMap R[X] (HyperbolicSpinor R[X]) (-2 * Polynomial.X))).IsSolution (hsjPoly R) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  intro n
  rw [hsjPoly_add_two, map_one, one_mul, show (-2 * Polynomial.X : R[X]) = -(2 * Polynomial.X)
    by ring, map_neg, neg_mul, sub_neg_eq_add, ← Algebra.smul_def]

/-- `hsjPolyAt x` solves `LinearRecurrence.orderTwo 1 (-algebraMap R _ (2 * x))`. -/
theorem isSolution_orderTwo_hsjPolyAt (x : R) :
    (LinearRecurrence.orderTwo (algebraMap R (HyperbolicSpinor R) 1)
      (algebraMap R (HyperbolicSpinor R) (-2 * x))).IsSolution (hsjPolyAt x) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff]
  intro n
  rw [hsjPolyAt_add_two, map_one, one_mul, show (-2 * x : R) = -(2 * x) by ring, map_neg,
    neg_mul, sub_neg_eq_add, ← Algebra.smul_def]

/-- Evaluating `hsjPoly R n` componentwise at `x : R` yields `hsjPolyAt x n`. -/
theorem eval_hsjPoly (x : R) (n : ℕ) :
    (fun i : Fin 2 ↦ (⟨(hsjPoly R n i).re.eval x, (hsjPoly R n i).im.eval x⟩ : SplitComplex R)) =
      hsjPolyAt x n := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change ⟨(hsjPoly R n 0).re.eval x, (hsjPoly R n 0).im.eval x⟩ = hsjPolyAt x n 0
    simp [hsjPoly_zero_coord, hsjPolyAt_zero_coord]
  · change ⟨(hsjPoly R n 1).re.eval x, (hsjPoly R n 1).im.eval x⟩ = hsjPolyAt x n 1
    simp [hsjPoly_one_coord, hsjPolyAt_one_coord]

/-- At `x = 1`, `hsjPolyAt 1 n` coincides with `hsj R n`. -/
@[simp, grind =]
theorem hsjPolyAt_one (n : ℕ) : hsjPolyAt (1 : R) n = hsj R n := by
  refine funext fun i ↦ ?_
  fin_cases i
  · change hsjPolyAt (1 : R) n 0 = hsj R n 0
    simp
  · change hsjPolyAt (1 : R) n 1 = hsj R n 1
    simp

end HSJPolyLemmas

end PolyDef

/-! ### 2. Binet formula for Jacobsthal polynomial spinors (Theorem 4.1, repaired) -/

section PolyBinet

/-- Repaired first Binet coefficient spinor $A(x, c) = [2 + (1 + 6x + (2x + 1)c)j,
-1 - c + (4x + 1 + c)j]^T$. -/
def polySpinorA {R : Type*} [CommRing R] (x c : R) : HyperbolicSpinor R :=
  ![⟨2, 1 + 6 * x + (2 * x + 1) * c⟩, ⟨-1 - c, 4 * x + 1 + c⟩]

/-- Repaired second Binet coefficient spinor $B(x, c) = [-2 + ((2x + 1)c - 6x - 1)j,
1 - c + (c - 4x - 1)j]^T$. -/
def polySpinorB {R : Type*} [CommRing R] (x c : R) : HyperbolicSpinor R :=
  ![⟨-2, (2 * x + 1) * c - 6 * x - 1⟩, ⟨1 - c, c - 4 * x - 1⟩]

section PolyBinetLemmas

variable {R : Type*} [CommRing R]

/-- Definitional unfolding of `HyperbolicSpinor.polySpinorA`. -/
theorem polySpinorA_def (x c : R) :
    polySpinorA x c = ![⟨2, 1 + 6 * x + (2 * x + 1) * c⟩, ⟨-1 - c, 4 * x + 1 + c⟩] := rfl

/-- Definitional unfolding of `HyperbolicSpinor.polySpinorB`. -/
theorem polySpinorB_def (x c : R) :
    polySpinorB x c = ![⟨-2, (2 * x + 1) * c - 6 * x - 1⟩, ⟨1 - c, c - 4 * x - 1⟩] := rfl

@[simp, grind =]
theorem polySpinorA_zero (x c : R) :
    polySpinorA x c 0 = ⟨2, 1 + 6 * x + (2 * x + 1) * c⟩ := rfl

@[simp, grind =]
theorem polySpinorA_one (x c : R) :
    polySpinorA x c 1 = ⟨-1 - c, 4 * x + 1 + c⟩ := rfl

@[simp, grind =]
theorem polySpinorB_zero (x c : R) :
    polySpinorB x c 0 = ⟨-2, (2 * x + 1) * c - 6 * x - 1⟩ := rfl

@[simp, grind =]
theorem polySpinorB_one (x c : R) :
    polySpinorB x c 1 = ⟨1 - c, c - 4 * x - 1⟩ := rfl

end PolyBinetLemmas

/-- Division-free algebraic Binet formula for `hsjPolyAt x n` over any commutative ring `R`
whenever $\alpha + \beta = 1$ and $\alpha \beta = -2x$:
$2(\alpha - \beta) HSJ_n(x) = \alpha^n A(x, \alpha - \beta) + \beta^n B(x, \alpha - \beta)$. -/
theorem two_mul_sub_smul_hsjPolyAt {R : Type*} [CommRing R] {x α β : R}
    (hsum : α + β = 1) (hmul : α * β = -2 * x) (n : ℕ) :
    (2 * (α - β)) • hsjPolyAt x n =
      α ^ n • polySpinorA x (α - β) + β ^ n • polySpinorB x (α - β) := by
  have hU (k : ℕ) : (α - β) * jacobsthalPolyAt x k = α ^ k - β ^ k := by
    have h := LinearRecurrence.sub_mul_lucasU_eq_sub_pow α β k
    rwa [hsum, hmul, ← jacobsthalPolyAt_def] at h
  have ha1 : 2 * α = 1 + (α - β) := by linear_combination hsum
  have hb1 : 2 * β = 1 - (α - β) := by linear_combination hsum
  have ha2 : 2 * α ^ 2 = 4 * x + 1 + (α - β) := by
    calc
      2 * α ^ 2 = 2 * α * (α + β) - 2 * (α * β) := by ring
      _ = (1 + (α - β)) * 1 - 2 * (-2 * x) := by rw [ha1, hsum, hmul]
      _ = 4 * x + 1 + (α - β) := by ring
  have hb2 : -2 * β ^ 2 = (α - β) - 4 * x - 1 := by
    calc
      -2 * β ^ 2 = -(2 * β) * (α + β) + 2 * (α * β) := by ring
      _ = -(1 - (α - β)) * 1 + 2 * (-2 * x) := by rw [hb1, hsum, hmul]
      _ = (α - β) - 4 * x - 1 := by ring
  have ha3 : 2 * α ^ 3 = 1 + 6 * x + (2 * x + 1) * (α - β) := by
    calc
      2 * α ^ 3 = 2 * α ^ 2 * (α + β) - 2 * (α * β) * α := by ring
      _ = (4 * x + 1 + (α - β)) * 1 - (-2 * x) * (2 * α) := by rw [ha2, hsum, hmul]; ring
      _ = (4 * x + 1 + (α - β)) + 2 * x * (1 + (α - β)) := by rw [ha1]; ring
      _ = 1 + 6 * x + (2 * x + 1) * (α - β) := by ring
  have hb3 : -2 * β ^ 3 = (2 * x + 1) * (α - β) - 6 * x - 1 := by
    calc
      -2 * β ^ 3 = -2 * β ^ 2 * (α + β) + 2 * (α * β) * β := by ring
      _ = ((α - β) - 4 * x - 1) * 1 + (-2 * x) * (2 * β) := by rw [hb2, hsum, hmul]; ring
      _ = ((α - β) - 4 * x - 1) - 2 * x * (1 - (α - β)) := by rw [hb1]; ring
      _ = (2 * x + 1) * (α - β) - 6 * x - 1 := by ring
  refine funext fun i ↦ ?_
  fin_cases i
  · change ((2 * (α - β)) • hsjPolyAt x n) 0 =
        (α ^ n • polySpinorA x (α - β) + β ^ n • polySpinorB x (α - β)) 0
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [Pi.smul_apply, Pi.add_apply, hsjPolyAt_zero_coord, polySpinorA_zero,
        polySpinorB_zero, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add, smul_eq_mul]
      rw [mul_assoc 2, hU n]; ring
    · simp only [Pi.smul_apply, Pi.add_apply, hsjPolyAt_zero_coord, polySpinorA_zero,
        polySpinorB_zero, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add, smul_eq_mul]
      rw [mul_assoc 2, hU (n + 3), ← ha3, ← hb3]
      ring
  · change ((2 * (α - β)) • hsjPolyAt x n) 1 =
        (α ^ n • polySpinorA x (α - β) + β ^ n • polySpinorB x (α - β)) 1
    refine QuadraticAlgebra.ext ?_ ?_
    · simp only [Pi.smul_apply, Pi.add_apply, hsjPolyAt_one_coord, polySpinorA_one,
        polySpinorB_one, QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add, smul_eq_mul]
      have hp : 2 * (α ^ (n + 1) - β ^ (n + 1)) = α ^ n * (2 * α) - β ^ n * (2 * β) := by ring
      rw [mul_neg, mul_assoc 2, hU (n + 1), hp, ha1, hb1]
      ring
    · simp only [Pi.smul_apply, Pi.add_apply, hsjPolyAt_one_coord, polySpinorA_one,
        polySpinorB_one, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add, smul_eq_mul]
      rw [mul_assoc 2, hU (n + 2), ← ha2, ← hb2]
      ring

/-- Field Binet formula for `hsjPolyAt x n` over any field `K` with `2 ≠ 0` and distinct roots
$\alpha \neq \beta$ satisfying $\alpha + \beta = 1$ and $\alpha \beta = -2x$:
$HSJ_n(x) = \frac{1}{2(\alpha - \beta)}
(\alpha^n A(x, \alpha - \beta) + \beta^n B(x, \alpha - \beta))$. -/
theorem hsjPolyAt_binet_field {K : Type*} [Field K] [NeZero (2 : K)] {x α β : K}
    (hsum : α + β = 1) (hmul : α * β = -2 * x) (hne : α ≠ β) (n : ℕ) :
    hsjPolyAt x n =
      (2 * (α - β))⁻¹ • (α ^ n • polySpinorA x (α - β) + β ^ n • polySpinorB x (α - β)) := by
  have hne2 : 2 * (α - β) ≠ 0 := mul_ne_zero (NeZero.ne (2 : K)) (sub_ne_zero.mpr hne)
  rw [← two_mul_sub_smul_hsjPolyAt hsum hmul n, inv_smul_smul₀ hne2]

/-- Real Binet formula for `hsjPolyAt x n` for $x > -1/8$:
with $c = \sqrt{8x + 1}$, $\alpha = \frac{1 + c}{2}$, $\beta = \frac{1 - c}{2}$,
$HSJ_n(x) = \frac{1}{2c}(\alpha^n A(x, c) + \beta^n B(x, c))$. -/
theorem hsjPolyAt_binet_real {x : ℝ} (hx : -(1 / 8 : ℝ) < x) (n : ℕ) :
    let c := Real.sqrt (8 * x + 1)
    let α := (1 + c) / 2
    let β := (1 - c) / 2
    hsjPolyAt x n = (2 * c)⁻¹ • (α ^ n • polySpinorA x c + β ^ n • polySpinorB x c) := by
  intro c α β
  have hpos : 0 < 8 * x + 1 := by linarith
  have hcsq : c ^ 2 = 8 * x + 1 := Real.sq_sqrt hpos.le
  have hsum : α + β = 1 := by dsimp only [α, β]; ring
  have hmul : α * β = -2 * x := by
    dsimp only [α, β]
    calc
      (1 + c) / 2 * ((1 - c) / 2) = (1 - c ^ 2) / 4 := by ring
      _ = (1 - (8 * x + 1)) / 4 := by rw [hcsq]
      _ = -2 * x := by ring
  have hdiff : α - β = c := by dsimp only [α, β]; ring
  have hne : α ≠ β := by
    intro heq
    have hc0 : c = 0 := by rw [← hdiff, heq, sub_self]
    have hsqrt_pos : 0 < c := Real.sqrt_pos.mpr hpos
    linarith
  have hb := hsjPolyAt_binet_field hsum hmul hne n
  rwa [hdiff] at hb

/-- Counterexample to the polynomial spinor Binet expression with unexponentiated $\alpha, \beta$
and coefficients $A_{\text{paper}}, B_{\text{paper}}$: at $x = 1, n = 0$ over `ℝ` ($c = 3$,
$\alpha = 2$, $\beta = -1$), both the literal expression $(2c)^{-1}(\alpha A_{\text{paper}} +
\beta B_{\text{paper}})$ and the power-restored expression $(2c)^{-1}(\alpha^0 A_{\text{paper}} +
\beta^0 B_{\text{paper}})$ differ from $HSJ_0(1)$. -/
theorem hsjPolyAt_binet_paper_counterexample :
    let x : ℝ := 1
    let c := Real.sqrt (8 * x + 1)
    let α := (1 + c) / 2
    let β := (1 - c) / 2
    let aPaper : HyperbolicSpinor ℝ :=
      ![⟨-1 + c, 4 * x + 1 + c⟩, ⟨-1 - c, 4 * x + 1 + c⟩]
    let bPaper : HyperbolicSpinor ℝ :=
      ![⟨-2, c * (2 * x + 1) - 6 * x - 1⟩, ⟨-1 - c, c - 4 * x - 1⟩]
    (2 * c)⁻¹ • (α • aPaper + β • bPaper) ≠ hsjPolyAt x 0 ∧
      (2 * c)⁻¹ • (α ^ (0 : ℕ) • aPaper + β ^ (0 : ℕ) • bPaper) ≠ hsjPolyAt x 0 := by
  dsimp only
  have hc : Real.sqrt (8 * (1 : ℝ) + 1) = 3 := by
    rw [show (8 * (1 : ℝ) + 1) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hc]
  refine ⟨?_, ?_⟩
  · intro h
    have h0re := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 0).re) h
    simp only [Pi.smul_apply, Pi.add_apply, Matrix.cons_val_zero, hsjPolyAt_zero,
      QuadraticAlgebra.re_smul, QuadraticAlgebra.re_add, smul_eq_mul] at h0re
    norm_num at h0re
  · intro h
    have h0im := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 0).im) h
    simp only [pow_zero, one_smul, Pi.smul_apply, Pi.add_apply, Matrix.cons_val_zero,
      hsjPolyAt_zero, QuadraticAlgebra.im_smul, QuadraticAlgebra.im_add, smul_eq_mul] at h0im
    norm_num at h0im

end PolyBinet

/-! ### 3. Formal and analytic generating functions (Theorem 4.2, repaired) -/

section PolyGeneratingFunction

/-- Formal power-series generating function identity for `hsjPoly R` over
`(HyperbolicSpinor R[X])⟦X⟧`:
$(1 - T - 2X T^2) \sum_{n=0}^{\infty} HSJ_n(X) T^n = (1 - T) HSJ_0(X) + T\,HSJ_1(X)$. -/
theorem hsjPoly_powerSeries_mul {R : Type*} [CommRing R] :
    (1 - PowerSeries.X -
        PowerSeries.C (algebraMap R[X] (HyperbolicSpinor R[X]) (2 * Polynomial.X)) *
          PowerSeries.X ^ 2) *
        PowerSeries.mk (hsjPoly R) =
      (1 - PowerSeries.X) * PowerSeries.C ![⟨0, 2 * Polynomial.X + 1⟩, ⟨-1, 1⟩] +
        PowerSeries.C ![⟨1, 4 * Polynomial.X + 1⟩, ⟨-1, 2 * Polynomial.X + 1⟩] *
          PowerSeries.X := by
  have h := spinor_orderTwo_powerSeries_mul (isSolution_orderTwo_hsjPoly (R := R))
  have hlin :
      1 - PowerSeries.C (algebraMap R[X] (HyperbolicSpinor R[X]) 1) * PowerSeries.X +
          PowerSeries.C (algebraMap R[X] (HyperbolicSpinor R[X]) (-2 * Polynomial.X)) *
            PowerSeries.X ^ 2 =
        1 - PowerSeries.X -
          PowerSeries.C (algebraMap R[X] (HyperbolicSpinor R[X]) (2 * Polynomial.X)) *
            PowerSeries.X ^ 2 := by
    simp only [map_one, one_mul, map_neg, map_mul, map_ofNat]
    ring
  have h0 : hsjPoly R 0 = ![⟨0, 2 * Polynomial.X + 1⟩, ⟨-1, 1⟩] := by
    refine funext fun i ↦ ?_
    fin_cases i
    · change hsjPoly R 0 0 = ⟨0, 2 * Polynomial.X + 1⟩
      have h3 : jacobsthalPoly R 3 = 2 * Polynomial.X + 1 := by
        rw [show (3 : ℕ) = 1 + 2 by omega, jacobsthalPoly_add_two, jacobsthalPoly_two,
          jacobsthalPoly_one]
        ring
      rw [hsjPoly_zero_coord, jacobsthalPoly_zero, h3]
    · change hsjPoly R 0 1 = ⟨-1, 1⟩
      rw [hsjPoly_one_coord, jacobsthalPoly_one, jacobsthalPoly_two]
  have h1 : hsjPoly R 1 = ![⟨1, 4 * Polynomial.X + 1⟩, ⟨-1, 2 * Polynomial.X + 1⟩] := by
    refine funext fun i ↦ ?_
    have h3 : jacobsthalPoly R 3 = 2 * Polynomial.X + 1 := by
      rw [show (3 : ℕ) = 1 + 2 by omega, jacobsthalPoly_add_two, jacobsthalPoly_two,
        jacobsthalPoly_one]
      ring
    have h4 : jacobsthalPoly R 4 = 4 * Polynomial.X + 1 := by
      change jacobsthalPoly R (2 + 2) = 4 * Polynomial.X + 1
      rw [jacobsthalPoly_add_two, h3, jacobsthalPoly_two]
      ring
    fin_cases i
    · change hsjPoly R 1 0 = ⟨1, 4 * Polynomial.X + 1⟩
      rw [hsjPoly_zero_coord, jacobsthalPoly_one, h4]
    · change hsjPoly R 1 1 = ⟨-1, 2 * Polynomial.X + 1⟩
      rw [hsjPoly_one_coord, jacobsthalPoly_two, h3]
  rw [hlin, one_smul] at h
  calc
    (1 - PowerSeries.X -
        PowerSeries.C (algebraMap R[X] (HyperbolicSpinor R[X]) (2 * Polynomial.X)) *
          PowerSeries.X ^ 2) *
        PowerSeries.mk (hsjPoly R)
      = PowerSeries.C (hsjPoly R 0) + PowerSeries.C (hsjPoly R 1 - hsjPoly R 0) *
          PowerSeries.X := h
    _ = (1 - PowerSeries.X) * PowerSeries.C (hsjPoly R 0) +
          PowerSeries.C (hsjPoly R 1) * PowerSeries.X := by
          rw [map_sub, sub_mul]
          ring
    _ = (1 - PowerSeries.X) * PowerSeries.C ![⟨0, 2 * Polynomial.X + 1⟩, ⟨-1, 1⟩] +
          PowerSeries.C ![⟨1, 4 * Polynomial.X + 1⟩, ⟨-1, 2 * Polynomial.X + 1⟩] *
            PowerSeries.X := by rw [h0, h1]

private lemma hsjPolyAt_one_sub_zero {R : Type*} [CommRing R] (x : R) :
    hsjPolyAt x 1 - hsjPolyAt x 0 = ![⟨1, 2 * x⟩, ⟨0, 2 * x⟩] := by
  rw [hsjPolyAt_one_idx, hsjPolyAt_zero]
  refine funext fun i ↦ ?_
  fin_cases i
  · exact QuadraticAlgebra.ext (by simp) (by simp; ring)
  · exact QuadraticAlgebra.ext (by simp) (by simp)

/-- Formal power-series generating function identity for `hsjPolyAt x` over
`(HyperbolicSpinor R)⟦X⟧`:
$(1 - T - 2x T^2) \sum_{n=0}^{\infty} HSJ_n(x) T^n = (1 - T) HSJ_0(x) + T\,HSJ_1(x)$. -/
theorem hsjPolyAt_powerSeries_mul {R : Type*} [CommRing R] (x : R) :
    (1 - PowerSeries.X -
        PowerSeries.C (algebraMap R (HyperbolicSpinor R) (2 * x)) * PowerSeries.X ^ 2) *
        PowerSeries.mk (hsjPolyAt x) =
      (1 - PowerSeries.X) * PowerSeries.C ![⟨0, 2 * x + 1⟩, ⟨-1, 1⟩] +
        PowerSeries.C ![⟨1, 4 * x + 1⟩, ⟨-1, 2 * x + 1⟩] * PowerSeries.X := by
  have h := spinor_orderTwo_powerSeries_mul (isSolution_orderTwo_hsjPolyAt x)
  have hlin :
      1 - PowerSeries.C (algebraMap R (HyperbolicSpinor R) 1) * PowerSeries.X +
          PowerSeries.C (algebraMap R (HyperbolicSpinor R) (-2 * x)) * PowerSeries.X ^ 2 =
        1 - PowerSeries.X -
          PowerSeries.C (algebraMap R (HyperbolicSpinor R) (2 * x)) * PowerSeries.X ^ 2 := by
    simp only [map_one, one_mul, neg_mul, map_neg]
    ring
  rw [hlin, one_smul, hsjPolyAt_one_sub_zero, hsjPolyAt_zero] at h
  calc
    (1 - PowerSeries.X -
        PowerSeries.C (algebraMap R (HyperbolicSpinor R) (2 * x)) * PowerSeries.X ^ 2) *
        PowerSeries.mk (hsjPolyAt x)
      = PowerSeries.C ![⟨0, 2 * x + 1⟩, ⟨-1, 1⟩] +
          PowerSeries.C ![⟨1, 2 * x⟩, ⟨0, 2 * x⟩] * PowerSeries.X := h
    _ = (1 - PowerSeries.X) * PowerSeries.C ![⟨0, 2 * x + 1⟩, ⟨-1, 1⟩] +
          PowerSeries.C ![⟨1, 4 * x + 1⟩, ⟨-1, 2 * x + 1⟩] * PowerSeries.X := by
          have hsplit :
              (![⟨1, 2 * x⟩, ⟨0, 2 * x⟩] : HyperbolicSpinor R) =
                ![⟨1, 4 * x + 1⟩, ⟨-1, 2 * x + 1⟩] - ![⟨0, 2 * x + 1⟩, ⟨-1, 1⟩] := by
            refine funext fun i ↦ ?_
            fin_cases i
            · exact QuadraticAlgebra.ext (by simp) (by simp; ring)
            · exact QuadraticAlgebra.ext (by simp) (by simp)
          rw [hsplit, map_sub, sub_mul]
          ring

/-- Explicit inverse formal power series formula for `PowerSeries.mk (hsjPolyAt x)`. -/
theorem hsjPolyAt_powerSeries_eq_mul_inv {R : Type*} [CommRing R] (x : R) :
    PowerSeries.mk (hsjPolyAt x) =
      ((Polynomial.C ![⟨0, 2 * x + 1⟩, ⟨-1, 1⟩] +
          Polynomial.C ![⟨1, 2 * x⟩, ⟨0, 2 * x⟩] * Polynomial.X :
          (HyperbolicSpinor R)[X]) : (HyperbolicSpinor R)⟦X⟧) *
        ↑((LinearRecurrence.orderTwo (algebraMap R (HyperbolicSpinor R) 1)
          (algebraMap R (HyperbolicSpinor R) (-2 * x))).isUnit_coe_denomPoly.unit⁻¹) := by
  have h := LinearRecurrence.mk_eq_coe_numeratorPoly_mul_inv
    (isSolution_orderTwo_hsjPolyAt (R := R) x)
  rw [orderTwo_numeratorPoly, map_one, one_mul, hsjPolyAt_one_sub_zero, hsjPolyAt_zero] at h
  exact h

private lemma real_hsjPolyAt_rec (x : ℝ) (n : ℕ) :
    hsjPolyAt x (n + 2) = (1 : ℝ) • hsjPolyAt x (n + 1) - (-2 * x) • hsjPolyAt x n := by
  rw [hsjPolyAt_add_two, one_smul, neg_mul, neg_smul, sub_neg_eq_add]

private lemma real_hsjPolyAt_bound {x t : ℝ} (ht : |t| + 2 * |x| * t ^ 2 < 1) :
    |(1 : ℝ) * t| + |(-2 * x)| * t ^ 2 < 1 := by
  rw [one_mul, abs_mul (-2 : ℝ) x, abs_neg, abs_two]
  exact ht

/-- Coordinate summability of the real power series $\sum_{n=0}^{\infty} t^n HSJ_n(x)$ whenever
$|t| + 2|x|t^2 < 1$. -/
theorem hsjPolyAt_summable_real {x t : ℝ} (ht : |t| + 2 * |x| * t ^ 2 < 1) (i : Fin 2) :
    Summable (fun n : ℕ ↦ (t ^ n • hsjPolyAt x n i).re) ∧
    Summable (fun n : ℕ ↦ (t ^ n • hsjPolyAt x n i).im) :=
  (spinor_orderTwo_tsum_eq (real_hsjPolyAt_rec x) (real_hsjPolyAt_bound ht)).1 i

/-- Convergent real-analytic generating function for `hsjPolyAt x` whenever $|t| + 2|x|t^2 < 1$:
$\sum_{n=0}^{\infty} t^n HSJ_n(x) = \frac{1}{1 - t - 2xt^2} ((1 - t) HSJ_0(x) + t\,HSJ_1(x))$. -/
theorem hsjPolyAt_tsum_real {x t : ℝ} (ht : |t| + 2 * |x| * t ^ 2 < 1) :
    (fun i : Fin 2 ↦
      (⟨∑' n : ℕ, (t ^ n • hsjPolyAt x n i).re,
        ∑' n : ℕ, (t ^ n • hsjPolyAt x n i).im⟩ : SplitComplex ℝ)) =
      (1 - t - 2 * x * t ^ 2)⁻¹ •
        ((1 - t) • ![⟨0, 2 * x + 1⟩, ⟨-1, 1⟩] +
          t • ![⟨1, 4 * x + 1⟩, ⟨-1, 2 * x + 1⟩]) := by
  have hts := (spinor_orderTwo_tsum_eq (real_hsjPolyAt_rec x) (real_hsjPolyAt_bound ht)).2
  have hden : 1 - (1 : ℝ) * t + (-2 * x) * t ^ 2 = 1 - t - 2 * x * t ^ 2 := by ring
  rw [hden, one_smul, hsjPolyAt_one_sub_zero, hsjPolyAt_zero] at hts
  have hsplit :
      (![⟨0, 2 * x + 1⟩, ⟨-1, 1⟩] : HyperbolicSpinor ℝ) + t • ![⟨1, 2 * x⟩, ⟨0, 2 * x⟩] =
        (1 - t) • ![⟨0, 2 * x + 1⟩, ⟨-1, 1⟩] +
          t • ![⟨1, 4 * x + 1⟩, ⟨-1, 2 * x + 1⟩] := by
    refine funext fun i ↦ ?_
    fin_cases i
    · exact QuadraticAlgebra.ext (by simp) (by simp; ring)
    · exact QuadraticAlgebra.ext (by simp; ring) (by simp; ring)
  rwa [hsplit] at hts

/-- Counterexample to the generating-function numerator $(1 - t)HSJ_0(x) + HSJ_1(x)$ omitting
the factor $t$: at $x = 1, t = 0$ over `ℝ`, the expression evaluates to
$[1 + 8j, -2 + 4j]^T \neq [3j, -1 + j]^T = HSJ_0(1)$. -/
theorem hsjPolyAt_gf_paper_counterexample :
    let x : ℝ := 1
    let t : ℝ := 0
    (1 - t - 2 * x * t ^ 2)⁻¹ •
        ((1 - t) • (![⟨0, 2 * x + 1⟩, ⟨-1, 1⟩] : HyperbolicSpinor ℝ) +
          ![⟨1, 4 * x + 1⟩, ⟨-1, 2 * x + 1⟩]) ≠
      hsjPolyAt x 0 := by
  dsimp only
  intro h
  have h0re := congrArg (fun φ : HyperbolicSpinor ℝ ↦ (φ 0).re) h
  simp only [mul_zero, sq, sub_zero, inv_one, one_smul, Pi.add_apply, Matrix.cons_val_zero,
    hsjPolyAt_zero, QuadraticAlgebra.re_add] at h0re
  norm_num at h0re

end PolyGeneratingFunction

end HyperbolicSpinor

end Papers.arxiv_2403_14632
