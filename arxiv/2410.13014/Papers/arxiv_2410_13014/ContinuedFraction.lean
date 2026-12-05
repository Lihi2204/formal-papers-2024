module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Velibor Bojković, Jovana Nikolić, Mladen
   Zekić, "A note on rational surgeries on a Hopf link", arXiv:2410.13014 (v1),
   https://arxiv.org/abs/2410.13014, DOI: https://doi.org/10.21136/CMJ.2023.0144-22. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2410_13014/README.md.
-/

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import PaperLib.LowDimTopology.DehnSurgery.SlopeDistance
public import Mathlib.LinearAlgebra.Matrix.ElementaryRowOperations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Projective Continued Fractions and Rolfsen Rational Calculus

This module formalizes the projective rational arithmetic on `OnePoint ℚ` (`ℚ ∪ {1/0}`), integer
continued fraction evaluation `[a₀; a₁, …, aₗ]`, the rational Rolfsen transformations `R_{1, m}`
and `R_{-1, m}` together with their alternating compositions, and the continued fraction calculus
used to reduce rational surgeries on a Hopf link.

## Main Definitions and Results

* `projAdd`, `projSub`, `projDivInfty`, `projInv`, `projUnitPow`, `projSignPow`: projective
  addition, subtraction, division by `∞`, inversion, and `(-1)^k`-power on `OnePoint ℚ`
  (Section 1, lines 77–81, and Section 2, line 201).
* `cfEval`, `cfEvalPrepend`, `snocAddOne`, `cfEvalSnocAddOne`: integer continued fraction
  evaluation `[a₀; a₁, …, aₗ] ∈ OnePoint ℚ`, prefix prepending, and last-entry increment
  `[b₀; b₁, …, bₗ + 1]` (Section 1, lines 78–81).
* `cfStepGL`, `cfStepsGL`, `cfListGL`, `cfEval_eq_glMobius`,
  `cfEval_eq_slopeValue_continuant`: `GL (Fin 2) ℤ` Möbius and Euler–Gauss continuant
  representations of projective continued fractions.
* `rolfsenPos`, `rolfsenNeg`, `rolfsenStep`, `rolfsenSign`, `rolfsenComp`,
  `rolfsenCompNegStart`, `rolfsenCompPosStart`: the Rolfsen rational operations `R_{1, m}` and
  `R_{-1, m}` and their alternating compositions (Section 2, lines 199–205 and 230–231).
* `cfEvalPrepend_replicate_zero`, `cfEval_zero_replicate_zero_append`: parity reduction of
  leading zeros in a continued fraction (Section 2, Equation (2.2)).
* `cfEval_add_eq_rolfsenPos`, `cfEval_zero_cons_eq_rolfsenNeg`: continued fraction action of
  `R_{1, m}` and `R_{-1, m}` (Section 2, Lemma 2.2).
* `rolfsenCompNegStart_cfEval`, `rolfsenCompPosStart_cons_cfEval`: iterated alternating
  compositions of `R_{±1, mᵢ}` on continued fractions (Section 2, Corollary 2.3).
* `rolfsenCompPosStart_take_neg_cfEval_eq_zeros`,
  `rolfsenCompPosStart_take_neg_cfEval_eq_projSignPow`: prefix cancellation of continued
  fraction entries (Section 2, Corollary 2.4).
* `rolfsenCompPosStart_neg_cfEvalSnocAddOne`: full prefix cancellation of `[a₀; a₁, …, aₗ + 1]`
  to `1` (Section 2, Corollary 2.5, lines 310–321).
* `cfEval_neg_add_one_reverse_zero_append`: symmetric negative-palindrome continued fraction
  collapse to `∞` (Section 3, Proof of Corollary 3.2, lines 401–404).

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2410_13014

open Matrix TauCeti
open scoped OnePoint

/-! ### 1. Projective arithmetic on `OnePoint ℚ` -/

/-- Projective addition of a finite rational `r : ℚ` to `x : OnePoint ℚ`. -/
def projAdd (x : OnePoint ℚ) (r : ℚ) : OnePoint ℚ := x.map (· + r)

/-- Definitional unfolding of `projAdd`. -/
theorem projAdd_def (x : OnePoint ℚ) (r : ℚ) : projAdd x r = x.map (· + r) := (rfl)

/-- Adding any rational number to `∞` yields `∞`. -/
@[simp] theorem projAdd_infty (r : ℚ) : projAdd ∞ r = ∞ := OnePoint.map_infty (· + r)

/-- Adding `r : ℚ` to a finite rational `s : ℚ` in `OnePoint ℚ` yields `s + r`. -/
@[simp] theorem projAdd_coe (s r : ℚ) :
    projAdd (s : OnePoint ℚ) r = ((s + r : ℚ) : OnePoint ℚ) := OnePoint.map_some (· + r) s

/-- Adding `0` acts as the identity on `OnePoint ℚ`. -/
@[simp] theorem projAdd_zero (x : OnePoint ℚ) : projAdd x 0 = x := by cases x <;> simp

/-- Sequential projective additions combine by adding the rational shifts. -/
theorem projAdd_add (x : OnePoint ℚ) (r₁ r₂ : ℚ) :
    projAdd (projAdd x r₁) r₂ = projAdd x (r₁ + r₂) := by
  cases x <;> simp [add_assoc]

/-- A projective sum equals `∞` if and only if the left operand is `∞`. -/
@[simp] theorem projAdd_eq_infty_iff {x : OnePoint ℚ} {r : ℚ} : projAdd x r = ∞ ↔ x = ∞ := by
  cases x <;> simp

/-- Projective subtraction of a finite rational `r : ℚ` from `x : OnePoint ℚ`. -/
def projSub (x : OnePoint ℚ) (r : ℚ) : OnePoint ℚ := projAdd x (-r)

/-- Definitional unfolding of `projSub`. -/
theorem projSub_def (x : OnePoint ℚ) (r : ℚ) : projSub x r = projAdd x (-r) := (rfl)

/-- Subtracting any rational number from `∞` yields `∞`. -/
@[simp] theorem projSub_infty (r : ℚ) : projSub ∞ r = ∞ := by simp [projSub_def]

/-- Subtracting `r : ℚ` from a finite rational `s : ℚ` in `OnePoint ℚ` yields `s - r`. -/
@[simp] theorem projSub_coe (s r : ℚ) :
    projSub (s : OnePoint ℚ) r = ((s - r : ℚ) : OnePoint ℚ) := by
  simp [projSub_def, sub_eq_add_neg]

/-- Subtracting `0` acts as the identity on `OnePoint ℚ`. -/
@[simp] theorem projSub_zero (x : OnePoint ℚ) : projSub x 0 = x := by simp [projSub_def]

/-- Projective subtraction cancels projective addition of the same rational shift. -/
@[simp] theorem projSub_projAdd_cancel (x : OnePoint ℚ) (r : ℚ) :
    projSub (projAdd x r) r = x := by
  rw [projSub_def, projAdd_add, add_neg_cancel, projAdd_zero]

/-- Projective addition cancels projective subtraction of the same rational shift. -/
@[simp] theorem projAdd_projSub_cancel (x : OnePoint ℚ) (r : ℚ) :
    projAdd (projSub x r) r = x := by
  rw [projSub_def, projAdd_add, neg_add_cancel, projAdd_zero]

/-- Projective division of a finite rational `r : ℚ` by `∞` (`1/0`), yielding `0`. -/
def projDivInfty (_r : ℚ) : OnePoint ℚ := ((0 : ℚ) : OnePoint ℚ)

/-- Definitional unfolding of `projDivInfty`. -/
theorem projDivInfty_def (r : ℚ) : projDivInfty r = ((0 : ℚ) : OnePoint ℚ) := (rfl)

/-- Dividing any finite rational by `∞` produces `0` in `OnePoint ℚ`. -/
@[simp] theorem projDivInfty_eq_zero (r : ℚ) : projDivInfty r = ((0 : ℚ) : OnePoint ℚ) := (rfl)

/-- Projective reciprocal on `OnePoint ℚ`, exchanging `0` and `∞` and inverting nonzero
rationals. -/
def projInv : OnePoint ℚ → OnePoint ℚ
  | ∞ => ((0 : ℚ) : OnePoint ℚ)
  | (r : ℚ) => if r = 0 then ∞ else ((r⁻¹ : ℚ) : OnePoint ℚ)

/-- Definitional unfolding of `projInv`. -/
theorem projInv_def (x : OnePoint ℚ) :
    projInv x = match x with
      | ∞ => ((0 : ℚ) : OnePoint ℚ)
      | (r : ℚ) => if r = 0 then ∞ else ((r⁻¹ : ℚ) : OnePoint ℚ) := (rfl)

/-- Explicit formula for `projInv` on a finite rational `r : ℚ`. -/
theorem projInv_coe (r : ℚ) :
    projInv (r : OnePoint ℚ) = if r = 0 then ∞ else ((r⁻¹ : ℚ) : OnePoint ℚ) := (rfl)

/-- The projective reciprocal of `∞` is `0`. -/
@[simp] theorem projInv_infty : projInv ∞ = ((0 : ℚ) : OnePoint ℚ) := (rfl)

/-- The projective reciprocal of `0` is `∞`. -/
@[simp] theorem projInv_zero : projInv ((0 : ℚ) : OnePoint ℚ) = ∞ := by simp [projInv_coe]

/-- On a nonzero rational `r`, `projInv` agrees with ordinary rational inversion `r⁻¹`. -/
theorem projInv_coe_of_ne_zero {r : ℚ} (hr : r ≠ 0) :
    projInv (r : OnePoint ℚ) = ((r⁻¹ : ℚ) : OnePoint ℚ) := by
  rw [projInv_coe, ite_eq_right_iff.mpr fun h ↦ absurd h hr]

/-- The projective reciprocal of `1` is `1`. -/
@[simp] theorem projInv_one : projInv ((1 : ℚ) : OnePoint ℚ) = ((1 : ℚ) : OnePoint ℚ) := by
  rw [projInv_coe_of_ne_zero one_ne_zero, inv_one]

/-- The projective reciprocal of `-1` is `-1`. -/
@[simp] theorem projInv_neg_one :
    projInv ((-1 : ℚ) : OnePoint ℚ) = ((-1 : ℚ) : OnePoint ℚ) := by
  rw [projInv_coe_of_ne_zero (by norm_num), inv_neg, inv_one]

/-- Projective inversion is an involution on `OnePoint ℚ`. -/
@[simp] theorem projInv_projInv (x : OnePoint ℚ) : projInv (projInv x) = x := by
  cases x with
  | infty => simp
  | coe r =>
    by_cases hr : r = 0
    · subst hr; simp
    · rw [projInv_coe_of_ne_zero hr, projInv_coe_of_ne_zero (inv_ne_zero hr), inv_inv]

/-- `projInv` is involutive. -/
theorem projInv_involutive : Function.Involutive projInv := projInv_projInv

/-- `projInv` is injective. -/
theorem projInv_injective : Function.Injective projInv := projInv_involutive.injective

/-- `projInv x = ∞` if and only if `x = 0`. -/
@[simp] theorem projInv_eq_infty_iff {x : OnePoint ℚ} :
    projInv x = ∞ ↔ x = ((0 : ℚ) : OnePoint ℚ) :=
  ⟨fun h ↦ by simpa using congrArg projInv h, fun h ↦ by simp [h]⟩

/-- `projInv x = 0` if and only if `x = ∞`. -/
@[simp] theorem projInv_eq_zero_iff {x : OnePoint ℚ} :
    projInv x = ((0 : ℚ) : OnePoint ℚ) ↔ x = ∞ :=
  ⟨fun h ↦ by simpa using congrArg projInv h, fun h ↦ by simp [h]⟩

/-- Projective integer-unit exponentiation on `OnePoint ℚ`, sending `u = -1` to `projInv x` and
all other integers (in particular `u = 1`) to `x`. -/
def projUnitPow (x : OnePoint ℚ) (u : ℤ) : OnePoint ℚ := if u = -1 then projInv x else x

/-- Definitional unfolding of `projUnitPow`. -/
theorem projUnitPow_def (x : OnePoint ℚ) (u : ℤ) :
    projUnitPow x u = if u = -1 then projInv x else x := (rfl)

/-- Raising `x : OnePoint ℚ` to `1` fixes `x`. -/
@[simp] theorem projUnitPow_one (x : OnePoint ℚ) : projUnitPow x 1 = x := by
  simp [projUnitPow_def]

/-- Raising `x : OnePoint ℚ` to `-1` takes its projective reciprocal. -/
@[simp] theorem projUnitPow_neg_one (x : OnePoint ℚ) : projUnitPow x (-1) = projInv x := by
  simp [projUnitPow_def]

/-- Alternating sign power `x ^ ((-1) ^ k)` on `OnePoint ℚ`. -/
def projSignPow (x : OnePoint ℚ) (k : ℕ) : OnePoint ℚ := if Even k then x else projInv x

/-- Definitional unfolding of `projSignPow`. -/
theorem projSignPow_def (x : OnePoint ℚ) (k : ℕ) :
    projSignPow x k = if Even k then x else projInv x := (rfl)

/-- `projSignPow x k` agrees with `projUnitPow x ((-1 : ℤ) ^ k)`. -/
theorem projSignPow_eq_projUnitPow (x : OnePoint ℚ) (k : ℕ) :
    projSignPow x k = projUnitPow x ((-1 : ℤ) ^ k) := by
  rw [projSignPow_def, projUnitPow_def]
  rcases Nat.even_or_odd k with hk | hk
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, hk.neg_one_pow]; simp
  · have hnot : ¬Even k := Nat.not_even_iff_odd.mpr hk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, hk.neg_one_pow]; simp

/-- At `k = 0`, `projSignPow` is the identity. -/
@[simp] theorem projSignPow_zero (x : OnePoint ℚ) : projSignPow x 0 = x := by
  simp [projSignPow_def]

/-- At `k = 1`, `projSignPow` is `projInv`. -/
@[simp] theorem projSignPow_one (x : OnePoint ℚ) : projSignPow x 1 = projInv x := by
  simp [projSignPow_def]

/-- For even `k`, `projSignPow x k = x`. -/
theorem projSignPow_of_even {k : ℕ} (hk : Even k) (x : OnePoint ℚ) : projSignPow x k = x := by
  rw [projSignPow_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]

/-- For odd `k`, `projSignPow x k = projInv x`. -/
theorem projSignPow_of_odd {k : ℕ} (hk : Odd k) (x : OnePoint ℚ) :
    projSignPow x k = projInv x := by
  have hnot : ¬Even k := Nat.not_even_iff_odd.mpr hk
  rw [projSignPow_def, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

/-- Incrementing the exponent in `projSignPow` applies `projInv`. -/
theorem projSignPow_succ (x : OnePoint ℚ) (k : ℕ) :
    projSignPow x (k + 1) = projInv (projSignPow x k) := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [projSignPow_of_even hk, projSignPow_of_odd hk.add_one]
  · rw [projSignPow_of_odd hk, projSignPow_of_even (Odd.add_odd hk odd_one), projInv_projInv]

/-- `projSignPow` commutes with `projInv`. -/
@[simp] theorem projSignPow_projInv (x : OnePoint ℚ) (k : ℕ) :
    projSignPow (projInv x) k = projInv (projSignPow x k) := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [projSignPow_of_even hk, projSignPow_of_even hk]
  · rw [projSignPow_of_odd hk, projSignPow_of_odd hk, projInv_projInv]

/-- `projSignPow` is `2`-periodic in the exponent. -/
@[simp] theorem projSignPow_add_two (x : OnePoint ℚ) (k : ℕ) :
    projSignPow x (k + 2) = projSignPow x k := by
  rw [projSignPow_succ, projSignPow_succ, projInv_projInv]

/-- At `2 * k`, `projSignPow` is the identity. -/
@[simp] theorem projSignPow_two_mul (x : OnePoint ℚ) (k : ℕ) : projSignPow x (2 * k) = x :=
  projSignPow_of_even (even_two_mul k) x

/-- `1` is fixed by `projSignPow` for every exponent `k`. -/
@[simp] theorem projSignPow_one_left (k : ℕ) :
    projSignPow ((1 : ℚ) : OnePoint ℚ) k = ((1 : ℚ) : OnePoint ℚ) := by
  rcases Nat.even_or_odd k with hk | hk
  · exact projSignPow_of_even hk _
  · simp [projSignPow_of_odd hk]

/-- `-1` is fixed by `projSignPow` for every exponent `k`. -/
@[simp] theorem projSignPow_neg_one_left (k : ℕ) :
    projSignPow ((-1 : ℚ) : OnePoint ℚ) k = ((-1 : ℚ) : OnePoint ℚ) := by
  rcases Nat.even_or_odd k with hk | hk
  · exact projSignPow_of_even hk _
  · simp [projSignPow_of_odd hk]

/-! ### 2. Continued fraction evaluation and `GL (Fin 2) ℤ` Möbius representation -/

/-- Projective evaluation of an integer continued fraction `[a₀; a₁, …, aₗ]` in `OnePoint ℚ`,
represented by its leading integer `a₀` and tail list `as = [a₁, …, aₗ]`. -/
def cfEval : ℤ → List ℤ → OnePoint ℚ
  | a₀, [] => ((a₀ : ℚ) : OnePoint ℚ)
  | a₀, a₁ :: rest => projAdd (projInv (cfEval a₁ rest)) (a₀ : ℚ)

/-- Definitional unfolding of `cfEval`. -/
theorem cfEval_def (a₀ : ℤ) (as : List ℤ) :
    cfEval a₀ as = match as with
      | [] => ((a₀ : ℚ) : OnePoint ℚ)
      | a₁ :: rest => projAdd (projInv (cfEval a₁ rest)) (a₀ : ℚ) := by cases as <;> rfl

/-- Evaluating `[a₀]` yields `(a₀ : ℚ)`. -/
@[simp] theorem cfEval_nil (a₀ : ℤ) : cfEval a₀ [] = ((a₀ : ℚ) : OnePoint ℚ) := (rfl)

/-- Recursive unfolding of `[a₀; a₁, …]` as `a₀ + 1 / [a₁; …]` in `OnePoint ℚ`. -/
@[simp] theorem cfEval_cons (a₀ a₁ : ℤ) (rest : List ℤ) :
    cfEval a₀ (a₁ :: rest) = projAdd (projInv (cfEval a₁ rest)) (a₀ : ℚ) := (rfl)

/-- A leading `0` in `[0; a₁, …]` takes the projective reciprocal of `[a₁; …]`. -/
theorem cfEval_zero_cons (a₁ : ℤ) (rest : List ℤ) :
    cfEval 0 (a₁ :: rest) = projInv (cfEval a₁ rest) := by simp

/-- The two-entry continued fraction `[a₀; 0]` evaluates to `∞` for every `a₀ : ℤ`. -/
theorem cfEval_singleton_zero (a₀ : ℤ) : cfEval a₀ [0] = ∞ := by simp

/-- Evaluates the continued fraction obtained by prepending `ms` before `a₀ :: as`. -/
def cfEvalPrepend : List ℤ → ℤ → List ℤ → OnePoint ℚ
  | [], a₀, as => cfEval a₀ as
  | m :: ms, a₀, as => cfEval m (ms ++ a₀ :: as)

/-- Definitional unfolding of `cfEvalPrepend`. -/
theorem cfEvalPrepend_def (ms : List ℤ) (a₀ : ℤ) (as : List ℤ) :
    cfEvalPrepend ms a₀ as = match ms with
      | [] => cfEval a₀ as
      | m :: rest => cfEval m (rest ++ a₀ :: as) := by cases ms <;> rfl

/-- Prepending `[]` leaves `cfEval a₀ as` unchanged. -/
@[simp] theorem cfEvalPrepend_nil (a₀ : ℤ) (as : List ℤ) :
    cfEvalPrepend [] a₀ as = cfEval a₀ as := (rfl)

/-- Prepending `m :: ms` before `a₀ :: as` evaluates `cfEval m (ms ++ a₀ :: as)`. -/
@[simp] theorem cfEvalPrepend_cons_eq_cfEval (m : ℤ) (ms : List ℤ) (a₀ : ℤ) (as : List ℤ) :
    cfEvalPrepend (m :: ms) a₀ as = cfEval m (ms ++ a₀ :: as) := (rfl)

/-- Inductive step for `cfEvalPrepend` on `m :: ms`. -/
theorem cfEvalPrepend_step (m : ℤ) (ms : List ℤ) (a₀ : ℤ) (as : List ℤ) :
    cfEvalPrepend (m :: ms) a₀ as = projAdd (projInv (cfEvalPrepend ms a₀ as)) (m : ℚ) := by
  cases ms <;> simp

/-- Prepending two prefix lists successively agrees with prepending their concatenation. -/
theorem cfEvalPrepend_append (ms₁ ms₂ : List ℤ) (a₀ : ℤ) (as : List ℤ) :
    cfEvalPrepend (ms₁ ++ ms₂) a₀ as =
      match ms₂ with
      | [] => cfEvalPrepend ms₁ a₀ as
      | m₂ :: rest => cfEvalPrepend ms₁ m₂ (rest ++ a₀ :: as) := by
  induction ms₁ with
  | nil => cases ms₂ <;> simp
  | cons _ _ _ => cases ms₂ <;> simp [List.append_assoc]

/-- Increments the final coefficient of `[b₀; b₁, …, bₗ]` by `1`. -/
def snocAddOne : ℤ → List ℤ → ℤ × List ℤ
  | b₀, [] => (b₀ + 1, [])
  | b₀, b₁ :: bs => (b₀, (snocAddOne b₁ bs).1 :: (snocAddOne b₁ bs).2)

/-- Definitional unfolding of `snocAddOne`. -/
theorem snocAddOne_def (b₀ : ℤ) (bs : List ℤ) :
    snocAddOne b₀ bs = match bs with
      | [] => (b₀ + 1, [])
      | b₁ :: rest => (b₀, (snocAddOne b₁ rest).1 :: (snocAddOne b₁ rest).2) := by
  cases bs <;> rfl

/-- On `[]`, `snocAddOne` increments the head coefficient. -/
@[simp] theorem snocAddOne_nil (b₀ : ℤ) : snocAddOne b₀ [] = (b₀ + 1, []) := (rfl)

/-- On `b₁ :: bs`, `snocAddOne` preserves `b₀` and recurses into `b₁ :: bs`. -/
@[simp] theorem snocAddOne_cons (b₀ b₁ : ℤ) (bs : List ℤ) :
    snocAddOne b₀ (b₁ :: bs) = (b₀, (snocAddOne b₁ bs).1 :: (snocAddOne b₁ bs).2) := (rfl)

/-- Explicit action of `snocAddOne` on `bs ++ [b]`. -/
theorem snocAddOne_append_singleton (b₀ : ℤ) (bs : List ℤ) (b : ℤ) :
    snocAddOne b₀ (bs ++ [b]) = (b₀, bs ++ [b + 1]) := by
  induction bs generalizing b₀ with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Projective value of the continued fraction `[b₀; b₁, …, bₗ + 1]`. -/
def cfEvalSnocAddOne (b₀ : ℤ) (bs : List ℤ) : OnePoint ℚ :=
  cfEval (snocAddOne b₀ bs).1 (snocAddOne b₀ bs).2

/-- Definitional unfolding of `cfEvalSnocAddOne`. -/
theorem cfEvalSnocAddOne_def (b₀ : ℤ) (bs : List ℤ) :
    cfEvalSnocAddOne b₀ bs = cfEval (snocAddOne b₀ bs).1 (snocAddOne b₀ bs).2 := (rfl)

/-- For `bs = []`, `cfEvalSnocAddOne b₀ []` evaluates `[b₀ + 1]`. -/
@[simp] theorem cfEvalSnocAddOne_nil (b₀ : ℤ) :
    cfEvalSnocAddOne b₀ [] = (((b₀ + 1 : ℤ) : ℚ) : OnePoint ℚ) := (rfl)

/-- Recursive unfolding of `cfEvalSnocAddOne` on `b₁ :: bs`. -/
@[simp] theorem cfEvalSnocAddOne_cons (b₀ b₁ : ℤ) (bs : List ℤ) :
    cfEvalSnocAddOne b₀ (b₁ :: bs) = projAdd (projInv (cfEvalSnocAddOne b₁ bs)) (b₀ : ℚ) := (rfl)

/-- On `bs ++ [b]`, `cfEvalSnocAddOne b₀ (bs ++ [b])` equals `cfEval b₀ (bs ++ [b + 1])`. -/
theorem cfEvalSnocAddOne_append_singleton (b₀ : ℤ) (bs : List ℤ) (b : ℤ) :
    cfEvalSnocAddOne b₀ (bs ++ [b]) = cfEval b₀ (bs ++ [b + 1]) := by
  rw [cfEvalSnocAddOne_def, snocAddOne_append_singleton]

/-- Every continued fraction `[c₀; c₁, …, cₘ]` can be written as `cfEvalSnocAddOne b₀ bs` of the
same length. -/
theorem exists_cfEvalSnocAddOne_eq (c₀ : ℤ) (cs : List ℤ) :
    ∃ (b₀ : ℤ) (bs : List ℤ), bs.length = cs.length ∧ cfEval c₀ cs = cfEvalSnocAddOne b₀ bs := by
  rcases cs.eq_nil_or_concat with rfl | ⟨csInit, cLast, rfl⟩
  · exact ⟨c₀ - 1, [], rfl, by simp [cfEvalSnocAddOne_nil]⟩
  · rw [List.concat_eq_append]
    exact ⟨c₀, csInit ++ [cLast - 1], by simp,
      by rw [cfEvalSnocAddOne_append_singleton, sub_add_cancel]⟩

/-- The elementary continued-fraction step matrix `[[a, 1], [1, 0]]` in `GL (Fin 2) ℤ`. -/
def cfStepGL (a : ℤ) : GL (Fin 2) ℤ where
  val := GenContFract.simpStepMatrix a
  inv := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => -a
  val_inv := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, GenContFract.simpStepMatrix_def]
  inv_val := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, GenContFract.simpStepMatrix_def]

/-- Underlying `2 × 2` integer matrix of `cfStepGL a`. -/
theorem coe_cfStepGL (a : ℤ) :
    (cfStepGL a : Matrix (Fin 2) (Fin 2) ℤ) = GenContFract.simpStepMatrix a := (rfl)

/-- Definitional characterization of `cfStepGL a` via its underlying matrix. -/
theorem cfStepGL_def (a : ℤ) : (cfStepGL a).val = GenContFract.simpStepMatrix a := (rfl)

/-- Top-left entry of `cfStepGL a`. -/
@[simp] theorem cfStepGL_zero_zero (a : ℤ) : cfStepGL a 0 0 = a := by
  rw [coe_cfStepGL, GenContFract.simpStepMatrix_zero_zero]

/-- Top-right entry of `cfStepGL a`. -/
@[simp] theorem cfStepGL_zero_one (a : ℤ) : cfStepGL a 0 1 = 1 := by
  rw [coe_cfStepGL, GenContFract.simpStepMatrix_zero_one]

/-- Bottom-left entry of `cfStepGL a`. -/
@[simp] theorem cfStepGL_one_zero (a : ℤ) : cfStepGL a 1 0 = 1 := by
  rw [coe_cfStepGL, GenContFract.simpStepMatrix_one_zero]

/-- Bottom-right entry of `cfStepGL a`. -/
@[simp] theorem cfStepGL_one_one (a : ℤ) : cfStepGL a 1 1 = 0 := by
  rw [coe_cfStepGL, GenContFract.simpStepMatrix_one_one]

/-- The determinant of `cfStepGL a` in `ℤ` is `-1`. -/
theorem det_cfStepGL (a : ℤ) : ((cfStepGL a).det : ℤ) = -1 := by
  rw [Matrix.GeneralLinearGroup.val_det_apply, coe_cfStepGL, GenContFract.det_simpStepMatrix]

/-- The swap matrix `cfStepGL 0` is involutive in `GL (Fin 2) ℤ`. -/
@[simp] theorem cfStepGL_zero_mul_self : cfStepGL 0 * cfStepGL 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Matrix identity `cfStepGL (-a) * cfStepGL 0 * cfStepGL a = cfStepGL 0` underlying middle-zero
cancellation `[-a, 0, a] ↦ [0]` in continued fractions. -/
theorem cfStepGL_neg_mul_zero_mul_self (a : ℤ) :
    cfStepGL (-a) * cfStepGL 0 * cfStepGL a = cfStepGL 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Product of continued-fraction step matrices along `as : List ℤ` in `GL (Fin 2) ℤ`. -/
def cfStepsGL (as : List ℤ) : GL (Fin 2) ℤ := (as.map cfStepGL).prod

/-- Definitional unfolding of `cfStepsGL`. -/
theorem cfStepsGL_def (as : List ℤ) : cfStepsGL as = (as.map cfStepGL).prod := (rfl)

/-- On the empty list, `cfStepsGL [] = 1`. -/
@[simp] theorem cfStepsGL_nil : cfStepsGL [] = 1 := (rfl)

/-- On `a :: as`, `cfStepsGL` multiplies on the left by `cfStepGL a`. -/
@[simp] theorem cfStepsGL_cons (a : ℤ) (as : List ℤ) :
    cfStepsGL (a :: as) = cfStepGL a * cfStepsGL as := by simp [cfStepsGL_def]

/-- `cfStepsGL` is a monoid homomorphism from list append to multiplication in `GL (Fin 2) ℤ`. -/
@[simp] theorem cfStepsGL_append (as bs : List ℤ) :
    cfStepsGL (as ++ bs) = cfStepsGL as * cfStepsGL bs := by simp [cfStepsGL_def]

/-- The underlying matrix of `cfStepsGL as` is `GenContFract.continuantMatrix as`. -/
theorem coe_cfStepsGL (as : List ℤ) :
    (cfStepsGL as : Matrix (Fin 2) (Fin 2) ℤ) = GenContFract.continuantMatrix as := by
  induction as with
  | nil => simp [GenContFract.continuantMatrix_nil]
  | cons a _ ih =>
    rw [cfStepsGL_cons, Units.val_mul, coe_cfStepGL, ih, GenContFract.continuantMatrix_cons]

/-- Continued-fraction matrix in `GL (Fin 2) ℤ` associated to `[a₀; a₁, …, aₗ]`. -/
def cfListGL (a₀ : ℤ) (as : List ℤ) : GL (Fin 2) ℤ := cfStepsGL (a₀ :: as)

/-- Definitional unfolding of `cfListGL`. -/
theorem cfListGL_def (a₀ : ℤ) (as : List ℤ) : cfListGL a₀ as = cfStepsGL (a₀ :: as) := (rfl)

/-- On `[]`, `cfListGL a₀ [] = cfStepGL a₀`. -/
@[simp] theorem cfListGL_nil (a₀ : ℤ) : cfListGL a₀ [] = cfStepGL a₀ := by simp [cfListGL_def]

/-- On `a₁ :: rest`, `cfListGL` factors as `cfStepGL a₀ * cfListGL a₁ rest`. -/
@[simp] theorem cfListGL_cons (a₀ a₁ : ℤ) (rest : List ℤ) :
    cfListGL a₀ (a₁ :: rest) = cfStepGL a₀ * cfListGL a₁ rest := by simp [cfListGL_def]

/-- Appending `bs` to the tail of `cfListGL a₀ as` multiplies on the right by `cfStepsGL bs`. -/
theorem cfListGL_append (a₀ : ℤ) (as bs : List ℤ) :
    cfListGL a₀ (as ++ bs) = cfListGL a₀ as * cfStepsGL bs := by
  rw [cfListGL_def, cfListGL_def, ← List.cons_append, cfStepsGL_append]

/-- The underlying matrix of `cfListGL a₀ as` is `GenContFract.continuantMatrix (a₀ :: as)`. -/
theorem coe_cfListGL (a₀ : ℤ) (as : List ℤ) :
    (cfListGL a₀ as : Matrix (Fin 2) (Fin 2) ℤ) = GenContFract.continuantMatrix (a₀ :: as) :=
  coe_cfStepsGL (a₀ :: as)

/-- Möbius action of a single step matrix `cfStepGL a` on `OnePoint ℚ`. -/
theorem glMobius_cfStepGL (a : ℤ) (x : OnePoint ℚ) :
    glMobius (cfStepGL a) x = projAdd (projInv x) (a : ℚ) := by
  cases x with
  | infty =>
    rw [glMobius_infty, cfStepGL_zero_zero, cfStepGL_one_zero,
      slopeValue_of_snd_ne_zero one_ne_zero]
    simp
  | coe r =>
    rw [glMobius_coe, cfStepGL_zero_zero, cfStepGL_zero_one, cfStepGL_one_zero, cfStepGL_one_one]
    by_cases hr : r = 0
    · subst hr; simp
    · have hden : ((1 : ℤ) : ℚ) * r + ((0 : ℤ) : ℚ) ≠ 0 := by simpa using hr
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hden, projInv_coe_of_ne_zero hr, projAdd_coe]
      congr 1; push_cast; simp only [one_mul, add_zero]; field_simp; ring

/-- Möbius action of `cfStepGL 0` is projective inversion `projInv`. -/
theorem glMobius_cfStepGL_zero (x : OnePoint ℚ) : glMobius (cfStepGL 0) x = projInv x := by
  rw [glMobius_cfStepGL]; simp

/-- Projective continued fraction evaluation agrees with the Möbius action of `cfListGL a₀ as` at
`∞`. -/
theorem cfEval_eq_glMobius (a₀ : ℤ) (as : List ℤ) :
    cfEval a₀ as = glMobius (cfListGL a₀ as) ∞ := by
  induction as generalizing a₀ with
  | nil => rw [cfEval_nil, cfListGL_nil, glMobius_cfStepGL]; simp
  | cons a₁ rest ih =>
    rw [cfEval_cons, ih a₁, ← glMobius_cfStepGL, ← glMobius_mul, ← cfListGL_cons]

/-- Projective continued fraction evaluation equals `slopeValue` of the Euler–Gauss continuants
`(continuant (a₀ :: as), continuant as)`. -/
theorem cfEval_eq_slopeValue_continuant (a₀ : ℤ) (as : List ℤ) :
    cfEval a₀ as =
      slopeValue (GenContFract.continuant (a₀ :: as), GenContFract.continuant as) := by
  rw [cfEval_eq_glMobius, glMobius_infty]
  congr 1
  ext <;> simp [coe_cfListGL, GenContFract.continuantMatrix_zero_zero,
    GenContFract.continuantMatrix_one_zero]

/-- Splitting a continued fraction at `b₀ :: bs` expresses `cfEval a₀ (as ++ b₀ :: bs)` as the
Möbius action of `cfListGL a₀ as` on `cfEval b₀ bs`. -/
theorem cfEval_append_eq_glMobius (a₀ : ℤ) (as : List ℤ) (b₀ : ℤ) (bs : List ℤ) :
    cfEval a₀ (as ++ b₀ :: bs) = glMobius (cfListGL a₀ as) (cfEval b₀ bs) := by
  rw [cfEval_eq_glMobius, cfListGL_append, ← cfListGL_def, glMobius_mul, ← cfEval_eq_glMobius]

/-! ### 3. Rolfsen rational operations and alternating compositions -/

private theorem glMobius_slopeValue_of_ne_zero (A : GL (Fin 2) ℤ) {v : ℤ × ℤ} (hv : v ≠ (0, 0)) :
    glMobius A (slopeValue v) = slopeValue (glProdEquiv A v) := by
  rcases eq_or_ne v.2 0 with hq | hq
  · have hp : v.1 ≠ 0 := fun hp ↦ hv (Prod.ext hp hq)
    rw [slopeValue_of_snd_eq_zero hq, glMobius_infty, glProdEquiv_apply, hq, mul_zero, add_zero,
      mul_zero, add_zero]
    rcases eq_or_ne (A 1 0) 0 with h10 | h10
    · rw [slopeValue_of_snd_eq_zero h10, slopeValue_of_snd_eq_zero (by simp [h10])]
    · rw [slopeValue_of_snd_ne_zero h10, slopeValue_of_snd_ne_zero (mul_ne_zero h10 hp)]
      congr 1; push_cast
      exact (mul_div_mul_right (A 0 0 : ℚ) (A 1 0 : ℚ) (Int.cast_ne_zero.mpr hp)).symm
  · rw [slopeValue_of_snd_ne_zero hq, glMobius_coe, glProdEquiv_apply]
    have hq_rat : (v.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
    have hden_iff : A 1 0 * v.1 + A 1 1 * v.2 = 0 ↔
        (A 1 0 : ℚ) * ((v.1 : ℚ) / (v.2 : ℚ)) + (A 1 1 : ℚ) = 0 := by
      have hcalc : (A 1 0 : ℚ) * ((v.1 : ℚ) / (v.2 : ℚ)) + (A 1 1 : ℚ) =
          ((A 1 0 * v.1 + A 1 1 * v.2 : ℤ) : ℚ) / (v.2 : ℚ) := by push_cast; field_simp
      rw [hcalc, div_eq_zero_iff, or_iff_left hq_rat, Int.cast_eq_zero]
    by_cases h0 : A 1 0 * v.1 + A 1 1 * v.2 = 0
    · rw [slopeValue_of_snd_eq_zero h0, ite_eq_left_iff.mpr fun h ↦ absurd (hden_iff.mp h0) h]
    · rw [slopeValue_of_snd_ne_zero h0, ite_eq_right_iff.mpr fun h ↦ absurd (hden_iff.mpr h) h0]
      congr 1; push_cast; field_simp

/-- Projective subtraction of an integer `m` from `slopeValue (p, q)` yields
`slopeValue (p - m * q, q)`. -/
theorem projSub_slopeValue (p q m : ℤ) :
    projSub (slopeValue (p, q)) (m : ℚ) = slopeValue (p - m * q, q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [slopeValue_of_snd_eq_zero rfl, projSub_infty, slopeValue_of_snd_eq_zero rfl]
  · rw [slopeValue_of_snd_ne_zero hq, projSub_coe, slopeValue_of_snd_ne_zero hq]
    have _ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
    congr 1; push_cast; field_simp

/-- Projective inversion exchanges the coordinates of any nonzero pair `(p, q)` under
`slopeValue`. -/
theorem projInv_slopeValue {p q : ℤ} (hpq : (p, q) ≠ (0, 0)) :
    projInv (slopeValue (p, q)) = slopeValue (q, p) := by
  rw [← glMobius_cfStepGL_zero, glMobius_slopeValue_of_ne_zero (cfStepGL 0) hpq]
  exact congrArg slopeValue (by ext <;> simp [glProdEquiv_apply])

/-- Projective inversion exchanges the coordinates of any coprime pair `(p, q)` under
`slopeValue`. -/
theorem projInv_slopeValue_of_isCoprime {p q : ℤ} (hpq : IsCoprime p q) :
    projInv (slopeValue (p, q)) = slopeValue (q, p) :=
  projInv_slopeValue fun h ↦ by
    injection h with hp hq; subst hp hq; exact not_isUnit_zero (isCoprime_zero_left.mp hpq)

/-- Positive Rolfsen transformation `R_{1, m}(x) = x + m` on `OnePoint ℚ`. -/
def rolfsenPos (m : ℤ) (x : OnePoint ℚ) : OnePoint ℚ := projAdd x (m : ℚ)

/-- Definitional unfolding of `rolfsenPos`. -/
theorem rolfsenPos_def (m : ℤ) (x : OnePoint ℚ) : rolfsenPos m x = projAdd x (m : ℚ) := (rfl)

/-- `rolfsenPos m` fixes `∞`. -/
@[simp] theorem rolfsenPos_infty (m : ℤ) : rolfsenPos m ∞ = ∞ := by simp [rolfsenPos_def]

/-- On a finite rational `r : ℚ`, `rolfsenPos m` adds `(m : ℚ)`. -/
@[simp] theorem rolfsenPos_coe (m : ℤ) (r : ℚ) :
    rolfsenPos m (r : OnePoint ℚ) = ((r + (m : ℚ) : ℚ) : OnePoint ℚ) := by simp [rolfsenPos_def]

/-- `rolfsenPos 0` is the identity on `OnePoint ℚ`. -/
@[simp] theorem rolfsenPos_zero (x : OnePoint ℚ) : rolfsenPos 0 x = x := by simp [rolfsenPos_def]

/-- `rolfsenPos` is an additive action of `ℤ` on `OnePoint ℚ`. -/
theorem rolfsenPos_add (m₁ m₂ : ℤ) (x : OnePoint ℚ) :
    rolfsenPos (m₁ + m₂) x = rolfsenPos m₁ (rolfsenPos m₂ x) := by
  rw [rolfsenPos_def, rolfsenPos_def, rolfsenPos_def, projAdd_add]
  push_cast
  rw [add_comm (m₁ : ℚ)]

/-- Fraction formula `R_{1, m}(p / q) = (p + m * q) / q` for `q ≠ 0`. -/
theorem rolfsenPos_rat_div {p q : ℤ} (hq : q ≠ 0) (m : ℤ) :
    rolfsenPos m (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ) =
      ((((p + m * q : ℤ) : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ) := by
  rw [rolfsenPos_coe]
  have _ : (q : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hq
  congr 1; push_cast; field_simp

/-- Action of `rolfsenPos m` on `slopeValue (p, q)`. -/
theorem rolfsenPos_slopeValue (p q m : ℤ) :
    rolfsenPos m (slopeValue (p, q)) = slopeValue (p + m * q, q) := by
  rcases eq_or_ne q 0 with rfl | hq
  · rw [slopeValue_of_snd_eq_zero rfl, rolfsenPos_infty, slopeValue_of_snd_eq_zero rfl]
  · rw [slopeValue_of_snd_ne_zero hq, slopeValue_of_snd_ne_zero hq]; exact rolfsenPos_rat_div hq m

/-- `rolfsenPos m` agrees with the Möbius action of the upper-triangular transvection
`[[1, m], [0, 1]]` in `GL (Fin 2) ℤ`. -/
theorem rolfsenPos_eq_glMobius_transvection (m : ℤ) (x : OnePoint ℚ) :
    rolfsenPos m x = glMobius (Matrix.GeneralLinearGroup.transvection 0 1 (by decide) m) x := by
  cases x <;>
    simp [glMobius_infty, glMobius_coe, Matrix.GeneralLinearGroup.val_transvection,
      Matrix.transvection, slopeValue_of_snd_eq_zero]

/-- Negative Rolfsen transformation `R_{-1, m}(x) = 1 / (m + 1 / x)` on `OnePoint ℚ`. -/
def rolfsenNeg (m : ℤ) (x : OnePoint ℚ) : OnePoint ℚ := projInv (rolfsenPos m (projInv x))

/-- Definitional unfolding of `rolfsenNeg`. -/
theorem rolfsenNeg_def (m : ℤ) (x : OnePoint ℚ) :
    rolfsenNeg m x = projInv (rolfsenPos m (projInv x)) := (rfl)

/-- `rolfsenNeg 0` is the identity on `OnePoint ℚ`. -/
@[simp] theorem rolfsenNeg_zero (x : OnePoint ℚ) : rolfsenNeg 0 x = x := by simp [rolfsenNeg_def]

/-- `rolfsenNeg m` fixes `0` for every `m : ℤ`. -/
@[simp] theorem rolfsenNeg_zero_arg (m : ℤ) :
    rolfsenNeg m ((0 : ℚ) : OnePoint ℚ) = ((0 : ℚ) : OnePoint ℚ) := by simp [rolfsenNeg_def]

/-- Action of `rolfsenNeg m` on `∞` (`1/0`). -/
theorem rolfsenNeg_infty (m : ℤ) :
    rolfsenNeg m ∞ = if m = 0 then ∞ else (((m : ℚ)⁻¹ : ℚ) : OnePoint ℚ) := by
  by_cases hm : m = 0 <;> simp [rolfsenNeg_def, projInv_coe, hm]

/-- For `m ≠ 0`, `rolfsenNeg m ∞ = (m : ℚ)⁻¹`. -/
theorem rolfsenNeg_infty_of_ne_zero {m : ℤ} (hm : m ≠ 0) :
    rolfsenNeg m ∞ = (((m : ℚ)⁻¹ : ℚ) : OnePoint ℚ) := by
  rw [rolfsenNeg_infty, ite_eq_right_iff.mpr fun h ↦ absurd h hm]

/-- `rolfsenNeg` is an additive action of `ℤ` on `OnePoint ℚ`. -/
theorem rolfsenNeg_add (m₁ m₂ : ℤ) (x : OnePoint ℚ) :
    rolfsenNeg (m₁ + m₂) x = rolfsenNeg m₁ (rolfsenNeg m₂ x) := by
  simp [rolfsenNeg_def, rolfsenPos_add]

/-- Projective inversion conjugates `rolfsenPos m` into `rolfsenNeg m`. -/
theorem projInv_rolfsenPos (m : ℤ) (x : OnePoint ℚ) :
    projInv (rolfsenPos m x) = rolfsenNeg m (projInv x) := by simp [rolfsenNeg_def]

/-- Projective inversion conjugates `rolfsenNeg m` into `rolfsenPos m`. -/
theorem projInv_rolfsenNeg (m : ℤ) (x : OnePoint ℚ) :
    projInv (rolfsenNeg m x) = rolfsenPos m (projInv x) := by simp [rolfsenNeg_def]

/-- `rolfsenNeg m` agrees with the Möbius action of the lower-triangular transvection
`[[1, 0], [m, 1]]` in `GL (Fin 2) ℤ`. -/
theorem rolfsenNeg_eq_glMobius_transvection (m : ℤ) (x : OnePoint ℚ) :
    rolfsenNeg m x = glMobius (Matrix.GeneralLinearGroup.transvection 1 0 (by decide) m) x := by
  rw [rolfsenNeg_def, ← glMobius_cfStepGL_zero, rolfsenPos_eq_glMobius_transvection,
    ← glMobius_cfStepGL_zero, ← glMobius_mul, ← glMobius_mul]
  refine congrArg (fun A ↦ glMobius A x) ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.GeneralLinearGroup.val_transvection,
      Matrix.transvection]

/-- Action of `rolfsenNeg m` on `slopeValue (p, q)` for any nonzero pair `(p, q)`. -/
theorem rolfsenNeg_slopeValue {p q : ℤ} (hpq : (p, q) ≠ (0, 0)) (m : ℤ) :
    rolfsenNeg m (slopeValue (p, q)) = slopeValue (p, q + m * p) := by
  rw [rolfsenNeg_eq_glMobius_transvection,
    glMobius_slopeValue_of_ne_zero
      (Matrix.GeneralLinearGroup.transvection 1 0 (by decide) m) hpq]
  exact congrArg slopeValue (by ext <;> simp [glProdEquiv_apply,
    Matrix.GeneralLinearGroup.val_transvection, Matrix.transvection, add_comm])

/-- Action of `rolfsenNeg m` on `slopeValue (p, q)` for coprime integers `p` and `q`. -/
theorem rolfsenNeg_slopeValue_of_isCoprime {p q : ℤ} (hpq : IsCoprime p q) (m : ℤ) :
    rolfsenNeg m (slopeValue (p, q)) = slopeValue (p, q + m * p) :=
  rolfsenNeg_slopeValue (fun h ↦ by
    injection h with hp hq; subst hp hq; exact not_isUnit_zero (isCoprime_zero_left.mp hpq)) m

/-- Expresses `rolfsenNeg m (p / q)` via `slopeValue (p, q + m * p)` whenever `q ≠ 0`. -/
theorem rolfsenNeg_rat_div_eq_slopeValue {p q : ℤ} (hq : q ≠ 0) (m : ℤ) :
    rolfsenNeg m (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ) = slopeValue (p, q + m * p) := by
  have hpq : (p, q) ≠ (0, 0) := fun h ↦ hq (congrArg Prod.snd h)
  rw [← slopeValue_of_snd_ne_zero (v := (p, q)) hq, rolfsenNeg_slopeValue hpq]

/-- Fraction formula `R_{-1, m}(p / q) = p / (q + m * p)` when `q ≠ 0` and `q + m * p ≠ 0`. -/
theorem rolfsenNeg_rat_div_of_ne_zero {p q : ℤ} (hq : q ≠ 0) (m : ℤ) (hden : q + m * p ≠ 0) :
    rolfsenNeg m (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ) =
      ((((p : ℚ) / ((q + m * p : ℤ) : ℚ)) : ℚ) : OnePoint ℚ) := by
  rw [rolfsenNeg_rat_div_eq_slopeValue hq, slopeValue_of_snd_ne_zero hden]

/-- Degenerate-denominator formula `R_{-1, m}(p / q) = ∞` when `q ≠ 0` and `q + m * p = 0`. -/
theorem rolfsenNeg_rat_div_of_eq_zero {p q : ℤ} (hq : q ≠ 0) (m : ℤ) (hden : q + m * p = 0) :
    rolfsenNeg m (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ) = ∞ := by
  rw [rolfsenNeg_rat_div_eq_slopeValue hq, slopeValue_of_snd_eq_zero hden]

/-- Coprime-fraction specialization of `R_{-1, m}(p / q) = ∞` when `q ≠ 0` and
`q + m * p = 0`. -/
theorem rolfsenNeg_rat_div_of_eq_zero_of_isCoprime {p q : ℤ} (_hpq : IsCoprime p q) (hq : q ≠ 0)
    (m : ℤ) (hden : q + m * p = 0) :
    rolfsenNeg m (((p : ℚ) / (q : ℚ) : ℚ) : OnePoint ℚ) = ∞ :=
  rolfsenNeg_rat_div_of_eq_zero hq m hden

/-- Boolean-indexed Rolfsen step (`rolfsenPos` on `true`, `rolfsenNeg` on `false`). -/
def rolfsenStep (pos : Bool) (m : ℤ) (x : OnePoint ℚ) : OnePoint ℚ :=
  if pos then rolfsenPos m x else rolfsenNeg m x

/-- Definitional unfolding of `rolfsenStep`. -/
theorem rolfsenStep_def (pos : Bool) (m : ℤ) (x : OnePoint ℚ) :
    rolfsenStep pos m x = if pos then rolfsenPos m x else rolfsenNeg m x := (rfl)

/-- `rolfsenStep true` is `rolfsenPos`. -/
@[simp] theorem rolfsenStep_true (m : ℤ) (x : OnePoint ℚ) :
    rolfsenStep true m x = rolfsenPos m x := (rfl)

/-- `rolfsenStep false` is `rolfsenNeg`. -/
@[simp] theorem rolfsenStep_false (m : ℤ) (x : OnePoint ℚ) :
    rolfsenStep false m x = rolfsenNeg m x := (rfl)

/-- Flipping the sign boolean in `rolfsenStep` conjugates by `projInv`. -/
theorem rolfsenStep_not_projInv (pos : Bool) (m : ℤ) (x : OnePoint ℚ) :
    rolfsenStep (!pos) m (projInv x) = projInv (rolfsenStep pos m x) := by
  cases pos <;> simp [rolfsenNeg_def]

/-- Sign-indexed Rolfsen operation `R_{ε, m}` (`rolfsenNeg m` when `ε = -1`, `rolfsenPos m`
otherwise). -/
def rolfsenSign (ε m : ℤ) (x : OnePoint ℚ) : OnePoint ℚ :=
  if ε = -1 then rolfsenNeg m x else rolfsenPos m x

/-- Definitional unfolding of `rolfsenSign`. -/
theorem rolfsenSign_def (ε m : ℤ) (x : OnePoint ℚ) :
    rolfsenSign ε m x = if ε = -1 then rolfsenNeg m x else rolfsenPos m x := (rfl)

/-- `rolfsenSign 1` is `rolfsenPos`. -/
@[simp] theorem rolfsenSign_one (m : ℤ) (x : OnePoint ℚ) :
    rolfsenSign 1 m x = rolfsenPos m x := by simp [rolfsenSign_def]

/-- `rolfsenSign (-1)` is `rolfsenNeg`. -/
@[simp] theorem rolfsenSign_neg_one (m : ℤ) (x : OnePoint ℚ) :
    rolfsenSign (-1) m x = rolfsenNeg m x := by simp [rolfsenSign_def]

/-- Relates `rolfsenSign ((-1 : ℤ) ^ k)` to `rolfsenStep (decide (Even k))`. -/
theorem rolfsenSign_neg_one_pow (k : ℕ) (m : ℤ) (x : OnePoint ℚ) :
    rolfsenSign ((-1 : ℤ) ^ k) m x = rolfsenStep (decide (Even k)) m x := by
  rcases Nat.even_or_odd k with hk | hk
  · rw [hk.neg_one_pow, rolfsenSign_one, decide_eq_true hk, rolfsenStep_true]
  · have hnot : ¬Even k := Nat.not_even_iff_odd.mpr hk
    rw [hk.neg_one_pow, rolfsenSign_neg_one, decide_eq_false hnot, rolfsenStep_false]

/-- Alternating composition of Rolfsen transformations along `ms : List ℤ`, starting with
`rolfsenStep pos` on the head of `ms`. -/
def rolfsenComp : Bool → List ℤ → OnePoint ℚ → OnePoint ℚ
  | _, [], x => x
  | pos, m :: ms, x => rolfsenComp (!pos) ms (rolfsenStep pos m x)

/-- Definitional unfolding of `rolfsenComp`. -/
theorem rolfsenComp_def (pos : Bool) (ms : List ℤ) (x : OnePoint ℚ) :
    rolfsenComp pos ms x = match ms with
      | [] => x
      | m :: rest => rolfsenComp (!pos) rest (rolfsenStep pos m x) := by cases ms <;> rfl

/-- On `[]`, `rolfsenComp` is the identity. -/
@[simp] theorem rolfsenComp_nil (pos : Bool) (x : OnePoint ℚ) : rolfsenComp pos [] x = x := (rfl)

/-- Recursive step of `rolfsenComp` on `m :: ms`. -/
@[simp] theorem rolfsenComp_cons (pos : Bool) (m : ℤ) (ms : List ℤ) (x : OnePoint ℚ) :
    rolfsenComp pos (m :: ms) x = rolfsenComp (!pos) ms (rolfsenStep pos m x) := (rfl)

/-- Behavior of `rolfsenComp` on list concatenation `ms₁ ++ ms₂`. -/
theorem rolfsenComp_append (pos : Bool) (ms₁ ms₂ : List ℤ) (x : OnePoint ℚ) :
    rolfsenComp pos (ms₁ ++ ms₂) x =
      rolfsenComp (if Even ms₁.length then pos else !pos) ms₂ (rolfsenComp pos ms₁ x) := by
  induction ms₁ generalizing pos x with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.cons_append, rolfsenComp_cons, ih, List.length_cons]
    rcases Nat.even_or_odd rest.length with hk | hk
    · have hnot : ¬Even (rest.length + 1) := Nat.not_even_iff_odd.mpr hk.add_one
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
    · have hnot : ¬Even rest.length := Nat.not_even_iff_odd.mpr hk
      have hev : Even (rest.length + 1) := Odd.add_odd hk odd_one
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_left_iff.mpr fun h ↦ absurd hev h,
        Bool.not_not]

/-- Flipping the starting sign of `rolfsenComp` conjugates the entire composition by `projInv`. -/
theorem rolfsenComp_not_projInv (pos : Bool) (ms : List ℤ) (x : OnePoint ℚ) :
    rolfsenComp (!pos) ms (projInv x) = projInv (rolfsenComp pos ms x) := by
  induction ms generalizing pos x with
  | nil => rfl
  | cons m rest ih =>
    rw [rolfsenComp_cons, rolfsenStep_not_projInv, ih (!pos), ← rolfsenComp_cons]

/-- Alternating Rolfsen composition `R_{(-1)^n, mₙ} ∘ … ∘ R_{1, m₂} ∘ R_{-1, m₁}(x)`. -/
def rolfsenCompNegStart (ms : List ℤ) (x : OnePoint ℚ) : OnePoint ℚ := rolfsenComp false ms x

/-- Definitional unfolding of `rolfsenCompNegStart`. -/
theorem rolfsenCompNegStart_def (ms : List ℤ) (x : OnePoint ℚ) :
    rolfsenCompNegStart ms x = rolfsenComp false ms x := (rfl)

/-- Alternating Rolfsen composition `R_{(-1)^{n+1}, mₙ} ∘ … ∘ R_{-1, m₂} ∘ R_{1, m₁}(x)`. -/
def rolfsenCompPosStart (ms : List ℤ) (x : OnePoint ℚ) : OnePoint ℚ := rolfsenComp true ms x

/-- Definitional unfolding of `rolfsenCompPosStart`. -/
theorem rolfsenCompPosStart_def (ms : List ℤ) (x : OnePoint ℚ) :
    rolfsenCompPosStart ms x = rolfsenComp true ms x := (rfl)

/-- On `[]`, `rolfsenCompNegStart` is the identity. -/
@[simp] theorem rolfsenCompNegStart_nil (x : OnePoint ℚ) : rolfsenCompNegStart [] x = x := (rfl)

/-- On `[]`, `rolfsenCompPosStart` is the identity. -/
@[simp] theorem rolfsenCompPosStart_nil (x : OnePoint ℚ) : rolfsenCompPosStart [] x = x := (rfl)

/-- On `m :: ms`, `rolfsenCompNegStart` applies `rolfsenNeg m` first and continues with
`rolfsenCompPosStart ms`. -/
@[simp] theorem rolfsenCompNegStart_cons (m : ℤ) (ms : List ℤ) (x : OnePoint ℚ) :
    rolfsenCompNegStart (m :: ms) x = rolfsenCompPosStart ms (rolfsenNeg m x) := (rfl)

/-- On `m :: ms`, `rolfsenCompPosStart` applies `rolfsenPos m` first and continues with
`rolfsenCompNegStart ms`. -/
@[simp] theorem rolfsenCompPosStart_cons (m : ℤ) (ms : List ℤ) (x : OnePoint ℚ) :
    rolfsenCompPosStart (m :: ms) x = rolfsenCompNegStart ms (rolfsenPos m x) := (rfl)

/-- Appending a final step `m` to `rolfsenCompNegStart ms` applies `R_{(-1)^{|ms|+1}, m}`. -/
theorem rolfsenCompNegStart_append_singleton (ms : List ℤ) (m : ℤ) (x : OnePoint ℚ) :
    rolfsenCompNegStart (ms ++ [m]) x =
      rolfsenSign ((-1 : ℤ) ^ (ms.length + 1)) m (rolfsenCompNegStart ms x) := by
  rw [rolfsenCompNegStart_def, rolfsenCompNegStart_def, rolfsenComp_append,
    rolfsenSign_neg_one_pow]
  rcases Nat.even_or_odd ms.length with hk | hk
  · have hnot : ¬Even (ms.length + 1) := Nat.not_even_iff_odd.mpr hk.add_one
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, decide_eq_false hnot]; rfl
  · have hnot : ¬Even ms.length := Nat.not_even_iff_odd.mpr hk
    have hev : Even (ms.length + 1) := Odd.add_odd hk odd_one
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, decide_eq_true hev]; rfl

/-- Appending a final step `m` to `rolfsenCompPosStart ms` applies `R_{(-1)^{|ms|}, m}`. -/
theorem rolfsenCompPosStart_append_singleton (ms : List ℤ) (m : ℤ) (x : OnePoint ℚ) :
    rolfsenCompPosStart (ms ++ [m]) x =
      rolfsenSign ((-1 : ℤ) ^ ms.length) m (rolfsenCompPosStart ms x) := by
  rw [rolfsenCompPosStart_def, rolfsenCompPosStart_def, rolfsenComp_append,
    rolfsenSign_neg_one_pow]
  rcases Nat.even_or_odd ms.length with hk | hk
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hk h, decide_eq_true hk]; rfl
  · have hnot : ¬Even ms.length := Nat.not_even_iff_odd.mpr hk
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, decide_eq_false hnot]; rfl

/-- Conjugation identity
`rolfsenCompNegStart ms (projInv x) = projInv (rolfsenCompPosStart ms x)`. -/
theorem rolfsenCompNegStart_projInv (ms : List ℤ) (x : OnePoint ℚ) :
    rolfsenCompNegStart ms (projInv x) = projInv (rolfsenCompPosStart ms x) :=
  rolfsenComp_not_projInv true ms x

/-- Conjugation identity
`rolfsenCompPosStart ms (projInv x) = projInv (rolfsenCompNegStart ms x)`. -/
theorem rolfsenCompPosStart_projInv (ms : List ℤ) (x : OnePoint ℚ) :
    rolfsenCompPosStart ms (projInv x) = projInv (rolfsenCompNegStart ms x) :=
  rolfsenComp_not_projInv false ms x

/-! ### 4. Continued fraction identities for rational surgery calculus (Section 2)

Source correspondence:
* `cfEvalPrepend_replicate_zero`, `cfEval_zero_replicate_zero_append` ↔ Equation (2.2)
  (`\label{Equation:Zeros}`, lines 256–261)
* `cfEval_add_eq_rolfsenPos`, `cfEval_zero_cons_eq_rolfsenNeg` ↔ Lemma 2.2
  (`\label{Lemma:Kirby}`, lines 264–276)
* `rolfsenCompNegStart_cfEval`, `rolfsenCompPosStart_cons_cfEval` ↔ Corollary 2.3
  (`\label{Corollary:KirbyComposition}`, lines 278–295)
* `rolfsenCompPosStart_take_neg_cfEval_eq_zeros`,
  `rolfsenCompPosStart_take_neg_cfEval_eq_projSignPow` ↔ Corollary 2.4
  (`\label{Corollary:Composition}`, lines 297–308)
* `rolfsenCompPosStart_neg_cfEvalSnocAddOne` ↔ Corollary 2.5 (lines 310–321)
-/

/-- Prepending `i` leading zeros to `[a; as]` equals `projSignPow (cfEval a as) i`. -/
theorem cfEvalPrepend_replicate_zero_eq_projSignPow (i : ℕ) (a : ℤ) (as : List ℤ) :
    cfEvalPrepend (List.replicate i 0) a as = projSignPow (cfEval a as) i := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, cfEvalPrepend_step, Int.cast_zero, projAdd_zero, ih,
      projSignPow_succ]

/-- Parity reduction of `i` leading zeros before `[a; as]`: `[0; …, 0, a, …]` equals `[a; …]`
for even `i` and `[0; a, …]` for odd `i`. -/
theorem cfEvalPrepend_replicate_zero (i : ℕ) (a : ℤ) (as : List ℤ) :
    cfEvalPrepend (List.replicate i 0) a as =
      if Even i then cfEval a as else cfEval 0 (a :: as) := by
  rw [cfEvalPrepend_replicate_zero_eq_projSignPow, projSignPow_def, cfEval_zero_cons]

/-- Evaluating `cfEval 0 (List.replicate k 0 ++ a :: as)` (`k + 1` leading zeros) yields
`projSignPow (cfEval a as) (k + 1)`. -/
theorem cfEval_zero_replicate_zero_append_eq_projSignPow (k : ℕ) (a : ℤ) (as : List ℤ) :
    cfEval 0 (List.replicate k 0 ++ a :: as) = projSignPow (cfEval a as) (k + 1) := by
  rw [← cfEvalPrepend_cons_eq_cfEval, ← List.replicate_succ,
    cfEvalPrepend_replicate_zero_eq_projSignPow]

/-- Parity reduction of `k + 1` leading zeros `[0; 0, …, 0, a, …]`. -/
theorem cfEval_zero_replicate_zero_append (k : ℕ) (a : ℤ) (as : List ℤ) :
    cfEval 0 (List.replicate k 0 ++ a :: as) =
      if Even (k + 1) then cfEval a as else cfEval 0 (a :: as) := by
  rw [← cfEvalPrepend_cons_eq_cfEval, ← List.replicate_succ, cfEvalPrepend_replicate_zero]

/-- Adding `m` to the initial entry `a₀` of `[a₀; a₁, …, aₙ]` applies `R_{1, m}` to its
continued fraction value. -/
theorem cfEval_add_eq_rolfsenPos (a₀ : ℤ) (as : List ℤ) (m : ℤ) :
    cfEval (a₀ + m) as = rolfsenPos m (cfEval a₀ as) := by
  cases as with
  | nil => simp [rolfsenPos_coe]
  | cons a₁ rest => rw [cfEval_cons, cfEval_cons, rolfsenPos_def, projAdd_add]; push_cast; rfl

/-- Hypothesis-threaded form of `[a₀ + m; a₁, …, aₙ] = R_{1, m}(x)` when `[a₀; a₁, …, aₙ] = x`.
-/
theorem cfEval_add_eq_rolfsenPos_of_eq {a₀ : ℤ} {as : List ℤ} {x : OnePoint ℚ}
    (hx : cfEval a₀ as = x) (m : ℤ) :
    cfEval (a₀ + m) as = rolfsenPos m x := by
  rw [← hx, cfEval_add_eq_rolfsenPos]

/-- Rational specialization of `[a₀ + m; a₁, …, aₙ] = R_{1, m}(r)` when `[a₀; a₁, …, aₙ] = r`.
-/
theorem cfEval_add_eq_rolfsenPos_rat {a₀ : ℤ} {as : List ℤ} {r : ℚ}
    (hr : cfEval a₀ as = (r : OnePoint ℚ)) (m : ℤ) :
    cfEval (a₀ + m) as = rolfsenPos m (r : OnePoint ℚ) :=
  cfEval_add_eq_rolfsenPos_of_eq hr m

/-- Prepending `0, m` to `[a₀; a₁, …, aₙ]` produces `[0; m, a₀, …, aₙ] = R_{-1, m}([a₀; …])`. -/
theorem cfEval_zero_cons_eq_rolfsenNeg (a₀ : ℤ) (as : List ℤ) (m : ℤ) :
    cfEval 0 (m :: a₀ :: as) = rolfsenNeg m (cfEval a₀ as) := by
  rw [cfEval_zero_cons, cfEval_cons, rolfsenNeg_def, rolfsenPos_def]

/-- Hypothesis-threaded form of `[0; m, a₀, …, aₙ] = R_{-1, m}(x)` when `[a₀; a₁, …, aₙ] = x`.
-/
theorem cfEval_zero_cons_eq_rolfsenNeg_of_eq {a₀ : ℤ} {as : List ℤ} {x : OnePoint ℚ}
    (hx : cfEval a₀ as = x) (m : ℤ) :
    cfEval 0 (m :: a₀ :: as) = rolfsenNeg m x := by
  rw [← hx, cfEval_zero_cons_eq_rolfsenNeg]

/-- Rational specialization of `[0; m, a₀, …, aₙ] = R_{-1, m}(r)` when `[a₀; a₁, …, aₙ] = r`. -/
theorem cfEval_zero_cons_eq_rolfsenNeg_rat {a₀ : ℤ} {as : List ℤ} {r : ℚ}
    (hr : cfEval a₀ as = (r : OnePoint ℚ)) (m : ℤ) :
    cfEval 0 (m :: a₀ :: as) = rolfsenNeg m (r : OnePoint ℚ) :=
  cfEval_zero_cons_eq_rolfsenNeg_of_eq hr m

/-- Iterated alternating composition `R_{(-1)^n, mₙ} ∘ … ∘ R_{-1, m₁}` applied to `[a₀; …, aₗ]`
yields `[mₙ; …, m₁, a₀, …, aₗ]^{(-1)^n}`. -/
theorem rolfsenCompNegStart_cfEval (ms : List ℤ) (a₀ : ℤ) (as : List ℤ) :
    rolfsenCompNegStart ms (cfEval a₀ as) =
      projSignPow (cfEvalPrepend ms.reverse a₀ as) ms.length := by
  induction ms using List.reverseRecOn with
  | nil => simp
  | append_singleton msInit m ih =>
    rw [rolfsenCompNegStart_append_singleton, ih, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.length_append, List.length_singleton]
    set y := cfEvalPrepend msInit.reverse a₀ as
    have hstep : cfEvalPrepend (m :: msInit.reverse) a₀ as = rolfsenPos m (projInv y) := by
      rw [cfEvalPrepend_step, rolfsenPos_def]
    rcases Nat.even_or_odd msInit.length with hk | hk
    · have hodd : Odd (msInit.length + 1) := hk.add_one
      rw [hodd.neg_one_pow, rolfsenSign_neg_one, projSignPow_of_even hk, projSignPow_of_odd hodd,
        rolfsenNeg_def, hstep]
    · have hev : Even (msInit.length + 1) := Odd.add_odd hk odd_one
      rw [hev.neg_one_pow, rolfsenSign_one, projSignPow_of_odd hk, projSignPow_of_even hev,
        hstep]

/-- Hypothesis-threaded form of `rolfsenCompNegStart ms x` when `cfEval a₀ as = x`. -/
theorem rolfsenCompNegStart_of_cfEval_eq {a₀ : ℤ} {as : List ℤ} {x : OnePoint ℚ}
    (hx : cfEval a₀ as = x) (ms : List ℤ) :
    rolfsenCompNegStart ms x = projSignPow (cfEvalPrepend ms.reverse a₀ as) ms.length := by
  rw [← hx, rolfsenCompNegStart_cfEval]

/-- Nonempty-list `getLast` form of `R_{(-1)^n, mₙ} ∘ … ∘ R_{-1, m₁}([a₀; …, aₗ])`. -/
theorem rolfsenCompNegStart_cons_cfEval_getLast (m₁ : ℤ) (ms : List ℤ) (a₀ : ℤ) (as : List ℤ) :
    rolfsenCompNegStart (m₁ :: ms) (cfEval a₀ as) =
      projSignPow
        (cfEval ((m₁ :: ms).getLast (List.cons_ne_nil m₁ ms))
          ((m₁ :: ms).reverse.tail ++ a₀ :: as))
        (m₁ :: ms).length := by
  rw [rolfsenCompNegStart_cfEval]
  congr 1
  have hne : (m₁ :: ms).reverse ≠ [] := List.reverse_ne_nil_iff.mpr (List.cons_ne_nil m₁ ms)
  conv_lhs => rw [← List.cons_head_tail hne]
  rw [cfEvalPrepend_cons_eq_cfEval, List.head_reverse]

/-- Iterated alternating composition `R_{(-1)^{n+1}, mₙ} ∘ … ∘ R_{1, m₁}` applied to
`[a₀; …, aₗ]` yields `[mₙ; …, m₂, m₁ + a₀, a₁, …, aₗ]^{(-1)^{n+1}}`. -/
theorem rolfsenCompPosStart_cons_cfEval (m₁ : ℤ) (ms : List ℤ) (a₀ : ℤ) (as : List ℤ) :
    rolfsenCompPosStart (m₁ :: ms) (cfEval a₀ as) =
      projSignPow (cfEvalPrepend ms.reverse (m₁ + a₀) as) ((m₁ :: ms).length + 1) := by
  rw [rolfsenCompPosStart_cons, ← cfEval_add_eq_rolfsenPos, add_comm a₀ m₁,
    rolfsenCompNegStart_cfEval, List.length_cons, projSignPow_add_two]

/-- Hypothesis-threaded form of `rolfsenCompPosStart (m₁ :: ms) x` when `cfEval a₀ as = x`. -/
theorem rolfsenCompPosStart_cons_of_cfEval_eq {a₀ : ℤ} {as : List ℤ} {x : OnePoint ℚ}
    (hx : cfEval a₀ as = x) (m₁ : ℤ) (ms : List ℤ) :
    rolfsenCompPosStart (m₁ :: ms) x =
      projSignPow (cfEvalPrepend ms.reverse (m₁ + a₀) as) ((m₁ :: ms).length + 1) := by
  rw [← hx, rolfsenCompPosStart_cons_cfEval]

/-- Nonempty-list form of `rolfsenCompPosStart ks (cfEval a₀ as)` for `ks ≠ []`. -/
theorem rolfsenCompPosStart_cfEval_of_ne_nil {ks : List ℤ} (hks : ks ≠ []) (a₀ : ℤ)
    (as : List ℤ) :
    rolfsenCompPosStart ks (cfEval a₀ as) =
      projSignPow (cfEvalPrepend ks.tail.reverse (ks.head hks + a₀) as) (ks.length + 1) := by
  rcases List.exists_cons_of_ne_nil hks with ⟨k₁, ksTail, rfl⟩
  exact rolfsenCompPosStart_cons_cfEval k₁ ksTail a₀ as

/-- Explicit two-step cancellation `[0; -a₁, 0, a₁, a₂, …] = [a₂; …]`. -/
theorem cfEval_zero_neg_zero_cons (a₁ a₂ : ℤ) (rest : List ℤ) :
    cfEval 0 (-a₁ :: 0 :: a₁ :: a₂ :: rest) = cfEval a₂ rest := by
  rw [cfEval_eq_glMobius, cfEval_eq_glMobius]
  refine congrArg (fun A ↦ glMobius A ∞) ?_
  rw [cfListGL_cons, cfListGL_cons, cfListGL_cons, cfListGL_cons]
  have hmid :
      cfStepGL 0 * (cfStepGL (-a₁) * (cfStepGL 0 * (cfStepGL a₁ * cfListGL a₂ rest))) =
        (cfStepGL 0 * (cfStepGL (-a₁) * cfStepGL 0 * cfStepGL a₁)) * cfListGL a₂ rest := by
    simp [mul_assoc]
  rw [hmid, cfStepGL_neg_mul_zero_mul_self, cfStepGL_zero_mul_self, one_mul]

/-- Prefix cancellation on `[a₀; bs ++ c₀ :: cs]`: applying `rolfsenCompPosStart` with the
negated prefix `(a₀ :: bs).map (- ·)` leaves `projSignPow (cfEval c₀ cs) (bs.length + 1)`. -/
theorem rolfsenCompPosStart_neg_append_cfEval (a₀ : ℤ) (bs : List ℤ) (c₀ : ℤ) (cs : List ℤ) :
    rolfsenCompPosStart ((a₀ :: bs).map (- ·)) (cfEval a₀ (bs ++ c₀ :: cs)) =
      projSignPow (cfEval c₀ cs) (bs.length + 1) := by
  induction bs generalizing a₀ with
  | nil =>
    rw [List.map_cons, List.map_nil, List.nil_append, rolfsenCompPosStart_cons,
      rolfsenCompNegStart_nil, ← cfEval_add_eq_rolfsenPos, add_neg_cancel, cfEval_zero_cons,
      List.length_nil, zero_add, projSignPow_one]
  | cons b₁ bsRest ih =>
    rw [List.map_cons, List.cons_append, rolfsenCompPosStart_cons, ← cfEval_add_eq_rolfsenPos,
      add_neg_cancel, cfEval_zero_cons, rolfsenCompNegStart_projInv, ih b₁, List.length_cons,
      ← projSignPow_succ]

/-- Prefix cancellation for `0 ≤ i ≤ l - 1` (`i < as.length`) in the `(-1)^{i+1}`-power form:
`R_{(-1)^i, -aᵢ} ∘ … ∘ R_{1, -a₀}([a₀; a₁, …, aₗ]) = [a_{i+1}; …, aₗ]^{(-1)^{i+1}}`. -/
theorem rolfsenCompPosStart_take_neg_cfEval_eq_projSignPow (a₀ : ℤ) (as : List ℤ) {i : ℕ}
    (hi : i < as.length) :
    rolfsenCompPosStart (((a₀ :: as).take (i + 1)).map (- ·)) (cfEval a₀ as) =
      projSignPow
        (cfEval ((a₀ :: as)[i + 1]'(Nat.succ_lt_succ hi)) ((a₀ :: as).drop (i + 2)))
        (i + 1) := by
  have hi_le : i ≤ as.length := Nat.le_of_lt hi
  have hdrop : as.drop i =
      (a₀ :: as)[i + 1]'(Nat.succ_lt_succ hi) :: (a₀ :: as).drop (i + 2) := by
    rw [List.drop_eq_getElem_cons hi, List.getElem_cons_succ, List.drop_succ_cons]
  have has :
      as = as.take i ++ (a₀ :: as)[i + 1]'(Nat.succ_lt_succ hi) :: (a₀ :: as).drop (i + 2) := by
    rw [← hdrop, List.take_append_drop]
  conv_lhs =>
    rw [List.take_succ_cons]
    arg 2
    rw [has]
  rw [rolfsenCompPosStart_neg_append_cfEval, List.length_take_of_le hi_le]

/-- Prefix cancellation for `0 ≤ i ≤ l - 1` (`i < as.length`) in the `(i + 1)`-leading-zeros
form: `R_{(-1)^i, -aᵢ} ∘ … ∘ R_{1, -a₀}([a₀; a₁, …, aₗ]) = [0; …, 0, a_{i+1}, …, aₗ]`. -/
theorem rolfsenCompPosStart_take_neg_cfEval_eq_zeros (a₀ : ℤ) (as : List ℤ) {i : ℕ}
    (hi : i < as.length) :
    rolfsenCompPosStart (((a₀ :: as).take (i + 1)).map (- ·)) (cfEval a₀ as) =
      cfEval 0
        (List.replicate i 0 ++
          (a₀ :: as)[i + 1]'(Nat.succ_lt_succ hi) :: (a₀ :: as).drop (i + 2)) := by
  rw [rolfsenCompPosStart_take_neg_cfEval_eq_projSignPow a₀ as hi,
    cfEval_zero_replicate_zero_append_eq_projSignPow]

/-- Combined hypothesis-threaded form of prefix cancellation when `cfEval a₀ as = x`. -/
theorem rolfsenCompPosStart_take_neg_of_cfEval_eq {a₀ : ℤ} {as : List ℤ} {x : OnePoint ℚ}
    (hx : cfEval a₀ as = x) {i : ℕ} (hi : i < as.length) :
    rolfsenCompPosStart (((a₀ :: as).take (i + 1)).map (- ·)) x =
        cfEval 0
          (List.replicate i 0 ++
            (a₀ :: as)[i + 1]'(Nat.succ_lt_succ hi) :: (a₀ :: as).drop (i + 2)) ∧
      rolfsenCompPosStart (((a₀ :: as).take (i + 1)).map (- ·)) x =
        projSignPow
          (cfEval ((a₀ :: as)[i + 1]'(Nat.succ_lt_succ hi)) ((a₀ :: as).drop (i + 2)))
          (i + 1) := by
  subst hx
  exact ⟨rolfsenCompPosStart_take_neg_cfEval_eq_zeros a₀ as hi,
    rolfsenCompPosStart_take_neg_cfEval_eq_projSignPow a₀ as hi⟩

/-- Full prefix cancellation on `[b₀; b₁, …, bₗ + 1]`:
`R_{(-1)^l, -bₗ} ∘ … ∘ R_{1, -b₀}([b₀; b₁, …, bₗ + 1]) = 1`. -/
theorem rolfsenCompPosStart_neg_cfEvalSnocAddOne (b₀ : ℤ) (bs : List ℤ) :
    rolfsenCompPosStart ((b₀ :: bs).map (- ·)) (cfEvalSnocAddOne b₀ bs) =
      ((1 : ℚ) : OnePoint ℚ) := by
  rcases bs.eq_nil_or_concat with rfl | ⟨bsInit, bLast, rfl⟩
  · simp [cfEvalSnocAddOne_nil, rolfsenPos_coe]
  · rw [List.concat_eq_append, cfEvalSnocAddOne_append_singleton]
    have hmap : ((b₀ :: (bsInit ++ [bLast])).map (- ·)) =
        ((b₀ :: bsInit).map (- ·)) ++ [-bLast] := by simp [List.cons_append]
    rw [hmap, rolfsenCompPosStart_append_singleton, rolfsenCompPosStart_neg_append_cfEval]
    have hlen : ((b₀ :: bsInit).map (- ·)).length = bsInit.length + 1 := by simp
    rw [hlen, cfEval_nil]
    set l := bsInit.length + 1
    rcases Nat.even_or_odd l with hl | hl
    · rw [hl.neg_one_pow, rolfsenSign_one, projSignPow_of_even hl, rolfsenPos_coe]
      congr 1; push_cast; ring
    · rw [hl.neg_one_pow, rolfsenSign_neg_one, projSignPow_of_odd hl, rolfsenNeg_def,
        projInv_projInv, rolfsenPos_coe]
      have h1 : (((bLast + 1 : ℤ) : ℚ) + (-bLast : ℤ) : ℚ) = 1 := by push_cast; ring
      rw [h1, projInv_one]

/-- Hypothesis-threaded form of `R_{(-1)^l, -bₗ} ∘ … ∘ R_{1, -b₀}(x) = 1` when
`cfEvalSnocAddOne b₀ bs = x`. -/
theorem rolfsenCompPosStart_neg_of_cfEvalSnocAddOne_eq {b₀ : ℤ} {bs : List ℤ} {x : OnePoint ℚ}
    (hx : cfEvalSnocAddOne b₀ bs = x) :
    rolfsenCompPosStart ((b₀ :: bs).map (- ·)) x = ((1 : ℚ) : OnePoint ℚ) := by
  rw [← hx, rolfsenCompPosStart_neg_cfEvalSnocAddOne]

/-- Non-empty tail specialization `R_{(-1)^l, -aₗ} ∘ … ∘ R_{1, -a₀}([a₀; …, aₗ + 1]) = 1`. -/
theorem rolfsenCompPosStart_neg_cfEval_append_add_one (a₀ : ℤ) (as : List ℤ) (aLast : ℤ) :
    rolfsenCompPosStart (((a₀ :: as) ++ [aLast]).map (- ·))
        (cfEval a₀ (as ++ [aLast + 1])) =
      ((1 : ℚ) : OnePoint ℚ) := by
  simpa [List.cons_append, cfEvalSnocAddOne_append_singleton] using
    rolfsenCompPosStart_neg_cfEvalSnocAddOne a₀ (as ++ [aLast])

/-! ### 5. Negative-palindrome continued fraction collapse (Section 3, Corollary 3.2) -/

/-- Matrix product collapse `(xs.reverse.map (- ·) ++ 0 :: xs) ↦ cfStepGL 0` in `GL (Fin 2) ℤ`. -/
theorem cfStepsGL_neg_reverse_zero_append (xs : List ℤ) :
    cfStepsGL (xs.reverse.map (- ·) ++ 0 :: xs) = cfStepGL 0 := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    have hlist : (x :: rest).reverse.map (- ·) ++ 0 :: x :: rest =
        rest.reverse.map (- ·) ++ [-x, 0, x] ++ rest := by simp [List.append_assoc]
    have hih : cfStepsGL (rest.reverse.map (- ·)) * cfStepGL 0 * cfStepsGL rest = cfStepGL 0 := by
      simpa [cfStepsGL_append, mul_assoc] using ih
    have h3 : cfStepsGL [-x, 0, x] = cfStepGL 0 := by
      simpa [mul_assoc] using cfStepGL_neg_mul_zero_mul_self x
    rw [hlist, cfStepsGL_append, cfStepsGL_append, h3, hih]

/-- Any continued fraction `[c; -xₙ, …, -x₀, 0, x₀, …, xₙ]` collapses to `[c; 0]` (`= ∞`). -/
theorem cfEval_neg_reverse_zero_append (c : ℤ) (xs : List ℤ) :
    cfEval c (xs.reverse.map (- ·) ++ 0 :: xs) = cfEval c [0] := by
  rw [cfEval_eq_glMobius, cfEval_eq_glMobius]
  refine congrArg (fun A ↦ glMobius A ∞) ?_
  rw [cfListGL_def, cfListGL_def, cfStepsGL_cons, cfStepsGL_neg_reverse_zero_append,
    cfStepsGL_cons, cfStepsGL_cons, cfStepsGL_nil, mul_one]

/-- Symmetric negative-palindrome collapse
`[-l + 1; -aₙ, …, -a₀, 0, a₀, …, aₙ] = [-l + 1; 0]` (`= ∞`). -/
theorem cfEval_neg_add_one_reverse_zero_append (l a₀ : ℤ) (as : List ℤ) :
    cfEval (-l + 1) ((a₀ :: as).reverse.map (- ·) ++ 0 :: a₀ :: as) = cfEval (-l + 1) [0] :=
  cfEval_neg_reverse_zero_append (-l + 1) (a₀ :: as)

/-- Evaluating `[-l + 1; -aₙ, …, -a₀, 0, a₀, …, aₙ]^{(-1)^k} - 1` yields `∞` (`1/0`) for even `k`
and `-1` (`1/(-1)`) for odd `k`. -/
theorem projSub_projSignPow_cfEval_neg_add_one_reverse_zero_append (l a₀ : ℤ) (as : List ℤ)
    (k : ℕ) :
    projSub
        (projSignPow (cfEval (-l + 1) ((a₀ :: as).reverse.map (- ·) ++ 0 :: a₀ :: as)) k)
        1 =
      if Even k then ∞ else ((-1 : ℚ) : OnePoint ℚ) := by
  rw [cfEval_neg_add_one_reverse_zero_append, cfEval_singleton_zero]
  rcases Nat.even_or_odd k with hk | hk
  · rw [projSignPow_of_even hk, projSub_infty, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
  · have hnot : ¬Even k := Nat.not_even_iff_odd.mpr hk
    rw [projSignPow_of_odd hk, projInv_infty, projSub_coe, zero_sub,
      ite_eq_right_iff.mpr fun h ↦ absurd h hnot]

end Papers.arxiv_2410_13014
