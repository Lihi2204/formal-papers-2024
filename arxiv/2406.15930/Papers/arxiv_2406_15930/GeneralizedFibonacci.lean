module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco López, "Irrationality of the
   Deformed Euler Numbers ${\rm e}_{s,t,u}$", arXiv:2406.15930,
   https://arxiv.org/abs/2406.15930. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.LucasLehmer

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Generalized `(s, t)`-Fibonacci Numbers, Characteristic Roots, and Sign Symmetry

This module formalizes the definition, classical specializations, characteristic roots, Binet
formula, scaling and alternating identities, `q`-integer deformation, parabolic and elliptic closed
forms, and absolute-value identity for generalized `(s, t)`-Fibonacci numbers `{n}_{s,t}` from
Section 2.1 (and the sequence scaling identity in Section 4) of Ronald Orozco López,
*Irrationality of the Deformed Euler Numbers $\mathrm{e}_{s,t,u}$* (`arXiv:2406.15930`), under
standard Lean axioms.

The generalized `(s, t)`-Fibonacci sequence is built directly on the canonical Horadam carrier
`LinearRecurrence.horadam 0 1 s t`, reusing `LinearRecurrence.horadamRootPlus`,
`LinearRecurrence.horadamRootMinus`, `QAnalogue.qInt`, `Nat.fib`, `Nat.pell`, `Nat.jacobsthal`,
and `mersenne`.

## Main declarations

* `genFib`, `genFib_one_one_eq_fib`, `genFib_two_one_eq_pell`, `genFib_one_two_eq_jacobsthal`,
  `genFib_three_neg_two_eq_mersenne`: generalized `(s, t)`-Fibonacci numbers over any semiring with
  bridges to canonical Fibonacci, Pell, Jacobsthal, and Mersenne sequences.
* `phiST`, `phiPrimeST`, `qRatio`, `genFib_eq_binet`, `genFib_scale_succ`, `genFib_scale_zpow`,
  `genFib_neg_left_succ`, `genFib_eq_qInt_succ`, `genFib_parabolic_succ`,
  `genFib_complex_parabolic_succ`, `genFib_elliptic_succ`, `genFib_elliptic_eq_sin`:
  characteristic roots, Binet formula, scaling, alternating, `q`-integer, parabolic, and elliptic
  identities.
* `abs_genFib_eq`, `not_abs_genFib_eq_of_disc_neg_witness`,
  `counterexample_elliptic_exponent_one_neg_two`: sharp identity `|{n}_{s,t}| = {n}_{|s|,t}` under
  `0 ≤ s ^ 2 + 4 * t`, sharpness outside `Δ ≥ 0`, and elliptic geometric-base counterexample.

## Source correspondence

* `eqn_def_fibo` and classical specializations (Section 2.1): `genFib`, `genFib_add_two`,
  `genFib_eq_lucasU`, `genFib_one_one_eq_fib`, `genFib_two_one_eq_pell`, `pell_initial_values`,
  `genFib_one_two_eq_jacobsthal`, `jacobsthal_initial_values`,
  `genFib_three_neg_two_eq_mersenne`, `mersenne_initial_values`.
* Binet, scaling, alternating, `q`-deformation, parabolic (`eqn_fibo_dege`), and elliptic formulas
  (Section 2.1 and Section 4): `phiST`, `phiPrimeST`, `qRatio`, `genFib_eq_binet`,
  `genFib_scale_succ`, `genFib_scale_zpow`, `genFib_neg_left_succ`, `genFib_eq_qInt_succ`,
  `genFib_parabolic_succ`, `genFib_complex_parabolic_succ`, `genFib_elliptic_succ`,
  `genFib_elliptic_eq_sin`, `horadamEllipticAngle_eq_arctan`,
  `genFib_elliptic_ne_zero_of_angle_ne_mul_pi_div`, `not_monotone_genFib_one_neg_two`.
* `lem_abs_nst` (Section 2.1): `abs_genFib_eq`, `not_abs_genFib_eq_of_disc_neg_witness`.

## Formalization Notes

* In the elliptic display `{n}_{√a, -b/4}` in Section 2.1, the geometric factor has base
  `√(b / 4) = √(-t)` rather than `b / 4 = -t` (`counterexample_elliptic_exponent_one_neg_two`,
  `genFib_elliptic_eq_sin`).
-/

@[expose] public section

namespace Papers.arxiv_2406_15930

/-! ### Generalized `(s, t)`-Fibonacci numbers over semirings and commutative rings -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The generalized `(s, t)`-Fibonacci sequence `{n}_{s,t}` over a semiring `R`, defined as the
Horadam sequence `LinearRecurrence.horadam 0 1 s t` with initial values `{0}_{s,t} = 0`,
`{1}_{s,t} = 1`, and `{n + 2}_{s,t} = s * {n + 1}_{s,t} + t * {n}_{s,t}`. -/
def genFib (s t : R) (n : ℕ) : R := LinearRecurrence.horadam 0 1 s t n

/-- Definitional identification of `genFib` with `LinearRecurrence.horadam 0 1`. -/
theorem genFib_def (s t : R) (n : ℕ) : genFib s t n = LinearRecurrence.horadam 0 1 s t n := rfl

@[simp, grind =] theorem genFib_zero (s t : R) : genFib s t 0 = 0 := rfl
@[simp, grind =] theorem genFib_one (s t : R) : genFib s t 1 = 1 := rfl

@[simp, grind =]
theorem genFib_add_two (s t : R) (n : ℕ) :
    genFib s t (n + 2) = s * genFib s t (n + 1) + t * genFib s t n := rfl

/-- Evaluation `{2}_{s,t} = s` over any semiring `R`. -/
theorem genFib_two (s t : R) : genFib s t 2 = s := by simp

/-- Evaluation `{3}_{s,t} = s * s + t` over any semiring `R`. -/
theorem genFib_three (s t : R) : genFib s t 3 = s * s + t := by
  change genFib s t (1 + 2) = s * s + t; rw [genFib_add_two, genFib_two, genFib_one, mul_one]

/-- Evaluation `{4}_{s,t} = s * (s * s + t) + t * s` over any semiring `R`. -/
theorem genFib_four (s t : R) : genFib s t 4 = s * (s * s + t) + t * s := by
  change genFib s t (2 + 2) = s * (s * s + t) + t * s; rw [genFib_add_two, genFib_three, genFib_two]

/-- Semiring homomorphisms commute with `genFib`. -/
theorem map_genFib {S : Type*} [Semiring S] (f : R →+* S) (s t : R) (n : ℕ) :
    f (genFib s t n) = genFib (f s) (f t) n := by
  simpa [genFib_def] using LinearRecurrence.horadam_map f 0 1 s t n

@[norm_cast]
theorem natCast_genFib (s t n : ℕ) : ((genFib s t n : ℕ) : R) = genFib (s : R) (t : R) n :=
  map_genFib (Nat.castRingHom R) s t n

/-- At `(s, t) = (1, 1)`, `{n}_{1,1}` coincides with `Nat.fib n` cast into `R`. -/
theorem genFib_one_one_eq_fib (n : ℕ) : genFib (1 : R) 1 n = (Nat.fib n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [genFib_add_two, Nat.fib_add_two, ih0, ih1, one_mul, one_mul, Nat.cast_add, add_comm]

/-- At `(s, t) = (2, 1)`, `{n}_{2,1}` coincides with the canonical Pell number `Nat.pell n` cast
into `R`. -/
theorem genFib_two_one_eq_pell (n : ℕ) : genFib (2 : R) 1 n = (Nat.pell n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [genFib_add_two, Nat.pell_add_two, ih0, ih1, one_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]

/-- At `(s, t) = (1, 2)`, `{n}_{1,2}` coincides with the canonical Jacobsthal number
`Nat.jacobsthal n` cast into `R`. -/
theorem genFib_one_two_eq_jacobsthal (n : ℕ) : genFib (1 : R) 2 n = (Nat.jacobsthal n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [genFib_add_two, Nat.jacobsthal_add_two, ih0, ih1, one_mul, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]

end Semiring

section RingCast

@[norm_cast]
theorem intCast_genFib {R : Type*} [Ring R] (s t : ℤ) (n : ℕ) :
    ((genFib s t n : ℤ) : R) = genFib (s : R) (t : R) n := map_genFib (Int.castRingHom R) s t n

theorem intCast_genFib_abs (s t : ℤ) (n : ℕ) :
    ((genFib |s| t n : ℤ) : ℝ) = genFib |(s : ℝ)| (t : ℝ) n := by rw [intCast_genFib, Int.cast_abs]

@[norm_cast]
theorem ratCast_genFib_real (s t : ℚ) (n : ℕ) :
    ((genFib s t n : ℚ) : ℝ) = genFib (s : ℝ) (t : ℝ) n := map_genFib (Rat.castHom ℝ) s t n

@[norm_cast]
theorem realCast_genFib_complex (s t : ℝ) (n : ℕ) :
    ((genFib s t n : ℝ) : ℂ) = genFib (s : ℂ) (t : ℂ) n := map_genFib Complex.ofRealHom s t n

end RingCast

section CommRing

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, `{n}_{s,t}` coincides with `LinearRecurrence.lucasU s (-t) n`. -/
theorem genFib_eq_lucasU (s t : R) (n : ℕ) : genFib s t n = LinearRecurrence.lucasU s (-t) n :=
  LinearRecurrence.horadam_zero_one_eq_lucasU s t n

/-- Evaluation `{3}_{s,t} = s ^ 2 + t` over any commutative ring `R`. -/
theorem genFib_three_sq (s t : R) : genFib s t 3 = s ^ 2 + t := by rw [genFib_three, sq]

/-- Addition identity for `genFib` over any commutative ring `R`. -/
theorem genFib_add_one (s t : R) (m n : ℕ) :
    genFib s t (m + n + 1) =
      genFib s t (m + 1) * genFib s t (n + 1) + t * genFib s t m * genFib s t n := by
  simp only [genFib_eq_lucasU]
  rw [LinearRecurrence.lucasU_add_one s (-t) m n]; ring

/-- Over any commutative ring `R`, `{n}_{2,-1} = n`. -/
@[simp] theorem genFib_two_neg_one (n : ℕ) : genFib (2 : R) (-1) n = (n : R) :=
  LinearRecurrence.horadam_parabolic_zero_one_one n

/-- **Scaling (`a`-deformation) identity for `genFib` over a commutative ring.** For all
`a, s, t : R` and `n : ℕ`, `{n + 1}_{a * s, a ^ 2 * t} = a ^ n * {n + 1}_{s, t}`. -/
theorem genFib_scale_succ (a s t : R) (n : ℕ) :
    genFib (a * s) (a ^ 2 * t) (n + 1) = a ^ n * genFib s t (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [genFib_add_two (a * s) (a ^ 2 * t) (n + 1), genFib_add_two s t (n + 1), ih1, ih0]; ring

/-- **Alternating generalized Fibonacci identity over a commutative ring.** For all `s, t : R` and
`n : ℕ`, `{n + 1}_{-s, t} = (-1) ^ n * {n + 1}_{s, t}`. -/
theorem genFib_neg_left_succ (s t : R) (n : ℕ) :
    genFib (-s) t (n + 1) = (-1 : R) ^ n * genFib s t (n + 1) := by
  simpa using genFib_scale_succ (-1 : R) s t n

end CommRing

/-! ### Classical hyperbolic specializations: Pell, Jacobsthal, and Mersenne numbers -/

/-- Initial values `(0, 1, 2, 5, 12, 29, 70, 169, 408)` of the Pell sequence `Nat.pell`. -/
theorem pell_initial_values :
    Nat.pell 0 = 0 ∧ Nat.pell 1 = 1 ∧ Nat.pell 2 = 2 ∧ Nat.pell 3 = 5 ∧ Nat.pell 4 = 12 ∧
      Nat.pell 5 = 29 ∧ Nat.pell 6 = 70 ∧ Nat.pell 7 = 169 ∧ Nat.pell 8 = 408 := by decide

/-- Closed form `J_n = (2 ^ n - (-1) ^ n) / 3` for the Jacobsthal numbers in `ℚ`. -/
theorem jacobsthal_rat_eq (n : ℕ) :
    (Nat.jacobsthal n : ℚ) = ((2 : ℚ) ^ n - (-1 : ℚ) ^ n) / 3 := by
  rw [eq_div_iff (by norm_num : (3 : ℚ) ≠ 0), mul_comm]
  exact Nat.three_mul_cast_jacobsthal_eq ℚ n

/-- Initial values `(0, 1, 1, 3, 5, 11, 21, 43, 85, 171)` of the Jacobsthal sequence. -/
theorem jacobsthal_initial_values :
    Nat.jacobsthal 0 = 0 ∧ Nat.jacobsthal 1 = 1 ∧ Nat.jacobsthal 2 = 1 ∧ Nat.jacobsthal 3 = 3 ∧
      Nat.jacobsthal 4 = 5 ∧ Nat.jacobsthal 5 = 11 ∧ Nat.jacobsthal 6 = 21 ∧
      Nat.jacobsthal 7 = 43 ∧ Nat.jacobsthal 8 = 85 ∧ Nat.jacobsthal 9 = 171 := by decide

/-- Over any commutative ring `R`, `{n}_{3, -2} = 2 ^ n - 1`. -/
theorem genFib_three_neg_two {R : Type*} [CommRing R] (n : ℕ) :
    genFib (3 : R) (-2) n = (2 : R) ^ n - 1 := by
  have h := LinearRecurrence.sub_mul_horadam_eq (0 : R) 1 2 1 n
  rw [show (2 : R) - 1 = 1 by ring, show (2 : R) + 1 = 3 by ring,
    show -((2 : R) * 1) = -2 by ring, one_mul] at h
  simpa [genFib_def] using h

/-- Over any commutative ring `R`, `{n}_{3, -2}` equals the canonical Mersenne number `mersenne n`
cast into `R`. -/
theorem genFib_three_neg_two_eq_mersenne {R : Type*} [CommRing R] (n : ℕ) :
    genFib (3 : R) (-2) n = (mersenne n : R) := by
  rw [genFib_three_neg_two, mersenne, Nat.cast_sub Nat.one_le_two_pow]; simp

/-- Initial values `(0, 1, 3, 7, 15, 31, 63, 127, 255)` of the Mersenne sequence `mersenne`. -/
theorem mersenne_initial_values :
    mersenne 0 = 0 ∧ mersenne 1 = 1 ∧ mersenne 2 = 3 ∧ mersenne 3 = 7 ∧ mersenne 4 = 15 ∧
      mersenne 5 = 31 ∧ mersenne 6 = 63 ∧ mersenne 7 = 127 ∧ mersenne 8 = 255 := by decide

/-! ### Field-valued `zpow` scaling and alternating identities -/

section Field

variable {K : Type*} [Field K]

/-- **Unconditional `zpow` scaling identity for `genFib` over a field.** For all `a, s, t : K` and
all `n : ℕ` (including `n = 0` and `a = 0`),
`{n}_{a * s, a ^ 2 * t} = a ^ ((n : ℤ) - 1) * {n}_{s,t}`. -/
theorem genFib_scale_zpow (a s t : K) (n : ℕ) :
    genFib (a * s) (a ^ 2 * t) n = a ^ ((n : ℤ) - 1) * genFib s t n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast, genFib_scale_succ]

/-- **Alternating generalized Fibonacci identity in `zpow` form over a field.** For all `s, t : K`
and all `n : ℕ`, `{n}_{-s, t} = (-1) ^ ((n : ℤ) - 1) * {n}_{s, t}`. -/
theorem genFib_neg_left_zpow (s t : K) (n : ℕ) :
    genFib (-s) t n = (-1 : K) ^ ((n : ℤ) - 1) * genFib s t n := by
  simpa using genFib_scale_zpow (-1 : K) s t n

private lemma genFib_add_neg_mul_eq_qInt {φ : K} (hφ : φ ≠ 0) (ψ : K) (n : ℕ) :
    genFib (φ + ψ) (-(φ * ψ)) (n + 1) = φ ^ n * QAnalogue.qInt (ψ / φ) (n + 1) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    rw [genFib_two, pow_one, QAnalogue.qInt_succ, QAnalogue.qInt_one_right, pow_one]
    field_simp [hφ]
  | more n ih0 ih1 =>
    rw [genFib_add_two (φ + ψ) (-(φ * ψ)) (n + 1), ih1, ih0,
      QAnalogue.qInt_succ _ (n + 2), QAnalogue.qInt_succ _ (n + 1), div_pow, div_pow]
    field_simp [hφ]; ring

end Field

/-! ### Characteristic roots, Binet formula, `q`-deformation, parabolic, and elliptic regimes -/

section RealRootsAndRegimes

/-- The larger real characteristic root `φ_{s,t} = (s + √(s ^ 2 + 4 * t)) / 2`, reusing
`LinearRecurrence.horadamRootPlus`. -/
noncomputable def phiST (s t : ℝ) : ℝ := LinearRecurrence.horadamRootPlus s t

/-- The conjugate real characteristic root `φ'_{s,t} = (s - √(s ^ 2 + 4 * t)) / 2`, reusing
`LinearRecurrence.horadamRootMinus`. -/
noncomputable def phiPrimeST (s t : ℝ) : ℝ := LinearRecurrence.horadamRootMinus s t

/-- The characteristic root ratio `q = φ'_{s,t} / φ_{s,t}` associated with `(s, t)`. -/
noncomputable def qRatio (s t : ℝ) : ℝ := phiPrimeST s t / phiST s t

/-- Definitional formula for `phiST` in terms of `s` and `t`. -/
theorem phiST_def (s t : ℝ) : phiST s t = (s + Real.sqrt (s ^ 2 + 4 * t)) / 2 := rfl

/-- Definitional formula for `phiPrimeST` in terms of `s` and `t`. -/
theorem phiPrimeST_def (s t : ℝ) : phiPrimeST s t = (s - Real.sqrt (s ^ 2 + 4 * t)) / 2 := rfl

/-- Definitional formula for `qRatio`. -/
theorem qRatio_def (s t : ℝ) : qRatio s t = phiPrimeST s t / phiST s t := rfl

/-- Vieta sum `φ_{s,t} + φ'_{s,t} = s`. -/
theorem phiST_add_phiPrimeST (s t : ℝ) : phiST s t + phiPrimeST s t = s :=
  LinearRecurrence.horadamRootPlus_add_horadamRootMinus s t

/-- Conjugate relation `φ'_{s,t} = s - φ_{s,t}`. -/
theorem phiPrimeST_eq_sub (s t : ℝ) : phiPrimeST s t = s - phiST s t := by
  linarith [phiST_add_phiPrimeST s t]

/-- Root difference `φ_{s,t} - φ'_{s,t} = √(s ^ 2 + 4 * t)`. -/
theorem phiST_sub_phiPrimeST (s t : ℝ) : phiST s t - phiPrimeST s t = Real.sqrt (s ^ 2 + 4 * t) :=
  LinearRecurrence.horadamRootPlus_sub_horadamRootMinus s t

/-- Vieta product `φ_{s,t} * φ'_{s,t} = -t` when `0 ≤ s ^ 2 + 4 * t`. -/
theorem phiST_mul_phiPrimeST {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) :
    phiST s t * phiPrimeST s t = -t :=
  LinearRecurrence.horadamRootPlus_mul_horadamRootMinus hΔ

/-- Conjugate quotient `φ'_{s,t} = -t / φ_{s,t}` when `0 ≤ s ^ 2 + 4 * t` and `φ_{s,t} ≠ 0`. -/
theorem phiPrimeST_eq_neg_div {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (hφ : phiST s t ≠ 0) :
    phiPrimeST s t = -t / phiST s t := by
  rw [eq_div_iff hφ, mul_comm, phiST_mul_phiPrimeST hΔ]

/-- Quadratic equation `φ_{s,t} ^ 2 - s * φ_{s,t} - t = 0` when `0 ≤ s ^ 2 + 4 * t`. -/
theorem phiST_sq_sub {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) :
    phiST s t ^ 2 - s * phiST s t - t = 0 := by
  linear_combination (phiST s t) * (phiST_add_phiPrimeST s t) - phiST_mul_phiPrimeST hΔ

/-- Quadratic equation `φ'_{s,t} ^ 2 - s * φ'_{s,t} - t = 0` when `0 ≤ s ^ 2 + 4 * t`. -/
theorem phiPrimeST_sq_sub {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) :
    phiPrimeST s t ^ 2 - s * phiPrimeST s t - t = 0 := by
  linear_combination (phiPrimeST s t) * (phiST_add_phiPrimeST s t) - phiST_mul_phiPrimeST hΔ

/-- Negating `s` swaps and negates the characteristic roots: `φ_{-s, t} = -φ'_{s, t}`. -/
theorem phiST_neg_left (s t : ℝ) : phiST (-s) t = -phiPrimeST s t := by
  rw [phiST_def, phiPrimeST_def, neg_sq]; ring

/-- Negating `s` swaps and negates the characteristic roots: `φ'_{-s, t} = -φ_{s, t}`. -/
theorem phiPrimeST_neg_left (s t : ℝ) : phiPrimeST (-s) t = -phiST s t := by
  rw [phiST_def, phiPrimeST_def, neg_sq]; ring

/-- Positive scaling of characteristic roots: for `0 ≤ a`, `φ_{a * s, a ^ 2 * t} = a * φ_{s, t}`. -/
theorem phiST_scale_of_nonneg {a : ℝ} (ha : 0 ≤ a) (s t : ℝ) :
    phiST (a * s) (a ^ 2 * t) = a * phiST s t := by
  rw [phiST_def, phiST_def, show (a * s) ^ 2 + 4 * (a ^ 2 * t) = a ^ 2 * (s ^ 2 + 4 * t) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]; ring

/-- Positive scaling of conjugate roots: for `0 ≤ a`, `φ'_{a * s, a ^ 2 * t} = a * φ'_{s, t}`. -/
theorem phiPrimeST_scale_of_nonneg {a : ℝ} (ha : 0 ≤ a) (s t : ℝ) :
    phiPrimeST (a * s) (a ^ 2 * t) = a * phiPrimeST s t := by
  rw [phiPrimeST_def, phiPrimeST_def,
    show (a * s) ^ 2 + 4 * (a ^ 2 * t) = a ^ 2 * (s ^ 2 + 4 * t) by ring,
    Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha]; ring

/-- Negative scaling: for `a ≤ 0`, `φ_{a * s, a ^ 2 * t} = a * φ'_{s, t}`. -/
theorem phiST_scale_of_nonpos {a : ℝ} (ha : a ≤ 0) (s t : ℝ) :
    phiST (a * s) (a ^ 2 * t) = a * phiPrimeST s t := by
  have h := phiST_scale_of_nonneg (neg_nonneg.mpr ha) (-s) t
  rw [show -a * -s = a * s by ring, show (-a) ^ 2 * t = a ^ 2 * t by ring, phiST_neg_left] at h
  linarith

/-- Negative scaling of conjugate roots: for `a ≤ 0`, `φ'_{a * s, a ^ 2 * t} = a * φ_{s, t}`. -/
theorem phiPrimeST_scale_of_nonpos {a : ℝ} (ha : a ≤ 0) (s t : ℝ) :
    phiPrimeST (a * s) (a ^ 2 * t) = a * phiST s t := by
  have h := phiPrimeST_scale_of_nonneg (neg_nonneg.mpr ha) (-s) t
  rw [show -a * -s = a * s by ring, show (-a) ^ 2 * t = a ^ 2 * t by ring,
    phiPrimeST_neg_left] at h
  linarith

/-- Distinctness `φ_{s,t} ≠ φ'_{s,t}` in the hyperbolic regime `0 < s ^ 2 + 4 * t`. -/
theorem phiST_ne_phiPrimeST {s t : ℝ} (hΔ : 0 < s ^ 2 + 4 * t) : phiST s t ≠ phiPrimeST s t :=
  LinearRecurrence.horadamRootPlus_ne_horadamRootMinus hΔ

/-- Strict inequality `φ'_{s,t} < φ_{s,t}` in the hyperbolic regime `0 < s ^ 2 + 4 * t`. -/
theorem phiPrimeST_lt_phiST {s t : ℝ} (hΔ : 0 < s ^ 2 + 4 * t) : phiPrimeST s t < phiST s t := by
  linarith [phiST_sub_phiPrimeST s t, Real.sqrt_pos.mpr hΔ]

/-- Positivity `0 < φ_{s,t}` whenever `0 < s`. -/
theorem phiST_pos_of_pos {s t : ℝ} (hs : 0 < s) : 0 < phiST s t := by
  rw [phiST_def]; linarith [Real.sqrt_nonneg (s ^ 2 + 4 * t)]

/-- Nonvanishing `φ_{s,t} ≠ 0` whenever `t ≠ 0` and `0 ≤ s ^ 2 + 4 * t`. -/
theorem phiST_ne_zero_of_ne_zero {s t : ℝ} (ht : t ≠ 0) (hΔ : 0 ≤ s ^ 2 + 4 * t) :
    phiST s t ≠ 0 := fun h0 ↦ by
  have hmul := phiST_mul_phiPrimeST hΔ
  rw [h0, zero_mul] at hmul
  exact ht (neg_eq_zero.mp hmul.symm)

/-- **Binet's `(s, t)`-identity.** Whenever `0 < s ^ 2 + 4 * t`,
`{n}_{s,t} = (φ_{s,t} ^ n - φ'_{s,t} ^ n) / (φ_{s,t} - φ'_{s,t})`. -/
theorem genFib_eq_binet {s t : ℝ} (hΔ : 0 < s ^ 2 + 4 * t) (n : ℕ) :
    genFib s t n = (phiST s t ^ n - phiPrimeST s t ^ n) / (phiST s t - phiPrimeST s t) :=
  LinearRecurrence.horadam_real_hyperbolic_zero_one hΔ n

/-- **`φ_{s,t}`-deformation `q`-integer identity (shifted form).** Whenever `0 ≤ s ^ 2 + 4 * t` and
`φ_{s,t} ≠ 0`, `{n + 1}_{s,t} = φ_{s,t} ^ n * [n + 1]_q` with `q = φ'_{s,t} / φ_{s,t}`. -/
theorem genFib_eq_qInt_succ {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (hφ : phiST s t ≠ 0) (n : ℕ) :
    genFib s t (n + 1) = phiST s t ^ n * QAnalogue.qInt (qRatio s t) (n + 1) := by
  have h := genFib_add_neg_mul_eq_qInt hφ (phiPrimeST s t) n
  rwa [phiST_add_phiPrimeST s t, show -(phiST s t * phiPrimeST s t) = t by
    linarith [phiST_mul_phiPrimeST hΔ], ← qRatio_def] at h

/-- **`φ_{s,t}`-deformation `q`-integer identity (`zpow` form for all `n : ℕ`).** Whenever
`0 ≤ s ^ 2 + 4 * t` and `φ_{s,t} ≠ 0`, `{n}_{s,t} = φ_{s,t} ^ (n - 1) * [n]_q`. -/
theorem genFib_eq_qInt_zpow {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (hφ : phiST s t ≠ 0) (n : ℕ) :
    genFib s t n = phiST s t ^ ((n : ℤ) - 1) * QAnalogue.qInt (qRatio s t) n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [show ((m + 1 : ℕ) : ℤ) - 1 = (m : ℤ) by omega, zpow_natCast, genFib_eq_qInt_succ hΔ hφ m]

/-- **Real parabolic degenerate formula.** When `s ^ 2 + 4 * t = 0`,
`{n + 1}_{s,t} = (n + 1) * (s / 2) ^ n`. -/
theorem genFib_parabolic_succ {s t : ℝ} (hΔ : s ^ 2 + 4 * t = 0) (n : ℕ) :
    genFib s t (n + 1) = (n + 1 : ℝ) * (s / 2) ^ n :=
  LinearRecurrence.horadam_real_parabolic_zero_one_succ hΔ n

/-- **Real parabolic `(±2 * √(-t), t)` formula.** For `t ≤ 0`,
`{n + 1}_{±2 * √(-t), t} = (n + 1) * (±√(-t)) ^ n`. -/
theorem genFib_parabolic_sqrt_succ {t : ℝ} (ht : t ≤ 0) (n : ℕ) :
    genFib (2 * Real.sqrt (-t)) t (n + 1) = (n + 1 : ℝ) * Real.sqrt (-t) ^ n ∧
      genFib (-2 * Real.sqrt (-t)) t (n + 1) = (n + 1 : ℝ) * (-Real.sqrt (-t)) ^ n := by
  have hsq : Real.sqrt (-t) ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht)
  exact ⟨by rw [genFib_parabolic_succ (by nlinarith) n]; ring,
    by rw [genFib_parabolic_succ (by nlinarith) n]; ring⟩

/-- Auxiliary complex-parabolic parameter identities for `(±2 * I * ρ, ρ ^ 2)`. -/
theorem complex_parabolic_params (ρ : ℂ) :
    2 * (Complex.I * ρ) = 2 * Complex.I * ρ ∧
      2 * (-Complex.I * ρ) = -2 * Complex.I * ρ ∧
      -((Complex.I * ρ) ^ 2) = ρ ^ 2 ∧
      -((-Complex.I * ρ) ^ 2) = ρ ^ 2 :=
  ⟨by ring, by ring, by rw [mul_pow, Complex.I_sq]; ring,
    by rw [mul_pow, neg_sq, Complex.I_sq]; ring⟩

/-- **Complex parabolic `(±2 * i * ρ, ρ ^ 2)` formula.** Over `ℂ`, for any `ρ : ℂ`,
`{n + 1}_{±2 * I * ρ, ρ ^ 2} = (n + 1) * (±I * ρ) ^ n`. For real `t < 0` with `√t = I * √(-t)`,
setting `ρ = √t` yields `±2 * I * √t = ∓2 * √(-t)` and `ρ ^ 2 = t`. -/
theorem genFib_complex_parabolic_succ (ρ : ℂ) (n : ℕ) :
    genFib (2 * Complex.I * ρ) (ρ ^ 2) (n + 1) = (n + 1 : ℂ) * (Complex.I * ρ) ^ n ∧
      genFib (-2 * Complex.I * ρ) (ρ ^ 2) (n + 1) = (n + 1 : ℂ) * (-Complex.I * ρ) ^ n := by
  rcases complex_parabolic_params ρ with ⟨hs1, hs2, ht1, ht2⟩
  have h1 := LinearRecurrence.horadam_parabolic_zero_one_succ (Complex.I * ρ) n
  have h2 := LinearRecurrence.horadam_parabolic_zero_one_succ (-Complex.I * ρ) n
  rw [hs1, ht1] at h1; rw [hs2, ht2] at h2; exact ⟨h1, h2⟩

/-- Parabolic specialization at `t = -1`: `{n + 1}_{-2, -1} = (n + 1) * (-1) ^ n`. -/
theorem genFib_neg_two_neg_one_succ {R : Type*} [CommRing R] (n : ℕ) :
    genFib (-2 : R) (-1) (n + 1) = (n + 1 : R) * (-1 : R) ^ n := by
  have h := LinearRecurrence.horadam_parabolic_zero_one_succ (-1 : R) n
  rwa [show (2 : R) * (-1) = -2 by ring, show -((-1 : R) ^ 2) = -1 by ring] at h

/-- **Elliptic trigonometric formula (`Δ < 0`, shifted form).** Whenever `s ^ 2 + 4 * t < 0`,
`{n + 1}_{s,t} = (√(-t)) ^ n * (sin ((n + 1) * θ) / sin θ)`. -/
theorem genFib_elliptic_succ {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) (n : ℕ) :
    genFib s t (n + 1) =
      LinearRecurrence.horadamEllipticModulus t ^ n *
        (Real.sin ((n + 1 : ℕ) * LinearRecurrence.horadamEllipticAngle s t) /
          Real.sin (LinearRecurrence.horadamEllipticAngle s t)) :=
  LinearRecurrence.horadam_real_elliptic_zero_one_succ hΔ n

private lemma sin_horadamEllipticAngle_eq {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) :
    Real.sin (LinearRecurrence.horadamEllipticAngle s t) =
      Real.sqrt (-4 * t - s ^ 2) / (2 * LinearRecurrence.horadamEllipticModulus t) := by
  have ht : t < 0 := by nlinarith [sq_nonneg s]
  have hr := LinearRecurrence.horadamEllipticModulus_pos ht
  have h2r : 0 < 2 * LinearRecurrence.horadamEllipticModulus t := by positivity
  have hr2 := LinearRecurrence.horadamEllipticModulus_sq ht.le
  rw [LinearRecurrence.horadamEllipticAngle_def, ← LinearRecurrence.horadamEllipticModulus_def,
    Real.sin_arccos,
    show 1 - (s / (2 * LinearRecurrence.horadamEllipticModulus t)) ^ 2 =
      (-4 * t - s ^ 2) / (2 * LinearRecurrence.horadamEllipticModulus t) ^ 2 by
      field_simp [h2r.ne']; nlinarith,
    Real.sqrt_div (by linarith), Real.sqrt_sq h2r.le]

/-- **Elliptic sine formula for all `n : ℕ` (`Δ < 0`).** With `a = s ^ 2` and `b = -4 * t`,
`{n}_{s,t} = (2 / √(b - a)) * (√(b / 4)) ^ n * sin (n * θ)` for every `n : ℕ`. -/
theorem genFib_elliptic_eq_sin {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0) (n : ℕ) :
    genFib s t n =
      2 / Real.sqrt (-4 * t - s ^ 2) * LinearRecurrence.horadamEllipticModulus t ^ n *
        Real.sin ((n : ℝ) * LinearRecurrence.horadamEllipticAngle s t) := by
  cases n with
  | zero => simp
  | succ m =>
    have ht : t < 0 := by nlinarith [sq_nonneg s]
    have hr := LinearRecurrence.horadamEllipticModulus_pos ht
    have hdisc : 0 < Real.sqrt (-4 * t - s ^ 2) := Real.sqrt_pos.mpr (by linarith)
    rw [genFib_elliptic_succ hΔ m, sin_horadamEllipticAngle_eq hΔ, pow_succ]
    field_simp [hr.ne', hdisc.ne']; ring

/-- When `0 < s` and `s ^ 2 + 4 * t < 0`, `horadamEllipticAngle s t` equals
`Real.arctan (Real.sqrt ((-4 * t) / s ^ 2 - 1))`. -/
theorem horadamEllipticAngle_eq_arctan {s t : ℝ} (hs : 0 < s) (hΔ : s ^ 2 + 4 * t < 0) :
    LinearRecurrence.horadamEllipticAngle s t =
      Real.arctan (Real.sqrt ((-4 * t) / s ^ 2 - 1)) := by
  have ht : t < 0 := by nlinarith [sq_nonneg s]
  have hr : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hrat_pos : 0 < (-4 * t) / s ^ 2 - 1 := by
    rw [lt_sub_iff_add_lt, zero_add, lt_div_iff₀ (sq_pos_of_pos hs)]; linarith
  set x : ℝ := Real.sqrt ((-4 * t) / s ^ 2 - 1)
  have hsqrt1x2 : Real.sqrt (1 + x ^ 2) = 2 * Real.sqrt (-t) / s := by
    rw [show 1 + x ^ 2 = (-4 * t) / s ^ 2 by rw [Real.sq_sqrt hrat_pos.le]; ring,
      Real.sqrt_div (by linarith), show (-4 * t : ℝ) = 2 ^ 2 * (-t) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), Real.sqrt_sq hs.le]
  have hcos : Real.cos (Real.arctan x) = s / (2 * Real.sqrt (-t)) := by
    rw [Real.cos_arctan, hsqrt1x2]; field_simp [hs.ne', hr.ne']
  rw [LinearRecurrence.horadamEllipticAngle_def, ← hcos,
    Real.arccos_cos (Real.arctan_nonneg.mpr (Real.sqrt_nonneg _))
      (le_trans (Real.arctan_lt_pi_div_two x).le (by linarith [Real.pi_pos]))]

/-- **Elliptic non-vanishing criterion.** When `s ^ 2 + 4 * t < 0` and
`horadamEllipticAngle s t ≠ k * π / m` for all `k : ℤ` and `m ≥ 1`, `{m}_{s,t} ≠ 0` for `m ≠ 0`. -/
theorem genFib_elliptic_ne_zero_of_angle_ne_mul_pi_div {s t : ℝ} (hΔ : s ^ 2 + 4 * t < 0)
    (hθ : ∀ (k : ℤ) (m : ℕ), 1 ≤ m →
      LinearRecurrence.horadamEllipticAngle s t ≠ (k : ℝ) * Real.pi / (m : ℝ))
    {m : ℕ} (hm : m ≠ 0) : genFib s t m ≠ 0 := fun hzero ↦ by
  rcases (LinearRecurrence.exists_pos_horadam_zero_one_eq_zero_iff_exists_rat hΔ).mp
    ⟨m, Nat.pos_of_ne_zero hm, hzero⟩ with ⟨q, hq⟩
  apply hθ q.num q.den q.pos
  rw [(div_eq_iff Real.pi_ne_zero).mp hq, Rat.cast_def]; ring

/-- Counterexample witness at `(s, t) = (1, -2)` (`a = 1`, `b = 8`, `n = 1`) confirming that the
elliptic formula requires `(√(b / 4)) ^ n` rather than `(b / 4) ^ n`. -/
theorem counterexample_elliptic_exponent_one_neg_two :
    genFib (1 : ℝ) (-2) 1 ≠
      2 / Real.sqrt (8 - 1) * (8 / 4 : ℝ) ^ (1 : ℕ) *
        Real.sin ((1 : ℝ) * LinearRecurrence.horadamEllipticAngle 1 (-2)) := by
  have h1 := genFib_elliptic_eq_sin (s := 1) (t := -2) (by norm_num) 1
  rw [genFib_one, Nat.cast_one, show (-4 * (-2 : ℝ) - 1 ^ 2) = 8 - 1 by ring,
    show LinearRecurrence.horadamEllipticModulus (-2) = Real.sqrt 2 by
      simp [LinearRecurrence.horadamEllipticModulus_def], pow_one] at h1
  intro hbad
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hmul : 2 / Real.sqrt (8 - 1) * (8 / 4 : ℝ) ^ (1 : ℕ) *
        Real.sin ((1 : ℝ) * LinearRecurrence.horadamEllipticAngle 1 (-2)) =
      Real.sqrt 2 * (2 / Real.sqrt (8 - 1) * Real.sqrt 2 *
        Real.sin ((1 : ℝ) * LinearRecurrence.horadamEllipticAngle 1 (-2))) := by
    linear_combination -2 / Real.sqrt (8 - 1) *
      Real.sin ((1 : ℝ) * LinearRecurrence.horadamEllipticAngle 1 (-2)) * hsq2
  rw [hmul, ← h1, mul_one, genFib_one] at hbad
  linarith [Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (show (1 : ℝ) < 2 by norm_num)]

/-- The elliptic sequence `{n}_{1, -2}` begins `(0, 1, 1, -1, -3, -1, 5, 7, -3)`. -/
theorem genFib_one_neg_two_values :
    genFib (1 : ℤ) (-2) 0 = 0 ∧ genFib (1 : ℤ) (-2) 1 = 1 ∧ genFib (1 : ℤ) (-2) 2 = 1 ∧
      genFib (1 : ℤ) (-2) 3 = -1 ∧ genFib (1 : ℤ) (-2) 4 = -3 ∧ genFib (1 : ℤ) (-2) 5 = -1 ∧
      genFib (1 : ℤ) (-2) 6 = 5 ∧ genFib (1 : ℤ) (-2) 7 = 7 ∧ genFib (1 : ℤ) (-2) 8 = -3 := by
  decide

/-- Witness that neither `{n}_{1, -2}` nor `|{n}_{1, -2}|` is monotone (`|-3| > |-1|`). -/
theorem not_monotone_genFib_one_neg_two :
    ¬ Monotone (genFib (1 : ℝ) (-2)) ∧ ¬ Monotone (fun n ↦ |genFib (1 : ℝ) (-2) n|) := by
  refine ⟨fun hmono ↦ ?_, fun hmono ↦ ?_⟩
  · have h := hmono (show 2 ≤ 3 by norm_num)
    have h3 : genFib (1 : ℝ) (-2) 3 = -1 := by rw [genFib_three]; norm_num
    simp only [genFib_two, h3] at h; norm_num at h
  · have h := hmono (show 4 ≤ 5 by norm_num)
    dsimp only at h
    have h4 : genFib (1 : ℝ) (-2) 4 = -3 := by rw [genFib_four]; norm_num
    have h5 : genFib (1 : ℝ) (-2) 5 = -1 := by
      change genFib (1 : ℝ) (-2) (3 + 2) = -1; rw [genFib_add_two, h4, genFib_three]; norm_num
    rw [h4, h5] at h; norm_num at h

end RealRootsAndRegimes

/-! ### Positivity and absolute value identity -/

section AbsIdentity

/-- Combined nonnegativity and geometric-difference lower bound for `genFib` when `0 ≤ s`,
`t ≤ 0`, and `0 ≤ s ^ 2 + 4 * t`. -/
theorem genFib_nonneg_and_diff_ge_sqrt_pow {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) (n : ℕ) :
    0 ≤ genFib s t n ∧
      Real.sqrt (-t) ^ n ≤ genFib s t (n + 1) - Real.sqrt (-t) * genFib s t n := by
  set r : ℝ := Real.sqrt (-t)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hr2 : r ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht)
  have h2r : 2 * r ≤ s := by
    have habs := sq_le_sq.mp (show (2 * r) ^ 2 ≤ s ^ 2 by rw [mul_pow, hr2]; linarith)
    rwa [abs_of_nonneg (by positivity), abs_of_nonneg hs] at habs
  induction n with
  | zero => simp
  | succ n ih =>
    rcases ih with ⟨h0, hdiff⟩
    have h1 : 0 ≤ genFib s t (n + 1) := by linarith [pow_nonneg hr n, mul_nonneg hr h0]
    refine ⟨h1, ?_⟩
    have hstep : genFib s t (n + 2) - r * genFib s t (n + 1) =
        (s - 2 * r) * genFib s t (n + 1) + r * (genFib s t (n + 1) - r * genFib s t n) := by
      rw [genFib_add_two s t n]; nlinarith [hr2]
    have hterm2 : r ^ (n + 1) ≤ r * (genFib s t (n + 1) - r * genFib s t n) := by
      rw [pow_succ']; exact mul_le_mul_of_nonneg_left hdiff hr
    linarith [mul_nonneg (sub_nonneg.mpr h2r) h1]

/-- Lower bound `{n + 1}_{s, t} ≥ (n + 1) * (√(-t)) ^ n` when `0 ≤ s`, `t ≤ 0`, and
`0 ≤ s ^ 2 + 4 * t`. -/
theorem genFib_ge_succ_mul_sqrt_pow {s t : ℝ} (hs : 0 ≤ s) (ht : t ≤ 0)
    (hΔ : 0 ≤ s ^ 2 + 4 * t) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * Real.sqrt (-t) ^ n ≤ genFib s t (n + 1) := by
  set r : ℝ := Real.sqrt (-t)
  induction n with
  | zero => simp
  | succ n ih =>
    have hdiff := (genFib_nonneg_and_diff_ge_sqrt_pow hs ht hΔ (n + 1)).2
    have hmul := mul_le_mul_of_nonneg_left ih (Real.sqrt_nonneg (-t))
    have hsum :
        ((n + 2 : ℕ) : ℝ) * r ^ (n + 1) = r * (((n + 1 : ℕ) : ℝ) * r ^ n) + r ^ (n + 1) := by
      push_cast; ring
    linarith

/-- Strict lower bound `{n + 1}_{s, t} > (n + 1) * (√(-t)) ^ n` for `n ≥ 1` when `0 < s`, `t < 0`,
and `0 < s ^ 2 + 4 * t`. -/
theorem genFib_gt_succ_mul_sqrt_pow {s t : ℝ} (hs : 0 < s) (ht : t < 0)
    (hΔ : 0 < s ^ 2 + 4 * t) {n : ℕ} (hn : 1 ≤ n) :
    ((n + 1 : ℕ) : ℝ) * Real.sqrt (-t) ^ n < genFib s t (n + 1) := by
  set r : ℝ := Real.sqrt (-t)
  have hr : 0 < r := Real.sqrt_pos.mpr (neg_pos.mpr ht)
  have hr2 : r ^ 2 = -t := Real.sq_sqrt (neg_nonneg.mpr ht.le)
  have h2r : 2 * r < s := by
    have habs := sq_lt_sq.mp (show (2 * r) ^ 2 < s ^ 2 by rw [mul_pow, hr2]; linarith)
    rwa [abs_of_pos (by positivity), abs_of_pos hs] at habs
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  induction m with
  | zero => simpa using h2r
  | succ m ih =>
    have hdiff := (genFib_nonneg_and_diff_ge_sqrt_pow hs.le ht.le hΔ.le (m + 2)).2
    have hmul := mul_lt_mul_of_pos_left (ih (by omega)) hr
    have hsum :
        ((m + 3 : ℕ) : ℝ) * r ^ (m + 2) = r * (((m + 2 : ℕ) : ℝ) * r ^ (m + 1)) + r ^ (m + 2) := by
      push_cast; ring
    linarith

/-- Nonnegativity `{n}_{s,t} ≥ 0` whenever `0 ≤ s` and `0 ≤ s ^ 2 + 4 * t`. -/
theorem genFib_nonneg_of_disc_nonneg {s t : ℝ} (hs : 0 ≤ s) (hΔ : 0 ≤ s ^ 2 + 4 * t) (n : ℕ) :
    0 ≤ genFib s t n := by
  rcases le_or_gt t 0 with ht | ht
  · exact (genFib_nonneg_and_diff_ge_sqrt_pow hs ht hΔ n).1
  · induction n using Nat.twoStepInduction with
    | zero => simp
    | one => simp
    | more n ih0 ih1 =>
      rw [genFib_add_two s t n]; exact add_nonneg (mul_nonneg hs ih1) (mul_nonneg ht.le ih0)

/-- Strict positivity `{n}_{s,t} > 0` for `n ≥ 1` whenever `0 < s` and `0 ≤ s ^ 2 + 4 * t`. -/
theorem genFib_pos_of_disc_nonneg {s t : ℝ} (hs : 0 < s) (hΔ : 0 ≤ s ^ 2 + 4 * t) {n : ℕ}
    (hn : 1 ≤ n) : 0 < genFib s t n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (by omega : n ≠ 0)
  rcases lt_or_ge t 0 with ht | ht
  · have hr : 0 < Real.sqrt (-t) := Real.sqrt_pos.mpr (neg_pos.mpr ht)
    exact lt_of_lt_of_le (by positivity) (genFib_ge_succ_mul_sqrt_pow hs.le ht.le hΔ m)
  · induction m with
    | zero => simp
    | succ m ih =>
      rw [genFib_add_two s t m]
      exact add_pos_of_pos_of_nonneg (mul_pos hs (ih (by omega)))
        (mul_nonneg ht (genFib_nonneg_of_disc_nonneg hs.le hΔ m))

/-- **Absolute value identity for generalized `(s, t)`-Fibonacci numbers.** Whenever
`0 ≤ s ^ 2 + 4 * t`, `|{n}_{s,t}| = {n}_{|s|,t}` holds for all `s, t : ℝ` and all `n : ℕ`. -/
theorem abs_genFib_eq {s t : ℝ} (hΔ : 0 ≤ s ^ 2 + 4 * t) (n : ℕ) :
    |genFib s t n| = genFib |s| t n := by
  have hnonneg : 0 ≤ genFib |s| t n :=
    genFib_nonneg_of_disc_nonneg (abs_nonneg s) (by rwa [sq_abs]) n
  rcases le_or_gt 0 s with hs | hs
  · rw [abs_of_nonneg hs, abs_of_nonneg (genFib_nonneg_of_disc_nonneg hs hΔ n)]
  · nth_rw 1 [show s = -|s| by rw [abs_of_neg hs, neg_neg]]
    cases n with
    | zero => simp
    | succ m =>
      rw [genFib_neg_left_succ, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_nonneg hnonneg]

/-- Nonvanishing `{n}_{s,t} ≠ 0` for `n ≥ 1` whenever `s ≠ 0` and `0 ≤ s ^ 2 + 4 * t`. -/
theorem genFib_ne_zero_of_disc_nonneg {s t : ℝ} (hs : s ≠ 0) (hΔ : 0 ≤ s ^ 2 + 4 * t) {n : ℕ}
    (hn : 1 ≤ n) : genFib s t n ≠ 0 := by
  rw [← abs_pos, abs_genFib_eq hΔ n]
  exact genFib_pos_of_disc_nonneg (abs_pos.mpr hs) (by rwa [sq_abs]) hn

/-- **Sharpness witness for the `0 ≤ s ^ 2 + 4 * t` hypothesis in `abs_genFib_eq`.** At
`(s, t) = (1, -2)` (`s ^ 2 + 4 * t = -7 < 0`) and `n = 3`,
`|{3}_{1, -2}| = 1 ≠ -1 = {3}_{|1|, -2}`. -/
theorem not_abs_genFib_eq_of_disc_neg_witness :
    (1 : ℝ) ≠ 0 ∧ (-2 : ℝ) ≠ 0 ∧ |genFib (1 : ℝ) (-2) 3| ≠ genFib |(1 : ℝ)| (-2) 3 := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1), genFib_three]; norm_num

end AbsIdentity

end Papers.arxiv_2406_15930
