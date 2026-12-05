module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gamaliel Cerda-Morales, "Introduction to
   generalized Leonardo-Alwyn hybrid numbers", arXiv:2405.13074 (v1),
   https://arxiv.org/abs/2405.13074v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Quaternion.HybridNumber
public import PaperLib.Algebra.Quaternion.HybridNumberAnalysis
public import PaperLib.Algebra.LinearRecurrence.Horadam
public import PaperLib.NumberTheory.FibonacciPolynomial.Leonardo
public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Generalized Leonardo-Alwyn Sequences and Hybrid Numbers: Core Definitions

This module formalizes the foundational definitions and basic identities from Sections 1 and 2 of
Gamaliel Cerda-Morales, *Introduction to generalized Leonardo-Alwyn hybrid numbers*
(`arXiv:2405.13074v1`), built on canonical carriers from `PaperLib`:

1. **Scalar generalized Leonardo-Alwyn sequences (`leonardoAlwyn`)**: recursive definition over
   arbitrary rings, the third-order linear recurrence, functoriality under ring homomorphisms,
   reduction to `LinearRecurrence.horadam`, specializations to Leonardo (`leonardoSeq`) and
   Ernst (`ernstSeq`) sequences, and formal disproofs of the printed initial condition
   misprint in Section 1.
2. **Characteristic roots and scalar Binet formulas (`psiOne`, `psiTwo`, `phiVal`)**: Vieta
   identities, quadratic equations, and Binet formulas over arbitrary fields, `ℝ` (`Δ > 0`), and
   `ℂ` (`Δ ≠ 0`).
3. **Hybrid number basis and Leonardo-Alwyn hybrid numbers (`hybridPsi`, `hybridPsiRoot`,
   `laH`)**: coordinate API, basis-unit expansions, functoriality under
   `QuaternionAlgebra.HybridNumber.map`, Özdemir's hybrid multiplication-table and quadratic-norm
   summaries, second- and third-order hybrid recurrences, sharp initial terms `laH ... 0` and
   `laH ... 1`, and formal disproofs of the printed initial-term misprints in Section 2.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2405_13074

open QuaternionAlgebra

/-! ### 1. Scalar generalized Leonardo-Alwyn sequences -/

section ScalarSequence

variable {R : Type*} [Ring R]

/-- The generalized Leonardo-Alwyn sequence `L𝒜_n^{(r)}` over a ring `R`, defined by
`L𝒜_0^{(r)} = a`, `L𝒜_1^{(r)} = b`, and
`L𝒜_{n + 2}^{(r)} = p * L𝒜_{n + 1}^{(r)} + q * L𝒜_n^{(r)} + r`. -/
def leonardoAlwyn (a b p q r : R) : ℕ → R
  | 0 => a
  | 1 => b
  | n + 2 => p * leonardoAlwyn a b p q r (n + 1) + q * leonardoAlwyn a b p q r n + r

/-- Explicit recursive unfolding equation for `leonardoAlwyn`. -/
theorem leonardoAlwyn_def (a b p q r : R) (n : ℕ) :
    leonardoAlwyn a b p q r n = match n with
      | 0 => a
      | 1 => b
      | n + 2 => p * leonardoAlwyn a b p q r (n + 1) + q * leonardoAlwyn a b p q r n + r := by
  rcases n with _ | _ | _ <;> rfl

/-- Initial term `L𝒜_0^{(r)} = a`. -/
@[simp, grind =]
theorem leonardoAlwyn_zero (a b p q r : R) : leonardoAlwyn a b p q r 0 = a := by rfl

/-- Initial term `L𝒜_1^{(r)} = b`. -/
@[simp, grind =]
theorem leonardoAlwyn_one (a b p q r : R) : leonardoAlwyn a b p q r 1 = b := by rfl

/-- Second-order nonhomogeneous recurrence for `leonardoAlwyn`. -/
@[simp, grind =]
theorem leonardoAlwyn_add_two (a b p q r : R) (n : ℕ) :
    leonardoAlwyn a b p q r (n + 2) =
      p * leonardoAlwyn a b p q r (n + 1) + q * leonardoAlwyn a b p q r n + r := by rfl

/-- Explicit value `L𝒜_2^{(r)} = p * b + q * a + r`. -/
theorem leonardoAlwyn_two (a b p q r : R) :
    leonardoAlwyn a b p q r 2 = p * b + q * a + r := by rfl

/-- Third-order homogeneous linear recurrence satisfied by `leonardoAlwyn`. -/
theorem leonardoAlwyn_add_three (a b p q r : R) (n : ℕ) :
    leonardoAlwyn a b p q r (n + 3) =
      (1 + p) * leonardoAlwyn a b p q r (n + 2) +
        (q - p) * leonardoAlwyn a b p q r (n + 1) - q * leonardoAlwyn a b p q r n := by
  have h1 : leonardoAlwyn a b p q r (n + 3) =
      p * leonardoAlwyn a b p q r (n + 2) + q * leonardoAlwyn a b p q r (n + 1) + r :=
    leonardoAlwyn_add_two a b p q r (n + 1)
  have h2 : leonardoAlwyn a b p q r (n + 2) =
      p * leonardoAlwyn a b p q r (n + 1) + q * leonardoAlwyn a b p q r n + r :=
    leonardoAlwyn_add_two a b p q r n
  calc
    leonardoAlwyn a b p q r (n + 3)
        = p * leonardoAlwyn a b p q r (n + 2) + q * leonardoAlwyn a b p q r (n + 1) + r := h1
    _ = p * leonardoAlwyn a b p q r (n + 2) + q * leonardoAlwyn a b p q r (n + 1) +
          (leonardoAlwyn a b p q r (n + 2) - p * leonardoAlwyn a b p q r (n + 1) -
            q * leonardoAlwyn a b p q r n) := by
        rw [h2]; noncomm_ring
    _ = (1 + p) * leonardoAlwyn a b p q r (n + 2) +
          (q - p) * leonardoAlwyn a b p q r (n + 1) - q * leonardoAlwyn a b p q r n := by
        noncomm_ring

end ScalarSequence

/-- Functoriality of `leonardoAlwyn` under ring homomorphisms. -/
theorem map_leonardoAlwyn {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (a b p q r : R) (n : ℕ) :
    f (leonardoAlwyn a b p q r n) = leonardoAlwyn (f a) (f b) (f p) (f q) (f r) n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    simp only [leonardoAlwyn_add_two, map_add, map_mul, ih0, ih1]

/-- Reduction of the affine sequence `leonardoAlwyn` to a homogeneous Horadam sequence over
any commutative ring `R`. -/
theorem one_sub_mul_leonardoAlwyn_sub_eq_horadam {R : Type*} [CommRing R]
    (a b p q r : R) (n : ℕ) :
    (1 - p - q) * leonardoAlwyn a b p q r n - r =
      LinearRecurrence.horadam ((1 - p - q) * a - r) ((1 - p - q) * b - r) p q n := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more n ih0 ih1 =>
    rw [leonardoAlwyn_add_two, LinearRecurrence.horadam_add_two, ← ih1, ← ih0]
    ring

/-! ### 2. Erratum 1 disproofs and Remark 1 specializations -/

/-- Disproof of the printed initial condition `L𝒜_3 = p * b + q * a + r` on the Leonardo
specialization `a = b = p = q = r = 1`: `leonardoAlwyn 1 1 1 1 1 3 = 5 ≠ 3`. -/
theorem erratum_initial_cond_three_ne :
    leonardoAlwyn (1 : ℝ) 1 1 1 1 3 = 5 ∧
      leonardoAlwyn (1 : ℝ) 1 1 1 1 3 ≠ 1 * 1 + 1 * 1 + 1 := by
  have h2 : leonardoAlwyn (1 : ℝ) 1 1 1 1 2 = 3 := by
    rw [leonardoAlwyn_two]
    norm_num
  have h3 : leonardoAlwyn (1 : ℝ) 1 1 1 1 3 = 5 := by
    change leonardoAlwyn (1 : ℝ) 1 1 1 1 (1 + 2) = 5
    rw [leonardoAlwyn_add_two, h2, leonardoAlwyn_one]
    norm_num
  exact ⟨h3, by rw [h3]; norm_num⟩

/-- Any sequence `x : ℕ → ℝ` satisfying the third-order recurrence with `p = q = 1` and the
printed initial values `x 0 = 1`, `x 1 = 1`, `x 3 = 3` forces `x 2 = 2`, which differs from the
Leonardo number `Le_2 = 2 * F_3 - 1 = 3`. -/
theorem erratum_e1_printed_init_ne {x : ℕ → ℝ} (hx0 : x 0 = 1) (hx1 : x 1 = 1)
    (hx3 : x 3 = 3) (he1 : ∀ n, x (n + 3) = (1 + 1) * x (n + 2) + (1 - 1) * x (n + 1) - 1 * x n) :
    x 2 = 2 ∧ x 2 ≠ 2 * (Nat.fib 3 : ℝ) - 1 := by
  have h := he1 0
  simp only [zero_add] at h
  rw [hx0, hx1, hx3] at h
  have hx2 : x 2 = 2 := by linarith
  have hfib : Nat.fib 3 = 2 := by decide
  refine ⟨hx2, ?_⟩
  rw [hx2, hfib]
  norm_num

/-- The classical Leonardo sequence `Le_n`, specialized from `leonardoAlwyn` at
`a = b = p = q = r = 1`. -/
def leonardoSeq (n : ℕ) : ℝ := leonardoAlwyn 1 1 1 1 1 n

/-- Definitional unfolding of `leonardoSeq`. -/
theorem leonardoSeq_def (n : ℕ) : leonardoSeq n = leonardoAlwyn 1 1 1 1 1 n := by rfl

@[simp, grind =]
theorem leonardoSeq_zero : leonardoSeq 0 = 1 := by rfl

@[simp, grind =]
theorem leonardoSeq_one : leonardoSeq 1 = 1 := by rfl

/-- Nonhomogeneous Fibonacci-type recurrence `Le_{n + 2} = Le_{n + 1} + Le_n + 1`. -/
@[simp, grind =]
theorem leonardoSeq_add_two (n : ℕ) :
    leonardoSeq (n + 2) = leonardoSeq (n + 1) + leonardoSeq n + 1 := by
  rw [leonardoSeq_def, leonardoAlwyn_add_two, one_mul, one_mul, leonardoSeq_def, leonardoSeq_def]

/-- `leonardoSeq n` is the evaluation at `1` of the `n`-th Leonardo polynomial. -/
theorem leonardoSeq_eq_eval_leonardoPoly (n : ℕ) :
    leonardoSeq n = (Polynomial.leonardoPoly ℝ n).eval 1 := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one =>
    simp only [leonardoSeq_one, Polynomial.leonardoPoly_one, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, Polynomial.eval_one]
    norm_num
  | more n ih0 ih1 =>
    rw [leonardoSeq_add_two, Polynomial.leonardoPoly_add_two, Polynomial.eval_add,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, ih1, ih0]
    ring

/-- Closed-form expression `Le_n = 2 * F_{n + 1} - 1`. -/
theorem leonardoSeq_eq_two_mul_fib_sub_one (n : ℕ) :
    leonardoSeq n = 2 * (Nat.fib (n + 1) : ℝ) - 1 := by
  rw [leonardoSeq_eq_eval_leonardoPoly, Polynomial.eval_one_leonardoPoly]

/-- The Ernst sequence `Er_n`, specialized from `leonardoAlwyn` at `a = b = p = r = 1`,
`q = 2`. -/
def ernstSeq (n : ℕ) : ℝ := leonardoAlwyn 1 1 1 2 1 n

/-- Definitional unfolding of `ernstSeq`. -/
theorem ernstSeq_def (n : ℕ) : ernstSeq n = leonardoAlwyn 1 1 1 2 1 n := by rfl

@[simp, grind =]
theorem ernstSeq_zero : ernstSeq 0 = 1 := by rfl

@[simp, grind =]
theorem ernstSeq_one : ernstSeq 1 = 1 := by rfl

/-- Recurrence relation `Er_{n + 2} = Er_{n + 1} + 2 * Er_n + 1` for the Ernst sequence. -/
@[simp, grind =]
theorem ernstSeq_add_two (n : ℕ) :
    ernstSeq (n + 2) = ernstSeq (n + 1) + 2 * ernstSeq n + 1 := by
  rw [ernstSeq_def, leonardoAlwyn_add_two, one_mul, ernstSeq_def, ernstSeq_def]

/-- Closed-form identity `Er_n = (3 * J_{n + 1} - 1) / 2` in terms of Jacobsthal numbers. -/
theorem ernstSeq_eq_jacobsthal (n : ℕ) :
    ernstSeq n = (3 * (Nat.jacobsthal (n + 1) : ℝ) - 1) / 2 := by
  have hpow : ernstSeq n = (2 ^ (n + 1) - (-1 : ℝ) ^ (n + 1) - 1) / 2 := by
    induction n using Nat.twoStepInduction with
    | zero => norm_num
    | one => norm_num
    | more n ih0 ih1 =>
      rw [ernstSeq_add_two, ih1, ih0]
      ring
  rw [hpow, ← Nat.three_mul_cast_jacobsthal_eq ℝ (n + 1)]

/-! ### 3. Characteristic roots and scalar Binet formulas -/

/-- The larger real characteristic root `ψ₁ = (p + √(p^2 + 4 q)) / 2` of `x^2 - p x - q = 0`. -/
noncomputable def psiOne (p q : ℝ) : ℝ := LinearRecurrence.horadamRootPlus p q

/-- The smaller real characteristic root `ψ₂ = (p - √(p^2 + 4 q)) / 2` of `x^2 - p x - q = 0`. -/
noncomputable def psiTwo (p q : ℝ) : ℝ := LinearRecurrence.horadamRootMinus p q

/-- Definitional formula for `psiOne`. -/
theorem psiOne_def (p q : ℝ) : psiOne p q = LinearRecurrence.horadamRootPlus p q := by rfl

/-- Definitional formula for `psiTwo`. -/
theorem psiTwo_def (p q : ℝ) : psiTwo p q = LinearRecurrence.horadamRootMinus p q := by rfl

/-- Auxiliary Binet coefficient
`Φ(ψ) = ((1 - p - q) * a - r) * ψ + (1 - p - q) * b + (p^2 + p * q - p) * a + (p - 1) * r`. -/
def phiVal {R : Type*} [CommRing R] (a b p q r ψ : R) : R :=
  ((1 - p - q) * a - r) * ψ + (1 - p - q) * b + (p ^ 2 + p * q - p) * a + (p - 1) * r

/-- Definitional expansion of `phiVal`. -/
theorem phiVal_def {R : Type*} [CommRing R] (a b p q r ψ : R) :
    phiVal a b p q r ψ =
      ((1 - p - q) * a - r) * ψ + (1 - p - q) * b + (p ^ 2 + p * q - p) * a + (p - 1) * r := by
  rfl

/-- Functoriality of `phiVal` under ring homomorphisms. -/
theorem map_phiVal {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b p q r ψ : R) :
    f (phiVal a b p q r ψ) = phiVal (f a) (f b) (f p) (f q) (f r) (f ψ) := by
  simp only [phiVal_def, map_add, map_sub, map_mul, map_pow, map_one]

/-- Vieta sum `ψ₁ + ψ₂ = p`. -/
theorem psiOne_add_psiTwo (p q : ℝ) : psiOne p q + psiTwo p q = p :=
  LinearRecurrence.horadamRootPlus_add_horadamRootMinus p q

/-- Vieta product `ψ₁ * ψ₂ = -q` under nonnegative discriminant `p^2 + 4 q ≥ 0`. -/
theorem psiOne_mul_psiTwo {p q : ℝ} (hΔ : 0 ≤ p ^ 2 + 4 * q) : psiOne p q * psiTwo p q = -q :=
  LinearRecurrence.horadamRootPlus_mul_horadamRootMinus hΔ

/-- Root difference `ψ₁ - ψ₂ = √(p^2 + 4 q)`. -/
theorem psiOne_sub_psiTwo (p q : ℝ) : psiOne p q - psiTwo p q = Real.sqrt (p ^ 2 + 4 * q) :=
  LinearRecurrence.horadamRootPlus_sub_horadamRootMinus p q

/-- Distinctness of characteristic roots `ψ₁ ≠ ψ₂` when `p^2 + 4 q > 0`. -/
theorem psiOne_ne_psiTwo {p q : ℝ} (hΔ : 0 < p ^ 2 + 4 * q) : psiOne p q ≠ psiTwo p q :=
  LinearRecurrence.horadamRootPlus_ne_horadamRootMinus hΔ

/-- Quadratic relation `ψ₁^2 = p * ψ₁ + q` under nonnegative discriminant. -/
theorem psiOne_sq {p q : ℝ} (hΔ : 0 ≤ p ^ 2 + 4 * q) : psiOne p q ^ 2 = p * psiOne p q + q := by
  have hadd := psiOne_add_psiTwo p q
  have hmul := psiOne_mul_psiTwo hΔ
  calc
    psiOne p q ^ 2 = (psiOne p q + psiTwo p q) * psiOne p q - psiOne p q * psiTwo p q := by ring
    _ = p * psiOne p q + q := by rw [hadd, hmul]; ring

/-- Quadratic relation `ψ₂^2 = p * ψ₂ + q` under nonnegative discriminant. -/
theorem psiTwo_sq {p q : ℝ} (hΔ : 0 ≤ p ^ 2 + 4 * q) : psiTwo p q ^ 2 = p * psiTwo p q + q := by
  have hadd := psiOne_add_psiTwo p q
  have hmul := psiOne_mul_psiTwo hΔ
  calc
    psiTwo p q ^ 2 = (psiOne p q + psiTwo p q) * psiTwo p q - psiOne p q * psiTwo p q := by ring
    _ = p * psiTwo p q + q := by rw [hadd, hmul]; ring

/-- Division-free scalar Binet identity over any commutative ring `R`. -/
theorem sub_mul_one_sub_mul_leonardoAlwyn_eq {R : Type*} [CommRing R]
    (a b p q r φ ψ : R) (hadd : φ + ψ = p) (hmul : φ * ψ = -q) (n : ℕ) :
    (φ - ψ) * ((1 - p - q) * leonardoAlwyn a b p q r n - r) =
      phiVal a b p q r φ * φ ^ n - phiVal a b p q r ψ * ψ ^ n := by
  have hbridge := one_sub_mul_leonardoAlwyn_sub_eq_horadam a b p q r n
  have hbin := LinearRecurrence.sub_mul_horadam_eq
    ((1 - p - q) * a - r) ((1 - p - q) * b - r) φ ψ n
  have hq : -(φ * ψ) = q := by rw [hmul, neg_neg]
  rw [hadd, hq, ← hbridge] at hbin
  have h1 : (1 - p - q) * b - r - ((1 - p - q) * a - r) * ψ = phiVal a b p q r φ := by
    rw [phiVal_def, ← hadd]; ring
  have h2 : (1 - p - q) * b - r - ((1 - p - q) * a - r) * φ = phiVal a b p q r ψ := by
    rw [phiVal_def, ← hadd]; ring
  rwa [h1, h2] at hbin

/-- Scalar Binet formula for `leonardoAlwyn` over an arbitrary field `K`. -/
theorem scalar_binet_field {K : Type*} [Field K] (a b p q r φ ψ : K)
    (hadd : φ + ψ = p) (hmul : φ * ψ = -q) (hne : φ ≠ ψ) (hρ : 1 - p - q ≠ 0) (n : ℕ) :
    leonardoAlwyn a b p q r n =
      (1 / (1 - p - q)) *
        (r + (phiVal a b p q r φ * φ ^ n - phiVal a b p q r ψ * ψ ^ n) / (φ - ψ)) := by
  have hdiv : (1 - p - q) * leonardoAlwyn a b p q r n - r =
      (phiVal a b p q r φ * φ ^ n - phiVal a b p q r ψ * ψ ^ n) / (φ - ψ) := by
    rw [eq_div_iff (sub_ne_zero.mpr hne), mul_comm]
    exact sub_mul_one_sub_mul_leonardoAlwyn_eq a b p q r φ ψ hadd hmul n
  have hmul_eq : (1 - p - q) * leonardoAlwyn a b p q r n =
      r + (phiVal a b p q r φ * φ ^ n - phiVal a b p q r ψ * ψ ^ n) / (φ - ψ) := by
    linear_combination hdiv
  rw [one_div, ← hmul_eq, inv_mul_cancel_left₀ hρ]

/-- Real scalar Binet formula for `leonardoAlwyn` with integer `(p, q, r)` and `p^2 + 4 q > 0`. -/
theorem scalar_binet_real (a b : ℝ) (p q r : ℤ)
    (hΔ : 0 < (p : ℝ) ^ 2 + 4 * (q : ℝ)) (hρ : 1 - (p : ℝ) - (q : ℝ) ≠ 0) (n : ℕ) :
    leonardoAlwyn a b (p : ℝ) (q : ℝ) (r : ℝ) n =
      (1 / (1 - (p : ℝ) - (q : ℝ))) *
        ((r : ℝ) +
          (phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ)) *
              psiOne (p : ℝ) (q : ℝ) ^ n -
            phiVal a b (p : ℝ) (q : ℝ) (r : ℝ) (psiTwo (p : ℝ) (q : ℝ)) *
              psiTwo (p : ℝ) (q : ℝ) ^ n) /
          (psiOne (p : ℝ) (q : ℝ) - psiTwo (p : ℝ) (q : ℝ))) :=
  scalar_binet_field a b (p : ℝ) (q : ℝ) (r : ℝ) (psiOne (p : ℝ) (q : ℝ))
    (psiTwo (p : ℝ) (q : ℝ)) (psiOne_add_psiTwo _ _) (psiOne_mul_psiTwo hΔ.le)
    (psiOne_ne_psiTwo hΔ) hρ n

/-- Complex scalar Binet formula for `leonardoAlwyn` with integer `(p, q, r)` and
`p^2 + 4 q ≠ 0`, given roots `ψ₁, ψ₂ : ℂ` satisfying Vieta's relations. -/
theorem scalar_binet_complex (a b : ℝ) (p q r : ℤ) (ψ₁ ψ₂ : ℂ)
    (hadd : ψ₁ + ψ₂ = (p : ℂ)) (hmul : ψ₁ * ψ₂ = -(q : ℂ))
    (hΔ : (p : ℂ) ^ 2 + 4 * (q : ℂ) ≠ 0) (hρ : 1 - (p : ℂ) - (q : ℂ) ≠ 0) (n : ℕ) :
    ((leonardoAlwyn a b (p : ℝ) (q : ℝ) (r : ℝ) n : ℝ) : ℂ) =
      (1 / (1 - (p : ℂ) - (q : ℂ))) *
        ((r : ℂ) +
          (phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ * ψ₁ ^ n -
            phiVal (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₂ * ψ₂ ^ n) /
          (ψ₁ - ψ₂)) := by
  have hne : ψ₁ ≠ ψ₂ := by
    intro heq
    apply hΔ
    have hsq : (ψ₁ - ψ₂) ^ 2 = (p : ℂ) ^ 2 + 4 * (q : ℂ) := by
      rw [← hadd, ← neg_eq_iff_eq_neg.mpr hmul]
      ring
    rw [← hsq, heq, sub_self, zero_pow two_ne_zero]
  have hmap : ((leonardoAlwyn a b (p : ℝ) (q : ℝ) (r : ℝ) n : ℝ) : ℂ) =
      leonardoAlwyn (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) n := by
    simpa [Complex.ofReal_intCast] using
      map_leonardoAlwyn Complex.ofRealHom a b (p : ℝ) (q : ℝ) (r : ℝ) n
  rw [hmap]
  exact scalar_binet_field (a : ℂ) (b : ℂ) (p : ℂ) (q : ℂ) (r : ℂ) ψ₁ ψ₂ hadd hmul hne hρ n

/-! ### 4. Hybrid algebra summary and Leonardo-Alwyn hybrid numbers -/

section HybridDefinitions

variable {R : Type*} [CommRing R]

/-- The all-ones hybrid number `Ψ = 1 + i + ε + h` in `HybridNumber R`. -/
def hybridPsi : HybridNumber R := ⟨1, 1, 1, 1⟩

/-- Definitional representation of `hybridPsi`. -/
theorem hybridPsi_def : (hybridPsi : HybridNumber R) = ⟨1, 1, 1, 1⟩ := by rfl

@[simp] theorem re_hybridPsi : (hybridPsi : HybridNumber R).re = 1 := by rfl
@[simp] theorem imI_hybridPsi : (hybridPsi : HybridNumber R).imI = 1 := by rfl
@[simp] theorem imEps_hybridPsi : (hybridPsi : HybridNumber R).imEps = 1 := by rfl
@[simp] theorem imH_hybridPsi : (hybridPsi : HybridNumber R).imH = 1 := by rfl

/-- Basis-unit expansion `Ψ = 1 + i + ε + h`. -/
theorem hybridPsi_eq :
    (hybridPsi : HybridNumber R) = 1 + HybridNumber.I + HybridNumber.eps + HybridNumber.H := by
  ext <;> simp

/-- The characteristic hybrid unit `Ψ(ψ) = 1 + ψ • i + ψ^2 • ε + ψ^3 • h`. -/
def hybridPsiRoot (ψ : R) : HybridNumber R := ⟨1, ψ, ψ ^ 2, ψ ^ 3⟩

/-- Definitional representation of `hybridPsiRoot`. -/
theorem hybridPsiRoot_def (ψ : R) : hybridPsiRoot ψ = ⟨1, ψ, ψ ^ 2, ψ ^ 3⟩ := by rfl

@[simp] theorem re_hybridPsiRoot (ψ : R) : (hybridPsiRoot ψ).re = 1 := by rfl
@[simp] theorem imI_hybridPsiRoot (ψ : R) : (hybridPsiRoot ψ).imI = ψ := by rfl
@[simp] theorem imEps_hybridPsiRoot (ψ : R) : (hybridPsiRoot ψ).imEps = ψ ^ 2 := by rfl
@[simp] theorem imH_hybridPsiRoot (ψ : R) : (hybridPsiRoot ψ).imH = ψ ^ 3 := by rfl

/-- Basis-unit expansion `Ψ(ψ) = 1 + ψ • i + ψ^2 • ε + ψ^3 • h`. -/
theorem hybridPsiRoot_eq (ψ : R) :
    hybridPsiRoot ψ =
      1 + ψ • HybridNumber.I + ψ ^ 2 • HybridNumber.eps + ψ ^ 3 • HybridNumber.H := by
  ext <;> simp

/-- The `m`-th generalized Leonardo-Alwyn hybrid number `Laℋ_m^{(r)}`. -/
def laH (a b p q r : R) (m : ℕ) : HybridNumber R :=
  ⟨leonardoAlwyn a b p q r m, leonardoAlwyn a b p q r (m + 1),
    leonardoAlwyn a b p q r (m + 2), leonardoAlwyn a b p q r (m + 3)⟩

/-- Definitional representation of `laH`. -/
theorem laH_def (a b p q r : R) (m : ℕ) :
    laH a b p q r m =
      ⟨leonardoAlwyn a b p q r m, leonardoAlwyn a b p q r (m + 1),
        leonardoAlwyn a b p q r (m + 2), leonardoAlwyn a b p q r (m + 3)⟩ := by rfl

@[simp] theorem re_laH (a b p q r : R) (m : ℕ) :
    (laH a b p q r m).re = leonardoAlwyn a b p q r m := by rfl

@[simp] theorem imI_laH (a b p q r : R) (m : ℕ) :
    (laH a b p q r m).imI = leonardoAlwyn a b p q r (m + 1) := by rfl

@[simp] theorem imEps_laH (a b p q r : R) (m : ℕ) :
    (laH a b p q r m).imEps = leonardoAlwyn a b p q r (m + 2) := by rfl

@[simp] theorem imH_laH (a b p q r : R) (m : ℕ) :
    (laH a b p q r m).imH = leonardoAlwyn a b p q r (m + 3) := by rfl

/-- Basis-unit expansion of `Laℋ_m^{(r)}`. -/
theorem laH_eq_units (a b p q r : R) (m : ℕ) :
    laH a b p q r m =
      algebraMap R (HybridNumber R) (leonardoAlwyn a b p q r m) +
        leonardoAlwyn a b p q r (m + 1) • HybridNumber.I +
        leonardoAlwyn a b p q r (m + 2) • HybridNumber.eps +
        leonardoAlwyn a b p q r (m + 3) • HybridNumber.H := by
  ext <;> simp

end HybridDefinitions

section HybridFunctoriality

@[simp] theorem map_hybridPsi {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    HybridNumber.map f (hybridPsi : HybridNumber R) = hybridPsi := by
  ext <;> simp

@[simp] theorem map_hybridPsiRoot {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (ψ : R) : HybridNumber.map f (hybridPsiRoot ψ) = hybridPsiRoot (f ψ) := by
  ext <;> simp

/-- Functoriality of `laH` under coordinatewise ring homomorphisms. -/
theorem map_laH {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (a b p q r : R) (m : ℕ) :
    HybridNumber.map f (laH a b p q r m) = laH (f a) (f b) (f p) (f q) (f r) m := by
  ext <;> simp [map_leonardoAlwyn]

end HybridFunctoriality

section HybridIdentities

/-- Remark 2 characteristic root `ψ₁ = (1 + √5) / 2` for `p = q = 1`. -/
theorem psiOne_leonardo : psiOne 1 1 = (1 + Real.sqrt 5) / 2 := by
  rw [psiOne_def, LinearRecurrence.horadamRootPlus_def]
  norm_num

/-- Remark 2 characteristic root `ψ₂ = (1 - √5) / 2` for `p = q = 1`. -/
theorem psiTwo_leonardo : psiTwo 1 1 = (1 - Real.sqrt 5) / 2 := by
  rw [psiTwo_def, LinearRecurrence.horadamRootMinus_def]
  norm_num

/-- Remark 2 Binet coefficient `Φ₁ = -2 * ψ₁` for the Leonardo specialization. -/
theorem phiVal_leonardo_one : phiVal (1 : ℝ) 1 1 1 1 (psiOne 1 1) = -2 * psiOne 1 1 := by
  rw [phiVal_def]
  ring

/-- Remark 2 Binet coefficient `Φ₂ = -2 * ψ₂` for the Leonardo specialization. -/
theorem phiVal_leonardo_two : phiVal (1 : ℝ) 1 1 1 1 (psiTwo 1 1) = -2 * psiTwo 1 1 := by
  rw [phiVal_def]
  ring

/-- Remark 2 specialization of `laH` to the hybrid Leonardo numbers `HL_m^{(1)}`. -/
theorem laH_leonardo_eq (m : ℕ) :
    laH (1 : ℝ) 1 1 1 1 m =
      algebraMap ℝ (HybridNumber ℝ) (leonardoSeq m) +
        leonardoSeq (m + 1) • HybridNumber.I +
        leonardoSeq (m + 2) • HybridNumber.eps +
        leonardoSeq (m + 3) • HybridNumber.H := by
  rw [laH_eq_units]
  simp only [leonardoSeq_def]

/-- Summary of Özdemir's hybrid-number relations on `HybridNumber R`: defining unit relations,
all nine Table 1 products, conjugation additivity, and character/quadratic norm formulas. -/
theorem hybrid_table_summary {R : Type*} [CommRing R] (p q : HybridNumber R) :
    ((HybridNumber.I : HybridNumber R) ^ 2 = -1 ∧
      (HybridNumber.eps : HybridNumber R) ^ 2 = 0 ∧
      (HybridNumber.H : HybridNumber R) ^ 2 = 1 ∧
      (HybridNumber.I : HybridNumber R) * HybridNumber.H = HybridNumber.eps + HybridNumber.I ∧
      -(HybridNumber.H * (HybridNumber.I : HybridNumber R)) =
        HybridNumber.eps + HybridNumber.I) ∧
    ((HybridNumber.I : HybridNumber R) * HybridNumber.I = -1 ∧
      (HybridNumber.I : HybridNumber R) * HybridNumber.eps = 1 - HybridNumber.H ∧
      (HybridNumber.I : HybridNumber R) * HybridNumber.H = HybridNumber.eps + HybridNumber.I ∧
      (HybridNumber.eps : HybridNumber R) * HybridNumber.I = 1 + HybridNumber.H ∧
      (HybridNumber.eps : HybridNumber R) * HybridNumber.eps = 0 ∧
      (HybridNumber.eps : HybridNumber R) * HybridNumber.H = -HybridNumber.eps ∧
      (HybridNumber.H : HybridNumber R) * HybridNumber.I = -(HybridNumber.eps + HybridNumber.I) ∧
      (HybridNumber.H : HybridNumber R) * HybridNumber.eps = HybridNumber.eps ∧
      (HybridNumber.H : HybridNumber R) * HybridNumber.H = 1) ∧
    (star (p + q) = star p + star q ∧
      q * star q = algebraMap R (HybridNumber R) (HybridNumber.normSq q) ∧
      star q * q = algebraMap R (HybridNumber R) (HybridNumber.normSq q) ∧
      HybridNumber.normSq q =
        q.re ^ 2 + (q.imI - q.imEps) ^ 2 - q.imEps ^ 2 - q.imH ^ 2) := by
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩,
    ⟨HybridNumber.I_mul_I, HybridNumber.I_mul_eps, ?_, HybridNumber.eps_mul_I,
      HybridNumber.eps_mul_eps, HybridNumber.eps_mul_H, ?_,
      HybridNumber.H_mul_eps, HybridNumber.H_mul_H⟩,
    ⟨star_add p q, HybridNumber.self_mul_star q, HybridNumber.star_mul_self q,
      HybridNumber.normSq_eq_char q⟩⟩
  · rw [sq, HybridNumber.I_mul_I]
  · rw [sq, HybridNumber.eps_mul_eps]
  · rw [sq, HybridNumber.H_mul_H]
  · rw [HybridNumber.I_mul_H, add_comm]
  · rw [HybridNumber.H_mul_I]; abel
  · rw [HybridNumber.I_mul_H, add_comm]
  · rw [HybridNumber.H_mul_I, add_comm]; abel

/-- Summary of the real hybrid norm `‖q‖_𝕂 = √|normSq q|` on `HybridNumber ℝ`. -/
theorem hybrid_norm_summary (p q : HybridNumber ℝ) :
    HybridNumber.hybridNorm q = Real.sqrt |HybridNumber.normSq q| ∧
      0 ≤ HybridNumber.hybridNorm q ∧
      HybridNumber.hybridNorm (star q) = HybridNumber.hybridNorm q ∧
      HybridNumber.hybridNorm (p * q) =
        HybridNumber.hybridNorm p * HybridNumber.hybridNorm q :=
  ⟨HybridNumber.hybridNorm_def q, HybridNumber.hybridNorm_nonneg q,
    HybridNumber.hybridNorm_star q, HybridNumber.hybridNorm_mul p q⟩

variable {R : Type*} [CommRing R]

/-- Second-order nonhomogeneous hybrid recurrence for `Laℋ_m^{(r)}`. -/
theorem laH_add_two (a b p q r : R) (m : ℕ) :
    laH a b p q r (m + 2) =
      p • laH a b p q r (m + 1) + q • laH a b p q r m + r • hybridPsi := by
  ext <;> simp only [re_laH, imI_laH, imEps_laH, imH_laH, HybridNumber.add_re,
    HybridNumber.add_imI, HybridNumber.add_imEps, HybridNumber.add_imH, HybridNumber.smul_re,
    HybridNumber.smul_imI, HybridNumber.smul_imEps, HybridNumber.smul_imH, re_hybridPsi,
    imI_hybridPsi, imEps_hybridPsi, imH_hybridPsi, smul_eq_mul, mul_one]
  · exact leonardoAlwyn_add_two a b p q r m
  · rw [Nat.add_right_comm m 2 1]
    exact leonardoAlwyn_add_two a b p q r (m + 1)
  · exact leonardoAlwyn_add_two a b p q r (m + 2)
  · rw [Nat.add_right_comm m 2 3]
    exact leonardoAlwyn_add_two a b p q r (m + 3)

/-- Third-order homogeneous linear recurrence for `Laℋ_m^{(r)}`. -/
theorem laH_add_three (a b p q r : R) (m : ℕ) :
    laH a b p q r (m + 3) =
      (1 + p) • laH a b p q r (m + 2) + (q - p) • laH a b p q r (m + 1) -
        q • laH a b p q r m := by
  ext <;> simp only [re_laH, imI_laH, imEps_laH, imH_laH, HybridNumber.sub_re,
    HybridNumber.sub_imI, HybridNumber.sub_imEps, HybridNumber.sub_imH, HybridNumber.add_re,
    HybridNumber.add_imI, HybridNumber.add_imEps, HybridNumber.add_imH, HybridNumber.smul_re,
    HybridNumber.smul_imI, HybridNumber.smul_imEps, HybridNumber.smul_imH, smul_eq_mul]
  · exact leonardoAlwyn_add_three a b p q r m
  · rw [Nat.add_right_comm m 3 1, Nat.add_right_comm m 2 1]
    exact leonardoAlwyn_add_three a b p q r (m + 1)
  · rw [Nat.add_right_comm m 3 2]
    exact leonardoAlwyn_add_three a b p q r (m + 2)
  · rw [Nat.add_right_comm m 3 3, Nat.add_right_comm m 2 3, Nat.add_right_comm m 1 3]
    exact leonardoAlwyn_add_three a b p q r (m + 3)

/-- Sharp initial hybrid number `Laℋ_0^{(r)}`, correcting the printed `(p*q + q)*a` typo in
Section 2 to `p*q*a`. -/
theorem laH_zero_eq (a b p q r : R) :
    laH a b p q r 0 =
      algebraMap R (HybridNumber R) a + b • HybridNumber.I +
        (p * b + q * a + r) • HybridNumber.eps +
        ((p ^ 2 + q) * b + p * q * a + (p + 1) * r) • HybridNumber.H := by
  (ext <;> simp [leonardoAlwyn_add_two]); ring

/-- Sharp initial hybrid number `Laℋ_1^{(r)}`, correcting the printed misprints in Section 2. -/
theorem laH_one_eq (a b p q r : R) :
    laH a b p q r 1 =
      algebraMap R (HybridNumber R) b + (p * b + q * a + r) • HybridNumber.I +
        ((p ^ 2 + q) * b + p * q * a + (p + 1) * r) • HybridNumber.eps +
        ((p ^ 3 + 2 * p * q) * b + (p ^ 2 * q + q ^ 2) * a +
          (p ^ 2 + p + q + 1) * r) • HybridNumber.H := by
  ext <;> simp [leonardoAlwyn_add_two] <;> ring

/-- Disproof of the printed formula for `Laℋ_0^{(1)}` at `a = b = p = q = r = 1` (`imH` is
`5`, whereas the printed formula yields `6`). -/
theorem erratum_laH_zero_printed_ne :
    laH (1 : ℝ) 1 1 1 1 0 ≠
      (1 : HybridNumber ℝ) + (1 : ℝ) • HybridNumber.I +
        ((1 : ℝ) * 1 + 1 * 1 + 1) • HybridNumber.eps +
        (((1 : ℝ) ^ 2 + 1) * 1 + (1 * 1 + 1) * 1 + (1 + 1) * 1) • HybridNumber.H := by
  intro heq
  have himH := congrArg HybridNumber.imH heq
  rw [laH_zero_eq] at himH
  simp only [HybridNumber.add_imH, HybridNumber.algebraMap_imH, HybridNumber.one_imH,
    HybridNumber.smul_imH, HybridNumber.I_imH, HybridNumber.eps_imH, HybridNumber.H_imH,
    smul_eq_mul, mul_zero, mul_one, zero_add] at himH
  norm_num at himH

/-- Disproof of the printed formula for `Laℋ_1^{(1)}` at `a = b = p = q = r = 1` (`imEps` is
`5` vs `6`, and `imH` is `9` vs `10`). -/
theorem erratum_laH_one_printed_ne :
    laH (1 : ℝ) 1 1 1 1 1 ≠
      (1 : HybridNumber ℝ) + ((1 : ℝ) * 1 + 1 * 1 + 1) • HybridNumber.I +
        (((1 : ℝ) ^ 2 + 1) * 1 + (1 * 1 + 1) * 1 + (1 + 1) * 1) • HybridNumber.eps +
        (((1 : ℝ) ^ 2 + 2 * 1 * 1) * 1 + (1 ^ 2 * 1 + 1 * 1 + 1 ^ 2) * 1 +
          (1 ^ 2 + 1 + 1 + 1) * 1) • HybridNumber.H := by
  intro heq
  have himEps := congrArg HybridNumber.imEps heq
  rw [laH_one_eq] at himEps
  simp only [HybridNumber.add_imEps, HybridNumber.algebraMap_imEps, HybridNumber.one_imEps,
    HybridNumber.smul_imEps, HybridNumber.I_imEps, HybridNumber.eps_imEps, HybridNumber.H_imEps,
    smul_eq_mul, mul_zero, mul_one, zero_add, add_zero] at himEps
  norm_num at himEps

end HybridIdentities

end Papers.arxiv_2405_13074
