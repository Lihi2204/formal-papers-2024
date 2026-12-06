module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir V. Kruchinin, Maria Y. Perminova,
   "Identities and Generating Functions of Products of Generalized Fibonacci numbers, Catalan
   and Harmonic Numbers", arXiv:2406.02937, https://arxiv.org/abs/2406.02937. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.FibonacciPolynomial.Lucas
public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Generalized Fibonacci and Lucas Sequences, Generating Series, and Fundamental Identities

This module formalizes Section 1 (Introduction, lines 90–265) of Vladimir V. Kruchinin and
Maria Y. Perminova, *"Identities and Generating Functions of Products of Generalized Fibonacci
numbers, Catalan and Harmonic Numbers"* (`arXiv:2406.02937v1`):

* Generalized Fibonacci numbers $F_{a,b}(n) = U_n(a, -b)$ (`genFib`, Equation `\label{LFiba}`,
  `main.tex:94-103`) and generalized Lucas numbers $L_{a,b}(n) = V_n(a, -b)$ (`genLucas`,
  `main.tex:109-111`), together with their two-sided integer extensions (`genFibZ`, `genLucasZ`)
  and the truncated integer sequence `genFibTruncZ` vanishing on $n \le 0$.
* Rational formal power series identities $(1 - a X - b X^2) F(X) = X$ (`main.tex:105-107`) and
  $(1 - a X - b X^2) L(X) = 2 - a X$ (`main.tex:113-115`).
* Table 1 specializations (`main.tex:121-144`) to standard Fibonacci (`Nat.fib`), Lucas
  (`Nat.lucas`), Pell (`Nat.pell`), Pell–Lucas (`Nat.pellLucas`), Jacobsthal (`Nat.jacobsthal`),
  and Jacobsthal–Lucas (`Nat.jacobsthalLucas`) numbers.
* The addition law $F(n + m) = b F(n - 1) F(m) + F(n) F(m + 1)$ (Equation `\label{Equa1}`,
  `main.tex:117-119`).
* **Proposition 1** (`\label{Prop1}`, `main.tex:148-182`):
  $2 F(n + m) = F(m) L(n) + L(m) F(n)$, and its duplication consequence
  $F(2n) = F(n) L(n)$ (Equation `\label{LF2}`, `main.tex:184-187`).
* **Proposition 2** (`\label{Prop2}`, `main.tex:189-216`, generalized Johnson's identity):
  $F(p) F(q) - F(c) F(d) = (-b)^r (F(p - r) F(q - r) - F(c - r) F(d - r))$ whenever
  $p + q = c + d$.
* **Proposition 3** (`\label{Prop3}`, `main.tex:219-250`, multiple-angle recurrence):
  $F(m n + j) = L(m) F(m(n - 1) + j) - (-b)^m F(m(n - 2) + j)$.
* **Proposition 4** (`\label{Prop4}`, `main.tex:252-264`):
  $F(n + j) F(m) - F(j) F(n + m) = (-1)^j b^j F(n) F(m - j)$.
-/

public section

namespace LucasSequence

/-- Compatibility alias for `LinearRecurrence.lucasU` preserving public signatures. -/
abbrev lucasU {R : Type*} [CommRing R] (p q : R) (n : ℕ) : R :=
  LinearRecurrence.lucasU p q n

/-- Compatibility alias for `LinearRecurrence.lucasV` preserving public signatures. -/
abbrev lucasV {R : Type*} [CommRing R] (p q : R) (n : ℕ) : R :=
  LinearRecurrence.lucasV p q n

/-- Two-sided integer-indexed Lucas sequence of the first kind over a field. -/
@[expose]
def lucasUZ {K : Type*} [Field K] (P Q : K) : ℤ → K
  | .ofNat n => lucasU P Q n
  | .negSucc n => -lucasU P Q (n + 1) / Q ^ (n + 1)

/-- Two-sided integer-indexed Lucas sequence of the second kind over a field. -/
@[expose]
def lucasVZ {K : Type*} [Field K] (P Q : K) : ℤ → K
  | .ofNat n => lucasV P Q n
  | .negSucc n => lucasV P Q (n + 1) / Q ^ (n + 1)

end LucasSequence

private lemma lucasUZ_add_two_aux {K : Type*} [Field K] (P : K) {Q : K} (hQ : Q ≠ 0) (n : ℤ) :
    LucasSequence.lucasUZ P Q (n + 2) =
      P * LucasSequence.lucasUZ P Q (n + 1) - Q * LucasSequence.lucasUZ P Q n := by
  cases n with
  | ofNat k => exact LinearRecurrence.lucasU_add_two P Q k
  | negSucc k =>
    rcases k with _ | _ | k
    · change LinearRecurrence.lucasU P Q 1 =
        P * LinearRecurrence.lucasU P Q 0 - Q * (-LinearRecurrence.lucasU P Q 1 / Q ^ 1)
      simp only [LinearRecurrence.lucasU_zero, LinearRecurrence.lucasU_one, pow_one]
      field_simp [hQ]
      ring
    · change LinearRecurrence.lucasU P Q 0 =
        P * (-LinearRecurrence.lucasU P Q 1 / Q ^ 1) -
          Q * (-LinearRecurrence.lucasU P Q 2 / Q ^ 2)
      simp only [LinearRecurrence.lucasU_zero, LinearRecurrence.lucasU_one,
        LinearRecurrence.lucasU_two, pow_one]
      field_simp [hQ]
      ring
    · change -LinearRecurrence.lucasU P Q (k + 1) / Q ^ (k + 1) =
        P * (-LinearRecurrence.lucasU P Q (k + 2) / Q ^ (k + 2)) -
          Q * (-LinearRecurrence.lucasU P Q (k + 3) / Q ^ (k + 3))
      have hrec := LinearRecurrence.lucasU_add_two P Q (k + 1)
      have hQ3 : Q ^ (k + 3) ≠ 0 := pow_ne_zero _ hQ
      have hQ2 : Q ^ (k + 2) ≠ 0 := pow_ne_zero _ hQ
      have hQ1 : Q ^ (k + 1) ≠ 0 := pow_ne_zero _ hQ
      rw [hrec]
      field_simp [hQ1, hQ2, hQ3]
      ring

private lemma lucasVZ_add_two_aux {K : Type*} [Field K] (P : K) {Q : K} (hQ : Q ≠ 0) (n : ℤ) :
    LucasSequence.lucasVZ P Q (n + 2) =
      P * LucasSequence.lucasVZ P Q (n + 1) - Q * LucasSequence.lucasVZ P Q n := by
  cases n with
  | ofNat k => exact LinearRecurrence.lucasV_add_two P Q k
  | negSucc k =>
    rcases k with _ | _ | k
    · change LinearRecurrence.lucasV P Q 1 =
        P * LinearRecurrence.lucasV P Q 0 - Q * (LinearRecurrence.lucasV P Q 1 / Q ^ 1)
      simp only [LinearRecurrence.lucasV_zero, LinearRecurrence.lucasV_one, pow_one]
      field_simp [hQ]
      ring
    · change LinearRecurrence.lucasV P Q 0 =
        P * (LinearRecurrence.lucasV P Q 1 / Q ^ 1) - Q * (LinearRecurrence.lucasV P Q 2 / Q ^ 2)
      simp only [LinearRecurrence.lucasV_zero, LinearRecurrence.lucasV_one,
        LinearRecurrence.lucasV_two, pow_one]
      field_simp [hQ]
      ring
    · change LinearRecurrence.lucasV P Q (k + 1) / Q ^ (k + 1) =
        P * (LinearRecurrence.lucasV P Q (k + 2) / Q ^ (k + 2)) -
          Q * (LinearRecurrence.lucasV P Q (k + 3) / Q ^ (k + 3))
      have hrec := LinearRecurrence.lucasV_add_two P Q (k + 1)
      have hQ3 : Q ^ (k + 3) ≠ 0 := pow_ne_zero _ hQ
      have hQ2 : Q ^ (k + 2) ≠ 0 := pow_ne_zero _ hQ
      have hQ1 : Q ^ (k + 1) ≠ 0 := pow_ne_zero _ hQ
      rw [hrec]
      field_simp [hQ1, hQ2, hQ3]
      ring

private lemma eq_of_rec_int_aux {K : Type*} [Field K] {P Q : K} (hQ : Q ≠ 0) {f g : ℤ → K}
    (hf : ∀ n, f (n + 2) = P * f (n + 1) - Q * f n)
    (hg : ∀ n, g (n + 2) = P * g (n + 1) - Q * g n)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (n : ℤ) : f n = g n := by
  have hnat : ∀ k : ℕ, f k = g k := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa using h0
    | one => simpa using h1
    | more k ih0 ih1 =>
      have hfk := hf k
      have hgk := hg k
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hfk hgk
      rw [hfk, hgk, ih0, ih1]
  have hneg : ∀ k : ℕ, f (-(k : ℤ)) = g (-(k : ℤ)) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simpa using h0
    | one =>
      have hf1 := hf (-1)
      have hg1 := hg (-1)
      rw [show (-1 : ℤ) + 2 = 1 by omega, show (-1 : ℤ) + 1 = 0 by omega] at hf1 hg1
      have hdiff : Q * (f (-1) - g (-1)) = 0 := by linear_combination hf1 - hg1 - h1 + P * h0
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hQ)
    | more k ih0 ih1 =>
      have hfk := hf (-((k + 2 : ℕ) : ℤ))
      have hgk := hg (-((k + 2 : ℕ) : ℤ))
      rw [show -((k + 2 : ℕ) : ℤ) + 2 = -(k : ℤ) by push_cast; ring,
        show -((k + 2 : ℕ) : ℤ) + 1 = -((k + 1 : ℕ) : ℤ) by push_cast; ring] at hfk hgk
      have hdiff : Q * (f (-((k + 2 : ℕ) : ℤ)) - g (-((k + 2 : ℕ) : ℤ))) = 0 := by
        linear_combination hfk - hgk - ih0 + P * ih1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hQ)
  cases n with
  | ofNat k => exact hnat k
  | negSucc k =>
    have h := hneg (k + 1)
    rwa [show -((k + 1 : ℕ) : ℤ) = Int.negSucc k by rw [Int.negSucc_eq]; push_cast; ring] at h

private lemma lucasUZ_neg_aux {K : Type*} [Field K] (P : K) {Q : K} (hQ : Q ≠ 0) (n : ℤ) :
    LucasSequence.lucasUZ P Q (-n) = -LucasSequence.lucasUZ P Q n / Q ^ n := by
  cases n with
  | ofNat k =>
    cases k with
    | zero =>
      change LucasSequence.lucasU P Q 0 = -LucasSequence.lucasU P Q 0 / Q ^ (0 : ℤ)
      simp
    | succ k =>
      change -LucasSequence.lucasU P Q (k + 1) / Q ^ (k + 1) =
        -LucasSequence.lucasU P Q (k + 1) / Q ^ ((k + 1 : ℕ) : ℤ)
      rw [zpow_natCast]
  | negSucc k =>
    change LucasSequence.lucasU P Q (k + 1) =
      -(-LucasSequence.lucasU P Q (k + 1) / Q ^ (k + 1)) / Q ^ Int.negSucc k
    have hQk : Q ^ (k + 1) ≠ 0 := pow_ne_zero _ hQ
    rw [zpow_negSucc]
    field_simp [hQk]

private lemma lucasUZ_add_add_zpow_mul_sub_aux {K : Type*} [Field K] (P : K) {Q : K}
    (hQ : Q ≠ 0) (n m : ℤ) :
    LucasSequence.lucasUZ P Q (n + m) + Q ^ m * LucasSequence.lucasUZ P Q (n - m) =
      LucasSequence.lucasVZ P Q m * LucasSequence.lucasUZ P Q n := by
  have h1 : LucasSequence.lucasUZ P Q (1 + m) + Q ^ m * LucasSequence.lucasUZ P Q (1 - m) =
      LucasSequence.lucasVZ P Q m := by
    have h1' : ∀ k : ℤ,
        LucasSequence.lucasUZ P Q (k + 1) - Q * LucasSequence.lucasUZ P Q (k - 1) =
          LucasSequence.lucasVZ P Q k := by
      intro k
      refine eq_of_rec_int_aux (P := P) hQ
        (f := fun j ↦ LucasSequence.lucasUZ P Q (j + 1) - Q * LucasSequence.lucasUZ P Q (j - 1))
        (g := LucasSequence.lucasVZ P Q)
        (fun j ↦ by
          have ha := lucasUZ_add_two_aux P hQ (j + 1)
          have hb := lucasUZ_add_two_aux P hQ (j - 1)
          rw [show j + 1 + 2 = j + 2 + 1 by ring] at ha
          rw [show j - 1 + 2 = j + 2 - 1 by ring, show j - 1 + 1 = j + 1 - 1 by ring] at hb
          linear_combination ha - Q * hb)
        (lucasVZ_add_two_aux P hQ) ?_ ?_ k
      · change LucasSequence.lucasU P Q 1 - Q * (-LucasSequence.lucasU P Q 1 / Q ^ 1) =
          LucasSequence.lucasV P Q 0
        simp only [LinearRecurrence.lucasU_one, LinearRecurrence.lucasV_zero, pow_one]
        field_simp [hQ]
        ring
      · change LucasSequence.lucasU P Q 2 - Q * LucasSequence.lucasU P Q 0 =
          LucasSequence.lucasV P Q 1
        simp only [LinearRecurrence.lucasU_two, LinearRecurrence.lucasU_zero,
          LinearRecurrence.lucasV_one, mul_zero, sub_zero]
    rw [show (1 : ℤ) + m = m + 1 by ring, show (1 : ℤ) - m = -(m - 1) by ring,
      lucasUZ_neg_aux P hQ (m - 1), zpow_sub_one₀ hQ m]
    have hQm : Q ^ m ≠ 0 := zpow_ne_zero m hQ
    have hsimp : Q ^ m * (-LucasSequence.lucasUZ P Q (m - 1) / (Q ^ m * Q⁻¹)) =
        -(Q * LucasSequence.lucasUZ P Q (m - 1)) := by
      field_simp [hQ, hQm]
    rw [hsimp, ← sub_eq_add_neg]
    exact h1' m
  refine eq_of_rec_int_aux (P := P) hQ
    (f := fun j ↦ LucasSequence.lucasUZ P Q (j + m) + Q ^ m * LucasSequence.lucasUZ P Q (j - m))
    (g := fun j ↦ LucasSequence.lucasVZ P Q m * LucasSequence.lucasUZ P Q j)
    (fun j ↦ by
      have ha := lucasUZ_add_two_aux P hQ (j + m)
      have hb := lucasUZ_add_two_aux P hQ (j - m)
      rw [show j + m + 2 = j + 2 + m by ring, show j + m + 1 = j + 1 + m by ring] at ha
      rw [show j - m + 2 = j + 2 - m by ring, show j - m + 1 = j + 1 - m by ring] at hb
      linear_combination ha + Q ^ m * hb)
    (fun j ↦ by
      have ha := lucasUZ_add_two_aux P hQ j
      linear_combination LucasSequence.lucasVZ P Q m * ha) ?_ ?_ n
  · rw [zero_add, zero_sub, lucasUZ_neg_aux P hQ m,
      show LucasSequence.lucasUZ P Q 0 = 0 from rfl, mul_zero]
    have hQm : Q ^ m ≠ 0 := zpow_ne_zero m hQ
    field_simp [hQm]
    ring
  · rw [show LucasSequence.lucasUZ P Q 1 = 1 from rfl, mul_one]
    exact h1

private lemma lucasUZ_add_sub_zpow_mul_sub_aux {K : Type*} [Field K] (P : K) {Q : K}
    (hQ : Q ≠ 0) (n m : ℤ) :
    LucasSequence.lucasUZ P Q (n + m) - Q ^ m * LucasSequence.lucasUZ P Q (n - m) =
      LucasSequence.lucasUZ P Q m * LucasSequence.lucasVZ P Q n := by
  refine eq_of_rec_int_aux (P := P) hQ
    (f := fun j ↦ LucasSequence.lucasUZ P Q (j + m) - Q ^ m * LucasSequence.lucasUZ P Q (j - m))
    (g := fun j ↦ LucasSequence.lucasUZ P Q m * LucasSequence.lucasVZ P Q j)
    (fun j ↦ by
      have ha := lucasUZ_add_two_aux P hQ (j + m)
      have hb := lucasUZ_add_two_aux P hQ (j - m)
      rw [show j + m + 2 = j + 2 + m by ring, show j + m + 1 = j + 1 + m by ring] at ha
      rw [show j - m + 2 = j + 2 - m by ring, show j - m + 1 = j + 1 - m by ring] at hb
      linear_combination ha - Q ^ m * hb)
    (fun j ↦ by
      have ha := lucasVZ_add_two_aux P hQ j
      linear_combination LucasSequence.lucasUZ P Q m * ha) ?_ ?_ n
  · rw [zero_add, zero_sub, lucasUZ_neg_aux P hQ m,
      show LucasSequence.lucasVZ P Q 0 = 2 from rfl]
    have hQm : Q ^ m ≠ 0 := zpow_ne_zero m hQ
    field_simp [hQm]
    ring
  · rw [show (1 : ℤ) + m = m + 1 by ring, show (1 : ℤ) - m = -(m - 1) by ring,
      lucasUZ_neg_aux P hQ (m - 1), zpow_sub_one₀ hQ m,
      show LucasSequence.lucasVZ P Q 1 = P from rfl]
    have hQm : Q ^ m ≠ 0 := zpow_ne_zero m hQ
    have hsimp : Q ^ m * (-LucasSequence.lucasUZ P Q (m - 1) / (Q ^ m * Q⁻¹)) =
        -(Q * LucasSequence.lucasUZ P Q (m - 1)) := by
      field_simp [hQ, hQm]
    rw [hsimp, sub_neg_eq_add]
    have hrec := lucasUZ_add_two_aux P hQ (m - 1)
    rw [show m - 1 + 2 = m + 1 by ring, show m - 1 + 1 = m by ring] at hrec
    linear_combination hrec

namespace Papers.arxiv_2406_02937

open PowerSeries

section CommRing

variable {R : Type*} [CommRing R]

/-! ### Generalized Fibonacci and Lucas sequences on `ℕ` -/

/-- Generalized Fibonacci numbers $F_{a,b}(n)$ with parameters $a, b \in R$ (Equation (1),
`main.tex:94-103`), defined via the canonical Lucas sequence of the first kind
`LucasSequence.lucasU a (-b) n`:
$F(0) = 0$, $F(1) = 1$, and $F(n + 2) = a F(n + 1) + b F(n)$. -/
def genFib (a b : R) (n : ℕ) : R :=
  LucasSequence.lucasU a (-b) n

/-- Unapplied definitional unfolding for `genFib`. -/
theorem genFib_def (a b : R) (n : ℕ) :
    genFib a b n = LucasSequence.lucasU a (-b) n := by rfl

/-- Generalized Lucas numbers $L_{a,b}(n)$ with parameters $a, b \in R$ (`main.tex:109-115`),
defined via the canonical Lucas sequence of the second kind `LucasSequence.lucasV a (-b) n`:
$L(0) = 2$, $L(1) = a$, and $L(n + 2) = a L(n + 1) + b L(n)$. -/
def genLucas (a b : R) (n : ℕ) : R :=
  LucasSequence.lucasV a (-b) n

/-- Unapplied definitional unfolding for `genLucas`. -/
theorem genLucas_def (a b : R) (n : ℕ) :
    genLucas a b n = LucasSequence.lucasV a (-b) n := by rfl

/-- Truncated integer-indexed generalized Fibonacci sequence (`main.tex:95-101`), taking the value
$0$ for all $n \le 0$ and agreeing with `genFib a b` for $n \ge 0$. -/
def genFibTruncZ (a b : R) (n : ℤ) : R :=
  if n ≤ 0 then 0 else genFib a b n.toNat

/-- Unapplied definitional unfolding for `genFibTruncZ`. -/
theorem genFibTruncZ_def (a b : R) (n : ℤ) :
    genFibTruncZ a b n = if n ≤ 0 then 0 else genFib a b n.toNat := by rfl

/-- Initial value $F_{a,b}(0) = 0$. -/
@[simp]
theorem genFib_zero (a b : R) : genFib a b 0 = 0 := by
  simp [genFib_def]

/-- Initial value $F_{a,b}(1) = 1$. -/
@[simp]
theorem genFib_one (a b : R) : genFib a b 1 = 1 := by
  simp [genFib_def]

/-- Two-step recurrence $F_{a,b}(n + 2) = a F_{a,b}(n + 1) + b F_{a,b}(n)$ (`main.tex:99`). -/
@[simp]
theorem genFib_add_two (a b : R) (n : ℕ) :
    genFib a b (n + 2) = a * genFib a b (n + 1) + b * genFib a b n := by
  simp [genFib_def, sub_neg_eq_add]

/-- Small value $F_{a,b}(2) = a$. -/
theorem genFib_two (a b : R) : genFib a b 2 = a := by
  exact LinearRecurrence.lucasU_two a (-b)

/-- Small value $F_{a,b}(3) = a^2 + b$. -/
theorem genFib_three (a b : R) : genFib a b 3 = a ^ 2 + b := by
  rw [genFib_def]
  change LinearRecurrence.lucasU a (-b) 3 = a ^ 2 + b
  rw [LinearRecurrence.lucasU_three, sub_neg_eq_add]

/-- Initial value $L_{a,b}(0) = 2$. -/
@[simp]
theorem genLucas_zero (a b : R) : genLucas a b 0 = 2 := by
  simp [genLucas_def]

/-- Initial value $L_{a,b}(1) = a$. -/
@[simp]
theorem genLucas_one (a b : R) : genLucas a b 1 = a := by
  simp [genLucas_def]

/-- Two-step recurrence $L_{a,b}(n + 2) = a L_{a,b}(n + 1) + b L_{a,b}(n)$. -/
@[simp]
theorem genLucas_add_two (a b : R) (n : ℕ) :
    genLucas a b (n + 2) = a * genLucas a b (n + 1) + b * genLucas a b n := by
  simp [genLucas_def, sub_neg_eq_add]

/-- Small value $L_{a,b}(2) = a^2 + 2 b$. -/
theorem genLucas_two (a b : R) : genLucas a b 2 = a ^ 2 + 2 * b := by
  change LinearRecurrence.lucasV a (-b) 2 = a ^ 2 + 2 * b
  rw [LinearRecurrence.lucasV_two]
  ring

/-- Small value $L_{a,b}(3) = a^3 + 3 a b$. -/
theorem genLucas_three (a b : R) : genLucas a b 3 = a ^ 3 + 3 * a * b := by
  change LinearRecurrence.lucasV a (-b) 3 = a ^ 3 + 3 * a * b
  rw [LinearRecurrence.lucasV_three]
  ring

/-- `genFibTruncZ` vanishes for $n \le 0$ (`main.tex:97`). -/
@[simp]
theorem genFibTruncZ_of_nonpos (a b : R) {n : ℤ} (hn : n ≤ 0) :
    genFibTruncZ a b n = 0 := by
  rw [genFibTruncZ_def, ite_eq_left_iff.mpr fun h ↦ (h hn).elim]

/-- `genFibTruncZ` agrees with `genFib` on all natural numbers `(n : ℕ)`. -/
@[simp]
theorem genFibTruncZ_natCast (a b : R) (n : ℕ) :
    genFibTruncZ a b (n : ℤ) = genFib a b n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [genFibTruncZ_def, ite_eq_right_iff.mpr fun h ↦ by omega]
    rfl

/-- `genFibTruncZ` satisfies the recurrence $F(n) = a F(n - 1) + b F(n - 2)$ for all $n > 1$
(Equation (1), `main.tex:95-101`). -/
theorem genFibTruncZ_rec_of_one_lt (a b : R) {n : ℤ} (hn : 1 < n) :
    genFibTruncZ a b n = a * genFibTruncZ a b (n - 1) + b * genFibTruncZ a b (n - 2) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = ((k + 2 : ℕ) : ℤ) := ⟨(n - 2).toNat, by omega⟩
  have h1 : (((k + 2 : ℕ) : ℤ) - 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have h2 : (((k + 2 : ℕ) : ℤ) - 2) = (k : ℤ) := by push_cast; ring
  rw [genFibTruncZ_natCast, h1, h2, genFibTruncZ_natCast, genFibTruncZ_natCast, genFib_add_two]

/-- Ring homomorphisms commute with `genFib`. -/
@[simp]
theorem map_genFib {S : Type*} [CommRing S] (f : R →+* S) (a b : R) (n : ℕ) :
    f (genFib a b n) = genFib (f a) (f b) n := by
  simp [genFib_def]

/-- Ring homomorphisms commute with `genLucas`. -/
@[simp]
theorem map_genLucas {S : Type*} [CommRing S] (f : R →+* S) (a b : R) (n : ℕ) :
    f (genLucas a b n) = genLucas (f a) (f b) n := by
  simp [genLucas_def]

/-- Relation $L(n + 1) = F(n + 2) + b F(n) = a F(n + 1) + 2 b F(n)$ (`main.tex:110, 544`). -/
theorem genLucas_succ_eq_genFib_add (a b : R) (n : ℕ) :
    genLucas a b (n + 1) = genFib a b (n + 2) + b * genFib a b n := by
  change LinearRecurrence.lucasV a (-b) (n + 1) =
    LinearRecurrence.lucasU a (-b) (n + 2) + b * LinearRecurrence.lucasU a (-b) n
  rw [LinearRecurrence.lucasV_succ_eq, LinearRecurrence.lucasU_add_two]
  ring

/-- Expanded relation $L(n + 1) = a F(n + 1) + 2 b F(n)$ (`main.tex:544`). -/
theorem genLucas_succ_eq_mul_genFib_add (a b : R) (n : ℕ) :
    genLucas a b (n + 1) = a * genFib a b (n + 1) + 2 * b * genFib a b n := by
  rw [genLucas_succ_eq_genFib_add, genFib_add_two]
  ring

/-- For $n \ge 1$, $L(n) = F(n + 1) + b F(n - 1)$ (`main.tex:110`). -/
theorem genLucas_eq_genFib_add_of_pos (a b : R) {n : ℕ} (hn : 1 ≤ n) :
    genLucas a b n = genFib a b (n + 1) + b * genFib a b (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using genLucas_succ_eq_genFib_add a b m

/-! ### Formal power series generating functions (`main.tex:104-115`) -/

/-- Formal power series $F(X) = \sum_{n=0}^\infty F_{a,b}(n) X^n \in R\llbracket X \rrbracket$
for generalized Fibonacci numbers (`main.tex:105-107`). -/
def genFibSeries (a b : R) : R⟦X⟧ :=
  PowerSeries.mk (genFib a b)

/-- Unapplied definitional unfolding for `genFibSeries`. -/
theorem genFibSeries_def (a b : R) :
    genFibSeries a b = PowerSeries.mk (genFib a b) := by rfl

/-- Coefficient extraction $[X^n] F(X) = F_{a,b}(n)$. -/
@[simp]
theorem coeff_genFibSeries (a b : R) (n : ℕ) :
    PowerSeries.coeff n (genFibSeries a b) = genFib a b n :=
  PowerSeries.coeff_mk n (genFib a b)

/-- Constant term $[X^0] F(X) = 0$. -/
@[simp]
theorem constantCoeff_genFibSeries (a b : R) :
    PowerSeries.constantCoeff (genFibSeries a b) = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genFibSeries, genFib_zero]

/-- Formal power series $L(X) = \sum_{n=0}^\infty L_{a,b}(n) X^n \in R\llbracket X \rrbracket$
for generalized Lucas numbers (`main.tex:112-115`). -/
def genLucasSeries (a b : R) : R⟦X⟧ :=
  PowerSeries.mk (genLucas a b)

/-- Unapplied definitional unfolding for `genLucasSeries`. -/
theorem genLucasSeries_def (a b : R) :
    genLucasSeries a b = PowerSeries.mk (genLucas a b) := by rfl

/-- Coefficient extraction $[X^n] L(X) = L_{a,b}(n)$. -/
@[simp]
theorem coeff_genLucasSeries (a b : R) (n : ℕ) :
    PowerSeries.coeff n (genLucasSeries a b) = genLucas a b n :=
  PowerSeries.coeff_mk n (genLucas a b)

/-- Constant term $[X^0] L(X) = 2$. -/
@[simp]
theorem constantCoeff_genLucasSeries (a b : R) :
    PowerSeries.constantCoeff (genLucasSeries a b) = 2 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_genLucasSeries, genLucas_zero]

/-- Rational generating function equation $(1 - a X - b X^2) F(X) = X$ in $R\llbracket X \rrbracket$
(`main.tex:105-107`). -/
theorem one_sub_mul_genFibSeries (a b : R) :
    (1 - C a * X - C b * X ^ 2) * genFibSeries a b = X := by
  ext n
  rcases n with _ | _ | m
  · simp [sub_mul]
  · simp [sub_mul, sq, mul_assoc, PowerSeries.coeff_succ_X_mul]
  · rw [sub_mul, sub_mul, map_sub, map_sub, one_mul, coeff_genFibSeries,
      mul_assoc (C a), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_genFibSeries,
      sq, mul_assoc (C b), mul_assoc X, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, coeff_genFibSeries, genFib_add_two, PowerSeries.coeff_X,
      ite_eq_right_iff.mpr fun h ↦ by omega]
    ring

/-- Rational generating function equation $(1 - a X - b X^2) L(X) = 2 - a X$ in
$R\llbracket X \rrbracket$ (`main.tex:113-115`). -/
theorem one_sub_mul_genLucasSeries (a b : R) :
    (1 - C a * X - C b * X ^ 2) * genLucasSeries a b = 2 - C a * X := by
  have h2 : (2 : R⟦X⟧) = C (2 : R) := by simp [map_ofNat]
  ext n
  rcases n with _ | _ | m
  · simp [sub_mul, h2]
  · rw [sub_mul, sub_mul, map_sub, map_sub, one_mul, coeff_genLucasSeries, genLucas_one,
      mul_assoc (C a), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_genLucasSeries,
      genLucas_zero, sq, mul_assoc (C b), mul_assoc X, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, map_sub, h2,
      PowerSeries.coeff_C_of_ne_zero (by omega), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    ring
  · rw [sub_mul, sub_mul, map_sub, map_sub, one_mul, coeff_genLucasSeries,
      mul_assoc (C a), PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, coeff_genLucasSeries,
      sq, mul_assoc (C b), mul_assoc X, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_succ_X_mul, coeff_genLucasSeries, genLucas_add_two, map_sub, h2,
      PowerSeries.coeff_C_of_ne_zero (by omega), PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X, ite_eq_right_iff.mpr fun h ↦ by omega]
    ring

/-! ### Table 1 OEIS Specializations (`main.tex:121-144`) -/

/-- At $a = 1, b = 1$, $F_{1,1}(n)$ coincides with the standard Fibonacci numbers `Nat.fib n`
(OEIS A000045, `main.tex:121, 127`). -/
@[simp]
theorem genFib_one_one (n : ℕ) : genFib (1 : R) 1 n = (Nat.fib n : R) := by
  exact LinearRecurrence.lucasU_one_neg_one_eq_fib n

/-- At $a = 1, b = 1$, $L_{1,1}(n)$ coincides with the standard Lucas numbers `Nat.lucas n`
(OEIS A000032, `main.tex:121, 127`). -/
@[simp]
theorem genLucas_one_one (n : ℕ) : genLucas (1 : R) 1 n = (Nat.lucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [genLucas_add_two, Nat.lucas_add_two, Nat.cast_add, ih0, ih1]
    ring

/-- At $a = 2, b = 1$, $F_{2,1}(n)$ coincides with the Pell numbers `Nat.pell n`
(OEIS A000129, `main.tex:121, 128`). -/
@[simp]
theorem genFib_two_one (n : ℕ) : genFib (2 : R) 1 n = (Nat.pell n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [genFib_add_two, Nat.pell_add_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, ih0, ih1]
    ring

/-- At $a = 2, b = 1$, $L_{2,1}(n)$ coincides with the Pell–Lucas numbers `Nat.pellLucas n`
(OEIS A002203, `main.tex:121, 128`). -/
@[simp]
theorem genLucas_two_one (n : ℕ) : genLucas (2 : R) 1 n = (Nat.pellLucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [genLucas_add_two, Nat.pellLucas_add_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      ih0, ih1]
    ring

/-- At $a = 1, b = 2$, $F_{1,2}(n)$ coincides with the Jacobsthal numbers `Nat.jacobsthal n`
(OEIS A001045, `main.tex:136`). -/
@[simp]
theorem genFib_one_two (n : ℕ) : genFib (1 : R) 2 n = (Nat.jacobsthal n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [genFib_add_two, Nat.jacobsthal_add_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      ih0, ih1]
    ring

/-- At $a = 1, b = 2$, $L_{1,2}(n)$ coincides with the Jacobsthal–Lucas numbers
`Nat.jacobsthalLucas n` (OEIS A014551, `main.tex:136`). -/
@[simp]
theorem genLucas_one_two (n : ℕ) : genLucas (1 : R) 2 n = (Nat.jacobsthalLucas n : R) := by
  induction n using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more k ih0 ih1 =>
    rw [genLucas_add_two, Nat.jacobsthalLucas_add_two, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      ih0, ih1]
    ring

/-! ### Equation (2) and Proposition 1 (`main.tex:117-187`) -/

/-- Shifted addition identity $F(n + 1 + m) = b F(n) F(m) + F(n + 1) F(m + 1)$
(Equation (2), `main.tex:117-119`). -/
theorem genFib_succ_add (a b : R) (n m : ℕ) :
    genFib a b (n + 1 + m) =
      b * genFib a b n * genFib a b m + genFib a b (n + 1) * genFib a b (m + 1) := by
  have h := LinearRecurrence.lucasU_add_one a (-b) n m
  rw [show n + m + 1 = n + 1 + m by omega] at h
  simp only [← genFib_def] at h
  linear_combination h

/-- Addition identity $F(n + m) = b F(n - 1) F(m) + F(n) F(m + 1)$ for $n \ge 1$
(Equation (2), `main.tex:117-119`). -/
theorem genFib_add_of_pos (a b : R) {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    genFib a b (n + m) =
      b * genFib a b (n - 1) * genFib a b m + genFib a b n * genFib a b (m + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using genFib_succ_add a b k m

/-- **Proposition 1** (`\label{Prop1}`, `main.tex:148-182`):
For all $n, m \in \mathbb{N}$ and $a, b \in R$,
$$2 F_{a,b}(n + m) = F_{a,b}(m) L_{a,b}(n) + L_{a,b}(m) F_{a,b}(n).$$
Proved following the paper's proof (`main.tex:154-182`) by summing Equation (2) for $(n, m)$ and
$(m, n)$ and substituting $L(k) = F(k + 1) + b F(k - 1)$ for $n, m \ge 1$ (with boundary checks
at $n = 0$ and $m = 0$). -/
theorem two_mul_genFib_add (a b : R) (n m : ℕ) :
    2 * genFib a b (n + m) =
      genFib a b m * genLucas a b n + genLucas a b m * genFib a b n := by
  rcases n with _ | n
  · simp [mul_comm]
  · rcases m with _ | m
    · simp
    · have h1 := genFib_succ_add a b n (m + 1)
      have h2 := genFib_succ_add a b m (n + 1)
      rw [show m + 1 + (n + 1) = n + 1 + (m + 1) by omega] at h2
      have hLn := genLucas_succ_eq_genFib_add a b n
      have hLm := genLucas_succ_eq_genFib_add a b m
      linear_combination h1 + h2 - genFib a b (m + 1) * hLn - genFib a b (n + 1) * hLm

/-- Duplication identity $F_{a,b}(2 n) = F_{a,b}(n) L_{a,b}(n)$ (Equation (4),
`main.tex:184-187`). -/
theorem genFib_two_mul (a b : R) (n : ℕ) :
    genFib a b (2 * n) = genFib a b n * genLucas a b n :=
  LinearRecurrence.lucasU_two_mul a (-b) n

/-! ### Propositions 2, 3, and 4 on `ℕ` (`main.tex:188-264`) -/

/-- One-step shift identity in the proof of Proposition 2 (`main.tex:197-211`):
if $p + q = c + d$, then
$$F(p + 1) F(q + 1) - F(c + 1) F(d + 1) = -b (F(p) F(q) - F(c) F(d)).$$ -/
theorem genFib_succ_mul_sub_eq_neg_mul (a b : R) {p q c d : ℕ} (h : p + q = c + d) :
    genFib a b (p + 1) * genFib a b (q + 1) - genFib a b (c + 1) * genFib a b (d + 1) =
      -b * (genFib a b p * genFib a b q - genFib a b c * genFib a b d) := by
  have hpq := genFib_succ_add a b p q
  have hcd := genFib_succ_add a b c d
  have heq : p + 1 + q = c + 1 + d := by omega
  rw [heq] at hpq
  linear_combination -hpq + hcd

/-- **Proposition 2** (`\label{Prop2}`, `main.tex:189-216`, generalized Johnson's identity on
$\mathbb{N}$): for all $p, q, c, d, r \in \mathbb{N}$ with $p + q = c + d$ and
$r \le p, q, c, d$,
$$F(p) F(q) - F(c) F(d) = (-b)^r \left(F(p - r) F(q - r) - F(c - r) F(d - r)\right).$$ -/
theorem genFib_mul_sub_genFib_mul (a b : R) {p q c d : ℕ} (r : ℕ)
    (hpq : p + q = c + d) (hrp : r ≤ p) (hrq : r ≤ q) (hrc : r ≤ c) (hrd : r ≤ d) :
    genFib a b p * genFib a b q - genFib a b c * genFib a b d =
      (-b) ^ r *
        (genFib a b (p - r) * genFib a b (q - r) - genFib a b (c - r) * genFib a b (d - r)) := by
  induction r generalizing p q c d with
  | zero => simp
  | succ r ih =>
    rcases p with _ | p
    · omega
    rcases q with _ | q
    · omega
    rcases c with _ | c
    · omega
    rcases d with _ | d
    · omega
    have hstep := genFib_succ_mul_sub_eq_neg_mul a b (p := p) (q := q) (c := c) (d := d) (by omega)
    have hrec := ih (p := p) (q := q) (c := c) (d := d) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    simp only [Nat.succ_sub_succ_eq_sub]
    rw [hstep, hrec, pow_succ']
    ring

/-- **Proposition 3** (`\label{Prop3}`, `main.tex:219-250`, multiple-angle recurrence on
$\mathbb{N}$): for all $a, b \in R$ and $m, n, j \in \mathbb{N}$,
$$F(m (n + 2) + j) = L(m) F(m (n + 1) + j) - (-b)^m F(m n + j).$$
Proved following the paper's derivation (`main.tex:226-250`) by applying Proposition 2 at
$p = m(n + 1) + j$, $q = m + 1$, $c = m(n + 1) + j + 1$, $d = m$, $r = m$ and adding
$b F(m(n + 1) + j) F(m - 1)$. -/
theorem genFib_mul_add_two_add (a b : R) (m n j : ℕ) :
    genFib a b (m * (n + 2) + j) =
      genLucas a b m * genFib a b (m * (n + 1) + j) - (-b) ^ m * genFib a b (m * n + j) := by
  rcases m with _ | m
  · simp [two_mul]
  · have hprop2 := genFib_mul_sub_genFib_mul a b (p := (m + 1) * (n + 1) + j) (q := m + 2)
      (c := (m + 1) * (n + 1) + j + 1) (d := m + 1) (m + 1)
      (by omega) (by nlinarith) (by omega) (by nlinarith) (by omega)
    have hsub_p : (m + 1) * (n + 1) + j - (m + 1) = (m + 1) * n + j := by
      rw [show (m + 1) * (n + 1) + j = ((m + 1) * n + j) + (m + 1) by ring, Nat.add_sub_cancel]
    have hsub_q : m + 2 - (m + 1) = 1 := by omega
    have hsub_c : (m + 1) * (n + 1) + j + 1 - (m + 1) = (m + 1) * n + j + 1 := by
      rw [show (m + 1) * (n + 1) + j + 1 = ((m + 1) * n + j + 1) + (m + 1) by ring,
        Nat.add_sub_cancel]
    have hsub_d : m + 1 - (m + 1) = 0 := Nat.sub_self (m + 1)
    rw [hsub_p, hsub_q, hsub_c, hsub_d, genFib_one, genFib_zero, mul_one, mul_zero, sub_zero]
      at hprop2
    have hadd := genFib_succ_add a b ((m + 1) * (n + 1) + j) m
    rw [show (m + 1) * (n + 1) + j + 1 + m = (m + 1) * (n + 2) + j by ring] at hadd
    have hL := genLucas_succ_eq_genFib_add a b m
    linear_combination hadd - hprop2 - genFib a b ((m + 1) * (n + 1) + j) * hL

/-- Multiple-angle recurrence in the paper's $(n - 1), (n - 2)$ indexing for $n \ge 2$
(**Proposition 3**, `main.tex:222`). -/
theorem genFib_mul_add_of_two_le (a b : R) (m : ℕ) {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    genFib a b (m * n + j) =
      genLucas a b m * genFib a b (m * (n - 1) + j) - (-b) ^ m * genFib a b (m * (n - 2) + j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using genFib_mul_add_two_add a b m k j

/-- **Proposition 4** (`\label{Prop4}`, `main.tex:252-264`):
for all $n, m, j \in \mathbb{N}$ with $j \le m$,
$$F(n + j) F(m) - F(j) F(n + m) = (-1)^j b^j F(n) F(m - j).$$
Proved following `main.tex:258-264` by specializing Proposition 2 to
$p = n + j$, $q = m$, $c = j$, $d = n + m$, $r = j$. -/
theorem genFib_add_mul_sub_genFib_mul_add (a b : R) (n : ℕ) {m j : ℕ} (hjm : j ≤ m) :
    genFib a b (n + j) * genFib a b m - genFib a b j * genFib a b (n + m) =
      (-1) ^ j * b ^ j * genFib a b n * genFib a b (m - j) := by
  have h := genFib_mul_sub_genFib_mul a b (p := n + j) (q := m) (c := j) (d := n + m) j
    (by omega) (by omega) hjm (le_refl j) (by omega)
  rw [Nat.add_sub_cancel, Nat.sub_self, genFib_zero, zero_mul, sub_zero,
    show (-b) ^ j = (-1) ^ j * b ^ j by rw [← mul_pow, neg_one_mul]] at h
  linear_combination h

/-- Companion shift identity $F(m + j) = L(m) F(j) + (-b)^j F(m - j)$ for $j \le m$
(used in the proof of Proposition 8, `main.tex:604-611`). -/
theorem genFib_add_eq_genLucas_mul_add (a b : R) {m j : ℕ} (hjm : j ≤ m) :
    genFib a b (m + j) = genLucas a b m * genFib a b j + (-b) ^ j * genFib a b (m - j) := by
  have h := LinearRecurrence.lucasU_add_sub_mul_sub a (-b) hjm
  simp only [← genFib_def, ← genLucas_def] at h
  linear_combination h

/-- Companion Lucas shift identity $L(m + j) = L(m) L(j) - (-b)^j L(m - j)$ for $j \le m$
(used in Equation (14), `main.tex:614-618`). -/
theorem genLucas_add_eq_genLucas_mul_sub (a b : R) {m j : ℕ} (hjm : j ≤ m) :
    genLucas a b (m + j) = genLucas a b m * genLucas a b j - (-b) ^ j * genLucas a b (m - j) := by
  have h := LinearRecurrence.lucasV_add_add_mul_sub a (-b) hjm
  simp only [← genLucas_def] at h
  linear_combination h

end CommRing

/-! ### Two-sided integer-indexed identities over fields (`main.tex:189-264`) -/

section Field

variable {K : Type*} [Field K]

/-- Two-sided integer-indexed generalized Fibonacci numbers $F_{a,b}(n) = U_n(a, -b)$ for
$n \in \mathbb{Z}$ over a field $K$. -/
def genFibZ (a b : K) (n : ℤ) : K :=
  LucasSequence.lucasUZ a (-b) n

/-- Unapplied definitional unfolding for `genFibZ`. -/
theorem genFibZ_def (a b : K) (n : ℤ) :
    genFibZ a b n = LucasSequence.lucasUZ a (-b) n := by rfl

/-- Two-sided integer-indexed generalized Lucas numbers $L_{a,b}(n) = V_n(a, -b)$ for
$n \in \mathbb{Z}$ over a field $K$. -/
def genLucasZ (a b : K) (n : ℤ) : K :=
  LucasSequence.lucasVZ a (-b) n

/-- Unapplied definitional unfolding for `genLucasZ`. -/
theorem genLucasZ_def (a b : K) (n : ℤ) :
    genLucasZ a b n = LucasSequence.lucasVZ a (-b) n := by rfl

/-- `genFibZ` agrees with `genFib` on natural numbers. -/
@[simp]
theorem genFibZ_natCast (a b : K) (n : ℕ) : genFibZ a b (n : ℤ) = genFib a b n := by rfl

/-- `genLucasZ` agrees with `genLucas` on natural numbers. -/
@[simp]
theorem genLucasZ_natCast (a b : K) (n : ℕ) : genLucasZ a b (n : ℤ) = genLucas a b n := by rfl

/-- Initial value $F_{a,b}(0) = 0$ on $\mathbb{Z}$. -/
@[simp]
theorem genFibZ_zero (a b : K) : genFibZ a b 0 = 0 := by rfl

/-- Initial value $F_{a,b}(1) = 1$ on $\mathbb{Z}$. -/
@[simp]
theorem genFibZ_one (a b : K) : genFibZ a b 1 = 1 := by rfl

/-- Initial value $L_{a,b}(0) = 2$ on $\mathbb{Z}$. -/
@[simp]
theorem genLucasZ_zero (a b : K) : genLucasZ a b 0 = 2 := by rfl

/-- Initial value $L_{a,b}(1) = a$ on $\mathbb{Z}$. -/
@[simp]
theorem genLucasZ_one (a b : K) : genLucasZ a b 1 = a := by rfl

/-- Two-step recurrence $F_{a,b}(n + 2) = a F_{a,b}(n + 1) + b F_{a,b}(n)$ for all
$n \in \mathbb{Z}$ when $b \ne 0$. -/
theorem genFibZ_add_two (a : K) {b : K} (hb : b ≠ 0) (n : ℤ) :
    genFibZ a b (n + 2) = a * genFibZ a b (n + 1) + b * genFibZ a b n := by
  have h := lucasUZ_add_two_aux (P := a) (Q := -b) (neg_ne_zero.mpr hb) n
  simp only [← genFibZ_def] at h
  linear_combination h

/-- Relation $L_{a,b}(n) = F_{a,b}(n + 1) + b F_{a,b}(n - 1)$ for all $n \in \mathbb{Z}$ when
$b \ne 0$ (`main.tex:110`). -/
theorem genLucasZ_eq_genFibZ_add (a : K) {b : K} (hb : b ≠ 0) (n : ℤ) :
    genLucasZ a b n = genFibZ a b (n + 1) + b * genFibZ a b (n - 1) := by
  have hQ : -b ≠ 0 := neg_ne_zero.mpr hb
  have h5 := lucasUZ_add_sub_zpow_mul_sub_aux (P := a) hQ n 1
  rw [zpow_one, show LucasSequence.lucasUZ a (-b) 1 = 1 from rfl, one_mul] at h5
  simp only [← genFibZ_def, ← genLucasZ_def] at h5
  linear_combination -h5

/-- **Proposition 1** on $\mathbb{Z}$ (`\label{Prop1}`, `main.tex:151`):
for all $n, m \in \mathbb{Z}$ and $b \ne 0$,
$$2 F_{a,b}(n + m) = F_{a,b}(m) L_{a,b}(n) + L_{a,b}(m) F_{a,b}(n).$$ -/
theorem two_mul_genFibZ_add (a : K) {b : K} (hb : b ≠ 0) (n m : ℤ) :
    2 * genFibZ a b (n + m) =
      genFibZ a b m * genLucasZ a b n + genLucasZ a b m * genFibZ a b n := by
  have hQ : -b ≠ 0 := neg_ne_zero.mpr hb
  have h1 := lucasUZ_add_add_zpow_mul_sub_aux (P := a) hQ n m
  have h2 := lucasUZ_add_sub_zpow_mul_sub_aux (P := a) hQ n m
  simp only [← genFibZ_def, ← genLucasZ_def] at h1 h2
  linear_combination h1 + h2

/-- Equation (2) (`\label{Equa1}`, `main.tex:118`) on $\mathbb{Z}$:
for all $n, m \in \mathbb{Z}$ and $b \ne 0$,
$$F(n + m) = b F(n - 1) F(m) + F(n) F(m + 1).$$ -/
theorem genFibZ_add (a : K) {b : K} (hb : b ≠ 0) (n m : ℤ) :
    genFibZ a b (n + m) =
      b * genFibZ a b (n - 1) * genFibZ a b m + genFibZ a b n * genFibZ a b (m + 1) := by
  have hnat : ∀ k : ℕ,
      genFibZ a b (n + k) =
        b * genFibZ a b (n - 1) * genFibZ a b k + genFibZ a b n * genFibZ a b ((k : ℤ) + 1) := by
    intro k
    induction k using Nat.twoStepInduction with
    | zero => simp
    | one =>
      have hrec := genFibZ_add_two a hb (n - 1)
      rw [show n - 1 + 2 = n + 1 by ring, show n - 1 + 1 = n by ring] at hrec
      have h2 : genFibZ a b ((1 : ℤ) + 1) = a := by
        change genFib a b 2 = a
        exact genFib_two a b
      rw [Nat.cast_one, genFibZ_one, h2, hrec]
      ring
    | more k ih0 ih1 =>
      have hrec1 := genFibZ_add_two a hb (n + k)
      have hrec2 := genFibZ_add_two a hb k
      have hrec3 := genFibZ_add_two a hb ((k : ℤ) + 1)
      rw [show (n + (k : ℤ)) + 2 = n + ((k + 2 : ℕ) : ℤ) by push_cast; ring,
        show (n + (k : ℤ)) + 1 = n + ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hrec1
      rw [show (k : ℤ) + 2 = ((k + 2 : ℕ) : ℤ) by push_cast; ring,
        show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by push_cast; ring] at hrec2
      rw [show (k : ℤ) + 1 + 2 = ((k + 2 : ℕ) : ℤ) + 1 by push_cast; ring,
        show (k : ℤ) + 1 + 1 = ((k + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at hrec3
      have hcast1 : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      rw [← hcast1] at hrec3 ih0
      linear_combination hrec1 + a * ih1 + b * ih0 - b * genFibZ a b (n - 1) * hrec2 -
        genFibZ a b n * hrec3
  cases m with
  | ofNat k => exact hnat k
  | negSucc k =>
    have hback : ∀ j : ℕ,
        genFibZ a b (n - j) =
          b * genFibZ a b (n - 1) * genFibZ a b (-(j : ℤ)) +
            genFibZ a b n * genFibZ a b (-(j : ℤ) + 1) := by
      intro j
      induction j using Nat.twoStepInduction with
      | zero => simp
      | one =>
        have hFneg1 : b * genFibZ a b (-1) = 1 := by
          change b * (-LinearRecurrence.lucasU a (-b) 1 / (-b) ^ 1) = 1
          rw [LinearRecurrence.lucasU_one, pow_one]
          field_simp [hb]
        rw [Nat.cast_one, neg_add_cancel, genFibZ_zero, mul_zero, add_zero]
        calc genFibZ a b (n - 1)
          _ = genFibZ a b (n - 1) * 1 := (mul_one _).symm
          _ = genFibZ a b (n - 1) * (b * genFibZ a b (-1)) := by rw [hFneg1]
          _ = b * genFibZ a b (n - 1) * genFibZ a b (-1) := by ring
      | more j ih0 ih1 =>
        have hrec1 := genFibZ_add_two a hb (n - ((j + 2 : ℕ) : ℤ))
        have hrec2 := genFibZ_add_two a hb (-((j + 2 : ℕ) : ℤ))
        have hrec3 := genFibZ_add_two a hb (-((j + 2 : ℕ) : ℤ) + 1)
        rw [show n - ((j + 2 : ℕ) : ℤ) + 2 = n - (j : ℤ) by push_cast; ring,
          show n - ((j + 2 : ℕ) : ℤ) + 1 = n - ((j + 1 : ℕ) : ℤ) by push_cast; ring] at hrec1
        rw [show -((j + 2 : ℕ) : ℤ) + 2 = -(j : ℤ) by push_cast; ring,
          show -((j + 2 : ℕ) : ℤ) + 1 = -((j + 1 : ℕ) : ℤ) by push_cast; ring] at hrec2
        rw [show -((j + 2 : ℕ) : ℤ) + 1 + 2 = -(j : ℤ) + 1 by push_cast; ring,
          show -((j + 2 : ℕ) : ℤ) + 1 + 1 = -((j + 1 : ℕ) : ℤ) + 1 by push_cast; ring] at hrec3
        have hmul_b : b * (genFibZ a b (n - ((j + 2 : ℕ) : ℤ)) -
            (b * genFibZ a b (n - 1) * genFibZ a b (-((j + 2 : ℕ) : ℤ)) +
              genFibZ a b n * genFibZ a b (-((j + 2 : ℕ) : ℤ) + 1))) = 0 := by
          linear_combination -hrec1 + ih0 - a * ih1 + b * genFibZ a b (n - 1) * hrec2 +
            genFibZ a b n * hrec3
        rcases mul_eq_zero.mp hmul_b with hbz | hdiff
        · exact (hb hbz).elim
        · exact sub_eq_zero.mp hdiff
    have h := hback (k + 1)
    rwa [show -((k + 1 : ℕ) : ℤ) = Int.negSucc k by rw [Int.negSucc_eq]; push_cast; ring,
      show n - ((k + 1 : ℕ) : ℤ) = n + Int.negSucc k by rw [Int.negSucc_eq]; push_cast; ring] at h

/-- **Proposition 2** on $\mathbb{Z}$ (`\label{Prop2}`, `main.tex:189-216`, Johnson's identity for
all $p, q, c, d, r \in \mathbb{Z}$ with $p + q = c + d$ and $b \ne 0$):
$$F(p) F(q) - F(c) F(d) = (-b)^r \left(F(p - r) F(q - r) - F(c - r) F(d - r)\right).$$ -/
theorem genFibZ_mul_sub_genFibZ_mul (a : K) {b : K} (hb : b ≠ 0) {p q c d : ℤ} (r : ℤ)
    (hpq : p + q = c + d) :
    genFibZ a b p * genFibZ a b q - genFibZ a b c * genFibZ a b d =
      (-b) ^ r *
        (genFibZ a b (p - r) * genFibZ a b (q - r) -
          genFibZ a b (c - r) * genFibZ a b (d - r)) := by
  have hQ : -b ≠ 0 := neg_ne_zero.mpr hb
  have hstep : ∀ x y u v : ℤ, x + y = u + v →
      genFibZ a b x * genFibZ a b y - genFibZ a b u * genFibZ a b v =
        (-b) * (genFibZ a b (x - 1) * genFibZ a b (y - 1) -
          genFibZ a b (u - 1) * genFibZ a b (v - 1)) := by
    intro x y u v hxy
    have h1 := genFibZ_add a hb x (y - 1)
    have h2 := genFibZ_add a hb u (v - 1)
    rw [show x + (y - 1) = u + (v - 1) by omega, sub_add_cancel] at h1
    rw [sub_add_cancel] at h2
    linear_combination -h1 + h2
  have hnat : ∀ (k : ℕ) (x y u v : ℤ), x + y = u + v →
      genFibZ a b x * genFibZ a b y - genFibZ a b u * genFibZ a b v =
        (-b) ^ (k : ℤ) *
          (genFibZ a b (x - k) * genFibZ a b (y - k) -
            genFibZ a b (u - k) * genFibZ a b (v - k)) := by
    intro k
    induction k with
    | zero => intro x y u v _; simp
    | succ k ih =>
      intro x y u v hxy
      rw [hstep x y u v hxy, ih (x - 1) (y - 1) (u - 1) (v - 1) (by omega)]
      push_cast
      rw [zpow_add_one₀ hQ]
      ring_nf
  cases r with
  | ofNat k => exact hnat k p q c d hpq
  | negSucc k =>
    have hrev := hnat (k + 1) (p - Int.negSucc k) (q - Int.negSucc k)
      (c - Int.negSucc k) (d - Int.negSucc k) (by omega)
    have hsub1 : p - Int.negSucc k - ((k + 1 : ℕ) : ℤ) = p := by omega
    have hsub2 : q - Int.negSucc k - ((k + 1 : ℕ) : ℤ) = q := by omega
    have hsub3 : c - Int.negSucc k - ((k + 1 : ℕ) : ℤ) = c := by omega
    have hsub4 : d - Int.negSucc k - ((k + 1 : ℕ) : ℤ) = d := by omega
    rw [hsub1, hsub2, hsub3, hsub4] at hrev
    have hzpow : (-b) ^ Int.negSucc k * (-b) ^ ((k + 1 : ℕ) : ℤ) = 1 := by
      rw [← zpow_add₀ hQ, show Int.negSucc k + ((k + 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
    calc genFibZ a b p * genFibZ a b q - genFibZ a b c * genFibZ a b d
      _ = 1 * (genFibZ a b p * genFibZ a b q - genFibZ a b c * genFibZ a b d) := (one_mul _).symm
      _ = (-b) ^ Int.negSucc k * ((-b) ^ ((k + 1 : ℕ) : ℤ) *
            (genFibZ a b p * genFibZ a b q - genFibZ a b c * genFibZ a b d)) := by
          rw [← mul_assoc, hzpow]
      _ = (-b) ^ Int.negSucc k *
            (genFibZ a b (p - Int.negSucc k) * genFibZ a b (q - Int.negSucc k) -
              genFibZ a b (c - Int.negSucc k) * genFibZ a b (d - Int.negSucc k)) := by
          rw [← hrev]

/-- **Proposition 3** on $\mathbb{Z}$ (`\label{Prop3}`, `main.tex:219-250`):
for all $m, n, j \in \mathbb{Z}$ and $b \ne 0$,
$$F(m n + j) = L(m) F(m(n - 1) + j) - (-b)^m F(m(n - 2) + j).$$ -/
theorem genFibZ_mul_add (a : K) {b : K} (hb : b ≠ 0) (m n j : ℤ) :
    genFibZ a b (m * n + j) =
      genLucasZ a b m * genFibZ a b (m * (n - 1) + j) -
        (-b) ^ m * genFibZ a b (m * (n - 2) + j) := by
  have hQ : -b ≠ 0 := neg_ne_zero.mpr hb
  have h := lucasUZ_add_add_zpow_mul_sub_aux (P := a) hQ (m * (n - 1) + j) m
  rw [show m * (n - 1) + j + m = m * n + j by ring,
    show m * (n - 1) + j - m = m * (n - 2) + j by ring] at h
  simp only [← genFibZ_def, ← genLucasZ_def] at h
  linear_combination h

/-- **Proposition 4** on $\mathbb{Z}$ (`\label{Prop4}`, `main.tex:252-264`):
for all $n, m, j \in \mathbb{Z}$ and $b \ne 0$,
$$F(n + j) F(m) - F(j) F(n + m) = (-b)^j F(n) F(m - j).$$ -/
theorem genFibZ_add_mul_sub_genFibZ_mul_add (a : K) {b : K} (hb : b ≠ 0) (n m j : ℤ) :
    genFibZ a b (n + j) * genFibZ a b m - genFibZ a b j * genFibZ a b (n + m) =
      (-b) ^ j * genFibZ a b n * genFibZ a b (m - j) := by
  have h := genFibZ_mul_sub_genFibZ_mul a hb (p := n + j) (q := m) (c := j) (d := n + m) j (by ring)
  rw [add_sub_cancel_right, sub_self, genFibZ_zero, zero_mul, sub_zero] at h
  linear_combination h

end Field

end Papers.arxiv_2406_02937
