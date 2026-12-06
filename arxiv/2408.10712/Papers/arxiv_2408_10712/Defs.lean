module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Prosper Kaggwa, "Perrin
   numbers that are palindromic concatenations of two repdigits", arXiv:2408.10712,
   https://arxiv.org/abs/2408.10712, DOI: https://doi.org/10.5281/zenodo.13886753. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import PaperLib.Data.Nat.Repdigit

/-!
# Core Definitions for `arXiv:2408.10712`

Defines the Perrin sequence $\{P_n\}_{n \ge 0}$, base-10 palindromic concatenations of two
repdigits (both the symmetric three-block form $\overline{d_1^\ell d_2^m d_1^\ell}$ of (1.1) and
the literal two-block concatenation form), the characteristic polynomial $X^3 - X - 1$, its unique
real root $\alpha$ (the plastic constant), its complex conjugate roots $\beta, \gamma$, the Binet
error term $e(n) = P_n - \alpha^n$, and the cubic number field $\mathbb{Q}(\alpha) \subseteq
\mathbb{R}$.
-/

namespace Papers.arxiv_2408_10712

open Polynomial

public section

/-! ### 1. The Perrin Sequence -/

/-- The Perrin sequence $\{P_n\}_{n \ge 0}$ defined by $P_0 = 3$, $P_1 = 0$, $P_2 = 2$, and
$P_{n+3} = P_{n+1} + P_n$ for all $n \ge 0$. -/
def perrin : ℕ → ℕ
  | 0 => 3
  | 1 => 0
  | 2 => 2
  | n + 3 => perrin (n + 1) + perrin n

/-- Definitional equation for `perrin`. -/
theorem perrin_def (n : ℕ) :
    perrin n = match n with
      | 0 => 3
      | 1 => 0
      | 2 => 2
      | k + 3 => perrin (k + 1) + perrin k := by
  rcases n with _ | _ | _ | k <;> rfl

/-- $P_0 = 3$. -/
@[simp]
theorem perrin_zero : perrin 0 = 3 := by rfl

/-- $P_1 = 0$. -/
@[simp]
theorem perrin_one : perrin 1 = 0 := by rfl

/-- $P_2 = 2$. -/
@[simp]
theorem perrin_two : perrin 2 = 2 := by rfl

/-- Recurrence relation $P_{n+3} = P_{n+1} + P_n$. -/
@[simp]
theorem perrin_add_three (n : ℕ) : perrin (n + 3) = perrin (n + 1) + perrin n := by rfl

/-- $P_{11} = 22$. -/
theorem perrin_eleven : perrin 11 = 22 := by
  decide

/-! ### 2. Palindromic Concatenations of Two Repdigits -/

/-- The base-10 integer formed by the symmetric concatenation
$\overline{\underbrace{d_1 \dots d_1}_{\ell}\underbrace{d_2 \dots d_2}_{m}
\underbrace{d_1 \dots d_1}_{\ell}}$, expressed using `Nat.repunit 10`. -/
def palindromicRepdigitConcat (d₁ d₂ l m : ℕ) : ℕ :=
  d₁ * Nat.repunit 10 l * 10 ^ (l + m) + d₂ * Nat.repunit 10 m * 10 ^ l + d₁ * Nat.repunit 10 l

/-- Definitional equation for `palindromicRepdigitConcat`. -/
theorem palindromicRepdigitConcat_def (d₁ d₂ l m : ℕ) :
    palindromicRepdigitConcat d₁ d₂ l m =
      d₁ * Nat.repunit 10 l * 10 ^ (l + m) + d₂ * Nat.repunit 10 m * 10 ^ l +
        d₁ * Nat.repunit 10 l := by rfl

/-- At `m = 0`, `palindromicRepdigitConcat d₁ d₂ l 0` reduces to the $2\ell$-digit repdigit
$d_1 \cdot \mathrm{repunit}_{10}(2\ell)$. -/
theorem palindromicRepdigitConcat_zero_right (d₁ d₂ l : ℕ) :
    palindromicRepdigitConcat d₁ d₂ l 0 = d₁ * Nat.repunit 10 (2 * l) := by
  rw [palindromicRepdigitConcat_def, Nat.repunit_zero]
  have hrep : Nat.repunit 10 (2 * l) = Nat.repunit 10 l + 10 ^ l * Nat.repunit 10 l := by
    rw [two_mul, Nat.repunit_add]
  rw [hrep]
  ring

/-- `palindromicRepdigitConcat 2 d₂ 1 0 = 22` for any middle digit `d₂`. -/
theorem palindromicRepdigitConcat_two_one_zero (d₂ : ℕ) :
    palindromicRepdigitConcat 2 d₂ 1 0 = 22 := by
  rw [palindromicRepdigitConcat_zero_right]
  decide

/-- Cleared-denominator integer form of a symmetric palindromic concatenation of two repdigits:
$$9 \cdot \mathrm{palindromicRepdigitConcat}(d_1, d_2, \ell, m)
  = d_1 \cdot 10^{2\ell + m} - (d_1 - d_2) \cdot 10^{\ell + m}
    + (d_1 - d_2) \cdot 10^\ell - d_1.$$ -/
theorem nine_mul_palindromicRepdigitConcat_int (d₁ d₂ l m : ℕ) :
    (9 : ℤ) * (palindromicRepdigitConcat d₁ d₂ l m : ℤ) =
      (d₁ : ℤ) * 10 ^ (2 * l + m) - ((d₁ : ℤ) - (d₂ : ℤ)) * 10 ^ (l + m) +
        ((d₁ : ℤ) - (d₂ : ℤ)) * 10 ^ l - (d₁ : ℤ) := by
  rw [palindromicRepdigitConcat_def]
  have hrl : (9 : ℤ) * (Nat.repunit 10 l : ℤ) = (10 : ℤ) ^ l - 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.sub_one_mul_repunit 10 l)
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow l 10 (by decide))] at h
    push_cast at h
    simpa using h
  have hrm : (9 : ℤ) * (Nat.repunit 10 m : ℤ) = (10 : ℤ) ^ m - 1 := by
    have h := congrArg (Nat.cast (R := ℤ)) (Nat.sub_one_mul_repunit 10 m)
    rw [Nat.cast_mul, Nat.cast_sub (Nat.one_le_pow m 10 (by decide))] at h
    push_cast at h
    simpa using h
  have hpow1 : (10 : ℤ) ^ (2 * l + m) = (10 : ℤ) ^ l * (10 : ℤ) ^ (l + m) := by
    rw [← pow_add]
    congr 1
    omega
  have hpow2 : (10 : ℤ) ^ (l + m) = (10 : ℤ) ^ m * (10 : ℤ) ^ l := by
    rw [← pow_add]
    congr 1
    omega
  push_cast
  calc
    9 * ((d₁ : ℤ) * (Nat.repunit 10 l : ℤ) * 10 ^ (l + m) +
        (d₂ : ℤ) * (Nat.repunit 10 m : ℤ) * 10 ^ l + (d₁ : ℤ) * (Nat.repunit 10 l : ℤ))
      = (d₁ : ℤ) * (9 * (Nat.repunit 10 l : ℤ)) * 10 ^ (l + m) +
          (d₂ : ℤ) * (9 * (Nat.repunit 10 m : ℤ)) * 10 ^ l +
          (d₁ : ℤ) * (9 * (Nat.repunit 10 l : ℤ)) := by ring
    _ = (d₁ : ℤ) * (10 ^ l - 1) * 10 ^ (l + m) +
          (d₂ : ℤ) * (10 ^ m - 1) * 10 ^ l + (d₁ : ℤ) * (10 ^ l - 1) := by rw [hrl, hrm]
    _ = (d₁ : ℤ) * (10 ^ l * 10 ^ (l + m)) - (d₁ : ℤ) * 10 ^ (l + m) +
          (d₂ : ℤ) * (10 ^ m * 10 ^ l) - (d₂ : ℤ) * 10 ^ l +
          (d₁ : ℤ) * 10 ^ l - (d₁ : ℤ) := by ring
    _ = (d₁ : ℤ) * 10 ^ (2 * l + m) - ((d₁ : ℤ) - (d₂ : ℤ)) * 10 ^ (l + m) +
          ((d₁ : ℤ) - (d₂ : ℤ)) * 10 ^ l - (d₁ : ℤ) := by rw [hpow1, hpow2]; ring

/-- Real-valued closed form for `palindromicRepdigitConcat d₁ d₂ l m`. -/
theorem palindromicRepdigitConcat_real (d₁ d₂ l m : ℕ) :
    (palindromicRepdigitConcat d₁ d₂ l m : ℝ) =
      ((d₁ : ℝ) * (10 : ℝ) ^ (2 * l + m) - ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ (l + m) +
        ((d₁ : ℝ) - (d₂ : ℝ)) * (10 : ℝ) ^ l - (d₁ : ℝ)) / 9 := by
  have h := congrArg (Int.cast (R := ℝ)) (nine_mul_palindromicRepdigitConcat_int d₁ d₂ l m)
  push_cast at h
  linarith

/-- Base-10 digit list of `palindromicRepdigitConcat d₁ d₂ l m` (little-endian, matching
`Nat.digits 10`). -/
theorem digits_palindromicRepdigitConcat {d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l) :
    Nat.digits 10 (palindromicRepdigitConcat d₁ d₂ l m) =
      List.replicate l d₁ ++ List.replicate m d₂ ++ List.replicate l d₁ := by
  let L := List.replicate l d₁ ++ List.replicate m d₂ ++ List.replicate l d₁
  have hval : Nat.ofDigits 10 L = palindromicRepdigitConcat d₁ d₂ l m := by
    simp only [L, Nat.ofDigits_append, Nat.ofDigits_replicate, List.length_append,
      List.length_replicate, palindromicRepdigitConcat_def]
    ring
  rw [← hval]
  refine Nat.digits_ofDigits 10 (by decide) L ?_ ?_
  · intro x hx
    simp only [L, List.mem_append, List.mem_replicate] at hx
    rcases hx with (⟨_, rfl⟩ | ⟨_, rfl⟩) | ⟨_, rfl⟩ <;> omega
  · intro hne
    have hlast : L.getLast hne = d₁ := by
      have hrep_ne : List.replicate l d₁ ≠ [] := by
        simp [List.replicate_eq_nil_iff]
        omega
      simp only [L, List.getLast_append_of_ne_nil _ hrep_ne]
      exact List.getLast_replicate hrep_ne
    rw [hlast]
    omega

/-- Every `palindromicRepdigitConcat d₁ d₂ l m` with $1 \le d_1 \le 9$, $d_2 \le 9$, and
$\ell \ge 1$ is a base-10 palindrome. -/
theorem digits_reverse_palindromicRepdigitConcat {d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l) :
    (Nat.digits 10 (palindromicRepdigitConcat d₁ d₂ l m)).reverse =
      Nat.digits 10 (palindromicRepdigitConcat d₁ d₂ l m) := by
  rw [digits_palindromicRepdigitConcat hd₁ hd₁9 hd₂9 hl]
  simp [List.reverse_append, List.append_assoc]

/-- Exact decimal magnitude bounds for `palindromicRepdigitConcat`:
$10^{2\ell + m - 1} \le N < 10^{2\ell + m}$. -/
theorem pow_le_palindromicRepdigitConcat_lt {d₁ d₂ l m : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₁9 : d₁ ≤ 9) (hd₂9 : d₂ ≤ 9) (hl : 1 ≤ l) :
    10 ^ (2 * l + m - 1) ≤ palindromicRepdigitConcat d₁ d₂ l m ∧
      palindromicRepdigitConcat d₁ d₂ l m < 10 ^ (2 * l + m) := by
  have hdig := digits_palindromicRepdigitConcat (m := m) hd₁ hd₁9 hd₂9 hl
  have hlen : (Nat.digits 10 (palindromicRepdigitConcat d₁ d₂ l m)).length = 2 * l + m := by
    rw [hdig]
    simp
    omega
  have hpos : 0 < palindromicRepdigitConcat d₁ d₂ l m := by
    rw [palindromicRepdigitConcat_def]
    have hrep : 1 ≤ Nat.repunit 10 l := Nat.repunit_pos 10 hl
    have hmul : 1 ≤ d₁ * Nat.repunit 10 l := Nat.mul_pos hd₁ hrep
    omega
  constructor
  · have h := Nat.base_pow_length_digits_le 10 (palindromicRepdigitConcat d₁ d₂ l m)
      (by decide) hpos.ne'
    rw [hlen, show 2 * l + m = (2 * l + m - 1) + 1 by omega, pow_succ'] at h
    omega
  · have h := Nat.lt_base_pow_length_digits (b := 10) (by decide)
      (m := palindromicRepdigitConcat d₁ d₂ l m)
    simpa [hlen] using h

/-- A natural number $N$ is a palindromic concatenation of two repdigits (allowing $m = 0$ so
even-length repdigits such as $22 = \overline{2}\,\overline{2}$ are included, as well as all
three-block palindromes $\overline{d_1^\ell d_2^m d_1^\ell}$ with $\ell \ge 1, m \ge 1$). -/
def IsPalindromicConcatTwoRepdigits (N : ℕ) : Prop :=
  ∃ d₁ d₂ l m : ℕ, 1 ≤ d₁ ∧ d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ 1 ≤ l ∧
    N = palindromicRepdigitConcat d₁ d₂ l m

/-- Definitional characterization of `IsPalindromicConcatTwoRepdigits`. -/
@[simp]
theorem isPalindromicConcatTwoRepdigits_iff {N : ℕ} :
    IsPalindromicConcatTwoRepdigits N ↔
      ∃ d₁ d₂ l m : ℕ, 1 ≤ d₁ ∧ d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ 1 ≤ l ∧
        N = palindromicRepdigitConcat d₁ d₂ l m := Iff.rfl

/-- A natural number $N$ is a literal two-block palindromic concatenation of two base-10 repdigits
(a leading nonempty repdigit $\overline{d_1 \dots d_1}$ with $1 \le d_1 \le 9$ followed by a
second nonempty block $\overline{d_2 \dots d_2}$ with $0 \le d_2 \le 9$, whose base-10 digit
representation is palindromic). -/
def IsPalindromicTwoBlockConcat (N : ℕ) : Prop :=
  ∃ d₁ d₂ k₁ k₂ : ℕ, 1 ≤ d₁ ∧ d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ ∧
    N = d₁ * Nat.repunit 10 k₁ * 10 ^ k₂ + d₂ * Nat.repunit 10 k₂ ∧
    (Nat.digits 10 N).reverse = Nat.digits 10 N

/-- Definitional characterization of `IsPalindromicTwoBlockConcat`. -/
@[simp]
theorem isPalindromicTwoBlockConcat_iff {N : ℕ} :
    IsPalindromicTwoBlockConcat N ↔
      ∃ d₁ d₂ k₁ k₂ : ℕ, 1 ≤ d₁ ∧ d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ 1 ≤ k₁ ∧ 1 ≤ k₂ ∧
        N = d₁ * Nat.repunit 10 k₁ * 10 ^ k₂ + d₂ * Nat.repunit 10 k₂ ∧
        (Nat.digits 10 N).reverse = Nat.digits 10 N := Iff.rfl

/-- Every literal two-block palindromic concatenation of two repdigits is a
`palindromicRepdigitConcat` with $\ell \ge 1$ and $m \ge 0$. -/
theorem IsPalindromicTwoBlockConcat.to_isPalindromicConcatTwoRepdigits {N : ℕ}
    (h : IsPalindromicTwoBlockConcat N) : IsPalindromicConcatTwoRepdigits N := by
  rcases h with ⟨d₁, d₂, k₁, k₂, hd₁, hd₁9, hd₂9, hk₁, hk₂, rfl, hpal⟩
  let L := List.replicate k₂ d₂ ++ List.replicate k₁ d₁
  have hof : Nat.ofDigits 10 L = d₁ * Nat.repunit 10 k₁ * 10 ^ k₂ + d₂ * Nat.repunit 10 k₂ := by
    simp only [L, Nat.ofDigits_append, Nat.ofDigits_replicate, List.length_replicate]
    ring
  have hdig : Nat.digits 10 (d₁ * Nat.repunit 10 k₁ * 10 ^ k₂ + d₂ * Nat.repunit 10 k₂) = L := by
    rw [← hof]
    refine Nat.digits_ofDigits 10 (by decide) L ?_ ?_
    · intro x hx
      simp only [L, List.mem_append, List.mem_replicate] at hx
      rcases hx with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> omega
    · intro hne
      have hk1_ne : List.replicate k₁ d₁ ≠ [] := by
        simp [List.replicate_eq_nil_iff]
        omega
      have hlast : L.getLast hne = d₁ := by
        simp only [L, List.getLast_append_of_ne_nil _ hk1_ne]
        exact List.getLast_replicate hk1_ne
      rw [hlast]
      omega
  have hne : L ≠ [] := by
    simp [L, List.replicate_eq_nil_iff]
    omega
  have hhead : L.head hne = d₂ := by
    have hk2_ne : List.replicate k₂ d₂ ≠ [] := by
      simp [List.replicate_eq_nil_iff]
      omega
    simp only [L, List.head_append_of_ne_nil hk2_ne]
    exact List.head_replicate hk2_ne
  have hlast : L.getLast hne = d₁ := by
    have hk1_ne : List.replicate k₁ d₁ ≠ [] := by
      simp [List.replicate_eq_nil_iff]
      omega
    simp only [L, List.getLast_append_of_ne_nil _ hk1_ne]
    exact List.getLast_replicate hk1_ne
  have hd_eq : d₁ = d₂ := by
    have hrev : L.reverse = L := by rwa [hdig] at hpal
    have h1 : L.head hne = L.getLast hne := by
      have hhead_rev : L.reverse.head (by simp [hne]) = L.getLast hne := List.head_reverse _
      rw [← hhead_rev]
      simp [hrev]
    rw [hhead, hlast] at h1
    exact h1.symm
  subst hd_eq
  refine ⟨d₁, d₁, 1, k₁ + k₂ - 2, hd₁, hd₁9, hd₁9, le_rfl, ?_⟩
  have hsum : d₁ * Nat.repunit 10 k₁ * 10 ^ k₂ + d₁ * Nat.repunit 10 k₂ =
      d₁ * Nat.repunit 10 (k₁ + k₂) := by
    rw [add_comm k₁ k₂, Nat.repunit_add]
    ring
  rw [hsum, palindromicRepdigitConcat_def]
  have hrep1 : Nat.repunit 10 1 = 1 := Nat.repunit_one 10
  have hcomb : 1 + (k₁ + k₂ - 2) + 1 = k₁ + k₂ := by omega
  have hrep_split : Nat.repunit 10 (k₁ + k₂) =
      Nat.repunit 10 1 + 10 ^ 1 * (Nat.repunit 10 (k₁ + k₂ - 2) +
        10 ^ (k₁ + k₂ - 2) * Nat.repunit 10 1) := by
    conv_lhs => rw [← hcomb]
    rw [show 1 + (k₁ + k₂ - 2) + 1 = 1 + ((k₁ + k₂ - 2) + 1) by omega]
    rw [Nat.repunit_add, Nat.repunit_add]
  rw [hrep_split, hrep1]
  have hpow : 10 ^ (1 + (k₁ + k₂ - 2)) = 10 ^ 1 * 10 ^ (k₁ + k₂ - 2) := pow_add 10 1 _
  rw [hpow]
  ring

/-- A solution $(n, d_1, d_2, \ell, m)$ to the Diophantine equation (1.1) with strict block lengths
$\ell \ge 1$ and $m \ge 1$. -/
def IsPerrinSolution (n d₁ d₂ l m : ℕ) : Prop :=
  1 ≤ d₁ ∧ d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ 1 ≤ l ∧ 1 ≤ m ∧
    perrin n = palindromicRepdigitConcat d₁ d₂ l m

/-- Definitional characterization of `IsPerrinSolution`. -/
@[simp]
theorem isPerrinSolution_iff {n d₁ d₂ l m : ℕ} :
    IsPerrinSolution n d₁ d₂ l m ↔
      1 ≤ d₁ ∧ d₁ ≤ 9 ∧ d₂ ≤ 9 ∧ 1 ≤ l ∧ 1 ≤ m ∧
        perrin n = palindromicRepdigitConcat d₁ d₂ l m := Iff.rfl

/-! ### 3. Characteristic Polynomial, Plastic Constant, and Binet Roots -/

/-- The characteristic polynomial $\phi(X) = X^3 - X - 1 \in \mathbb{Q}[X]$ of the Perrin
sequence. -/
noncomputable def perrinCharPoly : ℚ[X] :=
  X ^ 3 - X - 1

/-- Definitional equation for `perrinCharPoly`. -/
theorem perrinCharPoly_def : perrinCharPoly = X ^ 3 - X - 1 := by rfl

/-- The unique real root $\alpha \approx 1.3247179572\dots$ (plastic constant) of $X^3 - X - 1$,
defined explicitly via the corrected Cardano formula
$\alpha = \frac{\sqrt[3]{108 + 12\sqrt{69}} + \sqrt[3]{108 - 12\sqrt{69}}}{6}$. -/
noncomputable def plasticAlpha : ℝ :=
  ((108 + 12 * Real.sqrt 69 : ℝ) ^ ((1 : ℝ) / 3) +
    (108 - 12 * Real.sqrt 69 : ℝ) ^ ((1 : ℝ) / 3)) / 6

/-- Definitional equation for `plasticAlpha`. -/
theorem plasticAlpha_def :
    plasticAlpha =
      ((108 + 12 * Real.sqrt 69 : ℝ) ^ ((1 : ℝ) / 3) +
        (108 - 12 * Real.sqrt 69 : ℝ) ^ ((1 : ℝ) / 3)) / 6 := by rfl

/-- The complex root $\beta = -\frac{\alpha}{2} + i \frac{\sqrt{3\alpha^2 - 4}}{2}$ of
$X^3 - X - 1$. -/
noncomputable def plasticBeta : ℂ :=
  ⟨-(plasticAlpha / 2), Real.sqrt (3 * plasticAlpha ^ 2 - 4) / 2⟩

/-- Definitional equation for `plasticBeta`. -/
theorem plasticBeta_def :
    plasticBeta = ⟨-(plasticAlpha / 2), Real.sqrt (3 * plasticAlpha ^ 2 - 4) / 2⟩ := by rfl

/-- The complex conjugate root $\gamma = \overline{\beta}$ of $X^3 - X - 1$. -/
noncomputable def plasticGamma : ℂ :=
  starRingEnd ℂ plasticBeta

/-- Definitional equation for `plasticGamma`. -/
theorem plasticGamma_def : plasticGamma = starRingEnd ℂ plasticBeta := by rfl

/-- The Binet error term $e(n) := P_n - \alpha^n$. -/
noncomputable def perrinError (n : ℕ) : ℝ :=
  (perrin n : ℝ) - plasticAlpha ^ n

/-- Definitional equation for `perrinError`. -/
theorem perrinError_def (n : ℕ) : perrinError n = (perrin n : ℝ) - plasticAlpha ^ n := by rfl

/-- The cubic number field $\mathbb{Q}(\alpha)$ as an intermediate field of
$\mathbb{R}/\mathbb{Q}$. -/
noncomputable def plasticField : IntermediateField ℚ ℝ :=
  IntermediateField.adjoin ℚ {plasticAlpha}

/-- Definitional equation for `plasticField`. -/
theorem plasticField_def : plasticField = IntermediateField.adjoin ℚ {plasticAlpha} := by rfl

/-- `plasticAlpha` belongs to `plasticField`. -/
theorem plasticAlpha_mem_plasticField : plasticAlpha ∈ plasticField := by
  rw [plasticField_def]
  exact IntermediateField.subset_adjoin ℚ {plasticAlpha} (Set.mem_singleton _)

end

end Papers.arxiv_2408_10712
