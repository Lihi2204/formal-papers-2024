module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, Evan Chen, "Report on the 12th
   Annual USA Junior Mathematical Olympiad", arXiv:2406.11094 (v1),
   https://arxiv.org/abs/2406.11094v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.PNat.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Functional Equation $f(a^2 + b^2) = f(a)f(b)$ and $f(a^2) = f(a)^2$ on Positive Integers

Formalization of the first problem (proposed by Vincent Huang) and its official solution from
Bela Bajnok and Evan Chen, *Report on the 12th Annual USA Junior Mathematical Olympiad*
(`arXiv:2406.11094v1`).

## Main declarations

- `Papers.arxiv_2406_11094.problem1_iff`: classification of all functions $f : \mathbb{N}^+ \to
  \mathbb{N}^+$ satisfying $f(a^2 + b^2) = f(a) f(b)$ and $f(a^2) = f(a)^2$ for all
  $a, b \in \mathbb{N}^+$, showing that the constant function $f(n) = 1$ is the unique solution.
- `Papers.arxiv_2406_11094.problem1_nat_iff`: equivalent formulation for functions
  $f : \mathbb{N} \to \mathbb{N}$ mapping positive integers to positive integers.

## Source correspondence

- `JMO_CMJ_09_10.tex`, lines 58–76 (Problem 1 and Solution).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_11094

private lemma f_one_eq_one (f : ℕ+ → ℕ+) (hsq : ∀ a : ℕ+, f (a ^ 2) = f a ^ 2) : f 1 = 1 := by
  have h1 : f 1 = f 1 ^ 2 := by
    simpa only [one_pow] using hsq 1
  have h2 : (f 1 : ℕ) * 1 = (f 1 : ℕ) * (f 1 : ℕ) := by
    have := congrArg PNat.val h1
    simpa only [mul_one, PNat.pow_coe, PNat.mul_coe, sq] using this
  exact PNat.eq (Nat.eq_of_mul_eq_mul_left (f 1).pos h2.symm)

private lemma f_two_eq_one (f : ℕ+ → ℕ+)
    (hadd : ∀ a b : ℕ+, f (a ^ 2 + b ^ 2) = f a * f b)
    (hsq : ∀ a : ℕ+, f (a ^ 2) = f a ^ 2) : f 2 = 1 := by
  have h2 : (2 : ℕ+) = 1 ^ 2 + 1 ^ 2 := by decide
  rw [h2, hadd 1 1, f_one_eq_one f hsq, mul_one]

private lemma pnat_sub_sq_coe {u v : ℕ+} (hvu : v < u) :
    ((u ^ 2 - v ^ 2 : ℕ+) : ℕ) = (u : ℕ) ^ 2 - (v : ℕ) ^ 2 := by
  have hlt : v ^ 2 < u ^ 2 := by
    rw [← PNat.coe_lt_coe, PNat.pow_coe, PNat.pow_coe]
    exact Nat.pow_lt_pow_left hvu (by decide)
  rw [PNat.sub_coe, ite_eq_left_iff.mpr (fun h ↦ absurd hlt h), PNat.pow_coe, PNat.pow_coe]

private lemma pnat_pythagorean_triple {u v : ℕ+} (hvu : v < u) :
    (u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2 = (u ^ 2 + v ^ 2) ^ 2 := by
  apply PNat.eq
  have hlt : (v : ℕ) ^ 2 < (u : ℕ) ^ 2 := Nat.pow_lt_pow_left hvu (by decide)
  simp only [PNat.add_coe, PNat.pow_coe, PNat.mul_coe, PNat.val_ofNat, pnat_sub_sq_coe hvu]
  zify [Nat.le_of_lt hlt]
  ring

private lemma f_pythagorean_product (f : ℕ+ → ℕ+)
    (hadd : ∀ a b : ℕ+, f (a ^ 2 + b ^ 2) = f a * f b)
    (hsq : ∀ a : ℕ+, f (a ^ 2) = f a ^ 2)
    {u v : ℕ+} (hvu : v < u) :
    f (u ^ 2 - v ^ 2) * f (2 * u * v) = (f u * f v) ^ 2 := by
  calc
    f (u ^ 2 - v ^ 2) * f (2 * u * v)
      = f ((u ^ 2 - v ^ 2) ^ 2 + (2 * u * v) ^ 2) := (hadd _ _).symm
    _ = f ((u ^ 2 + v ^ 2) ^ 2) := by rw [pnat_pythagorean_triple hvu]
    _ = f (u ^ 2 + v ^ 2) ^ 2 := hsq _
    _ = (f u * f v) ^ 2 := by rw [hadd u v]

private lemma f_eq_one_of_pythagorean (f : ℕ+ → ℕ+)
    (hadd : ∀ a b : ℕ+, f (a ^ 2 + b ^ 2) = f a * f b)
    (hsq : ∀ a : ℕ+, f (a ^ 2) = f a ^ 2)
    {u v : ℕ+} (hvu : v < u) (hu : f u = 1) (hv : f v = 1) :
    f (u ^ 2 - v ^ 2) = 1 ∧ f (2 * u * v) = 1 := by
  have hprod : (f (u ^ 2 - v ^ 2) : ℕ) * (f (2 * u * v) : ℕ) = 1 := by
    have h := congrArg PNat.val (f_pythagorean_product f hadd hsq hvu)
    simpa only [PNat.mul_coe, hu, hv, mul_one, one_pow, PNat.one_coe] using h
  exact ⟨PNat.eq (Nat.eq_one_of_mul_eq_one_right hprod),
    PNat.eq (Nat.eq_one_of_mul_eq_one_left hprod)⟩

private lemma f_eq_one_of_functional_eq (f : ℕ+ → ℕ+)
    (hadd : ∀ a b : ℕ+, f (a ^ 2 + b ^ 2) = f a * f b)
    (hsq : ∀ a : ℕ+, f (a ^ 2) = f a ^ 2) :
    ∀ n : ℕ+, f n = 1 := by
  intro n
  obtain ⟨m, hm⟩ := n
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rcases eq_or_ne m 1 with rfl | hm1
    · have hn : (⟨1, hm⟩ : ℕ+) = (1 : ℕ+) := PNat.eq rfl
      rw [hn]
      exact f_one_eq_one f hsq
    rcases eq_or_ne m 2 with rfl | hm2
    · have hn : (⟨2, hm⟩ : ℕ+) = (2 : ℕ+) := PNat.eq rfl
      rw [hn]
      exact f_two_eq_one f hadd hsq
    have hm3 : 3 ≤ m := by omega
    rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hk2 : 2 ≤ k := by omega
      let u : ℕ+ := ⟨k, by omega⟩
      let v : ℕ+ := 1
      have hvu : v < u := by
        change (1 : ℕ) < k
        omega
      have hu : f u = 1 := ih k (by omega) u.2
      have hv : f v = 1 := f_one_eq_one f hsq
      have h2uv : 2 * u * v = ⟨k + k, hm⟩ := by
        apply PNat.eq
        change 2 * k * 1 = k + k
        omega
      rw [← h2uv]
      exact (f_eq_one_of_pythagorean f hadd hsq hvu hu hv).2
    · have hk1 : 1 ≤ k := by omega
      let u : ℕ+ := ⟨k + 1, by omega⟩
      let v : ℕ+ := ⟨k, by omega⟩
      have hvu : v < u := by
        change k < k + 1
        omega
      have hu : f u = 1 := ih (k + 1) (by omega) u.2
      have hv : f v = 1 := ih k (by omega) v.2
      have hdiff : u ^ 2 - v ^ 2 = ⟨2 * k + 1, hm⟩ := by
        apply PNat.eq
        rw [pnat_sub_sq_coe hvu]
        change (k + 1) ^ 2 - k ^ 2 = 2 * k + 1
        have hle : k ^ 2 ≤ (k + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        zify [hle]
        ring
      rw [← hdiff]
      exact (f_eq_one_of_pythagorean f hadd hsq hvu hu hv).1

/-- Classification of functions $f : \mathbb{N}^+ \to \mathbb{N}^+$ satisfying
$f(a^2 + b^2) = f(a) f(b)$ and $f(a^2) = f(a)^2$ for all positive integers $a, b$:
the only solution is the constant function $f(n) = 1$. -/
theorem problem1_iff (f : ℕ+ → ℕ+) :
    ((∀ a b : ℕ+, f (a ^ 2 + b ^ 2) = f a * f b) ∧ ∀ a : ℕ+, f (a ^ 2) = f a ^ 2) ↔
      ∀ n : ℕ+, f n = 1 := by
  constructor
  · rintro ⟨hadd, hsq⟩
    exact f_eq_one_of_functional_eq f hadd hsq
  · intro hconst
    exact ⟨fun a b ↦ by simp [hconst], fun a ↦ by simp [hconst]⟩

/-- Equivalent formulation on $\mathbb{N}$ for functions $f : \mathbb{N} \to \mathbb{N}$
sending positive integers to positive integers: $f(a^2 + b^2) = f(a) f(b)$ and
$f(a^2) = f(a)^2$ for all $a, b > 0$ holds if and only if $f(n) = 1$ for all $n > 0$. -/
theorem problem1_nat_iff (f : ℕ → ℕ) (hpos : ∀ n : ℕ, 0 < n → 0 < f n) :
    ((∀ a b : ℕ, 0 < a → 0 < b → f (a ^ 2 + b ^ 2) = f a * f b) ∧
      ∀ a : ℕ, 0 < a → f (a ^ 2) = f a ^ 2) ↔
    ∀ n : ℕ, 0 < n → f n = 1 := by
  let g : ℕ+ → ℕ+ := fun n ↦ ⟨f n.1, hpos n.1 n.2⟩
  have hiff : ((∀ a b : ℕ, 0 < a → 0 < b → f (a ^ 2 + b ^ 2) = f a * f b) ∧
        ∀ a : ℕ, 0 < a → f (a ^ 2) = f a ^ 2) ↔
      ((∀ a b : ℕ+, g (a ^ 2 + b ^ 2) = g a * g b) ∧ ∀ a : ℕ+, g (a ^ 2) = g a ^ 2) := by
    constructor
    · rintro ⟨hadd, hsq⟩
      refine ⟨fun a b ↦ PNat.eq ?_, fun a ↦ PNat.eq ?_⟩
      · exact hadd a.1 b.1 a.2 b.2
      · exact hsq a.1 a.2
    · rintro ⟨hadd, hsq⟩
      refine ⟨fun a b ha hb ↦ ?_, fun a ha ↦ ?_⟩
      · exact congrArg PNat.val (hadd ⟨a, ha⟩ ⟨b, hb⟩)
      · exact congrArg PNat.val (hsq ⟨a, ha⟩)
  rw [hiff, problem1_iff g]
  constructor
  · intro hg n hn
    exact congrArg PNat.val (hg ⟨n, hn⟩)
  · intro hf n
    exact PNat.eq (hf n.1 n.2)

end Papers.arxiv_2406_11094
