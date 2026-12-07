module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jamshid Saeidian, Bahareh Nouri, "A new
   Representation of $\alpha$-Bernstein Operators", arXiv:2407.16175 (v1),
   https://arxiv.org/abs/2407.16175v1. Original paper copyright (c) 2024 Jamshid Saeidian,
   Bahareh Nouri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Data.Matrix.Basic

/-!
# Recursive Representation of $\alpha$-Bernstein Polynomials

Formalization of Sections 1–3 of Saeidian and Nouri (`arXiv:2407.16175v1`), constructing general
order-two starting Bernstein-like bases and recursive higher-order bases, proving partition of unity
and symmetry, establishing equivalence between the recursive $\alpha$-Bernstein basis and Chen's
explicit binomial formula, deriving the order-reduction and matrix representations, and proving
nonnegativity (with sharpness outside $\alpha \in [0, 1]$), partition of unity, symmetry, and
endpoint interpolation.

## Main declarations
- `alphaBernstein`, `alphaBernstein_eval_eq_chen_formula`, `alphaBernsteinOperator`,
  `alphaBernsteinContinuous`, `alphaBernsteinApprox`, `alphaBernsteinPosLinearMap`.
- `bernsteinLikeIter`, `bernsteinLikeIterFrom`, `startingBernsteinBasis2`, `bernsteinLikeBasis`,
  `bernsteinLikeBasis_sum_eq_one`, `bernsteinLikeBasis_symm`, `bernsteinLikeBasis_classical_eq`,
  `sqStartingPhi`, `sqBasis`, `sqBasis_nonneg`.
- `alphaStartingBasis`, `alphaRecBasis`, `alphaRecPoly`, `alphaRecPoly_eq_alphaBernstein`,
  `alphaRecBasis_eq_alphaBernstein_eval`, `recursiveBasis_eq_sum_bernstein`,
  `bernsteinLikeIterFrom_eq_sum_bernstein`, `bernsteinLikeIterFrom_eq_sum_bernstein_init`,
  `bernsteinLikeIter_eq_sum_bernstein`, `alphaRecBasis_eq_sum_bernstein`,
  `alphaBernsteinTransitionMatrix`, `alphaBernsteinTransitionMatrix_mulVec`,
  `alphaRecBasis_nonneg`, `alphaRecBasis_sum_eq_one`, `alphaRecBasis_symm`,
  `alphaRecBasis_eval_zero`, `alphaRecBasis_eval_one`.

## Source correspondence
- `EtaBasis19112023.tex` (`arXiv:2407.16175v1`):
  Definition 1 (Eq. (1)), Definition 2 (Eqs. (2)–(3)), Lemma 1, Examples 1–2,
  Eq. (4), Theorem 1, Lemma 2 (Eq. (5)), Remark 1,
  Lemma 3 (Eq. (6)), Remark 2, Theorem 2 (Eq. (9)).

## Formalization Notes
None in Sections 1–3.
-/

public section

namespace Papers.arxiv_2407_16175

open Polynomial
open scoped unitInterval

noncomputable section

section ChenBasis

variable {R : Type*} [CommRing R]

/-- Chen's $\alpha$-Bernstein basis polynomial $B_{n,k}^{(\alpha)} \in R[X]$ of degree `n` and
index `k` (Definition 1, Eq. (1)). -/
@[expose] def alphaBernstein (α : R) : ℕ → ℕ → R[X]
  | 0, k => if k = 0 then 1 else 0
  | 1, 0 => 1 - X
  | 1, 1 => X
  | 1, _ + 2 => 0
  | n + 2, 0 => (1 - C α * X) * (1 - X) ^ (n + 1)
  | n + 2, m + 1 =>
    if m = n + 1 then (1 - C α * (1 - X)) * X ^ (n + 1)
    else if m ≤ n then
      (((n.choose (m + 1) : R[X]) * (1 - C α) * X +
        ((if m = 0 then 0 else n.choose (m - 1)) : R[X]) * (1 - C α) * (1 - X) +
        ((n + 2).choose (m + 1) : R[X]) * C α * X * (1 - X)) * X ^ m * (1 - X) ^ (n - m))
    else 0

@[simp, grind =]
theorem alphaBernstein_zero_zero (α : R) : alphaBernstein α 0 0 = 1 := rfl

@[simp, grind =]
theorem alphaBernstein_zero_succ (α : R) (k : ℕ) : alphaBernstein α 0 (k + 1) = 0 := rfl

@[simp, grind =]
theorem alphaBernstein_one_zero (α : R) : alphaBernstein α 1 0 = 1 - X := rfl

@[simp, grind =]
theorem alphaBernstein_one_one (α : R) : alphaBernstein α 1 1 = X := rfl

@[simp, grind =]
theorem alphaBernstein_one_add_two (α : R) (k : ℕ) : alphaBernstein α 1 (k + 2) = 0 := rfl

@[simp, grind =]
theorem alphaBernstein_two_add_zero (α : R) (n : ℕ) :
    alphaBernstein α (n + 2) 0 = (1 - C α * X) * (1 - X) ^ (n + 1) := rfl

@[simp, grind =]
theorem alphaBernstein_two_add_self (α : R) (n : ℕ) :
    alphaBernstein α (n + 2) (n + 2) = (1 - C α * (1 - X)) * X ^ (n + 1) := by
  simp [alphaBernstein]

/-- Evaluation formula for `alphaBernstein α (n + 2) (m + 1)` when `m ≤ n`. -/
theorem alphaBernstein_two_add_inner (α : R) {n m : ℕ} (hm : m ≤ n) :
    alphaBernstein α (n + 2) (m + 1) =
      (((n.choose (m + 1) : R[X]) * (1 - C α) * X +
        ((if m = 0 then 0 else n.choose (m - 1)) : R[X]) * (1 - C α) * (1 - X) +
        ((n + 2).choose (m + 1) : R[X]) * C α * X * (1 - X)) * X ^ m * (1 - X) ^ (n - m)) := by
  have hne : m ≠ n + 1 := by omega
  simp [alphaBernstein, hne, hm]

/-- Vanishing of `alphaBernstein α n k` for `n < k`. -/
@[simp, grind =]
theorem alphaBernstein_eq_zero_of_lt (α : R) {n k : ℕ} (h : n < k) :
    alphaBernstein α n k = 0 := by
  rcases n with _ | _ | n
  · rcases k with _ | k
    · omega
    · rfl
  · rcases k with _ | _ | k
    · omega
    · omega
    · rfl
  · rcases k with _ | m
    · omega
    · have h1 : m ≠ n + 1 := by omega
      have h2 : ¬ m ≤ n := by omega
      simp [alphaBernstein, h1, h2]

/-- Ring-homomorphism base change for `alphaBernstein`. -/
@[simp]
theorem alphaBernstein_map {S : Type*} [CommRing S] (f : R →+* S) (α : R) (n k : ℕ) :
    (alphaBernstein α n k).map f = alphaBernstein (f α) n k := by
  rcases n with _ | _ | n
  · rcases k with _ | k <;> simp
  · rcases k with _ | _ | k <;> simp
  · rcases k with _ | m
    · simp
    · by_cases h1 : m = n + 1
      · subst h1; simp
      · by_cases h2 : m ≤ n
        · rw [alphaBernstein_two_add_inner α h2, alphaBernstein_two_add_inner (f α) h2]
          by_cases hm0 : m = 0 <;> simp [hm0]
        · rw [alphaBernstein_eq_zero_of_lt α (by omega),
            alphaBernstein_eq_zero_of_lt (f α) (by omega), Polynomial.map_zero]

/-- Exact match with Chen's rational-exponent expression (Eq. (1)) for
`2 ≤ n`, `k ≤ n`, and `z ∉ {0, 1}` over any field `F`. -/
theorem alphaBernstein_eval_eq_chen_formula {F : Type*} [Field F] (α : F) {n k : ℕ}
    (hn : 2 ≤ n) (hk : k ≤ n) {z : F} (hz0 : z ≠ 0) (hz1 : z ≠ 1) :
    (alphaBernstein α n k).eval z =
      (((Nat.choose (n - 2) k : F) * (1 - α) * z +
        (if k < 2 then 0 else (Nat.choose (n - 2) (k - 2) : F)) * (1 - α) * (1 - z) +
        (Nat.choose n k : F) * α * z * (1 - z)) *
        z ^ ((k : ℤ) - 1) * (1 - z) ^ ((n : ℤ) - k - 1)) := by
  rcases n with _ | _ | m
  · omega
  · omega
  · clear hn
    have h1z : 1 - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz1)
    rcases k with _ | r
    · have h0lt2 : (0 : ℕ) < 2 := by decide
      simp only [alphaBernstein_two_add_zero, eval_mul, eval_sub, eval_one, eval_C, eval_X,
        eval_pow, Nat.choose_zero_right, Nat.cast_one, h0lt2, ↓reduceIte, CharP.cast_eq_zero,
        zero_mul, add_zero, zero_sub, zpow_neg_one]
      have hpow : (1 - z) ^ ((m + 2 : ℕ) - (0 : ℤ) - 1) = (1 - z) ^ (m + 1) := by
        have : ((m + 2 : ℕ) : ℤ) - 0 - 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
        rw [this, zpow_natCast]
      rw [hpow]
      field_simp
      ring
    · by_cases hr : r = m + 1
      · subst hr
        have hsub : m + 1 + 1 - 2 = m := by omega
        have hchoose0 : m.choose (m + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have hnotlt : ¬ m + 2 < 2 := by omega
        have hzpow1 : z ^ (((m + 2 : ℕ) : ℤ) - 1) = z ^ (m + 1) := by
          have : ((m + 2 : ℕ) : ℤ) - 1 = ((m + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [this, zpow_natCast]
        have hzpow2 : (1 - z) ^ (((m + 2 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) - 1) = (1 - z)⁻¹ := by
          have : ((m + 2 : ℕ) : ℤ) - ((m + 2 : ℕ) : ℤ) - 1 = -1 := by ring
          rw [this, zpow_neg_one]
        simp only [alphaBernstein_two_add_self, eval_mul, eval_sub, eval_one, eval_C, eval_X,
          eval_pow, hsub, hchoose0, hnotlt, ↓reduceIte,
          Nat.choose_self, Nat.cast_one, hzpow1, hzpow2]
        field_simp
        ring
      · have hrm : r ≤ m := by omega
        rw [alphaBernstein_two_add_inner α hrm]
        have hsub : m + 2 - 2 = m := by omega
        have hzpow1 : z ^ (((r + 1 : ℕ) : ℤ) - 1) = z ^ r := by
          have : ((r + 1 : ℕ) : ℤ) - 1 = (r : ℤ) := by push_cast; ring
          rw [this, zpow_natCast]
        have hzpow2 :
            (1 - z) ^ (((m + 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) - 1) = (1 - z) ^ (m - r) := by
          have : ((m + 2 : ℕ) : ℤ) - ((r + 1 : ℕ) : ℤ) - 1 = ((m - r : ℕ) : ℤ) := by
            omega
          rw [this, zpow_natCast]
        rw [hzpow1, hzpow2]
        simp only [hsub, eval_mul, eval_add, eval_sub, eval_one, eval_C, eval_X, eval_pow,
          eval_natCast]
        rcases r with _ | r'
        · have hlt2 : (0 : ℕ) + 1 < 2 := by decide
          simp only [Nat.zero_add, ↓reduceIte, hlt2, eval_zero]
        · have hnotlt : ¬ r' + 2 < 2 := by omega
          simp [hnotlt]

/-- The $\alpha$-Bernstein operator $\mathcal{B}_n^\alpha(f; z) = \sum_{k=0}^n B_{n,k}^{(\alpha)}(z)
f(k / n)$ on functions `f : F → F` over a field `F`. -/
@[expose] def alphaBernsteinOperator {F : Type*} [Field F]
    (α : F) (n : ℕ) (f : F → F) (z : F) : F :=
  if n = 0 then f 0
  else ∑ k ∈ Finset.range (n + 1), (alphaBernstein α n k).eval z * f ((k : F) / (n : F))

/-- Definitional equation for `alphaBernsteinOperator`. -/
lemma alphaBernsteinOperator_def {F : Type*} [Field F] (α : F) (n : ℕ) (f : F → F) (z : F) :
    alphaBernsteinOperator α n f z =
      if n = 0 then f 0
      else ∑ k ∈ Finset.range (n + 1), (alphaBernstein α n k).eval z * f ((k : F) / (n : F)) := rfl

@[simp, grind =]
theorem alphaBernsteinOperator_zero {F : Type*} [Field F] (α : F) (f : F → F) (z : F) :
    alphaBernsteinOperator α 0 f z = f 0 := by
  simp [alphaBernsteinOperator_def]

theorem alphaBernsteinOperator_of_ne_zero {F : Type*} [Field F] (α : F) {n : ℕ} (hn : n ≠ 0)
    (f : F → F) (z : F) :
    alphaBernsteinOperator α n f z =
      ∑ k ∈ Finset.range (n + 1), (alphaBernstein α n k).eval z * f ((k : F) / (n : F)) := by
  simp [alphaBernsteinOperator_def, hn]

end ChenBasis

section GeneralRecursiveBasis

variable {R : Type*} [CommRing R]

/-- Recursive generation of higher-order Bernstein-like basis functions from an order-two family
`g₂` via $F_{n,i}(z) = (1 - z) F_{n-1,i}(z) + z F_{n-1,i-1}(z)$ (Eq. (2)). -/
@[expose] def bernsteinLikeIter (g₂ : ℕ → R → R) : ℕ → ℕ → R → R
  | 0, _, _ => 0
  | 1, _, _ => 0
  | 2, i, z => g₂ i z
  | n + 3, 0, z => (1 - z) * bernsteinLikeIter g₂ (n + 2) 0 z
  | n + 3, i + 1, z =>
    (1 - z) * bernsteinLikeIter g₂ (n + 2) (i + 1) z + z * bernsteinLikeIter g₂ (n + 2) i z

@[simp, grind =]
theorem bernsteinLikeIter_two (g₂ : ℕ → R → R) (i : ℕ) (z : R) :
    bernsteinLikeIter g₂ 2 i z = g₂ i z := rfl

@[simp, grind =]
theorem bernsteinLikeIter_add_three_zero (g₂ : ℕ → R → R) (n : ℕ) (z : R) :
    bernsteinLikeIter g₂ (n + 3) 0 z = (1 - z) * bernsteinLikeIter g₂ (n + 2) 0 z := rfl

@[simp, grind =]
theorem bernsteinLikeIter_add_three_succ (g₂ : ℕ → R → R) (n i : ℕ) (z : R) :
    bernsteinLikeIter g₂ (n + 3) (i + 1) z =
      (1 - z) * bernsteinLikeIter g₂ (n + 2) (i + 1) z + z * bernsteinLikeIter g₂ (n + 2) i z := rfl

/-- Vanishing of `bernsteinLikeIter g₂ n i z` for `n < i` when `g₂` is supported on `{0, 1, 2}`. -/
theorem bernsteinLikeIter_eq_zero_of_lt (g₂ : ℕ → R → R) (hg₂ : ∀ i > 2, ∀ z, g₂ i z = 0)
    {n i : ℕ} (hi : n < i) (z : R) :
    bernsteinLikeIter g₂ n i z = 0 := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rcases n with _ | _ | n
    · rfl
    · exact hg₂ i hi z
    · rcases i with _ | i
      · omega
      · rw [bernsteinLikeIter_add_three_succ, ih (by omega), ih (by omega)]
        ring

/-- Recursive generation of higher-order Bernstein-like basis functions from an arbitrary
starting order `m₀ : ℕ` and starting basis `g₀ : ℕ → R → R` (`m₀ + 1` initial functions) via
$F_{n,i}(z) = (1 - z) F_{n-1,i}(z) + z F_{n-1,i-1}(z)$ (Eq. (2), Section 2,
Remark 2). -/
@[expose] def bernsteinLikeIterFrom (m₀ : ℕ) (g₀ : ℕ → R → R) : ℕ → ℕ → R → R
  | 0, i, z => if m₀ = 0 then g₀ i z else 0
  | n + 1, i, z =>
    if n + 1 < m₀ then 0
    else if n + 1 = m₀ then g₀ i z
    else match i with
      | 0 => (1 - z) * bernsteinLikeIterFrom m₀ g₀ n 0 z
      | i + 1 =>
        (1 - z) * bernsteinLikeIterFrom m₀ g₀ n (i + 1) z +
          z * bernsteinLikeIterFrom m₀ g₀ n i z

theorem bernsteinLikeIterFrom_of_lt (m₀ : ℕ) (g₀ : ℕ → R → R) {n : ℕ} (hn : n < m₀)
    (i : ℕ) (z : R) :
    bernsteinLikeIterFrom m₀ g₀ n i z = 0 := by
  rcases n with _ | n
  · simp [bernsteinLikeIterFrom, Nat.ne_of_gt hn]
  · simp [bernsteinLikeIterFrom, hn]

@[simp, grind =]
theorem bernsteinLikeIterFrom_init (m₀ : ℕ) (g₀ : ℕ → R → R) (i : ℕ) (z : R) :
    bernsteinLikeIterFrom m₀ g₀ m₀ i z = g₀ i z := by
  rcases m₀ with _ | m₀
  · simp [bernsteinLikeIterFrom]
  · simp [bernsteinLikeIterFrom]

theorem bernsteinLikeIterFrom_succ_zero (m₀ : ℕ) (g₀ : ℕ → R → R) {n : ℕ} (hn : m₀ ≤ n)
    (z : R) :
    bernsteinLikeIterFrom m₀ g₀ (n + 1) 0 z =
      (1 - z) * bernsteinLikeIterFrom m₀ g₀ n 0 z := by
  have h1 : ¬ n + 1 < m₀ := by omega
  have h2 : n + 1 ≠ m₀ := by omega
  simp [bernsteinLikeIterFrom, h1, h2]

theorem bernsteinLikeIterFrom_succ_succ (m₀ : ℕ) (g₀ : ℕ → R → R) {n : ℕ} (hn : m₀ ≤ n)
    (i : ℕ) (z : R) :
    bernsteinLikeIterFrom m₀ g₀ (n + 1) (i + 1) z =
      (1 - z) * bernsteinLikeIterFrom m₀ g₀ n (i + 1) z +
        z * bernsteinLikeIterFrom m₀ g₀ n i z := by
  have h1 : ¬ n + 1 < m₀ := by omega
  have h2 : n + 1 ≠ m₀ := by omega
  simp [bernsteinLikeIterFrom, h1, h2]

/-- Vanishing of `bernsteinLikeIterFrom m₀ g₀ n i z` for `n < i` when `g₀` is supported on
`{0, ..., m₀}`. -/
theorem bernsteinLikeIterFrom_eq_zero_of_lt (m₀ : ℕ) (g₀ : ℕ → R → R)
    (hg₀ : ∀ i > m₀, ∀ z, g₀ i z = 0) {n i : ℕ} (hi : n < i) (z : R) :
    bernsteinLikeIterFrom m₀ g₀ n i z = 0 := by
  rcases lt_or_ge n m₀ with hlt | hge
  · exact bernsteinLikeIterFrom_of_lt m₀ g₀ hlt i z
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hge
    clear hge
    induction d generalizing i with
    | zero =>
      rw [Nat.add_zero, bernsteinLikeIterFrom_init]
      exact hg₀ i (by omega) z
    | succ d ih =>
      rcases i with _ | i
      · omega
      · rw [← Nat.add_assoc, bernsteinLikeIterFrom_succ_succ m₀ g₀ (Nat.le_add_right m₀ d),
          ih (by omega), ih (by omega)]
        ring

/-- For starting order `m₀ = 2`, `bernsteinLikeIterFrom 2 g₂` agrees identically with
`bernsteinLikeIter g₂`. -/
theorem bernsteinLikeIterFrom_two_eq (g₂ : ℕ → R → R) (n i : ℕ) (z : R) :
    bernsteinLikeIterFrom 2 g₂ n i z = bernsteinLikeIter g₂ n i z := by
  induction n generalizing i with
  | zero => simp [bernsteinLikeIterFrom, bernsteinLikeIter]
  | succ n ih =>
    rcases n with _ | _ | n
    · simp [bernsteinLikeIterFrom, bernsteinLikeIter]
    · simp [bernsteinLikeIterFrom, bernsteinLikeIter]
    · rcases i with _ | i
      · rw [bernsteinLikeIterFrom_succ_zero 2 g₂ (by omega),
          bernsteinLikeIter_add_three_zero, ih 0]
      · rw [bernsteinLikeIterFrom_succ_succ 2 g₂ (by omega),
          bernsteinLikeIter_add_three_succ, ih (i + 1), ih i]

/-- Order-two starting Bernstein-like basis functions $g_{2,0}, g_{2,1}, g_{2,2}$ parametrized by
`a, b : R` and `φ : R → R` (Definition 2, Eq. (3)). -/
@[expose] def startingBernsteinBasis2 (a b : R) (φ : R → R) : ℕ → R → R
  | 0, z => a * z + b + φ z
  | 1, z => 1 - 2 * b - a - 2 * φ z
  | 2, z => -a * z + b + a + φ z
  | _ + 3, _ => 0

@[simp, grind =]
theorem startingBernsteinBasis2_zero (a b : R) (φ : R → R) (z : R) :
    startingBernsteinBasis2 a b φ 0 z = a * z + b + φ z := rfl

@[simp, grind =]
theorem startingBernsteinBasis2_one (a b : R) (φ : R → R) (z : R) :
    startingBernsteinBasis2 a b φ 1 z = 1 - 2 * b - a - 2 * φ z := rfl

@[simp, grind =]
theorem startingBernsteinBasis2_two (a b : R) (φ : R → R) (z : R) :
    startingBernsteinBasis2 a b φ 2 z = -a * z + b + a + φ z := rfl

@[simp, grind =]
theorem startingBernsteinBasis2_add_three (a b : R) (φ : R → R) (k : ℕ) (z : R) :
    startingBernsteinBasis2 a b φ (k + 3) z = 0 := rfl

/-- General Bernstein-like basis functions $g_{n,i}(z)$ of order `n ≥ 2` generated from
`startingBernsteinBasis2 a b φ` (Definition 2). -/
@[expose] def bernsteinLikeBasis (a b : R) (φ : R → R) (n i : ℕ) (z : R) : R :=
  bernsteinLikeIter (startingBernsteinBasis2 a b φ) n i z

/-- Definitional equation for `bernsteinLikeBasis`. -/
lemma bernsteinLikeBasis_def (a b : R) (φ : R → R) (n i : ℕ) (z : R) :
    bernsteinLikeBasis a b φ n i z = bernsteinLikeIter (startingBernsteinBasis2 a b φ) n i z := rfl

@[simp, grind =]
theorem bernsteinLikeBasis_two (a b : R) (φ : R → R) (i : ℕ) (z : R) :
    bernsteinLikeBasis a b φ 2 i z = startingBernsteinBasis2 a b φ i z := rfl

@[simp, grind =]
theorem bernsteinLikeBasis_add_three_zero (a b : R) (φ : R → R) (n : ℕ) (z : R) :
    bernsteinLikeBasis a b φ (n + 3) 0 z = (1 - z) * bernsteinLikeBasis a b φ (n + 2) 0 z := rfl

@[simp, grind =]
theorem bernsteinLikeBasis_add_three_succ (a b : R) (φ : R → R) (n i : ℕ) (z : R) :
    bernsteinLikeBasis a b φ (n + 3) (i + 1) z =
      (1 - z) * bernsteinLikeBasis a b φ (n + 2) (i + 1) z +
        z * bernsteinLikeBasis a b φ (n + 2) i z := rfl

theorem bernsteinLikeBasis_eq_zero_of_lt (a b : R) (φ : R → R) {n i : ℕ} (hi : n < i) (z : R) :
    bernsteinLikeBasis a b φ n i z = 0 :=
  bernsteinLikeIter_eq_zero_of_lt _ (fun k hk _ ↦ by
    rcases k with _ | _ | _ | m
    · omega
    · omega
    · omega
    · rfl) hi z

/-- Partition of unity for any recursive family supported on `{0, ..., n}` whose order-two
basis sums to `1`. -/
theorem bernsteinLikeIter_sum_eq_one (g₂ : ℕ → R → R) (hg₂_supp : ∀ i > 2, ∀ z, g₂ i z = 0)
    (hg₂_sum : ∀ z, ∑ i ∈ Finset.range 3, g₂ i z = 1) {n : ℕ} (hn : 2 ≤ n) (z : R) :
    ∑ i ∈ Finset.range (n + 1), bernsteinLikeIter g₂ n i z = 1 := by
  rcases n with _ | _ | m
  · omega
  · omega
  · clear hn
    induction m with
    | zero => exact hg₂_sum z
    | succ m ih =>
      rw [Finset.sum_range_succ']
      simp only [bernsteinLikeIter_add_three_zero, bernsteinLikeIter_add_three_succ]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      have hsplit :
          ((1 - z) * ∑ x ∈ Finset.range (m + 3), bernsteinLikeIter g₂ (m + 2) (x + 1) z +
           z * ∑ x ∈ Finset.range (m + 3), bernsteinLikeIter g₂ (m + 2) x z) +
          (1 - z) * bernsteinLikeIter g₂ (m + 2) 0 z =
          (1 - z) * (∑ x ∈ Finset.range (m + 4), bernsteinLikeIter g₂ (m + 2) x z) +
            z * (∑ x ∈ Finset.range (m + 3), bernsteinLikeIter g₂ (m + 2) x z) := by
        rw [Finset.sum_range_succ' (fun x ↦ bernsteinLikeIter g₂ (m + 2) x z) (m + 3)]
        ring
      rw [hsplit, Finset.sum_range_succ,
        bernsteinLikeIter_eq_zero_of_lt g₂ hg₂_supp (by omega : m + 2 < m + 3) z, add_zero, ih]
      ring

/-- **Lemma 1(a)**: Partition of unity $\sum_{i=0}^n g_{n,i}(z) = 1$ for every
`n ≥ 2` and arbitrary `a, b, φ`. -/
theorem bernsteinLikeBasis_sum_eq_one (a b : R) (φ : R → R) {n : ℕ} (hn : 2 ≤ n) (z : R) :
    ∑ i ∈ Finset.range (n + 1), bernsteinLikeBasis a b φ n i z = 1 :=
  bernsteinLikeIter_sum_eq_one _
    (fun k hk _ ↦ by
      rcases k with _ | _ | _ | m
      · omega
      · omega
      · omega
      · rfl)
    (fun z ↦ by simp [Finset.sum_range_succ]; ring) hn z

/-- **Lemma 1(b)**: Symmetry $g_{n,i}(z) = g_{n,n-i}(1 - z)$ for `n ≥ 2` and
`0 ≤ i ≤ n` whenever $\varphi(1 - z) = \varphi(z)$. -/
theorem bernsteinLikeBasis_symm (a b : R) (φ : R → R) (hφ : ∀ z : R, φ (1 - z) = φ z)
    {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) (z : R) :
    bernsteinLikeBasis a b φ n i z = bernsteinLikeBasis a b φ n (n - i) (1 - z) := by
  rcases n with _ | _ | m
  · omega
  · omega
  · clear hn
    revert hi
    induction m generalizing i with
    | zero =>
      intro hi
      rcases i with _ | _ | _ | i
      · simp [hφ z]; ring
      · simp [hφ z]
      · simp [hφ z]; ring
      · omega
    | succ m ih =>
      intro hi
      rcases i with _ | i
      · have hsub : m + 3 - 0 = (m + 2) + 1 := by omega
        rw [hsub, bernsteinLikeBasis_add_three_zero, bernsteinLikeBasis_add_three_succ,
          bernsteinLikeBasis_eq_zero_of_lt a b φ (by omega : m + 2 < m + 3),
          ih (by omega : 0 ≤ m + 2)]
        simp [sub_sub_cancel]
      · by_cases hi_top : i = m + 2
        · subst hi_top
          simp only [Nat.sub_self, bernsteinLikeBasis_add_three_succ,
            bernsteinLikeBasis_add_three_zero,
            bernsteinLikeBasis_eq_zero_of_lt a b φ (by omega : m + 2 < m + 3),
            ih (by omega : m + 2 ≤ m + 2), Nat.sub_self]
          simp [sub_sub_cancel]
        · have hsub1 : m + 3 - (i + 1) = (m + 2 - (i + 1)) + 1 := by omega
          have hsub2 : m + 2 - i = (m + 2 - (i + 1)) + 1 := by omega
          rw [hsub1, bernsteinLikeBasis_add_three_succ, bernsteinLikeBasis_add_three_succ,
            ih (by omega : i + 1 ≤ m + 2), ih (by omega : i ≤ m + 2), hsub2]
          simp only [sub_sub_cancel]
          ring

/-- **Example 1**: Setting `a = -1`, `b = 0`, and $\varphi(z) = z^2 - z + 1$ in Definition 2
recovers the classical Bernstein polynomials $B_{n,i}(z)$ for all `n ≥ 2`. -/
theorem bernsteinLikeBasis_classical_eq {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (z : R) :
    bernsteinLikeBasis (-1) 0 (fun t : R ↦ t ^ 2 - t + 1) n i z =
      (bernsteinPolynomial R n i).eval z := by
  rcases n with _ | _ | m
  · omega
  · omega
  · clear hn
    induction m generalizing i with
    | zero =>
      rcases i with _ | _ | _ | i
      · simp [bernsteinPolynomial, Nat.choose]; ring
      · simp [bernsteinPolynomial, Nat.choose]; ring
      · simp [bernsteinPolynomial, Nat.choose]; ring
      · rw [bernsteinLikeBasis_eq_zero_of_lt (-1) 0 _ (by omega : 2 < i + 3),
          bernsteinPolynomial.eq_zero_of_lt R (by omega : 2 < i + 3), eval_zero]
    | succ m ih =>
      rcases i with _ | i
      · rw [bernsteinLikeBasis_add_three_zero, ih 0]
        simp [bernsteinPolynomial, pow_succ]; ring
      · rw [bernsteinLikeBasis_add_three_succ, ih (i + 1), ih i]
        by_cases hi : i + 1 ≤ m + 3
        · by_cases hi_top : i = m + 2
          · subst hi_top
            rw [bernsteinPolynomial.eq_zero_of_lt R (by omega : m + 2 < m + 3)]
            simp [bernsteinPolynomial, pow_succ]; ring
          · have hch : (m + 3).choose (i + 1) = (m + 2).choose i + (m + 2).choose (i + 1) := by
              rw [show m + 3 = (m + 2) + 1 by omega, Nat.choose_succ_succ]
            simp only [bernsteinPolynomial, eval_mul, eval_add, eval_natCast, eval_pow, eval_X,
              eval_sub, eval_one, hch, Nat.cast_add, Nat.succ_sub_succ_eq_sub, pow_succ]
            have hsub2 : m + 2 - i = (m + 1 - i) + 1 := by omega
            rw [hsub2, pow_succ']
            ring
        · rw [bernsteinPolynomial.eq_zero_of_lt R (by omega : m + 2 < i + 1),
            bernsteinPolynomial.eq_zero_of_lt R (by omega : m + 2 < i),
            bernsteinPolynomial.eq_zero_of_lt R (by omega : m + 3 < i + 1)]
          simp

end GeneralRecursiveBasis

section SqBasisExample

/-- Order-two generating function $\varphi(z) = \sqrt{(1 - \nu)(z^2 - z) + 1/4}$ for the
$sq$-basis of Nouri et al. (Example 2). -/
@[expose] noncomputable def sqStartingPhi (ν : ℝ) (z : ℝ) : ℝ :=
  Real.sqrt ((1 - ν) * (z ^ 2 - z) + 1 / 4)

/-- Definitional equation for `sqStartingPhi`. -/
lemma sqStartingPhi_def (ν z : ℝ) :
    sqStartingPhi ν z = Real.sqrt ((1 - ν) * (z ^ 2 - z) + 1 / 4) := rfl

@[simp, grind =]
theorem sqStartingPhi_zero (ν : ℝ) : sqStartingPhi ν 0 = 1 / 2 := by
  rw [sqStartingPhi_def, show (1 - ν) * ((0 : ℝ) ^ 2 - 0) + 1 / 4 = (1 / 2) ^ 2 by ring,
    Real.sqrt_sq (by norm_num)]

@[simp, grind =]
theorem sqStartingPhi_one (ν : ℝ) : sqStartingPhi ν 1 = 1 / 2 := by
  rw [sqStartingPhi_def, show (1 - ν) * ((1 : ℝ) ^ 2 - 1) + 1 / 4 = (1 / 2) ^ 2 by ring,
    Real.sqrt_sq (by norm_num)]

theorem sqStartingPhi_symm (ν z : ℝ) : sqStartingPhi ν (1 - z) = sqStartingPhi ν z := by
  simp only [sqStartingPhi_def]
  congr 1
  ring

/-- **Example 2**: The $sq$-basis functions of order `n ≥ 2` generated by `a = -1`, `b = 1/2`,
and `sqStartingPhi ν`. -/
@[expose] noncomputable def sqBasis (ν : ℝ) (n i : ℕ) (z : ℝ) : ℝ :=
  bernsteinLikeBasis (-1) (1 / 2) (sqStartingPhi ν) n i z

/-- Definitional equation for `sqBasis`. -/
lemma sqBasis_def (ν : ℝ) (n i : ℕ) (z : ℝ) :
    sqBasis ν n i z = bernsteinLikeBasis (-1) (1 / 2) (sqStartingPhi ν) n i z := rfl

/-- Partition of unity for the $sq$-basis (Example 2). -/
theorem sqBasis_sum_eq_one (ν : ℝ) {n : ℕ} (hn : 2 ≤ n) (z : ℝ) :
    ∑ i ∈ Finset.range (n + 1), sqBasis ν n i z = 1 :=
  bernsteinLikeBasis_sum_eq_one (-1) (1 / 2) (sqStartingPhi ν) hn z

/-- Symmetry of the $sq$-basis (Example 2). -/
theorem sqBasis_symm (ν : ℝ) {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) (z : ℝ) :
    sqBasis ν n i z = sqBasis ν n (n - i) (1 - z) :=
  bernsteinLikeBasis_symm (-1) (1 / 2) (sqStartingPhi ν) (sqStartingPhi_symm ν) hn hi z

/-- Nonnegativity of the $sq$-basis on `[0, 1]` for `ν ∈ [0, 1]` and `n ≥ 2` (Example 2). -/
theorem sqBasis_nonneg {ν z : ℝ} (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    0 ≤ sqBasis ν n i z := by
  have hz1z : 0 ≤ z * (1 - z) := mul_nonneg hz0 (sub_nonneg.mpr hz1)
  have hz1z_le : z * (1 - z) ≤ 1 / 4 := by
    have hsq : 0 ≤ (z - 1 / 2) ^ 2 := sq_nonneg _
    linarith
  have hrad_nonneg : 0 ≤ (1 - ν) * (z ^ 2 - z) + 1 / 4 := by
    have : (1 - ν) * (z ^ 2 - z) + 1 / 4 = 1 / 4 - (1 - ν) * (z * (1 - z)) := by ring
    rw [this]
    nlinarith
  have hphi_le : sqStartingPhi ν z ≤ 1 / 2 := by
    rw [sqStartingPhi_def]
    calc
      Real.sqrt ((1 - ν) * (z ^ 2 - z) + 1 / 4) ≤ Real.sqrt (1 / 4) := by
        apply Real.sqrt_le_sqrt
        nlinarith
      _ = 1 / 2 := by
        rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have habs_le_phi : |z - 1 / 2| ≤ sqStartingPhi ν z := by
    rw [← Real.sqrt_sq_eq_abs, sqStartingPhi_def]
    apply Real.sqrt_le_sqrt
    have : (1 - ν) * (z ^ 2 - z) + 1 / 4 - (z - 1 / 2) ^ 2 = ν * (z * (1 - z)) := by ring
    nlinarith
  have h2_nonneg : ∀ k, 0 ≤ startingBernsteinBasis2 (-1) (1 / 2) (sqStartingPhi ν) k z := by
    intro k
    have h1 := (abs_le.mp habs_le_phi).1
    have h2 := (abs_le.mp habs_le_phi).2
    rcases k with _ | _ | _ | k
    · simp only [startingBernsteinBasis2_zero]; linarith
    · dsimp [startingBernsteinBasis2]; linarith
    · dsimp [startingBernsteinBasis2]; linarith
    · simp
  rcases n with _ | _ | m
  · omega
  · omega
  · clear hn
    rw [sqBasis_def]
    induction m generalizing i with
    | zero => exact h2_nonneg i
    | succ m ih =>
      rcases i with _ | i
      · rw [bernsteinLikeBasis_add_three_zero]
        exact mul_nonneg (sub_nonneg.mpr hz1) (ih 0)
      · rw [bernsteinLikeBasis_add_three_succ]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz1) (ih (i + 1))) (mul_nonneg hz0 (ih i))

/-- Endpoint interpolation at `z = 0` for the $sq$-basis (Example 2). -/
theorem sqBasis_eval_zero (ν : ℝ) {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) :
    sqBasis ν n i 0 = if i = 0 then 1 else 0 := by
  rcases n with _ | _ | m
  · omega
  · omega
  · clear hn
    revert hi
    rw [sqBasis_def]
    induction m generalizing i with
    | zero =>
      intro hi
      rcases i with _ | _ | _ | i
      · simp [sqStartingPhi_zero]; norm_num
      · simp [sqStartingPhi_zero]
      · simp [sqStartingPhi_zero]; norm_num
      · omega
    | succ m ih =>
      intro hi
      rcases i with _ | i
      · rw [bernsteinLikeBasis_add_three_zero, ih (by omega)]
        simp
      · rw [bernsteinLikeBasis_add_three_succ]
        by_cases hi_top : i = m + 2
        · subst hi_top
          rw [bernsteinLikeBasis_eq_zero_of_lt (-1) (1 / 2) _ (by omega : m + 2 < m + 3)]
          simp
        · rw [ih (by omega), ih (by omega)]
          simp

/-- Endpoint interpolation at `z = 1` for the $sq$-basis (Example 2). -/
theorem sqBasis_eval_one (ν : ℝ) {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) :
    sqBasis ν n i 1 = if i = n then 1 else 0 := by
  rw [sqBasis_symm ν hn hi 1, sub_self, sqBasis_eval_zero ν hn (Nat.sub_le n i)]
  by_cases h : i = n
  · subst h; simp
  · have hlt : i < n := Nat.lt_of_le_of_ne hi h
    have hne : n - i ≠ 0 := by omega
    simp [h, hne]

end SqBasisExample

section RecursiveAlphaRepresentation

variable {R : Type*} [CommRing R]

/-- Order-two starting basis functions $F_{2,0}, F_{2,1}, F_{2,2}$ for $\alpha$-Bernstein
polynomials (`a = -1`, `b = 1`, $\varphi(z) = \alpha(z^2 - z)$, Eq. (4)). -/
@[expose] def alphaStartingBasis (α : R) (i : ℕ) (z : R) : R :=
  startingBernsteinBasis2 (-1) 1 (fun t : R ↦ α * (t ^ 2 - t)) i z

/-- Definitional equation for `alphaStartingBasis`. -/
lemma alphaStartingBasis_def (α : R) (i : ℕ) (z : R) :
    alphaStartingBasis α i z = startingBernsteinBasis2 (-1) 1 (fun t : R ↦ α * (t ^ 2 - t)) i z :=
  rfl

@[simp, grind =]
theorem alphaStartingBasis_zero (α : R) (z : R) :
    alphaStartingBasis α 0 z = 1 - z + α * (z ^ 2 - z) := by
  simp [alphaStartingBasis_def]; ring

@[simp, grind =]
theorem alphaStartingBasis_one (α : R) (z : R) :
    alphaStartingBasis α 1 z = -2 * α * (z ^ 2 - z) := by
  simp [alphaStartingBasis_def]; ring

@[simp, grind =]
theorem alphaStartingBasis_two (α : R) (z : R) :
    alphaStartingBasis α 2 z = z + α * (z ^ 2 - z) := by
  simp [alphaStartingBasis_def]

@[simp, grind =]
theorem alphaStartingBasis_add_three (α : R) (k : ℕ) (z : R) :
    alphaStartingBasis α (k + 3) z = 0 := rfl

/-- Recursive $\alpha$-Bernstein basis functions $F_{n,i}(z)$ for `n ≥ 2` generated from
`alphaStartingBasis α` via Eq. (2). -/
@[expose] def alphaRecBasis (α : R) (n i : ℕ) (z : R) : R :=
  bernsteinLikeBasis (-1) 1 (fun t : R ↦ α * (t ^ 2 - t)) n i z

/-- Definitional equation for `alphaRecBasis`. -/
lemma alphaRecBasis_def (α : R) (n i : ℕ) (z : R) :
    alphaRecBasis α n i z = bernsteinLikeBasis (-1) 1 (fun t : R ↦ α * (t ^ 2 - t)) n i z := rfl

@[simp, grind =]
theorem alphaRecBasis_two (α : R) (i : ℕ) (z : R) :
    alphaRecBasis α 2 i z = alphaStartingBasis α i z := rfl

@[simp, grind =]
theorem alphaRecBasis_add_three_zero (α : R) (n : ℕ) (z : R) :
    alphaRecBasis α (n + 3) 0 z = (1 - z) * alphaRecBasis α (n + 2) 0 z := rfl

@[simp, grind =]
theorem alphaRecBasis_add_three_succ (α : R) (n i : ℕ) (z : R) :
    alphaRecBasis α (n + 3) (i + 1) z =
      (1 - z) * alphaRecBasis α (n + 2) (i + 1) z + z * alphaRecBasis α (n + 2) i z := rfl

theorem alphaRecBasis_eq_zero_of_lt (α : R) {n i : ℕ} (hi : n < i) (z : R) :
    alphaRecBasis α n i z = 0 :=
  bernsteinLikeBasis_eq_zero_of_lt (-1) 1 (fun t : R ↦ α * (t ^ 2 - t)) hi z

/-- Polynomial realization $F_{n,i} \in R[X]$ of the recursive $\alpha$-Bernstein basis. -/
@[expose] def alphaRecPoly (α : R) : ℕ → ℕ → R[X]
  | 0, _ => 0
  | 1, _ => 0
  | 2, 0 => 1 - X + C α * (X ^ 2 - X)
  | 2, 1 => -2 * C α * (X ^ 2 - X)
  | 2, 2 => X + C α * (X ^ 2 - X)
  | 2, _ + 3 => 0
  | n + 3, 0 => (1 - X) * alphaRecPoly α (n + 2) 0
  | n + 3, i + 1 => (1 - X) * alphaRecPoly α (n + 2) (i + 1) + X * alphaRecPoly α (n + 2) i

@[simp, grind =]
theorem alphaRecPoly_eval (α : R) (n i : ℕ) (z : R) :
    (alphaRecPoly α n i).eval z = alphaRecBasis α n i z := by
  rcases n with _ | _ | n
  · simp [alphaRecPoly, alphaRecBasis, bernsteinLikeBasis, bernsteinLikeIter]
  · simp [alphaRecPoly, alphaRecBasis, bernsteinLikeBasis, bernsteinLikeIter]
  · induction n generalizing i with
    | zero =>
      rcases i with _ | _ | _ | i <;> simp [alphaRecPoly]
    | succ n ih =>
      rcases i with _ | i
      · simp [alphaRecPoly, ih 0]
      · simp [alphaRecPoly, ih (i + 1), ih i]

/-- **Theorem 1** (polynomial form): The recursive $\alpha$-Bernstein polynomials `alphaRecPoly`
coincide identically with Chen's $\alpha$-Bernstein polynomials `alphaBernstein` for all `n ≥ 2`. -/
theorem alphaRecPoly_eq_alphaBernstein (α : R) {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    alphaRecPoly α n i = alphaBernstein α n i := by
  rcases n with _ | _ | m
  · omega
  · omega
  · clear hn
    induction m generalizing i with
    | zero =>
      rcases i with _ | _ | _ | i
      · simp [alphaRecPoly]; ring
      · rw [alphaBernstein_two_add_inner α le_rfl]
        simp [alphaRecPoly, Nat.choose]; ring
      · simp [alphaRecPoly]; ring
      · rw [alphaBernstein_eq_zero_of_lt α (by omega : 2 < i + 3)]
        rfl
    | succ m ih =>
      rcases i with _ | i
      · simp only [alphaRecPoly, ih 0, alphaBernstein_two_add_zero]
        ring
      · by_cases hi_top : i = m + 2
        · subst hi_top
          have hgt : alphaBernstein α (m + 2) (m + 3) = 0 :=
            alphaBernstein_eq_zero_of_lt α (by omega)
          simp only [alphaRecPoly, ih (m + 3), ih (m + 2), hgt, alphaBernstein_two_add_self]
          ring
        · by_cases hi_le : i ≤ m + 1
          · simp only [alphaRecPoly, ih (i + 1), ih i]
            rw [alphaBernstein_two_add_inner α hi_le]
            rcases i with _ | r
            · rw [alphaBernstein_two_add_inner α (Nat.zero_le m), alphaBernstein_two_add_zero]
              have hpow1 : (1 - X : R[X]) ^ (m + 1) = (1 - X) * (1 - X) ^ m := by
                rw [pow_succ']
              simp [hpow1, Nat.choose_one_right]; ring
            · by_cases hr_top : r = m
              · subst hr_top
                rw [show r + 1 + 1 = r + 2 by omega, alphaBernstein_two_add_self,
                  alphaBernstein_two_add_inner α le_rfl]
                have hchoose0 : (r + 1).choose (r + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
                have hchoose1 : r.choose (r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
                have hsub2 : r + 1 - (r + 1) = 0 := Nat.sub_self _
                have hsub3 : r - r = 0 := Nat.sub_self _
                simp only [hchoose0, hchoose1, Nat.add_eq_zero_iff, one_ne_zero, and_false,
                  ↓reduceIte, Nat.add_sub_cancel, hsub2, hsub3, pow_zero, mul_one]
                rcases r with _ | r'
                · simp; ring
                · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                    Nat.add_sub_cancel, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
                  have hpowX : (X : R[X]) ^ (r' + 1 + 1) = X * X ^ (r' + 1) := by
                    rw [pow_succ']
                  rw [hpowX]
                  ring
              · have hr_lt : r < m := by omega
                have hr1_le : r + 1 ≤ m := by omega
                rw [alphaBernstein_two_add_inner α hr1_le,
                  alphaBernstein_two_add_inner α (Nat.le_of_lt hr_lt)]
                have hsub1 : m + 1 - (r + 1) = m - r := by omega
                have hsub2 : m - r = (m - (r + 1)) + 1 := by omega
                have hpowX : (X : R[X]) ^ (r + 1) = X * X ^ r := by rw [pow_succ']
                have hpow1X : (1 - X : R[X]) ^ (m - r) = (1 - X) * (1 - X) ^ (m - (r + 1)) := by
                  rw [hsub2, pow_succ']
                have hite1 : ¬ r + 1 = 0 := by omega
                have hch1 : (m + 1).choose (r + 2) = m.choose (r + 1) + m.choose (r + 2) := by
                  rw [Nat.choose_succ_succ]
                have hch3 : (m + 3).choose (r + 2) = (m + 2).choose (r + 1) +
                    (m + 2).choose (r + 2) := by
                  rw [show m + 3 = (m + 2) + 1 by omega, Nat.choose_succ_succ]
                simp only [hite1, ↓reduceIte, Nat.add_sub_cancel, hsub1, hpowX, hpow1X,
                  hch1, hch3, Nat.cast_add]
                rcases r with _ | r'
                · simp [Nat.choose_zero_right, Nat.choose_one_right]; ring
                · have hite2 : ¬ r' + 1 = 0 := by omega
                  have hch2 : (m + 1).choose (r' + 1) = m.choose r' + m.choose (r' + 1) := by
                    rw [Nat.choose_succ_succ]
                  simp only [hite2, ↓reduceIte, Nat.add_sub_cancel, hch2, Nat.cast_add]
                  ring
          · rw [alphaRecPoly, ih (i + 1), ih i,
              alphaBernstein_eq_zero_of_lt α (by omega : m + 2 < i + 1),
              alphaBernstein_eq_zero_of_lt α (by omega : m + 2 < i),
              alphaBernstein_eq_zero_of_lt α (by omega : m + 3 < i + 1)]
            ring

/-- **Theorem 1** (pointwise form): For every `n ≥ 2` and `i : ℕ`, `alphaRecBasis α n i z`
equals `(alphaBernstein α n i).eval z`. -/
theorem alphaRecBasis_eq_alphaBernstein_eval (α : R) {n : ℕ} (hn : 2 ≤ n) (i : ℕ) (z : R) :
    alphaRecBasis α n i z = (alphaBernstein α n i).eval z := by
  rw [← alphaRecPoly_eval, alphaRecPoly_eq_alphaBernstein α hn]

/-- **Lemma 3** (Eq. (6)): Universal order-reduction formula.
For any family `F : ℕ → ℕ → R → R` satisfying the recursive relation Eq. (2) from
order `m` upwards and any `m ≤ n`, `F n i z` expands in terms of order-`m` basis elements via
classical Bernstein polynomials of order `n - m`. -/
theorem recursiveBasis_eq_sum_bernstein (F : ℕ → ℕ → R → R) {m n : ℕ}
    (hrec_zero : ∀ k, m ≤ k → ∀ z, F (k + 1) 0 z = (1 - z) * F k 0 z)
    (hrec_succ : ∀ k, m ≤ k → ∀ i z,
      F (k + 1) (i + 1) z = (1 - z) * F k (i + 1) z + z * F k i z)
    (hmn : m ≤ n) (i : ℕ) (z : R) :
    F n i z =
      ∑ j ∈ Finset.range (n - m + 1),
        (if j ≤ i then (bernsteinPolynomial R (n - m) j).eval z * F m (i - j) z
         else 0) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  clear hmn
  induction d generalizing i with
  | zero =>
    simp [bernsteinPolynomial]
  | succ d ih =>
    have hsub_add : m + (d + 1) - m = d + 1 := by omega
    have hsub_d : m + d - m = d := by omega
    rw [hsub_add]
    rcases i with _ | i
    · rw [← Nat.add_assoc, hrec_zero (m + d) (Nat.le_add_right m d) z]
      simp only [nonpos_iff_eq_zero, Finset.sum_ite_eq', Finset.mem_range,
        Nat.zero_lt_succ, ↓reduceIte, Nat.sub_zero, ih 0, hsub_d,
        bernsteinPolynomial, eval_mul, eval_natCast,
        Nat.choose_zero_right, Nat.cast_one, eval_pow, eval_X, pow_zero, eval_sub, eval_one]
      ring
    · rw [← Nat.add_assoc, hrec_succ (m + d) (Nat.le_add_right m d) i z]
      have hih1 : F (m + d) (i + 1) z =
          ∑ j ∈ Finset.range (d + 1),
            (if j ≤ i + 1 then (bernsteinPolynomial R d j).eval z * F m (i + 1 - j) z
             else 0) := by
        rw [ih (i + 1), hsub_d]
      have hih0 : F (m + d) i z =
          ∑ j ∈ Finset.range (d + 1),
            (if j ≤ i then (bernsteinPolynomial R d j).eval z * F m (i - j) z else 0) := by
        rw [ih i, hsub_d]
      rw [hih1, hih0, Finset.mul_sum, Finset.mul_sum, Finset.sum_range_succ',
        Finset.sum_range_succ]
      conv_rhs => rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, Nat.add_le_add_iff_right,
        Nat.succ_sub_succ_eq_sub]
      have hmid :
          (∑ x ∈ Finset.range d,
            (1 - z) * (if x ≤ i then (bernsteinPolynomial R d (x + 1)).eval z *
              F m (i - x) z else 0)) +
          (∑ x ∈ Finset.range d,
            z * (if x ≤ i then (bernsteinPolynomial R d x).eval z * F m (i - x) z else 0)) =
          ∑ x ∈ Finset.range d,
            (if x ≤ i then (bernsteinPolynomial R (d + 1) (x + 1)).eval z *
              F m (i - x) z else 0) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x hx
        have hx1 : x + 1 ≤ d := Finset.mem_range.mp hx
        by_cases hxi : x ≤ i
        · simp only [hxi, ↓reduceIte]
          have hsub1 : d + 1 - (x + 1) = d - x := by omega
          have hsub2 : d - x = (d - (x + 1)) + 1 := by omega
          simp only [bernsteinPolynomial, eval_mul, eval_add, eval_natCast, eval_pow, eval_X,
            eval_sub, eval_one, Nat.choose_succ_succ, Nat.cast_add, hsub1, pow_succ]
          rw [hsub2, pow_succ']
          ring
        · simp [hxi]
      have hlast :
          z * (if d ≤ i then (bernsteinPolynomial R d d).eval z * F m (i - d) z else 0) =
          if d ≤ i then (bernsteinPolynomial R (d + 1) (d + 1)).eval z *
            F m (i - d) z else 0 := by
        by_cases hdi : d ≤ i
        · simp [hdi, bernsteinPolynomial, pow_succ]; ring
        · simp [hdi]
      have h0 :
          (1 - z) * ((bernsteinPolynomial R d 0).eval z * F m (i + 1) z) =
          (bernsteinPolynomial R (d + 1) 0).eval z * F m (i + 1) z := by
        simp [bernsteinPolynomial, pow_succ]; ring
      calc
        ((∑ x ∈ Finset.range d,
            (1 - z) * if x ≤ i then (bernsteinPolynomial R d (x + 1)).eval z *
              F m (i - x) z else 0) +
          (1 - z) * ((bernsteinPolynomial R d 0).eval z * F m (i + 1) z)) +
        ((∑ x ∈ Finset.range d,
            z * if x ≤ i then (bernsteinPolynomial R d x).eval z * F m (i - x) z else 0) +
          z * (if d ≤ i then (bernsteinPolynomial R d d).eval z * F m (i - d) z else 0)) =
        (((∑ x ∈ Finset.range d,
            (1 - z) * if x ≤ i then (bernsteinPolynomial R d (x + 1)).eval z *
              F m (i - x) z else 0) +
          ∑ x ∈ Finset.range d,
            z * if x ≤ i then (bernsteinPolynomial R d x).eval z * F m (i - x) z else 0) +
          z * (if d ≤ i then (bernsteinPolynomial R d d).eval z * F m (i - d) z else 0)) +
        (1 - z) * ((bernsteinPolynomial R d 0).eval z * F m (i + 1) z) := by
          ring
        _ = ((∑ x ∈ Finset.range d,
              if x ≤ i then (bernsteinPolynomial R (d + 1) (x + 1)).eval z *
                F m (i - x) z else 0) +
            if d ≤ i then (bernsteinPolynomial R (d + 1) (d + 1)).eval z *
              F m (i - d) z else 0) +
          (bernsteinPolynomial R (d + 1) 0).eval z * F m (i + 1) z := by
          rw [hmid, hlast, h0]

/-- **Lemma 3 / Remark 2** (arbitrary starting order `m₀`): Any recursive basis
`bernsteinLikeIterFrom m₀ g₀` of order `n ≥ m ≥ m₀` expands in terms of order `m` via classical
Bernstein polynomials of order `n - m`. -/
theorem bernsteinLikeIterFrom_eq_sum_bernstein (m₀ : ℕ) (g₀ : ℕ → R → R) {m n : ℕ}
    (hm : m₀ ≤ m) (hmn : m ≤ n) (i : ℕ) (z : R) :
    bernsteinLikeIterFrom m₀ g₀ n i z =
      ∑ j ∈ Finset.range (n - m + 1),
        (if j ≤ i then
          (bernsteinPolynomial R (n - m) j).eval z * bernsteinLikeIterFrom m₀ g₀ m (i - j) z
         else 0) :=
  recursiveBasis_eq_sum_bernstein (bernsteinLikeIterFrom m₀ g₀)
    (fun _ hk z' ↦ bernsteinLikeIterFrom_succ_zero m₀ g₀ (hm.trans hk) z')
    (fun _ hk i' z' ↦ bernsteinLikeIterFrom_succ_succ m₀ g₀ (hm.trans hk) i' z')
    hmn i z

/-- **Remark 2** (universal expansion in terms of an arbitrary-size starting basis): For any
starting order `m₀ : ℕ`, initial basis `g₀ : ℕ → R → R` (`m₀ + 1` starting functions), and
`m₀ ≤ n`, `bernsteinLikeIterFrom m₀ g₀ n i z` expands directly in terms of `g₀`. -/
theorem bernsteinLikeIterFrom_eq_sum_bernstein_init (m₀ : ℕ) (g₀ : ℕ → R → R) {n : ℕ}
    (hn : m₀ ≤ n) (i : ℕ) (z : R) :
    bernsteinLikeIterFrom m₀ g₀ n i z =
      ∑ j ∈ Finset.range (n - m₀ + 1),
        (if j ≤ i then (bernsteinPolynomial R (n - m₀) j).eval z * g₀ (i - j) z
         else 0) := by
  simpa [bernsteinLikeIterFrom_init] using
    bernsteinLikeIterFrom_eq_sum_bernstein m₀ g₀ le_rfl hn i z

/-- **Lemma 3** (Eq. (6), order-2 specialization): Expansion of
`bernsteinLikeIter g₂ n i z` in terms of order `m` (`2 ≤ m ≤ n`). -/
theorem bernsteinLikeIter_eq_sum_bernstein (g₂ : ℕ → R → R)
    (_hg₂ : ∀ i > 2, ∀ z, g₂ i z = 0) {m n : ℕ} (hm : 2 ≤ m) (hmn : m ≤ n)
    {i : ℕ} (_hi : i ≤ n) (z : R) :
    bernsteinLikeIter g₂ n i z =
      ∑ j ∈ Finset.range (n - m + 1),
        (if j ≤ i then (bernsteinPolynomial R (n - m) j).eval z * bernsteinLikeIter g₂ m (i - j) z
         else 0) := by
  simp only [← bernsteinLikeIterFrom_two_eq g₂]
  exact bernsteinLikeIterFrom_eq_sum_bernstein 2 g₂ hm hmn i z


/-- **Lemma 2** (Eq. (5)): Expansion of the recursive
$\alpha$-Bernstein polynomials of order `n ≥ 2` in terms of classical Bernstein polynomials
of order `n - 2` and the order-two starting basis. -/
theorem alphaRecBasis_eq_sum_bernstein (α : R) {n : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi : i ≤ n) (z : R) :
    alphaRecBasis α n i z =
      ∑ j ∈ Finset.range (n - 2 + 1),
        (if j ≤ i then (bernsteinPolynomial R (n - 2) j).eval z * alphaStartingBasis α (i - j) z
         else 0) :=
  bernsteinLikeIter_eq_sum_bernstein _
    (fun k hk _ ↦ by
      rcases k with _ | _ | _ | m
      · omega
      · omega
      · omega
      · rfl) le_rfl hn hi z

/-- **Remark 1**: The `(n + 1) × 3` banded Bernstein matrix representing
`(F_{n,0}(z), ..., F_{n,n}(z))` in terms of `(F_{2,0}(z), F_{2,1}(z), F_{2,2}(z))`. -/
@[expose] def alphaBernsteinTransitionMatrix (n : ℕ) (z : R) : Matrix (Fin (n + 1)) (Fin 3) R :=
  Matrix.of fun i c ↦
    if (c : ℕ) ≤ (i : ℕ) then (bernsteinPolynomial R (n - 2) ((i : ℕ) - (c : ℕ))).eval z else 0

@[simp, grind =]
theorem alphaBernsteinTransitionMatrix_apply (n : ℕ) (z : R) (i : Fin (n + 1)) (c : Fin 3) :
    alphaBernsteinTransitionMatrix n z i c =
      if (c : ℕ) ≤ (i : ℕ) then
        (bernsteinPolynomial R (n - 2) ((i : ℕ) - (c : ℕ))).eval z
      else 0 := rfl

/-- **Remark 1** (matrix multiplication identity): Multiplying `alphaBernsteinTransitionMatrix n z`
by the starting vector `(F_{2,0}(z), F_{2,1}(z), F_{2,2}(z))` recovers `F_{n,i}(z)`. -/
theorem alphaBernsteinTransitionMatrix_mulVec (α : R) {n : ℕ} (hn : 2 ≤ n) (z : R)
    (i : Fin (n + 1)) :
    (alphaBernsteinTransitionMatrix n z).mulVec (fun c : Fin 3 ↦ alphaStartingBasis α c z) i =
      alphaRecBasis α n i z := by
  rw [alphaRecBasis_eq_sum_bernstein α hn (Nat.lt_succ_iff.mp i.2) z]
  simp only [Matrix.mulVec, dotProduct, alphaBernsteinTransitionMatrix, Matrix.of_apply,
    Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
  have hsum :
      (∑ j ∈ Finset.range (n - 2 + 1),
        (if j ≤ (i : ℕ) then (bernsteinPolynomial R (n - 2) j).eval z *
          alphaStartingBasis α ((i : ℕ) - j) z else 0)) =
      ∑ j ∈ Finset.range (n + 1),
        (if j ≤ (i : ℕ) then (bernsteinPolynomial R (n - 2) j).eval z *
          alphaStartingBasis α ((i : ℕ) - j) z else 0) := by
    have hsub : n - 2 + 1 ≤ n + 1 := Nat.add_le_add_right (Nat.sub_le n 2) 1
    apply Finset.sum_subset (Finset.range_mono hsub)
    intro j _ hj_not
    rw [Finset.mem_range] at hj_not
    have hgt : n - 2 < j := Nat.sub_lt_left_of_lt_add hn (by omega)
    simp [bernsteinPolynomial.eq_zero_of_lt R hgt]
  rw [hsum]
  rcases i with ⟨iv, hiv⟩
  rcases iv with _ | _ | iv
  · simp
  · have hsplit1 :
        (∑ j ∈ Finset.range (n + 1),
          (if j ≤ 1 then (bernsteinPolynomial R (n - 2) j).eval z *
            alphaStartingBasis α (1 - j) z else 0)) =
        ∑ j ∈ Finset.range 2,
          (if j ≤ 1 then (bernsteinPolynomial R (n - 2) j).eval z *
            alphaStartingBasis α (1 - j) z else 0) := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro j _ hj_not
      rw [Finset.mem_range] at hj_not
      simp [show ¬ j ≤ 1 by omega]
    rw [hsplit1, Finset.sum_range_succ, Finset.sum_range_succ]
    simp; ring
  · have hsplit :
        (∑ j ∈ Finset.range (n + 1),
          (if j ≤ iv + 2 then (bernsteinPolynomial R (n - 2) j).eval z *
            alphaStartingBasis α (iv + 2 - j) z else 0)) =
        ∑ j ∈ Finset.range (iv + 3),
          (bernsteinPolynomial R (n - 2) j).eval z * alphaStartingBasis α (iv + 2 - j) z := by
      have h1 :
          (∑ j ∈ Finset.range (n + 1),
            (if j ≤ iv + 2 then (bernsteinPolynomial R (n - 2) j).eval z *
              alphaStartingBasis α (iv + 2 - j) z else 0)) =
          ∑ j ∈ Finset.range (iv + 3),
            (if j ≤ iv + 2 then (bernsteinPolynomial R (n - 2) j).eval z *
              alphaStartingBasis α (iv + 2 - j) z else 0) := by
        symm
        apply Finset.sum_subset (Finset.range_mono (by omega))
        intro j _ hj_not
        rw [Finset.mem_range] at hj_not
        simp [show ¬ j ≤ iv + 2 by omega]
      rw [h1]
      apply Finset.sum_congr rfl
      intro j hj
      have hj_le : j ≤ iv + 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      simp [hj_le]
    rw [hsplit]
    have hzero_prefix :
        ∑ j ∈ Finset.range iv,
          (bernsteinPolynomial R (n - 2) j).eval z * alphaStartingBasis α (iv + 2 - j) z = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      have hj_lt : j < iv := Finset.mem_range.mp hj
      have : iv + 2 - j = (iv - j - 1) + 3 := by omega
      rw [this, alphaStartingBasis_add_three, mul_zero]
    have hrange3 :
        (∑ j ∈ Finset.range (iv + 3),
          (bernsteinPolynomial R (n - 2) j).eval z * alphaStartingBasis α (iv + 2 - j) z) =
        (∑ j ∈ Finset.range iv,
          (bernsteinPolynomial R (n - 2) j).eval z * alphaStartingBasis α (iv + 2 - j) z) +
          ((bernsteinPolynomial R (n - 2) iv).eval z * alphaStartingBasis α 2 z +
           (bernsteinPolynomial R (n - 2) (iv + 1)).eval z * alphaStartingBasis α 1 z +
           (bernsteinPolynomial R (n - 2) (iv + 2)).eval z * alphaStartingBasis α 0 z) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel_left, show iv + 2 - (iv + 1) = 1 by omega,
        show iv + 2 - (iv + 2) = 0 by omega]
      ring
    rw [hrange3, hzero_prefix, zero_add]
    have hc1 : (1 : ℕ) ≤ iv + 2 := Nat.le_add_left 1 (iv + 1)
    have hc2 : (2 : ℕ) ≤ iv + 2 := Nat.le_add_left 2 iv
    have hsub1 : iv + 2 - 1 = iv + 1 := Nat.add_sub_cancel (iv + 1) 1
    have hsub2 : iv + 2 - 2 = iv := Nat.add_sub_cancel iv 2
    simp only [Nat.zero_le, hc1, hc2, ↓reduceIte, Nat.sub_zero, hsub1, hsub2]
    ring

/-- **Theorem 2(a)**: Nonnegativity $F_{n,i}(z) \ge 0$ for all `n ≥ 2`, `i : ℕ`,
`α ∈ [0, 1]`, and `z ∈ [0, 1]`. -/
theorem alphaRecBasis_nonneg {α z : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1)
    {n : ℕ} (hn : 2 ≤ n) (i : ℕ) :
    0 ≤ alphaRecBasis α n i z := by
  have h2 : ∀ k, 0 ≤ alphaStartingBasis α k z := by
    intro k
    rcases k with _ | _ | _ | k
    · rw [alphaStartingBasis_zero]
      have : 1 - z + α * (z ^ 2 - z) = (1 - z) * (1 - α * z) := by ring
      rw [this]
      have hαz : α * z ≤ 1 := (mul_le_mul_of_nonneg_right hα1 hz0).trans (by linarith)
      exact mul_nonneg (sub_nonneg.mpr hz1) (sub_nonneg.mpr hαz)
    · rw [alphaStartingBasis_one]
      have : -2 * α * (z ^ 2 - z) = 2 * α * z * (1 - z) := by ring
      rw [this]
      exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hα0) hz0) (sub_nonneg.mpr hz1)
    · rw [alphaStartingBasis_two]
      have : z + α * (z ^ 2 - z) = z * (1 - α * (1 - z)) := by ring
      rw [this]
      have hα1z : α * (1 - z) ≤ 1 :=
        (mul_le_mul_of_nonneg_right hα1 (sub_nonneg.mpr hz1)).trans (by linarith)
      exact mul_nonneg hz0 (sub_nonneg.mpr hα1z)
    · simp
  rcases n with _ | _ | m
  · omega
  · omega
  · clear hn
    induction m generalizing i with
    | zero => exact h2 i
    | succ m ih =>
      rcases i with _ | i
      · rw [alphaRecBasis_add_three_zero]
        exact mul_nonneg (sub_nonneg.mpr hz1) (ih 0)
      · rw [alphaRecBasis_add_three_succ]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr hz1) (ih (i + 1))) (mul_nonneg hz0 (ih i))

/-- Sharpness of Theorem 2(a) for `α < 0`: `F_{2,1}(1/2) < 0`. -/
theorem alphaRecBasis_neg_of_lt_zero {α : ℝ} (hα : α < 0) :
    alphaRecBasis α 2 1 (1 / 2) < 0 := by
  rw [alphaRecBasis_two, alphaStartingBasis_one]
  linarith

/-- Sharpness of Theorem 2(a) for `1 < α`: at $z = (1 + \alpha^{-1}) / 2 \in (0, 1)$,
`F_{2,0}(z) < 0`. -/
theorem alphaRecBasis_neg_of_one_lt {α : ℝ} (hα : 1 < α) :
    alphaRecBasis α 2 0 ((1 + α⁻¹) / 2) < 0 := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  rw [alphaRecBasis_two, alphaStartingBasis_zero]
  have hfac :
      1 - (1 + α⁻¹) / 2 + α * (((1 + α⁻¹) / 2) ^ 2 - (1 + α⁻¹) / 2) =
        ((1 - α⁻¹) / 2) * ((1 - α) / 2) := by
    field_simp
    ring
  rw [hfac]
  have h1 : 0 < (1 - α⁻¹) / 2 := by
    have : α⁻¹ < 1 := inv_lt_one_of_one_lt₀ hα
    linarith
  have h2 : (1 - α) / 2 < 0 := by linarith
  exact mul_neg_of_pos_of_neg h1 h2

/-- **Theorem 2(b)**: Partition of unity $\sum_{i=0}^n F_{n,i}(z) = 1$ for
all `n ≥ 2`. -/
theorem alphaRecBasis_sum_eq_one (α : R) {n : ℕ} (hn : 2 ≤ n) (z : R) :
    ∑ i ∈ Finset.range (n + 1), alphaRecBasis α n i z = 1 :=
  bernsteinLikeBasis_sum_eq_one (-1) 1 (fun t : R ↦ α * (t ^ 2 - t)) hn z

/-- **Theorem 2(c)**: Symmetry $F_{n,i}(z) = F_{n,n-i}(1 - z)$ for all `n ≥ 2`
and `0 ≤ i ≤ n`. -/
theorem alphaRecBasis_symm (α : R) {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) (z : R) :
    alphaRecBasis α n i z = alphaRecBasis α n (n - i) (1 - z) :=
  bernsteinLikeBasis_symm (-1) 1 (fun t : R ↦ α * (t ^ 2 - t))
    (fun t ↦ by ring) hn hi z

/-- **Theorem 2(d)** (Eq. (9), at `z = 0`): End-point interpolation
$F_{n,i}(0) = \delta_{i,0}$ for all `n ≥ 2` and `0 ≤ i ≤ n`. -/
theorem alphaRecBasis_eval_zero (α : R) {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) :
    alphaRecBasis α n i 0 = if i = 0 then 1 else 0 := by
  rcases n with _ | _ | m
  · omega
  · omega
  · clear hn
    revert hi
    induction m generalizing i with
    | zero =>
      intro hi
      rcases i with _ | _ | _ | i
      · simp
      · simp
      · simp
      · omega
    | succ m ih =>
      intro hi
      rcases i with _ | i
      · rw [alphaRecBasis_add_three_zero, ih (by omega)]
        simp
      · rw [alphaRecBasis_add_three_succ]
        by_cases hi_top : i = m + 2
        · subst hi_top
          rw [alphaRecBasis_eq_zero_of_lt α (by omega : m + 2 < m + 3)]
          simp
        · rw [ih (by omega), ih (by omega)]
          simp

/-- **Theorem 2(d)** (Eq. (9), at `z = 1`): End-point interpolation
$F_{n,i}(1) = \delta_{i,n}$ for all `n ≥ 2` and `0 ≤ i ≤ n`. -/
theorem alphaRecBasis_eval_one (α : R) {n i : ℕ} (hn : 2 ≤ n) (hi : i ≤ n) :
    alphaRecBasis α n i 1 = if i = n then 1 else 0 := by
  rw [alphaRecBasis_symm α hn hi 1, sub_self, alphaRecBasis_eval_zero α hn (Nat.sub_le n i)]
  by_cases h : i = n
  · subst h; simp
  · have hlt : i < n := Nat.lt_of_le_of_ne hi h
    have hne : n - i ≠ 0 := by omega
    simp [h, hne]

end RecursiveAlphaRepresentation

section ContinuousMapOperators

/-- The `(n, k)`-th $\alpha$-Bernstein basis polynomial as a continuous function on
`unitInterval = [0, 1]`. -/
@[expose] def alphaBernsteinContinuous (α : ℝ) (n k : ℕ) : C(unitInterval, ℝ) :=
  (alphaBernstein α n k).toContinuousMapOn unitInterval

/-- Definitional equation for `alphaBernsteinContinuous`. -/
lemma alphaBernsteinContinuous_def (α : ℝ) (n k : ℕ) :
    alphaBernsteinContinuous α n k = (alphaBernstein α n k).toContinuousMapOn unitInterval := rfl

@[simp, grind =]
theorem alphaBernsteinContinuous_apply (α : ℝ) (n k : ℕ) (x : unitInterval) :
    alphaBernsteinContinuous α n k x = (alphaBernstein α n k).eval (x : ℝ) := rfl

theorem alphaBernsteinContinuous_nonneg {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (n k : ℕ) (x : unitInterval) :
    0 ≤ alphaBernsteinContinuous α n k x := by
  rw [alphaBernsteinContinuous_apply]
  rcases n with _ | _ | n
  · rcases k with _ | k <;> simp
  · rcases k with _ | _ | k
    · simp [sub_nonneg.mpr x.2.2]
    · simp [x.2.1]
    · simp
  · rw [← alphaRecBasis_eq_alphaBernstein_eval α (by omega : 2 ≤ n + 2)]
    exact alphaRecBasis_nonneg hα0 hα1 x.2.1 x.2.2 (by omega) k

theorem alphaBernsteinContinuous_sum_eq_one (α : ℝ) (n : ℕ) (x : unitInterval) :
    ∑ k : Fin (n + 1), alphaBernsteinContinuous α n k x = 1 := by
  rw [Fin.sum_univ_eq_sum_range fun k ↦ alphaBernsteinContinuous α n k x]
  rcases n with _ | _ | n
  · simp
  · simp [Finset.sum_range_succ]
  · simp only [alphaBernsteinContinuous_apply,
      ← alphaRecBasis_eq_alphaBernstein_eval α (by omega : 2 ≤ n + 2)]
    exact alphaRecBasis_sum_eq_one α (by omega) (x : ℝ)

/-- The `n`-th $\alpha$-Bernstein approximation operator on `C(unitInterval, ℝ)`. -/
@[expose] def alphaBernsteinApprox (α : ℝ) (n : ℕ)
    (f : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  ∑ k : Fin (n + 1), alphaBernsteinContinuous α n k • .const _ (f (bernstein.z k))

/-- Definitional equation for `alphaBernsteinApprox`. -/
lemma alphaBernsteinApprox_def (α : ℝ) (n : ℕ) (f : C(unitInterval, ℝ)) :
    alphaBernsteinApprox α n f =
      ∑ k : Fin (n + 1), alphaBernsteinContinuous α n k • .const _ (f (bernstein.z k)) := rfl

@[simp, grind =]
theorem alphaBernsteinApprox_apply (α : ℝ) (n : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    alphaBernsteinApprox α n f x =
      ∑ k : Fin (n + 1), alphaBernsteinContinuous α n k x * f (bernstein.z k) := by
  simp [alphaBernsteinApprox_def]

@[simp, grind =]
theorem alphaBernsteinApprox_one (α : ℝ) (n : ℕ) :
    alphaBernsteinApprox α n 1 = 1 := by
  ext x
  rw [alphaBernsteinApprox_apply]
  simpa using alphaBernsteinContinuous_sum_eq_one α n x

/-- The `n`-th $\alpha$-Bernstein operator bundled as a `PositiveLinearMap` on
`C(unitInterval, ℝ)` for `α ∈ [0, 1]`. -/
@[expose] def alphaBernsteinPosLinearMap {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := alphaBernsteinApprox α n
      map_add' := fun f g ↦ by
        ext x; simp [Finset.sum_add_distrib, mul_add]
      map_smul' := fun c f ↦ by
        ext x; simp [Finset.mul_sum, mul_left_comm] }
    fun f hf ↦ ContinuousMap.le_def.mpr fun x ↦ by
      change 0 ≤ alphaBernsteinApprox α n f x
      rw [alphaBernsteinApprox_apply]
      exact Finset.sum_nonneg fun k _ ↦
        mul_nonneg (alphaBernsteinContinuous_nonneg hα0 hα1 n k x) (hf (bernstein.z k))

/-- Definitional equation for `alphaBernsteinPosLinearMap`. -/
lemma alphaBernsteinPosLinearMap_def {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    ⇑(alphaBernsteinPosLinearMap hα0 hα1 n) = alphaBernsteinApprox α n := rfl

@[simp, grind =]
theorem alphaBernsteinPosLinearMap_apply {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ)
    (f : C(unitInterval, ℝ)) (x : unitInterval) :
    alphaBernsteinPosLinearMap hα0 hα1 n f x =
      ∑ k : Fin (n + 1), alphaBernsteinContinuous α n k x * f (bernstein.z k) := by
  simp [alphaBernsteinPosLinearMap_def]

@[simp, grind =]
theorem alphaBernsteinPosLinearMap_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (n : ℕ) :
    alphaBernsteinPosLinearMap hα0 hα1 n 1 = 1 :=
  alphaBernsteinApprox_one α n

end ContinuousMapOperators

end

end Papers.arxiv_2407_16175
