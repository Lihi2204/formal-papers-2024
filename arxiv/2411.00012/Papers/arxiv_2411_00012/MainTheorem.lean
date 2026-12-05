module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pang Ern, "Finding Squares in a
   Product of Squares", arXiv:2411.00012, https://arxiv.org/abs/2411.00012. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_00012.PrimeWitnessLarge

import Mathlib.Tactic.NormNum.Prime

/-!
# Non-Squareness of Shifted-Square Products and the Main Diophantine Theorem

Formalization in Lean 4 under standard Lean axioms of the small-$n$ prime-divisor interval
elimination and the main theorems (`lines 127–130, 144–148, 494–502`) of Thang Pang Ern,
*Finding Squares in a Product involving Squares*, `arXiv:2411.00012v1`
(`main.tex`).

This module develops:
1. **Prime-divisor interval elimination for $4 \le n \le 28730$ (`lines 494–501`)**:
   the single-prime odd-valuation criterion showing that whenever $p = k_0^2 + 1$ is prime with
   $1 \le k_0$ and $k_0 \le n < p - k_0$, we have $v_p(P_n) = 1$ and hence $P_n$ is not a square
   (`Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_eq_one_of_prime_eq_sq_add_one`,
   `Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one`), covering
   $4 \le n \le 1830$ (`Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd_of_four_le_le_1830`)
   and $4 \le n \le 28730$
   (`Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd_of_four_le_le_28730`) via the primes
   $p \in \{17, 101, 1297, 1601, 2917, 8101, 28901\}$.
2. **Main non-squareness theorem and uniqueness of $(b, n) = (10, 3)$ (`lines 127–130, 144–148,
   502`, Eq. (7))**:
   - `Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd`: $P_n$ is not a square for every
     $n > 3$ (`\label{pn non square}`).
   - `Papers.«arxiv-2411.00012».isSquare_sqPlusOneProd_iff`: for $n \ge 1$, $P_n$ is a square if
     and only if $n = 3$.
   - `Papers.«arxiv-2411.00012».sqPlusOneProd_eq_sq_iff` and
     `Papers.«arxiv-2411.00012».existsUnique_pos_sqPlusOneProd_eq_sq`: $(b, n) = (10, 3)$ is the
     unique positive integer solution to $\prod_{k=1}^n (k^2 + 1) = b^2$.
   - `Papers.«arxiv-2411.00012».gaussShiftProd_re_eq_zero_iff`: for $n \ge 1$, the Gaussian
     product $\prod_{k=1}^n (k + i)$ is purely imaginary if and only if $n = 3$.

## Main declarations

- **Single-prime odd-valuation criterion and finite interval elimination**:
  - `Papers.«arxiv-2411.00012».padicValNat_sqPlusOneProd_eq_one_of_prime_eq_sq_add_one`,
    `Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one`,
    `Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd_of_four_le_le_1830`,
    `Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd_of_four_le_le_28730`.
- **Main theorems of the paper**:
  - `Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd`,
    `Papers.«arxiv-2411.00012».isSquare_sqPlusOneProd_iff`,
    `Papers.«arxiv-2411.00012».sqPlusOneProd_eq_sq_iff`,
    `Papers.«arxiv-2411.00012».existsUnique_pos_sqPlusOneProd_eq_sq`,
    `Papers.«arxiv-2411.00012».gaussShiftProd_re_eq_zero_iff`.

## Source correspondence

Corresponds to `main.tex` (`lines 127–130, 144–148, 494–502`):
- Finite interval elimination $4 \le n \le 1830$ (`lines 494–501`):
  `Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one`,
  `Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd_of_four_le_le_1830`.
- Theorem `\label{pn non square}` (`lines 144–148, 502`):
  `Papers.«arxiv-2411.00012».not_isSquare_sqPlusOneProd`,
  `Papers.«arxiv-2411.00012».isSquare_sqPlusOneProd_iff`.
- Diophantine equation (7) and Gaussian product (`lines 127–130, 502`):
  `Papers.«arxiv-2411.00012».sqPlusOneProd_eq_sq_iff`,
  `Papers.«arxiv-2411.00012».existsUnique_pos_sqPlusOneProd_eq_sq`,
  `Papers.«arxiv-2411.00012».gaussShiftProd_re_eq_zero_iff`.
-/

namespace Papers.arxiv_2411_00012

@[expose] public section

/-! ### Prime-divisor interval elimination (`lines 494–501`) -/

private lemma padicValNat_prime_mul {p a b : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hb : b ≠ 0) :
    padicValNat p (a * b) = padicValNat p a + padicValNat p b := by
  rw [Nat.padicValNat_def, Nat.padicValNat_def, Nat.padicValNat_def,
    ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp, ← Nat.factorization_def _ hp,
    Nat.factorization_mul ha hb, Finsupp.add_apply]

/-- If $p = k_0^2 + 1$ is prime with $1 \le k_0$ and $k_0 \le n < p - k_0$, then $k = k_0$ is the
unique index in $[1, n]$ with $p \mid k^2 + 1$, and $v_p(P_n) = 1$. -/
theorem padicValNat_sqPlusOneProd_eq_one_of_prime_eq_sq_add_one {p k₀ n : ℕ} (hp : p.Prime)
    (hp_eq : p = k₀ ^ 2 + 1) (hk₀ : 1 ≤ k₀) (hlo : k₀ ≤ n) (hhi : n < p - k₀) :
    padicValNat p (sqPlusOneProd n) = 1 := by
  have hk₀_le_sq : k₀ ≤ k₀ ^ 2 := Nat.le_self_pow (by decide) k₀
  have hnot_dvd : ∀ k : ℕ, 1 ≤ k → k < p - k₀ → k ≠ k₀ → ¬ (p ∣ k ^ 2 + 1) := by
    intro k hk1 hk_hi hne hdvd
    have hdvd_int : ((p : ℤ)) ∣ ((k : ℤ) - (k₀ : ℤ)) * ((k : ℤ) + (k₀ : ℤ)) := by
      have hdvd' : ((p : ℤ)) ∣ ((k : ℤ) ^ 2 + 1) := by exact_mod_cast hdvd
      have hdiff : ((k : ℤ) - (k₀ : ℤ)) * ((k : ℤ) + (k₀ : ℤ)) =
          ((k : ℤ) ^ 2 + 1) - (p : ℤ) := by
        have hp_int : (p : ℤ) = (k₀ : ℤ) ^ 2 + 1 := by exact_mod_cast hp_eq
        rw [hp_int]
        ring
      rw [hdiff]
      exact dvd_sub hdvd' dvd_rfl
    have hp_int_prime : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hp_int_prime.dvd_or_dvd hdvd_int with hsub | hadd
    · obtain ⟨q, hq⟩ := hsub
      have hq0 : q = 0 := by
        rcases lt_trichotomy q 0 with hneg | rfl | hpos
        · have hle : (p : ℤ) * q ≤ (p : ℤ) * (-1) :=
            mul_le_mul_of_nonneg_left (by omega) (by positivity)
          rw [← hq] at hle
          omega
        · rfl
        · have hge : (p : ℤ) * 1 ≤ (p : ℤ) * q :=
            mul_le_mul_of_nonneg_left (by omega) (by positivity)
          rw [← hq] at hge
          omega
      rw [hq0, mul_zero] at hq
      omega
    · obtain ⟨q, hq⟩ := hadd
      have hq_pos : 0 < q := by
        by_contra hle
        have hle' : (p : ℤ) * q ≤ (p : ℤ) * 0 :=
          mul_le_mul_of_nonneg_left (by omega) (by positivity)
        rw [← hq] at hle'
        omega
      have hge : (p : ℤ) * 1 ≤ (p : ℤ) * q :=
        mul_le_mul_of_nonneg_left (by omega) (by positivity)
      rw [← hq] at hge
      omega
  have hval_one : padicValNat p 1 = 0 := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp, Nat.factorization_one,
      Finsupp.coe_zero, Pi.zero_apply]
  have hval_self : padicValNat p p = 1 := by
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp, hp.factorization_self]
  have hval_not_dvd : ∀ m : ℕ, ¬ (p ∣ m) → padicValNat p m = 0 := by
    intro m hm
    rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp]
    exact Nat.factorization_eq_zero_of_not_dvd hm
  have h_below : ∀ m : ℕ, m < k₀ → padicValNat p (sqPlusOneProd m) = 0 := by
    intro m
    induction m with
    | zero =>
      intro _
      rw [sqPlusOneProd_zero]
      exact hval_one
    | succ m ih =>
      intro hm
      rw [sqPlusOneProd_succ, padicValNat_prime_mul hp (sqPlusOneProd_ne_zero m) (by positivity),
        ih (by omega), zero_add]
      exact hval_not_dvd _ (hnot_dvd (m + 1) (by omega) (by omega) (by omega))
  have h_above : ∀ m : ℕ, k₀ ≤ m → m < p - k₀ → padicValNat p (sqPlusOneProd m) = 1 := by
    intro m hm_lo
    induction m, hm_lo using Nat.le_induction with
    | base =>
      intro _
      rcases k₀ with _ | k'
      · omega
      · rw [sqPlusOneProd_succ,
          padicValNat_prime_mul hp (sqPlusOneProd_ne_zero k') (by positivity),
          h_below k' (by omega), zero_add, ← hp_eq]
        exact hval_self
    | succ m hm_lo ih =>
      intro hm_hi
      rw [sqPlusOneProd_succ, padicValNat_prime_mul hp (sqPlusOneProd_ne_zero m) (by positivity),
        ih (by omega),
        hval_not_dvd _ (hnot_dvd (m + 1) (by omega) (by omega) (by omega)),
        add_zero]
  exact h_above n hlo hhi

/-- Single-prime odd-valuation criterion (`lines 497–498`, `\label{important lemma}`): if
$p = k_0^2 + 1$ is prime with $1 \le k_0$ and $k_0 \le n < p - k_0$, then $P_n$ is not a square. -/
theorem not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one {p k₀ n : ℕ} (hp : p.Prime)
    (hp_eq : p = k₀ ^ 2 + 1) (hk₀ : 1 ≤ k₀) (hlo : k₀ ≤ n) (hhi : n < p - k₀) :
    ¬ IsSquare (sqPlusOneProd n) := by
  rintro ⟨m, hm⟩
  have hm0 : m ≠ 0 := by
    rintro rfl
    simp only [zero_mul] at hm
    exact sqPlusOneProd_ne_zero n hm
  have hval := padicValNat_sqPlusOneProd_eq_one_of_prime_eq_sq_add_one hp hp_eq hk₀ hlo hhi
  rw [hm, padicValNat_prime_mul hp hm0 hm0] at hval
  omega

/-- $P_n$ is not a perfect square for $4 \le n \le 1830$ (`lines 494–501`). -/
theorem not_isSquare_sqPlusOneProd_of_four_le_le_1830 {n : ℕ} (hlo : 4 ≤ n) (hhi : n ≤ 1830) :
    ¬ IsSquare (sqPlusOneProd n) := by
  by_cases h1 : n ≤ 12
  · exact not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one (p := 17) (k₀ := 4)
      (by norm_num) rfl (by omega) (by omega) (by omega)
  by_cases h2 : n ≤ 90
  · exact not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one (p := 101) (k₀ := 10)
      (by norm_num) rfl (by omega) (by omega) (by omega)
  by_cases h3 : n ≤ 1260
  · exact not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one (p := 1297) (k₀ := 36)
      (by norm_num) rfl (by omega) (by omega) (by omega)
  by_cases h4 : n ≤ 1560
  · exact not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one (p := 1601) (k₀ := 40)
      (by norm_num) rfl (by omega) (by omega) (by omega)
  · exact not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one (p := 2917) (k₀ := 54)
      (by norm_num) rfl (by omega) (by omega) (by omega)

/-- $P_n$ is not a perfect square for $4 \le n \le 28730$, bridging $n = 4$ to the analytic
threshold $n \ge 28663$. -/
theorem not_isSquare_sqPlusOneProd_of_four_le_le_28730 {n : ℕ} (hlo : 4 ≤ n) (hhi : n ≤ 28730) :
    ¬ IsSquare (sqPlusOneProd n) := by
  by_cases h1 : n ≤ 1830
  · exact not_isSquare_sqPlusOneProd_of_four_le_le_1830 hlo h1
  by_cases h2 : n ≤ 2862
  · exact not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one (p := 2917) (k₀ := 54)
      (by norm_num) rfl (by omega) (by omega) (by omega)
  by_cases h3 : n ≤ 8010
  · exact not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one (p := 8101) (k₀ := 90)
      (by norm_num) rfl (by omega) (by omega) (by omega)
  · exact not_isSquare_sqPlusOneProd_of_prime_eq_sq_add_one (p := 28901) (k₀ := 170)
      (by norm_num) rfl (by omega) (by omega) (by omega)

/-! ### Main theorems (`\label{pn non square}` and Eq. (7)) -/

/-- **Main Theorem (`\label{pn non square}`, `lines 144–148, 502`)**:
For every integer $n > 3$, the shifted-square product $P_n = \prod_{k=1}^n (k^2 + 1)$ is not a
perfect square. -/
theorem not_isSquare_sqPlusOneProd {n : ℕ} (hn : 3 < n) : ¬ IsSquare (sqPlusOneProd n) := by
  by_cases hle : n ≤ 28730
  · exact not_isSquare_sqPlusOneProd_of_four_le_le_28730 (by omega) hle
  · exact not_isSquare_sqPlusOneProd_of_ge_28663 (by omega)

/-- Complete classification of square values of $P_n$ for $n \ge 1$: $P_n$ is a perfect square if
and only if $n = 3$. -/
theorem isSquare_sqPlusOneProd_iff {n : ℕ} (hn : 1 ≤ n) : IsSquare (sqPlusOneProd n) ↔ n = 3 := by
  constructor
  · intro hsq
    rcases lt_trichotomy n 3 with hlt | rfl | hgt
    · have hn12 : n = 1 ∨ n = 2 := by omega
      rcases hn12 with rfl | rfl
      · norm_num [sqPlusOneProd_succ, sqPlusOneProd_zero] at hsq
        rcases hsq with ⟨_ | _ | m, hm⟩
        · simp at hm
        · simp at hm
        · simp only [Nat.add_mul, Nat.mul_add] at hm
          omega
      · norm_num [sqPlusOneProd_succ, sqPlusOneProd_zero] at hsq
        rcases hsq with ⟨_ | _ | _ | _ | m, hm⟩
        · simp at hm
        · simp at hm
        · simp at hm
        · simp at hm
        · simp only [Nat.add_mul, Nat.mul_add] at hm
          omega
    · rfl
    · exact absurd hsq (not_isSquare_sqPlusOneProd hgt)
  · rintro rfl
    exact isSquare_sqPlusOneProd_three

/-- **Diophantine Equation (7) (`lines 127–130, 502`)**:
In positive integers $b, n \ge 1$, $\prod_{k=1}^n (k^2 + 1) = b^2$ holds if and only if
$b = 10$ and $n = 3$. -/
theorem sqPlusOneProd_eq_sq_iff {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    sqPlusOneProd n = b ^ 2 ↔ b = 10 ∧ n = 3 := by
  constructor
  · intro heq
    have hsq : IsSquare (sqPlusOneProd n) := ⟨b, by rw [heq, sq]⟩
    have hn3 : n = 3 := (isSquare_sqPlusOneProd_iff hn).mp hsq
    subst hn3
    rw [sqPlusOneProd_three] at heq
    have hb10 : b = 10 := by
      nlinarith [show b ^ 2 = 100 from heq.symm]
    exact ⟨hb10, rfl⟩
  · rintro ⟨rfl, rfl⟩
    rw [sqPlusOneProd_three]
    norm_num

/-- Uniqueness form of Diophantine Equation (7) (`lines 127–130, 502`): $(10, 3)$ is the unique
positive integer pair $(b, n)$ satisfying $\prod_{k=1}^n (k^2 + 1) = b^2$. -/
theorem existsUnique_pos_sqPlusOneProd_eq_sq :
    ∃! p : ℕ × ℕ, 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ sqPlusOneProd p.2 = p.1 ^ 2 := by
  refine ⟨(10, 3), ⟨by decide, by decide, by rw [sqPlusOneProd_three]; norm_num⟩, ?_⟩
  rintro ⟨b, n⟩ ⟨hb, hn, heq⟩
  obtain ⟨rfl, rfl⟩ := (sqPlusOneProd_eq_sq_iff hb hn).mp heq
  rfl

/-- Answer to the opening Gaussian-product question (`lines 127–130`): for $n \ge 1$, the complex
product $\prod_{k=1}^n (k + i)$ has zero real part if and only if $n = 3$. -/
theorem gaussShiftProd_re_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) :
    (gaussShiftProd n).re = 0 ↔ n = 3 := by
  constructor
  · intro hre
    exact (isSquare_sqPlusOneProd_iff hn).mp (isSquare_sqPlusOneProd_of_re_eq_zero hre)
  · rintro rfl
    norm_num [gaussShiftProd_three]

end

end Papers.arxiv_2411_00012
