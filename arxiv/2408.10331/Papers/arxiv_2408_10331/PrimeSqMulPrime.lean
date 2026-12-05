module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yikai Chao, Josh Gabel, Carlye Larson,
   George David Nasr, "Revisiting Dice Relabeling using Cyclotomic Polynomials",
   arXiv:2408.10331 (v2), https://arxiv.org/abs/2408.10331. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Set.Card
public import Papers.arxiv_2408_10331.PrimeSqMulPrimeElimination

import Mathlib.RingTheory.Polynomial.Cyclotomic.Eval

/-!
# Classification of Two-Dice Relabelings of Size `p^2 q`

This module completes the classification of two-dice relabelings of size `m = p^2 q` for distinct
primes `p ≠ q`, establishing Theorem 4.6 in Lean with standard axioms, following Yikai Chao,
Josh Gabel, Carlye Larson, and George David Nasr, *Revisiting Dice Relabeling using Cyclotomic
Polynomials* (`arXiv:2408.10331v2`).

## Main declarations

* `Papers.arxiv_2408_10331.divisors_p2q_erase_one`,
  `Papers.arxiv_2408_10331.freqPoly_two_p2q`, `Papers.arxiv_2408_10331.p2qDual`,
  `Papers.arxiv_2408_10331.p2qPoly_mul_dual`: divisor structure of `p^2 q`, frequency-polynomial
  factorization, and dual symmetry of candidate generating polynomials.
* `Papers.arxiv_2408_10331.p2qPoly_injective`,
  `Papers.arxiv_2408_10331.dieOfPoly_p2qPoly_injective`,
  `Papers.arxiv_2408_10331.p2q_candidate_of_mul_genPoly_eq`: uniqueness of exponent vectors and
  reduction of every valid size-`p^2 q` pair to `p2qPoly` and its dual.
* `Papers.arxiv_2408_10331.p2qValidVectors`, `Papers.arxiv_2408_10331.p2qValidPairs`,
  `Papers.arxiv_2408_10331.isNonnegPoly_p2qCore_of_mem`,
  `Papers.arxiv_2408_10331.isDiePoly_p2qPoly_of_mem`,
  `Papers.arxiv_2408_10331.mem_p2qValidVectors_of_isNonnegPoly_both`: Table 4 exponent vectors
  and pairs, positivity of all 15 valid solutions, and elimination of the remaining 12 vectors.
* `Papers.arxiv_2408_10331.isSolutionDieFor_two_p2q_iff`,
  `Papers.arxiv_2408_10331.isTwoDicePair_p2q_iff`,
  `Papers.arxiv_2408_10331.finite_solutionDice_p2q`,
  `Papers.arxiv_2408_10331.ncard_solutionDice_p2q`,
  `Papers.arxiv_2408_10331.ncard_twoDicePairs_p2q`: Theorem 4.6 characterization, finiteness,
  exact counts (`15` solution dice, `8` unordered pairs), and `p = 2, q = 3` non-vacuity.

## Source correspondence

* Section 4, candidate reduction and dual symmetry: `divisors_p2q_erase_one`,
  `freqPoly_two_p2q`, `p2qDual`, `p2qPoly_mul_dual`, `p2q_candidate_of_mul_genPoly_eq`,
  `p2q_candidate_of_isSolutionDieFor`.
* Tables 1–3: `mem_p2qValidVectors_of_isNonnegPoly_both`.
* Table 4: `p2qValidVectors`, `p2qValidPairs`,
  `isNonnegPoly_p2qCore_of_mem`, `isDiePoly_p2qPoly_of_mem`.
* Theorem 4.6: `isSolutionDieFor_two_p2q_iff`, `isTwoDicePair_p2q_iff`,
  `isTwoDicePair_p2q_mk_iff`, `finite_solutionDice_p2q`, `ncard_solutionDice_p2q`,
  `ncard_twoDicePairs_p2q`.

## Formalization notes

* In Section 4 (`arXiv:2408.10331v2`, `Revisiting_Dice_Cyclotomic.tex:385`), the identity
  `\phi_{p^2} \phi_{qp^2} = \phi_{p^2}(x^q)` is misprinted as
  `\phi_{p^2}\phi_{qp^2}=\phi_{p^2}(x^2)`. All 15 vectors in Table 4 remain valid using
  `Φ_{p^2}(X) Φ_{p^2 q}(X) = Φ_{p^2}(X^q)` (`¬ q ∣ p^2`).
-/

public section

namespace Papers.arxiv_2408_10331

/-! ### 1. Divisors of `p^2 q`, Frequency Factorization, and Candidate Form -/

private lemma p2q_q_ne_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : q ≠ p ^ 2 := fun heq ↦ by
  rcases hq.eq_one_or_self_of_dvd p ⟨p, by rw [heq, sq]⟩ with h1 | hself
  · exact hp.ne_one h1
  · have := hp.two_le; rw [sq] at heq; nlinarith

private lemma p2q_sq_ne_mul {p q : ℕ} (hp : p.Prime) (hpq : p ≠ q) : p ^ 2 ≠ p * q :=
  fun heq ↦ hpq (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [sq] using heq))

private lemma p2q_lt_bounds {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    1 < p ∧ 1 < q ∧ p < p ^ 2 ∧ p < p * q ∧ q < p * q ∧ p ^ 2 < p ^ 2 * q ∧
      p * q < p ^ 2 * q ∧ q < p ^ 2 * q := by
  have hp2 : 2 ≤ p := hp.two_le; have hq2 : 2 ≤ q := hq.two_le
  have hp_sq : p < p ^ 2 := by rw [sq]; nlinarith
  have hp_pq : p < p * q := by nlinarith
  have hq_pq : q < p * q := by nlinarith
  have hp2_p2q : p ^ 2 < p ^ 2 * q := by
    have hpos : 0 < p ^ 2 := pow_pos hp.pos 2
    nlinarith
  have hpq_p2q : p * q < p ^ 2 * q := by
    have hpos : 0 < p * q := mul_pos hp.pos hq.pos
    rw [sq, mul_assoc]; nlinarith
  exact ⟨by omega, by omega, hp_sq, hp_pq, hq_pq, hp2_p2q, hpq_p2q, lt_trans hq_pq hpq_p2q⟩

/-- For distinct primes `p ≠ q`, the divisors of `p^2 q` greater than `1` are precisely
`{p, p^2, q, p * q, p^2 * q}`. -/
theorem divisors_p2q_erase_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    (p ^ 2 * q).divisors.erase 1 = {p, p ^ 2, q, p * q, p ^ 2 * q} := by
  have hp2q_ne : p ^ 2 * q ≠ 0 := (mul_pos (pow_pos hp.pos 2) hq.pos).ne'
  rcases p2q_lt_bounds hp hq with ⟨h1p, h1q, _, _, _, _, _, _⟩
  ext d
  simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd1, hdvd, _⟩
    by_cases hqd : q ∣ d
    · rcases hqd with ⟨k, rfl⟩
      have hk_dvd : k ∣ p ^ 2 := by
        rw [mul_comm (p ^ 2) q] at hdvd
        exact (Nat.mul_dvd_mul_iff_left hq.pos).mp hdvd
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hk_dvd
      interval_cases i
      · simp
      · right; right; right; left; ring
      · right; right; right; right; ring
    · have hcop : d.Coprime q := (hq.coprime_iff_not_dvd.mpr hqd).symm
      have hd_p2 : d ∣ p ^ 2 := hcop.dvd_of_dvd_mul_right hdvd
      obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hd_p2
      interval_cases i
      · exact absurd rfl hd1
      · left; simp
      · right; left; rfl
  · rintro (h | h | h | h | h) <;> rw [h]
    · exact ⟨h1p.ne', ⟨p * q, by ring⟩, hp2q_ne⟩
    · exact ⟨by nlinarith, ⟨q, by ring⟩, hp2q_ne⟩
    · exact ⟨h1q.ne', ⟨p ^ 2, by ring⟩, hp2q_ne⟩
    · exact ⟨by nlinarith, ⟨p, by ring⟩, hp2q_ne⟩
    · exact ⟨by nlinarith, dvd_rfl, hp2q_ne⟩

private lemma prod_p2q_divisors {M : Type*} [CommMonoid M] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (f : ℕ → M) :
    ∏ d ∈ (p ^ 2 * q).divisors.erase 1, f d =
      f p * f (p ^ 2) * f q * f (p * q) * f (p ^ 2 * q) := by
  rw [divisors_p2q_erase_one hp hq]
  rcases p2q_lt_bounds hp hq with ⟨_, _, hp_p2, hp_pq, hq_pq, hp2_p2q, hpq_p2q, _⟩
  have hp_mem : p ∉ ({p ^ 2, q, p * q, p ^ 2 * q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e | e) <;> [omega; exact hpq e; omega; omega]
  have hp2_mem : p ^ 2 ∉ ({q, p * q, p ^ 2 * q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e) <;> [exact p2q_q_ne_sq hp hq e.symm; exact p2q_sq_ne_mul hp hpq e; omega]
  have hq_mem : q ∉ ({p * q, p ^ 2 * q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (e | e) <;> omega
  have hpq_mem : p * q ∉ ({p ^ 2 * q} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [Finset.prod_insert hp_mem, Finset.prod_insert hp2_mem, Finset.prod_insert hq_mem,
    Finset.prod_insert hpq_mem, Finset.prod_singleton]
  simp only [mul_assoc]

/-- Cyclotomic factorization of the two-dice frequency polynomial of size `p^2 q`. -/
theorem freqPoly_two_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    freqPoly 2 (p ^ 2 * q) =
      Polynomial.X ^ 2 * Polynomial.cyclotomic q ℤ ^ 2 *
        Polynomial.cyclotomic p ℤ ^ 2 * Polynomial.cyclotomic (p ^ 2) ℤ ^ 2 *
        Polynomial.cyclotomic (p * q) ℤ ^ 2 * Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ 2 := by
  have hpos : 0 < p ^ 2 * q := mul_pos (pow_pos hp.pos 2) hq.pos
  rw [freqPoly_eq_X_pow_mul_prod_cyclotomic hpos,
    prod_p2q_divisors hp hq hpq (fun d ↦ Polynomial.cyclotomic d ℤ ^ 2)]
  ring

/-- The standard `(p^2 q)`-sided die corresponds to the exponent vector `(1, 1, 1, 1)`. -/
theorem p2qPoly_standard {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    p2qPoly p q 1 1 1 1 = (standardDie (p ^ 2 * q)).genPoly := by
  have hpos : 0 < p ^ 2 * q := mul_pos (pow_pos hp.pos 2) hq.pos
  rw [genPoly_standardDie_eq_X_mul_prod_cyclotomic hpos,
    prod_p2q_divisors hp hq hpq (fun d ↦ Polynomial.cyclotomic d ℤ), p2qPoly_def, p2qCore_def]
  simp only [pow_one]
  ring

/-- Dual exponent-vector involution `(c_p, c_{p^2}, c_{pq}, c_{p^2 q}) ↦
(2 - c_p, 2 - c_{p^2}, 2 - c_{pq}, 2 - c_{p^2 q})` pairing two candidate dice of size `p^2 q`. -/
def p2qDual (v : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (2 - v.1, 2 - v.2.1, 2 - v.2.2.1, 2 - v.2.2.2)

theorem p2qDual_def (v : ℕ × ℕ × ℕ × ℕ) :
    p2qDual v = (2 - v.1, 2 - v.2.1, 2 - v.2.2.1, 2 - v.2.2.2) := by rfl

@[simp] theorem p2qDual_mk (a b c d : ℕ) :
    p2qDual (a, b, c, d) = (2 - a, 2 - b, 2 - c, 2 - d) := by rfl

/-- Product of `p2qPoly` and its dual equals `freqPoly 2 (p^2 * q)` whenever all exponents are
at most `2`. -/
theorem p2qPoly_mul_dual {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {c_p c_p2 c_pq c_p2q : ℕ} (hcp : c_p ≤ 2) (hcp2 : c_p2 ≤ 2) (hcpq : c_pq ≤ 2)
    (hcp2q : c_p2q ≤ 2) :
    p2qPoly p q c_p c_p2 c_pq c_p2q *
        p2qPoly p q (2 - c_p) (2 - c_p2) (2 - c_pq) (2 - c_p2q) =
      freqPoly 2 (p ^ 2 * q) := by
  have h1 : c_p + (2 - c_p) = 2 := by omega
  have h2 : c_p2 + (2 - c_p2) = 2 := by omega
  have h3 : c_pq + (2 - c_pq) = 2 := by omega
  have h4 : c_p2q + (2 - c_p2q) = 2 := by omega
  rw [freqPoly_two_p2q hp hq hpq, p2qPoly_def, p2qPoly_def, p2qCore_def, p2qCore_def]
  calc
    (Polynomial.X * (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic p ℤ ^ c_p *
        Polynomial.cyclotomic (p ^ 2) ℤ ^ c_p2 * Polynomial.cyclotomic (p * q) ℤ ^ c_pq *
        Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ c_p2q)) *
      (Polynomial.X * (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic p ℤ ^ (2 - c_p) *
        Polynomial.cyclotomic (p ^ 2) ℤ ^ (2 - c_p2) *
        Polynomial.cyclotomic (p * q) ℤ ^ (2 - c_pq) *
        Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ (2 - c_p2q))) =
      Polynomial.X ^ 2 * Polynomial.cyclotomic q ℤ ^ 2 *
        (Polynomial.cyclotomic p ℤ ^ c_p * Polynomial.cyclotomic p ℤ ^ (2 - c_p)) *
        (Polynomial.cyclotomic (p ^ 2) ℤ ^ c_p2 * Polynomial.cyclotomic (p ^ 2) ℤ ^ (2 - c_p2)) *
        (Polynomial.cyclotomic (p * q) ℤ ^ c_pq * Polynomial.cyclotomic (p * q) ℤ ^ (2 - c_pq)) *
        (Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ c_p2q *
          Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ (2 - c_p2q)) := by ring
    _ = Polynomial.X ^ 2 * Polynomial.cyclotomic q ℤ ^ 2 * Polynomial.cyclotomic p ℤ ^ 2 *
        Polynomial.cyclotomic (p ^ 2) ℤ ^ 2 * Polynomial.cyclotomic (p * q) ℤ ^ 2 *
        Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ 2 := by
      rw [← pow_add, h1, ← pow_add, h2, ← pow_add, h3, ← pow_add, h4]

private lemma prod_p2q_expSupport {M : Type*} [CommMonoid M] {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (f : ℕ → M) :
    ∏ d ∈ ({p, p ^ 2, p * q, p ^ 2 * q} : Finset ℕ), f d =
      f p * f (p ^ 2) * f (p * q) * f (p ^ 2 * q) := by
  rcases p2q_lt_bounds hp hq with ⟨_, _, _, _, _, _, _, _⟩
  have hp_mem : p ∉ ({p ^ 2, p * q, p ^ 2 * q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (e | e | e) <;> omega
  have hp2_mem : p ^ 2 ∉ ({p * q, p ^ 2 * q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e) <;> [exact p2q_sq_ne_mul hp hpq e; omega]
  have hpq_mem : p * q ∉ ({p ^ 2 * q} : Finset ℕ) := by
    simp only [Finset.mem_singleton]; omega
  rw [Finset.prod_insert hp_mem, Finset.prod_insert hp2_mem, Finset.prod_insert hpq_mem,
    Finset.prod_singleton]
  simp only [mul_assoc]

/-- Uniqueness of exponent tuples `(c_p, c_{p^2}, c_{pq}, c_{p^2 q})` for `p2qPoly`. -/
theorem p2qPoly_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {c_p c_p2 c_pq c_p2q c'_p c'_p2 c'_pq c'_p2q : ℕ}
    (h : p2qPoly p q c_p c_p2 c_pq c_p2q = p2qPoly p q c'_p c'_p2 c'_pq c'_p2q) :
    c_p = c'_p ∧ c_p2 = c'_p2 ∧ c_pq = c'_pq ∧ c_p2q = c'_p2q := by
  have hne : Polynomial.X * Polynomial.cyclotomic q ℤ ≠ 0 :=
    mul_ne_zero (Polynomial.X_ne_zero (R := ℤ)) (Polynomial.cyclotomic_ne_zero q ℤ)
  have hcore :
      Polynomial.cyclotomic p ℤ ^ c_p * Polynomial.cyclotomic (p ^ 2) ℤ ^ c_p2 *
          Polynomial.cyclotomic (p * q) ℤ ^ c_pq * Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ c_p2q =
        Polynomial.cyclotomic p ℤ ^ c'_p * Polynomial.cyclotomic (p ^ 2) ℤ ^ c'_p2 *
          Polynomial.cyclotomic (p * q) ℤ ^ c'_pq *
          Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ c'_p2q := by
    apply mul_left_cancel₀ hne
    calc
      (Polynomial.X * Polynomial.cyclotomic q ℤ) *
          (Polynomial.cyclotomic p ℤ ^ c_p * Polynomial.cyclotomic (p ^ 2) ℤ ^ c_p2 *
            Polynomial.cyclotomic (p * q) ℤ ^ c_pq *
            Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ c_p2q) =
          p2qPoly p q c_p c_p2 c_pq c_p2q := by
        rw [p2qPoly_def, p2qCore_def]; ring
      _ = p2qPoly p q c'_p c'_p2 c'_pq c'_p2q := h
      _ = (Polynomial.X * Polynomial.cyclotomic q ℤ) *
          (Polynomial.cyclotomic p ℤ ^ c'_p * Polynomial.cyclotomic (p ^ 2) ℤ ^ c'_p2 *
            Polynomial.cyclotomic (p * q) ℤ ^ c'_pq *
            Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ c'_p2q) := by
        rw [p2qPoly_def, p2qCore_def]; ring
  let S : Finset ℕ := {p, p ^ 2, p * q, p ^ 2 * q}
  have hS : ∀ d ∈ S, 0 < d := fun d hd ↦ by
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact hp.pos
    · exact pow_pos hp.pos 2
    · exact mul_pos hp.pos hq.pos
    · exact mul_pos (pow_pos hp.pos 2) hq.pos
  let f₁ : ℕ → ℕ := fun d ↦
    if d = p then c_p else if d = p ^ 2 then c_p2 else if d = p * q then c_pq else c_p2q
  let f₂ : ℕ → ℕ := fun d ↦
    if d = p then c'_p else if d = p ^ 2 then c'_p2 else if d = p * q then c'_pq else c'_p2q
  rcases p2q_lt_bounds hp hq with ⟨_, _, hp_p2, hp_pq, _, hp2_p2q, hpq_p2q, _⟩
  have hp_p2q : p < p ^ 2 * q := lt_trans hp_pq hpq_p2q
  have hsq_ne : p ^ 2 ≠ p * q := p2q_sq_ne_mul hp hpq
  have hf₁_eq : ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ f₁ d =
      Polynomial.cyclotomic p ℤ ^ c_p * Polynomial.cyclotomic (p ^ 2) ℤ ^ c_p2 *
        Polynomial.cyclotomic (p * q) ℤ ^ c_pq * Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ c_p2q := by
    rw [prod_p2q_expSupport hp hq hpq]
    simp only [f₁, ↓reduceIte, hp_p2.ne', hp_pq.ne', hsq_ne.symm, hp_p2q.ne', hp2_p2q.ne',
      hpq_p2q.ne']
  have hf₂_eq : ∏ d ∈ S, Polynomial.cyclotomic d ℤ ^ f₂ d =
      Polynomial.cyclotomic p ℤ ^ c'_p * Polynomial.cyclotomic (p ^ 2) ℤ ^ c'_p2 *
        Polynomial.cyclotomic (p * q) ℤ ^ c'_pq *
        Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ c'_p2q := by
    rw [prod_p2q_expSupport hp hq hpq]
    simp only [f₂, ↓reduceIte, hp_p2.ne', hp_pq.ne', hsq_ne.symm, hp_p2q.ne', hp2_p2q.ne',
      hpq_p2q.ne']
  have hinj := prod_cyclotomic_pow_injective hS (hf₁_eq.trans (hcore.trans hf₂_eq.symm))
  have hp_eq := hinj p (by simp [S])
  have hp2_eq := hinj (p ^ 2) (by simp [S])
  have hpq_eq := hinj (p * q) (by simp [S])
  have hp2q_eq := hinj (p ^ 2 * q) (by simp [S])
  simp only [f₁, f₂, ↓reduceIte, hp_p2.ne', hp_pq.ne', hsq_ne.symm, hp_p2q.ne', hp2_p2q.ne',
    hpq_p2q.ne'] at hp_eq hp2_eq hpq_eq hp2q_eq
  exact ⟨hp_eq, hp2_eq, hpq_eq, hp2q_eq⟩

/-- Uniqueness of exponent tuples `(c_p, c_{p^2}, c_{pq}, c_{p^2 q})` under `dieOfPoly` composed
with `p2qPoly`. -/
theorem dieOfPoly_p2qPoly_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {v₁ v₂ : ℕ × ℕ × ℕ × ℕ}
    (hv₁ : IsDiePoly (p2qPoly p q v₁.1 v₁.2.1 v₁.2.2.1 v₁.2.2.2))
    (hv₂ : IsDiePoly (p2qPoly p q v₂.1 v₂.2.1 v₂.2.2.1 v₂.2.2.2))
    (h : dieOfPoly (p2qPoly p q v₁.1 v₁.2.1 v₁.2.2.1 v₁.2.2.2) hv₁ =
      dieOfPoly (p2qPoly p q v₂.1 v₂.2.1 v₂.2.2.1 v₂.2.2.2) hv₂) :
    v₁ = v₂ := by
  have hgen := congrArg Die.genPoly h
  rw [genPoly_dieOfPoly, genPoly_dieOfPoly] at hgen
  rcases p2qPoly_injective hp hq hpq hgen with ⟨h1, h2, h3, h4⟩
  rcases v₁ with ⟨a1, b1, c1, d1⟩
  rcases v₂ with ⟨a2, b2, c2, d2⟩
  simp only at h1 h2 h3 h4
  simp [h1, h2, h3, h4]

/-- Any pair of dice whose product of generating polynomials equals `freqPoly 2 (p^2 * q)` comes
from an exponent vector `(c_p, c_{p^2}, c_{pq}, c_{p^2 q})` with `c_p + c_{p^2} = 2`, `c_{pq} ≤ 2`,
`c_{p^2 q} ≤ 2`, and its dual, both having nonnegative coefficients. -/
theorem p2q_candidate_of_mul_genPoly_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {D₁ D₂ : Die} (hsz₁ : D₁.size = p ^ 2 * q)
    (hmul : D₁.genPoly * D₂.genPoly = freqPoly 2 (p ^ 2 * q)) :
    ∃ c_p c_p2 c_pq c_p2q : ℕ,
      c_p + c_p2 = 2 ∧ c_pq ≤ 2 ∧ c_p2q ≤ 2 ∧
      D₁.genPoly = p2qPoly p q c_p c_p2 c_pq c_p2q ∧
      D₂.genPoly = p2qPoly p q (2 - c_p) (2 - c_p2) (2 - c_pq) (2 - c_p2q) ∧
      IsNonnegPoly (p2qPoly p q c_p c_p2 c_pq c_p2q) ∧
      IsNonnegPoly (p2qPoly p q (2 - c_p) (2 - c_p2) (2 - c_pq) (2 - c_p2q)) := by
  have hp2q_pos : 0 < p ^ 2 * q := mul_pos (pow_pos hp.pos 2) hq.pos
  let S := (p ^ 2 * q).divisors.erase 1
  have hS : ∀ d ∈ S, 1 < d := fun d hd ↦ by
    rcases Finset.mem_erase.mp hd with ⟨hd1, hd_div⟩
    have hd_pos := Nat.pos_of_mem_divisors hd_div
    omega
  rw [freqPoly_eq_X_pow_mul_prod_cyclotomic hp2q_pos] at hmul
  obtain ⟨c₁, c₂, hgen₁, hgen₂, hsum⟩ := genPoly_mul_eq_cyclotomic_factorization hS hmul
  have hS_eq : S = {p, p ^ 2, q, p * q, p ^ 2 * q} := divisors_p2q_erase_one hp hq
  have hp_mem : p ∈ S := by rw [hS_eq]; simp
  have hp2_mem : p ^ 2 ∈ S := by rw [hS_eq]; simp
  have hq_mem : q ∈ S := by rw [hS_eq]; simp
  have hpq_mem : p * q ∈ S := by rw [hS_eq]; simp
  have hp2q_mem : p ^ 2 * q ∈ S := by rw [hS_eq]; simp
  have hsum_p := hsum p hp_mem
  have hsum_p2 := hsum (p ^ 2) hp2_mem
  have hsum_q := hsum q hq_mem
  have hsum_pq := hsum (p * q) hpq_mem
  have hsum_p2q := hsum (p ^ 2 * q) hp2q_mem
  have hev1 : (p ^ 2 * q : ℤ) =
      (p : ℤ) ^ (c₁ p + c₁ (p ^ 2)) * (q : ℤ) ^ c₁ q := by
    have h1 := eval_one_genPoly D₁
    rw [hsz₁, hgen₁, Polynomial.eval_mul, Polynomial.eval_X, one_mul, Polynomial.eval_prod] at h1
    rw [prod_p2q_divisors hp hq hpq] at h1
    simp only [Polynomial.eval_pow, eval_one_cyclotomic_prime_int hp,
      eval_one_cyclotomic_prime_pow_int (by decide : 1 ≤ 2) hp,
      eval_one_cyclotomic_prime_int hq, eval_one_cyclotomic_mul_primes hp hq hpq,
      eval_one_cyclotomic_sq_mul_prime hp hq hpq, one_pow, mul_one] at h1
    rw [← pow_add] at h1
    exact h1.symm
  have hev1_nat : p ^ 2 * q = p ^ (c₁ p + c₁ (p ^ 2)) * q ^ c₁ q := by
    exact_mod_cast hev1
  have hcq_le : c₁ q ≤ 2 := by omega
  have hq_ndvd_p : ¬ q ∣ p := fun hd ↦ by
    rcases hp.eq_one_or_self_of_dvd q hd with h1 | hs
    · exact hq.ne_one h1
    · exact hpq hs.symm
  have hcq : c₁ q = 1 := by
    interval_cases hc : c₁ q
    · exfalso
      simp only [pow_zero, mul_one] at hev1_nat
      have hqdvd : q ∣ p ^ (c₁ p + c₁ (p ^ 2)) := ⟨p ^ 2, by linarith⟩
      exact hq_ndvd_p (hq.dvd_of_dvd_pow hqdvd)
    · rfl
    · exfalso
      have hcancel : p ^ 2 = p ^ (c₁ p + c₁ (p ^ 2)) * q := by
        rw [pow_two q] at hev1_nat
        nlinarith [hq.pos]
      have hqdvd : q ∣ p ^ 2 := ⟨p ^ (c₁ p + c₁ (p ^ 2)), by linarith⟩
      exact hq_ndvd_p (hq.dvd_of_dvd_pow hqdvd)
  have hcp_sum : c₁ p + c₁ (p ^ 2) = 2 := by
    rw [hcq, pow_one] at hev1_nat
    have hp_eq : p ^ 2 = p ^ (c₁ p + c₁ (p ^ 2)) := Nat.eq_of_mul_eq_mul_right hq.pos hev1_nat
    exact (Nat.pow_right_injective hp.two_le hp_eq).symm
  have hcq₂ : c₂ q = 1 := by omega
  have hcp₂ : c₂ p = 2 - c₁ p := by omega
  have hcp2₂ : c₂ (p ^ 2) = 2 - c₁ (p ^ 2) := by omega
  have hcpq₂ : c₂ (p * q) = 2 - c₁ (p * q) := by omega
  have hcp2q₂ : c₂ (p ^ 2 * q) = 2 - c₁ (p ^ 2 * q) := by omega
  have hD₁_eq : D₁.genPoly = p2qPoly p q (c₁ p) (c₁ (p ^ 2)) (c₁ (p * q)) (c₁ (p ^ 2 * q)) := by
    rw [hgen₁, prod_p2q_divisors hp hq hpq, p2qPoly_def, p2qCore_def, hcq, pow_one]
    ring
  have hD₂_eq : D₂.genPoly =
      p2qPoly p q (2 - c₁ p) (2 - c₁ (p ^ 2)) (2 - c₁ (p * q)) (2 - c₁ (p ^ 2 * q)) := by
    rw [hgen₂, prod_p2q_divisors hp hq hpq, p2qPoly_def, p2qCore_def, hcq₂, pow_one,
      hcp₂, hcp2₂, hcpq₂, hcp2q₂]
    ring
  refine ⟨c₁ p, c₁ (p ^ 2), c₁ (p * q), c₁ (p ^ 2 * q), hcp_sum, by omega, by omega,
    hD₁_eq, hD₂_eq, ?_, ?_⟩
  · exact hD₁_eq ▸ isNonnegPoly_genPoly D₁
  · exact hD₂_eq ▸ isNonnegPoly_genPoly D₂

/-- Reduction of any two-dice solution die of size `p^2 q` to the candidate `p2qPoly` form with
nonnegative dual. -/
theorem p2q_candidate_of_isSolutionDieFor {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {D : Die} (hD : IsSolutionDieFor 2 (p ^ 2 * q) D) :
    ∃ c_p c_p2 c_pq c_p2q : ℕ,
      c_p + c_p2 = 2 ∧ c_pq ≤ 2 ∧ c_p2q ≤ 2 ∧
      D.genPoly = p2qPoly p q c_p c_p2 c_pq c_p2q ∧
      IsNonnegPoly (p2qPoly p q c_p c_p2 c_pq c_p2q) ∧
      IsNonnegPoly (p2qPoly p q (2 - c_p) (2 - c_p2) (2 - c_pq) (2 - c_p2q)) := by
  rw [isSolutionDieFor_two_iff] at hD
  rcases hD with ⟨hszD, E, _, hfreq⟩
  rw [samePairSumFreq_iff_mul_genPoly_eq, ← sq, ← freqPoly_two] at hfreq
  obtain ⟨c_p, c_p2, c_pq, c_p2q, hsum, hpq_le, hp2q_le, hgenD, _, hnn1, hnn2⟩ :=
    p2q_candidate_of_mul_genPoly_eq hp hq hpq hszD hfreq
  exact ⟨c_p, c_p2, c_pq, c_p2q, hsum, hpq_le, hp2q_le, hgenD, hnn1, hnn2⟩

/-! ### 2. Table 4 Valid Vectors and Positivity of All 15 Solutions -/

/-- The 15 valid exponent vectors `(c_p, c_{p^2}, c_{pq}, c_{p^2 q})` from Table 4 of the paper. -/
def p2qValidVectors : Finset (ℕ × ℕ × ℕ × ℕ) :=
  { (1, 1, 0, 0), (1, 1, 2, 2),
    (1, 1, 0, 1), (1, 1, 2, 1),
    (1, 1, 1, 0), (1, 1, 1, 2),
    (2, 0, 1, 0), (0, 2, 1, 2),
    (2, 0, 1, 1), (0, 2, 1, 1),
    (2, 0, 2, 0), (0, 2, 0, 2),
    (2, 0, 2, 1), (0, 2, 0, 1),
    (1, 1, 1, 1) }

theorem p2qValidVectors_def :
    p2qValidVectors =
      { (1, 1, 0, 0), (1, 1, 2, 2),
        (1, 1, 0, 1), (1, 1, 2, 1),
        (1, 1, 1, 0), (1, 1, 1, 2),
        (2, 0, 1, 0), (0, 2, 1, 2),
        (2, 0, 1, 1), (0, 2, 1, 1),
        (2, 0, 2, 0), (0, 2, 0, 2),
        (2, 0, 2, 1), (0, 2, 0, 1),
        (1, 1, 1, 1) } := by rfl

/-- The 8 unordered dual pairs of valid exponent vectors from Table 4 of the paper. -/
def p2qValidPairs : Finset (Sym2 (ℕ × ℕ × ℕ × ℕ)) :=
  { s((1, 1, 0, 0), (1, 1, 2, 2)),
    s((1, 1, 0, 1), (1, 1, 2, 1)),
    s((1, 1, 1, 0), (1, 1, 1, 2)),
    s((2, 0, 1, 0), (0, 2, 1, 2)),
    s((2, 0, 1, 1), (0, 2, 1, 1)),
    s((2, 0, 2, 0), (0, 2, 0, 2)),
    s((2, 0, 2, 1), (0, 2, 0, 1)),
    s((1, 1, 1, 1), (1, 1, 1, 1)) }

theorem p2qValidPairs_def :
    p2qValidPairs =
      { s((1, 1, 0, 0), (1, 1, 2, 2)),
        s((1, 1, 0, 1), (1, 1, 2, 1)),
        s((1, 1, 1, 0), (1, 1, 1, 2)),
        s((2, 0, 1, 0), (0, 2, 1, 2)),
        s((2, 0, 1, 1), (0, 2, 1, 1)),
        s((2, 0, 2, 0), (0, 2, 0, 2)),
        s((2, 0, 2, 1), (0, 2, 0, 1)),
        s((1, 1, 1, 1), (1, 1, 1, 1)) } := by rfl

/-- There are `15` valid exponent vectors in Table 4. -/
@[simp] theorem card_p2qValidVectors : p2qValidVectors.card = 15 := by decide

/-- There are `8` valid unordered pairs of exponent vectors in Table 4. -/
@[simp] theorem card_p2qValidPairs : p2qValidPairs.card = 8 := by decide

/-- The set `p2qValidVectors` is closed under the dual involution `p2qDual`. -/
theorem mem_p2qValidVectors_dual {v : ℕ × ℕ × ℕ × ℕ} (hv : v ∈ p2qValidVectors) :
    p2qDual v ∈ p2qValidVectors := by
  revert v hv; decide

/-- `p2qDual` is an involution on `p2qValidVectors`. -/
theorem p2qDual_involutive_of_mem {v : ℕ × ℕ × ℕ × ℕ} (hv : v ∈ p2qValidVectors) :
    p2qDual (p2qDual v) = v := by
  revert v hv; decide

/-- Every valid vector `v ∈ p2qValidVectors` has coordinate bounds `v.1 ≤ 2`, `v.2.1 ≤ 2`,
`v.2.2.1 ≤ 2`, and `v.2.2.2 ≤ 2`. -/
theorem bounds_of_mem_p2qValidVectors {v : ℕ × ℕ × ℕ × ℕ} (hv : v ∈ p2qValidVectors) :
    v.1 ≤ 2 ∧ v.2.1 ≤ 2 ∧ v.2.2.1 ≤ 2 ∧ v.2.2.2 ≤ 2 := by
  revert v hv; decide

/-- Membership of `s(u, v)` in `p2qValidPairs` characterizes dual valid vectors. -/
theorem mem_p2qValidPairs_iff {u v : ℕ × ℕ × ℕ × ℕ} :
    s(u, v) ∈ p2qValidPairs ↔ u ∈ p2qValidVectors ∧ v = p2qDual u := by
  constructor
  · intro h
    simp only [p2qValidPairs, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff] at h
    rcases h with (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
        (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      decide
  · rintro ⟨hu, rfl⟩
    revert u hu; decide

private lemma isNonnegPoly_cyclotomic_p_mul_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    IsNonnegPoly (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ) := by
  have hndvd : ¬ q ∣ p := fun hd ↦ by
    rcases hp.eq_one_or_self_of_dvd q hd with h1 | hs
    · exact hq.ne_one h1
    · exact hpq hs.symm
  rw [mul_comm p q, cyclotomic_mul_cyclotomic_prime_mul hq hndvd]
  exact (isNonnegPoly_cyclotomic_prime hp).expand q

private lemma isNonnegPoly_cyclotomic_p2_mul_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    IsNonnegPoly (Polynomial.cyclotomic (p ^ 2) ℤ * Polynomial.cyclotomic (p ^ 2 * q) ℤ) := by
  have hndvd : ¬ q ∣ p ^ 2 := fun hd ↦ by
    rcases hp.eq_one_or_self_of_dvd q (hq.dvd_of_dvd_pow hd) with h1 | hs
    · exact hq.ne_one h1
    · exact hpq hs.symm
  rw [mul_comm (p ^ 2) q, cyclotomic_mul_cyclotomic_prime_mul hq hndvd]
  exact (isNonnegPoly_cyclotomic_prime_pow hp (by decide : 1 ≤ 2)).expand q

private lemma isNonnegPoly_cyclotomic_q_mul_pq_mul_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    IsNonnegPoly (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p * q) ℤ *
      Polynomial.cyclotomic (p ^ 2 * q) ℤ) := by
  have hprod := isNonnegPoly_prod_cyclotomic_prime_pow_mul hp hq hpq 2
  simpa [Finset.prod_range_succ, pow_zero, pow_one, one_mul, mul_assoc] using hprod

/-- Every exponent vector in `p2qValidVectors` yields a `p2qCore` polynomial with nonnegative
coefficients for all distinct primes `p ≠ q`. -/
theorem isNonnegPoly_p2qCore_of_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {v : ℕ × ℕ × ℕ × ℕ} (hv : v ∈ p2qValidVectors) :
    IsNonnegPoly (p2qCore p q v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  have hA : IsNonnegPoly (Polynomial.cyclotomic p ℤ) := isNonnegPoly_cyclotomic_prime hp
  have hB : IsNonnegPoly (Polynomial.cyclotomic q ℤ) := isNonnegPoly_cyclotomic_prime hq
  have hC : IsNonnegPoly (Polynomial.cyclotomic (p ^ 2) ℤ) :=
    isNonnegPoly_cyclotomic_prime_pow hp (by decide : 1 ≤ 2)
  have hD₁ : IsNonnegPoly (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ) :=
    isNonnegPoly_cyclotomic_p_mul_pq hp hq hpq
  have hD₃ : IsNonnegPoly (Polynomial.cyclotomic (p ^ 2) ℤ *
      Polynomial.cyclotomic (p ^ 2 * q) ℤ) :=
    isNonnegPoly_cyclotomic_p2_mul_p2q hp hq hpq
  have hD₄ : IsNonnegPoly (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p * q) ℤ *
      Polynomial.cyclotomic (p ^ 2 * q) ℤ) :=
    isNonnegPoly_cyclotomic_q_mul_pq_mul_p2q hp hq hpq
  simp only [p2qValidVectors, Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show p2qCore p q 1 1 0 0 =
        Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic p ℤ *
          Polynomial.cyclotomic (p ^ 2) ℤ by simp [p2qCore_def]]
    exact (hB.mul hA).mul hC
  · rw [show p2qCore p q 1 1 2 2 =
        (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p * q) ℤ *
          Polynomial.cyclotomic (p ^ 2 * q) ℤ) *
          (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ) *
          (Polynomial.cyclotomic (p ^ 2) ℤ * Polynomial.cyclotomic (p ^ 2 * q) ℤ) by
        rw [p2qCore_def]; ring]
    exact (hD₄.mul hD₁).mul hD₃
  · rw [show p2qCore p q 1 1 0 1 =
        Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic p ℤ *
          (Polynomial.cyclotomic (p ^ 2) ℤ * Polynomial.cyclotomic (p ^ 2 * q) ℤ) by
        rw [p2qCore_def]; ring]
    exact (hB.mul hA).mul hD₃
  · rw [show p2qCore p q 1 1 2 1 =
        (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p * q) ℤ *
          Polynomial.cyclotomic (p ^ 2 * q) ℤ) *
          (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ) *
          Polynomial.cyclotomic (p ^ 2) ℤ by
        rw [p2qCore_def]; ring]
    exact (hD₄.mul hD₁).mul hC
  · rw [show p2qCore p q 1 1 1 0 =
        Polynomial.cyclotomic q ℤ *
          (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ) *
          Polynomial.cyclotomic (p ^ 2) ℤ by
        rw [p2qCore_def]; ring]
    exact (hB.mul hD₁).mul hC
  · rw [show p2qCore p q 1 1 1 2 =
        (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p * q) ℤ *
          Polynomial.cyclotomic (p ^ 2 * q) ℤ) * Polynomial.cyclotomic p ℤ *
          (Polynomial.cyclotomic (p ^ 2) ℤ * Polynomial.cyclotomic (p ^ 2 * q) ℤ) by
        rw [p2qCore_def]; ring]
    exact (hD₄.mul hA).mul hD₃
  · rw [show p2qCore p q 2 0 1 0 =
        Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic p ℤ *
          (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ) by
        rw [p2qCore_def]; ring]
    exact (hB.mul hA).mul hD₁
  · rw [show p2qCore p q 0 2 1 2 =
        (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p * q) ℤ *
          Polynomial.cyclotomic (p ^ 2 * q) ℤ) * Polynomial.cyclotomic (p ^ 2) ℤ *
          (Polynomial.cyclotomic (p ^ 2) ℤ * Polynomial.cyclotomic (p ^ 2 * q) ℤ) by
        rw [p2qCore_def]; ring]
    exact (hD₄.mul hC).mul hD₃
  · rw [show p2qCore p q 2 0 1 1 =
        (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p * q) ℤ *
          Polynomial.cyclotomic (p ^ 2 * q) ℤ) * Polynomial.cyclotomic p ℤ ^ 2 by
        rw [p2qCore_def]; ring]
    exact hD₄.mul (hA.pow 2)
  · rw [show p2qCore p q 0 2 1 1 =
        (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p * q) ℤ *
          Polynomial.cyclotomic (p ^ 2 * q) ℤ) * Polynomial.cyclotomic (p ^ 2) ℤ ^ 2 by
        rw [p2qCore_def]; ring]
    exact hD₄.mul (hC.pow 2)
  · rw [show p2qCore p q 2 0 2 0 =
        Polynomial.cyclotomic q ℤ *
          (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ) ^ 2 by
        rw [p2qCore_def]; ring]
    exact hB.mul (hD₁.pow 2)
  · rw [show p2qCore p q 0 2 0 2 =
        Polynomial.cyclotomic q ℤ *
          (Polynomial.cyclotomic (p ^ 2) ℤ * Polynomial.cyclotomic (p ^ 2 * q) ℤ) ^ 2 by
        rw [p2qCore_def]; ring]
    exact hB.mul (hD₃.pow 2)
  · rw [show p2qCore p q 2 0 2 1 =
        (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p * q) ℤ *
          Polynomial.cyclotomic (p ^ 2 * q) ℤ) * Polynomial.cyclotomic p ℤ *
          (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ) by
        rw [p2qCore_def]; ring]
    exact (hD₄.mul hA).mul hD₁
  · rw [show p2qCore p q 0 2 0 1 =
        Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p ^ 2) ℤ *
          (Polynomial.cyclotomic (p ^ 2) ℤ * Polynomial.cyclotomic (p ^ 2 * q) ℤ) by
        rw [p2qCore_def]; ring]
    exact (hB.mul hC).mul hD₃
  · rw [show p2qCore p q 1 1 1 1 =
        (Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (p * q) ℤ *
          Polynomial.cyclotomic (p ^ 2 * q) ℤ) * Polynomial.cyclotomic p ℤ *
          Polynomial.cyclotomic (p ^ 2) ℤ by
        rw [p2qCore_def]; ring]
    exact (hD₄.mul hA).mul hC

/-- Every exponent vector in `p2qValidVectors` produces a valid die generating polynomial
`p2qPoly`. -/
theorem isDiePoly_p2qPoly_of_mem {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {v : ℕ × ℕ × ℕ × ℕ} (hv : v ∈ p2qValidVectors) :
    IsDiePoly (p2qPoly p q v.1 v.2.1 v.2.2.1 v.2.2.2) :=
  (isDiePoly_p2qPoly_iff p q v.1 v.2.1 v.2.2.1 v.2.2.2).mpr
    (isNonnegPoly_p2qCore_of_mem hp hq hpq hv)

/-! ### 3. Elimination of the Remaining 12 Candidate Vectors -/

/-- Among the `27` exponent vectors satisfying `c_p + c_{p^2} = 2`, `c_{pq} ≤ 2`, and
`c_{p^2 q} ≤ 2`, only the `15` vectors in `p2qValidVectors` have both `p2qPoly` and its dual
nonnegative. -/
theorem mem_p2qValidVectors_of_isNonnegPoly_both {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) {c_p c_p2 c_pq c_p2q : ℕ}
    (hsum : c_p + c_p2 = 2) (hpq_le : c_pq ≤ 2) (hp2q_le : c_p2q ≤ 2)
    (h1 : IsNonnegPoly (p2qPoly p q c_p c_p2 c_pq c_p2q))
    (h2 : IsNonnegPoly (p2qPoly p q (2 - c_p) (2 - c_p2) (2 - c_pq) (2 - c_p2q))) :
    (c_p, c_p2, c_pq, c_p2q) ∈ p2qValidVectors := by
  have hcp_le : c_p ≤ 2 := by omega
  have hcp2 : c_p2 = 2 - c_p := by omega
  subst hcp2
  interval_cases c_p <;> interval_cases c_pq <;> interval_cases c_p2q <;>
    simp only [Nat.reduceSub] at h1 h2
  · exact absurd h2 (not_isNonnegPoly_p2qPoly_2022 hp hq hpq)
  · decide
  · decide
  · exact absurd h2 (not_isNonnegPoly_p2qPoly_2012 hp hq hpq)
  · decide
  · decide
  · exact absurd h1 (not_isNonnegPoly_p2qPoly_of_lt hp hq hpq (by decide))
  · exact absurd h1 (not_isNonnegPoly_p2qPoly_of_lt hp hq hpq (by decide))
  · exact absurd h1 (not_isNonnegPoly_p2qPoly_of_lt hp hq hpq (by decide))
  · decide
  · decide
  · exact absurd h1 (not_isNonnegPoly_p2qPoly_1102 hp hq hpq)
  · decide
  · decide
  · decide
  · exact absurd h2 (not_isNonnegPoly_p2qPoly_1102 hp hq hpq)
  · decide
  · decide
  · exact absurd h2 (not_isNonnegPoly_p2qPoly_of_lt hp hq hpq (by decide))
  · exact absurd h2 (not_isNonnegPoly_p2qPoly_of_lt hp hq hpq (by decide))
  · exact absurd h2 (not_isNonnegPoly_p2qPoly_of_lt hp hq hpq (by decide))
  · decide
  · decide
  · exact absurd h1 (not_isNonnegPoly_p2qPoly_2012 hp hq hpq)
  · decide
  · decide
  · exact absurd h1 (not_isNonnegPoly_p2qPoly_2022 hp hq hpq)

/-! ### 4. Theorem 4.6: Exact Classification, Cardinalities, and Non-Vacuity -/

private lemma sum_fst_snd_of_mem_p2qValidVectors {v : ℕ × ℕ × ℕ × ℕ}
    (hv : v ∈ p2qValidVectors) : v.1 + v.2.1 = 2 := by
  revert v hv; decide

private lemma dual_sum_fst_snd_of_mem_p2qValidVectors {v : ℕ × ℕ × ℕ × ℕ}
    (hv : v ∈ p2qValidVectors) : (2 - v.1) + (2 - v.2.1) = 2 := by
  revert v hv; decide

/-- Exact characterization of two-dice solution dice of size `p^2 q` (Theorem 4.6). -/
theorem isSolutionDieFor_two_p2q_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {D : Die} :
    IsSolutionDieFor 2 (p ^ 2 * q) D ↔
      ∃ v ∈ p2qValidVectors, D.genPoly = p2qPoly p q v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  constructor
  · intro hD
    obtain ⟨c_p, c_p2, c_pq, c_p2q, hsum, hpq_le, hp2q_le, hgen, h1, h2⟩ :=
      p2q_candidate_of_isSolutionDieFor hp hq hpq hD
    exact ⟨(c_p, c_p2, c_pq, c_p2q),
      mem_p2qValidVectors_of_isNonnegPoly_both hp hq hpq hsum hpq_le hp2q_le h1 h2, hgen⟩
  · rintro ⟨v, hv, hgen⟩
    have hv' := mem_p2qValidVectors_dual hv
    have hbounds := bounds_of_mem_p2qValidVectors hv
    let E : Die := dieOfPoly
      (p2qPoly p q (p2qDual v).1 (p2qDual v).2.1 (p2qDual v).2.2.1 (p2qDual v).2.2.2)
      (isDiePoly_p2qPoly_of_mem hp hq hpq hv')
    rw [isSolutionDieFor_two_iff]
    have hDsz : D.size = p ^ 2 * q := by
      have hev := eval_one_genPoly D
      rw [hgen, eval_one_p2qPoly hp hq hpq, sum_fst_snd_of_mem_p2qValidVectors hv] at hev
      exact Int.ofNat.inj (by
        calc
          (D.size : ℤ) = (q : ℤ) * (p : ℤ) ^ 2 := hev.symm
          _ = ((p ^ 2 * q : ℕ) : ℤ) := by push_cast; ring)
    have hEsz : E.size = p ^ 2 * q := by
      dsimp only [E]
      rw [size_dieOfPoly, eval_one_p2qPoly hp hq hpq, p2qDual_def]
      dsimp only
      rw [dual_sum_fst_snd_of_mem_p2qValidVectors hv]
      have hcast : ((q : ℤ) * (p : ℤ) ^ 2) = ((p ^ 2 * q : ℕ) : ℤ) := by push_cast; ring
      rw [hcast, Int.toNat_natCast]
    refine ⟨hDsz, E, hEsz, ?_⟩
    dsimp only [E]
    rw [samePairSumFreq_iff_mul_genPoly_eq, hgen, genPoly_dieOfPoly, p2qDual_def]
    dsimp only
    rw [← sq, ← freqPoly_two]
    exact p2qPoly_mul_dual hp hq hpq hbounds.1 hbounds.2.1 hbounds.2.2.1 hbounds.2.2.2

private lemma isTwoDicePair_p2q_of_gens {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {A B : Die} {w : ℕ × ℕ × ℕ × ℕ} (hw : w ∈ p2qValidVectors)
    (hA : A.genPoly = p2qPoly p q w.1 w.2.1 w.2.2.1 w.2.2.2)
    (hB : B.genPoly = p2qPoly p q (2 - w.1) (2 - w.2.1) (2 - w.2.2.1) (2 - w.2.2.2)) :
    IsTwoDicePair (p ^ 2 * q) s(A, B) := by
  have hwb := bounds_of_mem_p2qValidVectors hw
  have hAsz : A.size = p ^ 2 * q := by
    have hev := eval_one_genPoly A
    rw [hA, eval_one_p2qPoly hp hq hpq, sum_fst_snd_of_mem_p2qValidVectors hw] at hev
    exact Int.ofNat.inj (by
      calc
        (A.size : ℤ) = (q : ℤ) * (p : ℤ) ^ 2 := hev.symm
        _ = ((p ^ 2 * q : ℕ) : ℤ) := by push_cast; ring)
  have hBsz : B.size = p ^ 2 * q := by
    have hev := eval_one_genPoly B
    rw [hB, eval_one_p2qPoly hp hq hpq, dual_sum_fst_snd_of_mem_p2qValidVectors hw] at hev
    exact Int.ofNat.inj (by
      calc
        (B.size : ℤ) = (q : ℤ) * (p : ℤ) ^ 2 := hev.symm
        _ = ((p ^ 2 * q : ℕ) : ℤ) := by push_cast; ring)
  rw [isTwoDicePair_mk_iff]
  refine ⟨hAsz, hBsz, ?_⟩
  rw [samePairSumFreq_iff_mul_genPoly_eq, hA, hB, ← sq, ← freqPoly_two]
  exact p2qPoly_mul_dual hp hq hpq hwb.1 hwb.2.1 hwb.2.2.1 hwb.2.2.2

/-- Exact characterization of unordered two-dice pairs of size `p^2 q` (Theorem 4.6). -/
theorem isTwoDicePair_p2q_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {P : Sym2 Die} :
    IsTwoDicePair (p ^ 2 * q) P ↔
      ∃ Q ∈ p2qValidPairs,
        P.map Die.genPoly = Q.map fun v ↦ p2qPoly p q v.1 v.2.1 v.2.2.1 v.2.2.2 := by
  constructor
  · intro hP
    rcases P with ⟨D₁, D₂⟩
    rw [isTwoDicePair_mk_iff] at hP
    rcases hP with ⟨hsz₁, _, hfreq⟩
    rw [samePairSumFreq_iff_mul_genPoly_eq, ← sq, ← freqPoly_two] at hfreq
    obtain ⟨c_p, c_p2, c_pq, c_p2q, hsum, hpq_le, hp2q_le, hgen₁, hgen₂, h1, h2⟩ :=
      p2q_candidate_of_mul_genPoly_eq hp hq hpq hsz₁ hfreq
    have hv : (c_p, c_p2, c_pq, c_p2q) ∈ p2qValidVectors :=
      mem_p2qValidVectors_of_isNonnegPoly_both hp hq hpq hsum hpq_le hp2q_le h1 h2
    refine ⟨s((c_p, c_p2, c_pq, c_p2q), p2qDual (c_p, c_p2, c_pq, c_p2q)),
      mem_p2qValidPairs_iff.mpr ⟨hv, rfl⟩, ?_⟩
    simp only [Sym2.map_mk, p2qDual_mk, hgen₁, hgen₂]
  · rintro ⟨Q, hQ, hmap⟩
    rcases P with ⟨D₁, D₂⟩
    rcases Q with ⟨u, v⟩
    obtain ⟨hu, rfl⟩ := mem_p2qValidPairs_iff.mp hQ
    simp only [Sym2.map_mk, Sym2.eq_iff, p2qDual_def] at hmap
    rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact isTwoDicePair_p2q_of_gens hp hq hpq hu h1 h2
    · change IsTwoDicePair (p ^ 2 * q) s(D₁, D₂)
      rw [Sym2.eq_swap]
      exact isTwoDicePair_p2q_of_gens hp hq hpq hu h2 h1

/-- Explicit pair characterization of `IsTwoDicePair (p^2 * q) s(D₁, D₂)` in terms of
`p2qValidVectors`. -/
theorem isTwoDicePair_p2q_mk_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {D₁ D₂ : Die} :
    IsTwoDicePair (p ^ 2 * q) s(D₁, D₂) ↔
      ∃ v ∈ p2qValidVectors,
        D₁.genPoly = p2qPoly p q v.1 v.2.1 v.2.2.1 v.2.2.2 ∧
        D₂.genPoly = p2qPoly p q (2 - v.1) (2 - v.2.1) (2 - v.2.2.1) (2 - v.2.2.2) := by
  rw [isTwoDicePair_p2q_iff hp hq hpq]
  constructor
  · rintro ⟨Q, hQ, hmap⟩
    rcases Q with ⟨u, v⟩
    obtain ⟨hu, rfl⟩ := mem_p2qValidPairs_iff.mp hQ
    simp only [Sym2.map_mk, Sym2.eq_iff, p2qDual_def] at hmap
    rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨u, hu, h1, h2⟩
    · have hbounds := bounds_of_mem_p2qValidVectors hu
      refine ⟨p2qDual u, mem_p2qValidVectors_dual hu, h1, ?_⟩
      rw [h2, p2qDual_def]
      have ha : 2 - (2 - u.1) = u.1 := by omega
      have hb : 2 - (2 - u.2.1) = u.2.1 := by omega
      have hc : 2 - (2 - u.2.2.1) = u.2.2.1 := by omega
      have hd : 2 - (2 - u.2.2.2) = u.2.2.2 := by omega
      rw [ha, hb, hc, hd]
  · rintro ⟨v, hv, h1, h2⟩
    refine ⟨s(v, p2qDual v), mem_p2qValidPairs_iff.mpr ⟨hv, rfl⟩, ?_⟩
    simp only [Sym2.map_mk, p2qDual_def, h1, h2]

/-- General finiteness of the set of two-dice solution dice of size `m`. -/
theorem finite_solutionDice_two (m : ℕ) :
    Finite {D : Die // IsSolutionDieFor 2 m D} := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : Subsingleton {D : Die // IsSolutionDieFor 2 0 D} := ⟨fun D₁ D₂ ↦ by
      rcases D₁ with ⟨D₁, h1⟩; rcases D₂ with ⟨D₂, h2⟩
      obtain ⟨hs1, _⟩ := isSolutionDieFor_two_iff.mp h1
      obtain ⟨hs2, _⟩ := isSolutionDieFor_two_iff.mp h2
      have hcard₁ : D₁.faces.card = 0 := by rw [Die.card_faces]; exact hs1
      have hcard₂ : D₂.faces.card = 0 := by rw [Die.card_faces]; exact hs2
      ext j
      rw [Multiset.card_eq_zero.mp hcard₁, Multiset.card_eq_zero.mp hcard₂]⟩
    exact Finite.of_subsingleton
  · have hbound : ∀ D : {D : Die // IsSolutionDieFor 2 m D},
        ∀ l ∈ D.1.faces, l ∈ Finset.Icc 1 (2 * m) := by
      rintro ⟨D, hD⟩ l hl
      obtain ⟨_, E, hEsz, hfreq⟩ := isSolutionDieFor_two_iff.mp hD
      have hEne : E.faces ≠ 0 := by
        intro h0
        rw [← Die.card_faces, h0, Multiset.card_zero] at hEsz
        omega
      obtain ⟨k, hk⟩ := Multiset.exists_mem_of_ne_zero hEne
      have hmem : l + k ∈ pairSums D E := by
        rw [pairSums_def]
        exact Multiset.mem_map.mpr ⟨(l, k), Multiset.mem_product.mpr ⟨hl, hk⟩, rfl⟩
      rw [samePairSumFreq_def] at hfreq
      rw [hfreq, pairSums_def] at hmem
      rcases Multiset.mem_map.mp hmem with ⟨p, hp_mem, hsum⟩
      rcases Multiset.mem_product.mp hp_mem with ⟨hp1, hp2⟩
      rw [faces_standardDie, Finset.mem_val, Finset.mem_Icc] at hp1 hp2
      exact Finset.mem_Icc.mpr ⟨D.faces_pos l hl, by omega⟩
    let f : {D : Die // IsSolutionDieFor 2 m D} → (Finset.Icc 1 (2 * m) → Fin (m + 1)) :=
      fun D x ↦ ⟨D.1.faces.count x.1, by
        obtain ⟨hsz, _⟩ := isSolutionDieFor_two_iff.mp D.2
        have hle := Multiset.count_le_card x.1 D.1.faces
        rw [Die.card_faces, hsz] at hle
        omega⟩
    refine Finite.of_injective f fun D₁ D₂ h ↦ ?_
    ext j
    by_cases hj : j ∈ Finset.Icc 1 (2 * m)
    · have hfx := congrArg (fun g ↦ (g ⟨j, hj⟩).val) h
      simpa [f] using hfx
    · have hc1 : D₁.1.faces.count j = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ hj (hbound D₁ j hmem)
      have hc2 : D₂.1.faces.count j = 0 :=
        Multiset.count_eq_zero.mpr fun hmem ↦ hj (hbound D₂ j hmem)
      rw [hc1, hc2]

/-- General finiteness of the set of unordered two-dice relabeling pairs of size `m`. -/
theorem finite_twoDicePairs (m : ℕ) :
    Finite {P : Sym2 Die // IsTwoDicePair m P} := by
  have : Finite {D : Die // IsSolutionDieFor 2 m D} := finite_solutionDice_two m
  have hpairs : ∀ P : {P : Sym2 Die // IsTwoDicePair m P},
      ∃ p : Sym2 {D : Die // IsSolutionDieFor 2 m D}, p.map Subtype.val = P.1 := by
    rintro ⟨P, hP⟩
    rcases P with ⟨D₁, D₂⟩
    rw [isTwoDicePair_mk_iff] at hP
    rcases hP with ⟨h1, h2, hfreq⟩
    have hs1 : IsSolutionDieFor 2 m D₁ := isSolutionDieFor_two_iff.mpr ⟨h1, D₂, h2, hfreq⟩
    have hs2 : IsSolutionDieFor 2 m D₂ :=
      isSolutionDieFor_two_iff.mpr ⟨h2, D₁, h1, (samePairSumFreq_comm_left _ _ _ _).mp hfreq⟩
    exact ⟨s(⟨D₁, hs1⟩, ⟨D₂, hs2⟩), rfl⟩
  choose g hg using hpairs
  refine Finite.of_injective g fun P₁ P₂ h ↦ ?_
  apply Subtype.ext
  rw [← hg P₁, ← hg P₂, h]

/-- Explicit bijection between size-`(p^2 q)` two-dice solution dice and `p2qValidVectors`. -/
noncomputable def solutionDiceP2qEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    {D : Die // IsSolutionDieFor 2 (p ^ 2 * q) D} ≃ p2qValidVectors := by
  let toVec : {D : Die // IsSolutionDieFor 2 (p ^ 2 * q) D} → p2qValidVectors := fun D ↦
    ⟨Classical.choose ((isSolutionDieFor_two_p2q_iff hp hq hpq).mp D.2),
      (Classical.choose_spec ((isSolutionDieFor_two_p2q_iff hp hq hpq).mp D.2)).1⟩
  let ofVec : p2qValidVectors → {D : Die // IsSolutionDieFor 2 (p ^ 2 * q) D} := fun v ↦
    ⟨dieOfPoly (p2qPoly p q v.1.1 v.1.2.1 v.1.2.2.1 v.1.2.2.2)
        (isDiePoly_p2qPoly_of_mem hp hq hpq v.2),
      (isSolutionDieFor_two_p2q_iff hp hq hpq).mpr
        ⟨v.1, v.2, genPoly_dieOfPoly _ (isDiePoly_p2qPoly_of_mem hp hq hpq v.2)⟩⟩
  refine ⟨toVec, ofVec, ?_, ?_⟩
  · intro D
    apply Subtype.ext
    apply genPoly_injective
    dsimp only [toVec, ofVec]
    rw [genPoly_dieOfPoly]
    exact (Classical.choose_spec ((isSolutionDieFor_two_p2q_iff hp hq hpq).mp D.2)).2.symm
  · intro v
    apply Subtype.ext
    dsimp only [toVec, ofVec]
    have hw_spec := (Classical.choose_spec ((isSolutionDieFor_two_p2q_iff hp hq hpq).mp
      ((isSolutionDieFor_two_p2q_iff hp hq hpq).mpr
        ⟨v.1, v.2, genPoly_dieOfPoly _ (isDiePoly_p2qPoly_of_mem hp hq hpq v.2)⟩))).2
    have hgen := hw_spec.symm.trans (genPoly_dieOfPoly _ _)
    rcases p2qPoly_injective hp hq hpq hgen with ⟨h1, h2, h3, h4⟩
    rcases v with ⟨⟨a, b, c, d⟩, hv⟩
    ext <;> simp only at h1 h2 h3 h4 ⊢
    · exact h1
    · exact h2
    · exact h3
    · exact h4

private lemma sym2_map_injective {α β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (Sym2.map f) := by
  intro x y h
  rcases x with ⟨a, b⟩
  rcases y with ⟨c, d⟩
  simp only [Sym2.map_mk, Sym2.eq_iff] at h ⊢
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨hf h1, hf h2⟩
  · exact Or.inr ⟨hf h1, hf h2⟩

/-- Explicit bijection between size-`(p^2 q)` two-dice relabeling pairs and `p2qValidPairs`. -/
noncomputable def twoDicePairsP2qEquiv {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    {P : Sym2 Die // IsTwoDicePair (p ^ 2 * q) P} ≃ p2qValidPairs := by
  let polyOfVec : ℕ × ℕ × ℕ × ℕ → Polynomial ℤ :=
    fun v ↦ p2qPoly p q v.1 v.2.1 v.2.2.1 v.2.2.2
  let vecToDie : ℕ × ℕ × ℕ × ℕ → Die := fun v ↦
    if hv : v ∈ p2qValidVectors then
      dieOfPoly (polyOfVec v) (isDiePoly_p2qPoly_of_mem hp hq hpq hv)
    else standardDie 1
  have hgen_vecToDie : ∀ {v : ℕ × ℕ × ℕ × ℕ}, v ∈ p2qValidVectors →
      (vecToDie v).genPoly = polyOfVec v := by
    intro v hv
    dsimp only [vecToDie]
    rw [dite_eq_left hv, genPoly_dieOfPoly]
  have hmap_pair_gen : ∀ {Q₀ : Sym2 (ℕ × ℕ × ℕ × ℕ)}, Q₀ ∈ p2qValidPairs →
      (Q₀.map vecToDie).map Die.genPoly = Q₀.map polyOfVec := by
    intro Q₀ hQ₀
    rcases Q₀ with ⟨a, b⟩
    obtain ⟨ha, rfl⟩ := mem_p2qValidPairs_iff.mp hQ₀
    rw [Sym2.map_map]
    simp only [Sym2.map_mk, Function.comp_def, hgen_vecToDie ha,
      hgen_vecToDie (mem_p2qValidVectors_dual ha)]
  have hpoly_inj : Function.Injective polyOfVec := by
    intro v₁ v₂ hv
    rcases p2qPoly_injective hp hq hpq hv with ⟨h1, h2, h3, h4⟩
    rcases v₁ with ⟨a1, b1, c1, d1⟩
    rcases v₂ with ⟨a2, b2, c2, d2⟩
    simp only at h1 h2 h3 h4
    simp [h1, h2, h3, h4]
  have hmap_poly_inj : Function.Injective (Sym2.map polyOfVec) :=
    sym2_map_injective hpoly_inj
  have hmap_gen_inj : Function.Injective (Sym2.map Die.genPoly) :=
    sym2_map_injective genPoly_injective
  let toPair : {P : Sym2 Die // IsTwoDicePair (p ^ 2 * q) P} → p2qValidPairs := fun P ↦
    ⟨Classical.choose ((isTwoDicePair_p2q_iff hp hq hpq).mp P.2),
      (Classical.choose_spec ((isTwoDicePair_p2q_iff hp hq hpq).mp P.2)).1⟩
  let ofPair : p2qValidPairs → {P : Sym2 Die // IsTwoDicePair (p ^ 2 * q) P} := fun Q ↦
    ⟨Q.1.map vecToDie,
      (isTwoDicePair_p2q_iff hp hq hpq).mpr ⟨Q.1, Q.2, hmap_pair_gen Q.2⟩⟩
  refine ⟨toPair, ofPair, ?_, ?_⟩
  · intro P
    apply Subtype.ext
    apply hmap_gen_inj
    dsimp only [toPair, ofPair]
    have hQ₀ := Classical.choose_spec ((isTwoDicePair_p2q_iff hp hq hpq).mp P.2)
    rw [hmap_pair_gen hQ₀.1, ← hQ₀.2]
  · intro Q
    apply Subtype.ext
    apply hmap_poly_inj
    dsimp only [toPair, ofPair]
    have hQ₀ := Classical.choose_spec ((isTwoDicePair_p2q_iff hp hq hpq).mp
      ((isTwoDicePair_p2q_iff hp hq hpq).mpr ⟨Q.1, Q.2, hmap_pair_gen Q.2⟩))
    rw [← hQ₀.2, hmap_pair_gen Q.2]

/-- The set of size-`(p^2 q)` two-dice solution dice is finite. -/
theorem finite_solutionDice_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    {D : Die | IsSolutionDieFor 2 (p ^ 2 * q) D}.Finite := by
  rw [← Set.finite_coe_iff]
  exact Finite.of_equiv _ (solutionDiceP2qEquiv hp hq hpq).symm

/-- The set of size-`(p^2 q)` unordered two-dice pairs is finite. -/
theorem finite_twoDicePairs_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    {P : Sym2 Die | IsTwoDicePair (p ^ 2 * q) P}.Finite := by
  rw [← Set.finite_coe_iff]
  exact Finite.of_equiv _ (twoDicePairsP2qEquiv hp hq hpq).symm

/-- For distinct primes `p ≠ q`, there are `15` two-dice solution dice of size `p^2 q`
(Theorem 4.6, `Set.ncard`). -/
theorem ncard_solutionDice_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ({D : Die | IsSolutionDieFor 2 (p ^ 2 * q) D}).ncard = 15 := by
  have hs := finite_solutionDice_p2q hp hq hpq
  rw [Set.ncard_eq_toFinset_card _ hs, ← Fintype.card_coe hs.toFinset,
    Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ hs.mem_toFinset).trans
      (solutionDiceP2qEquiv hp hq hpq)),
    Fintype.card_coe, card_p2qValidVectors]

/-- For distinct primes `p ≠ q`, there are `8` unordered two-dice pairs of size `p^2 q`
(Theorem 4.6, `Set.ncard`). -/
theorem ncard_twoDicePairs_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ({P : Sym2 Die | IsTwoDicePair (p ^ 2 * q) P}).ncard = 8 := by
  have hs := finite_twoDicePairs_p2q hp hq hpq
  rw [Set.ncard_eq_toFinset_card _ hs, ← Fintype.card_coe hs.toFinset,
    Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ hs.mem_toFinset).trans
      (twoDicePairsP2qEquiv hp hq hpq)),
    Fintype.card_coe, card_p2qValidPairs]

/-- Non-vacuity benchmark at `p = 2, q = 3` (`m = 12`): there exists a non-standard two-dice
relabeling of size `12`, and the exact counts are `15` solution dice and `8` pairs. -/
theorem nonvacuity_p2q_twelve :
    (∃ D₁ D₂ : Die, D₁ ≠ standardDie 12 ∧ IsTwoDicePair (2 ^ 2 * 3) s(D₁, D₂)) ∧
      ({D : Die | IsSolutionDieFor 2 (2 ^ 2 * 3) D}).ncard = 15 ∧
      ({P : Sym2 Die | IsTwoDicePair (2 ^ 2 * 3) P}).ncard = 8 := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hq : Nat.Prime 3 := Nat.prime_three
  have hpq : (2 : ℕ) ≠ 3 := by decide
  have hv₁ : (1, 1, 0, 0) ∈ p2qValidVectors := by decide
  have hv₂ : (1, 1, 2, 2) ∈ p2qValidVectors := by decide
  let D₁ : Die := dieOfPoly (p2qPoly 2 3 1 1 0 0) (isDiePoly_p2qPoly_of_mem hp hq hpq hv₁)
  let D₂ : Die := dieOfPoly (p2qPoly 2 3 1 1 2 2) (isDiePoly_p2qPoly_of_mem hp hq hpq hv₂)
  refine ⟨⟨D₁, D₂, ?_, ?_⟩, ncard_solutionDice_p2q hp hq hpq, ncard_twoDicePairs_p2q hp hq hpq⟩
  · intro heq
    have hgen := congrArg Die.genPoly heq
    rw [genPoly_dieOfPoly] at hgen
    have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
    rw [h12, ← p2qPoly_standard hp hq hpq] at hgen
    have hinj := p2qPoly_injective hp hq hpq hgen
    omega
  · rw [isTwoDicePair_p2q_mk_iff hp hq hpq]
    exact ⟨(1, 1, 0, 0), hv₁, genPoly_dieOfPoly _ _, genPoly_dieOfPoly _ _⟩

end Papers.arxiv_2408_10331
