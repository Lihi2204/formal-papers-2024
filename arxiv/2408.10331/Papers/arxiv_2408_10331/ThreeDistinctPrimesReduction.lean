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

public import Papers.arxiv_2408_10331.ThreePrimesElimination

/-!
# Three-Prime Cyclotomic Exponent Reduction and Corollary 5.2 Repair

This module formalizes the cyclotomic divisor parameterization and Corollary 5.2 analysis for
two-dice relabelings of size `m = p * q * r` (`p, q, r` pairwise distinct primes) in Lean with
standard axioms, following Yikai Chao, Josh Gabel, Carlye Larson, and George David Nasr,
*Revisiting Dice Relabeling using Cyclotomic Polynomials* (`arXiv:2408.10331v2`).

We disprove the literal statement of Corollary 5.2 via concrete counterexamples at
`(p, q, r) = (2, 3, 5)` and an explicit universal negation (`not_cor52_literal`), and prove the
sharp repaired reduction theorem restricting each three-prime triple `(1, 1, 0, 1)`, `(1, 0, 1, 1)`,
`(0, 1, 1, 1)` to at most one application (`isNonnegPoly_pqrCore_of_repaired_reduction`).

## Main declarations

* `Papers.arxiv_2408_10331.divisors_pqr_erase_one`,
  `Papers.arxiv_2408_10331.genPoly_standardDie_pqr_eq`,
  `Papers.arxiv_2408_10331.pqrPoly_mul_dual`, `Papers.arxiv_2408_10331.pqrPoly_inj`,
  `Papers.arxiv_2408_10331.genPoly_mul_eq_pqrPoly`: divisor decomposition and cyclotomic
  exponent parametrization for two-dice factorizations of `freqPoly 2 (p * q * r)`.
* `Papers.arxiv_2408_10331.counterexample_cor53_1102`,
  `Papers.arxiv_2408_10331.counterexample_cor53_0222`,
  `Papers.arxiv_2408_10331.not_cor52_literal`,
  `Papers.arxiv_2408_10331.isNonnegPoly_pqrCore_of_repaired_reduction`: counterexamples and
  universal negation refuting literal Corollary 5.2, and the sharp repaired reduction rule.

## Source correspondence

* Section 5:
  * Exponent vector characterization: `divisors_pqr_erase_one`, `genPoly_standardDie_pqr_eq`,
    `pqrPoly_mul_dual`, `pqrPoly_inj`, `genPoly_mul_eq_pqrPoly`.
  * Corollary 5.2: `counterexample_cor53_1102`,
    `counterexample_cor53_0222`, `not_cor52_literal`,
    `isNonnegPoly_pqrCore_of_repaired_reduction`.

## Formalization notes

* Corollary 5.2 (`\label{cor:josh_reduction}`, `Revisiting_Dice_Cyclotomic.tex:732-734` in
  `arXiv:2408.10331v2`) states that if an exponent vector reduces via successive differences
  with `(1, 1, 0, 1)`, `(1, 0, 1, 1)`, or `(0, 1, 1, 1)` to a vector having at most one `1`,
  then the corresponding polynomial has nonnegative coefficients. This fails in two ways at
  `(p, q, r) = (2, 3, 5)`:
  1. `(1, 1, 0, 2) - (1, 1, 0, 1) = (0, 0, 0, 1)` has only one `1` and no `2`s, yet both
     `(pqrCore 2 3 5 1 1 0 2).coeff 5 = -1 < 0` and `(pqrCore 2 3 5 0 0 0 1).coeff 6 = -6 < 0`
     (`counterexample_cor53_1102`).
  2. `(0, 2, 2, 2) - 2 • (0, 1, 1, 1) = (0, 0, 0, 0)` has zero `1`s and zero `2`s, yet
     `(pqrCore 2 3 5 0 2 2 2).coeff 3 = -1 < 0` (`counterexample_cor53_0222`), and in fact fails
     for all pairwise distinct primes `p, q, r` (`not_isNonnegPoly_pqrPoly_0222`), giving the
     universal refutation `not_cor52_literal`.
  Each of `Φ_p`, `Φ_q`, `Φ_r` occurs with exponent `1`, so each triple `(1, 1, 0, 1)`,
  `(1, 0, 1, 1)`, `(0, 1, 1, 1)` may be applied at most once, and any residual `Φ_{pqr}` cannot be
  absorbed (`isNonnegPoly_pqrCore_of_repaired_reduction`).
-/

public section

namespace Papers.arxiv_2408_10331

/-! ### 1. Divisor Decomposition and Cyclotomic Exponent Parametrization -/

private lemma pqr_prime_eq {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (h : a ∣ b) : a = b :=
  (hb.eq_one_or_self_of_dvd a h).resolve_left ha.ne_one

private lemma pqr_prime_ne_mul {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    a ≠ b * c := fun h ↦ by
  have hb2 := hb.two_le; have hc2 := hc.two_le
  rcases ha.eq_one_or_self_of_dvd b (h ▸ dvd_mul_right b c) with h1 | rfl <;> nlinarith

private lemma pqr_ne_mul_right {a b : ℕ} (ha : 0 < a) (hb : 1 < b) : a ≠ a * b :=
  fun h ↦ by nlinarith

private lemma pqr_ne_mul_left {a b : ℕ} (ha : 1 < a) (hb : 0 < b) : b ≠ a * b :=
  fun h ↦ by nlinarith

private lemma pqr_dvd_iff {p q r d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    d ∣ p * q * r ↔
      d = 1 ∨ d = p ∨ d = q ∨ d = r ∨ d = p * q ∨ d = p * r ∨ d = q * r ∨ d = p * q * r := by
  constructor
  · intro hd
    obtain ⟨a, b, ha, hb, rfl⟩ := Nat.dvd_mul.mp hd
    obtain ⟨a₁, a₂, ha₁, ha₂, rfl⟩ := Nat.dvd_mul.mp ha
    rcases hp.eq_one_or_self_of_dvd a₁ ha₁ with rfl | rfl <;>
      rcases hq.eq_one_or_self_of_dvd a₂ ha₂ with rfl | rfl <;>
      rcases hr.eq_one_or_self_of_dvd b hb with rfl | rfl <;>
      simp
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
    · exact one_dvd _
    · exact ⟨q * r, by ring⟩
    · exact ⟨p * r, by ring⟩
    · exact ⟨p * q, by ring⟩
    · exact ⟨r, by ring⟩
    · exact ⟨q, by ring⟩
    · exact ⟨p, by ring⟩
    · exact dvd_refl _

/-- For pairwise distinct primes `p, q, r`, the divisors of `p * q * r` greater than `1` are
precisely `{p, q, r, p * q, p * r, q * r, p * q * r}`. -/
theorem divisors_pqr_erase_one {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    (p * q * r).divisors.erase 1 = {p, q, r, p * q, p * r, q * r, p * q * r} := by
  have hpqr_ne : p * q * r ≠ 0 := mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
  have hp1 := hp.one_lt; have hq1 := hq.one_lt; have hr1 := hr.one_lt
  have hpq1 : 1 < p * q := by nlinarith
  ext d; simp only [Finset.mem_erase, Nat.mem_divisors, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hd1, hd, _⟩
    rw [pqr_dvd_iff hp hq hr] at hd
    rcases hd with rfl | h
    · exact absurd rfl hd1
    · exact h
  · intro h
    have hd1 : d ≠ 1 := by
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> nlinarith
    refine ⟨hd1, (pqr_dvd_iff hp hq hr).mpr (Or.inr h), hpqr_ne⟩

private lemma prod_divisors_pqr_erase_one {R : Type*} [CommMonoid R] {p q r : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (f : ℕ → R) :
    ∏ d ∈ (p * q * r).divisors.erase 1, f d =
      f p * f q * f r * f (p * q) * f (p * r) * f (q * r) * f (p * q * r) := by
  have hp1 := hp.one_lt; have hq1 := hq.one_lt; have hr1 := hr.one_lt
  have hp_pq := pqr_ne_mul_right hp.pos hq1; have hp_pr := pqr_ne_mul_right hp.pos hr1
  have hp_qr := pqr_prime_ne_mul hp hq hr
  have hp_pqr : p ≠ p * q * r := by
    rw [mul_assoc]; exact pqr_ne_mul_right hp.pos (one_lt_mul_of_lt_of_le hq1 hr.pos)
  have hq_pq := pqr_ne_mul_left hp1 hq.pos; have hq_pr := pqr_prime_ne_mul hq hp hr
  have hq_qr := pqr_ne_mul_right hq.pos hr1
  have hq_pqr : q ≠ p * q * r := by
    rw [mul_right_comm, mul_comm p r]
    exact pqr_ne_mul_left (one_lt_mul_of_lt_of_le hr1 hp.pos) hq.pos
  have hr_pq := pqr_prime_ne_mul hr hp hq; have hr_pr := pqr_ne_mul_left hp1 hr.pos
  have hr_qr := pqr_ne_mul_left hq1 hr.pos
  have hr_pqr := pqr_ne_mul_left (one_lt_mul_of_lt_of_le hp1 hq.pos) hr.pos
  have hpq_pr : p * q ≠ p * r := fun h ↦ hqr (mul_left_cancel₀ hp.ne_zero h)
  have hpq_qr : p * q ≠ q * r := fun h ↦ hpr (mul_right_cancel₀ hq.ne_zero (by linarith))
  have hpq_pqr := pqr_ne_mul_right (mul_pos hp.pos hq.pos) hr1
  have hpr_qr : p * r ≠ q * r := fun h ↦ hpq (mul_right_cancel₀ hr.ne_zero h)
  have hpr_pqr : p * r ≠ p * q * r := by
    rw [mul_right_comm]; exact pqr_ne_mul_right (mul_pos hp.pos hr.pos) hq1
  have hqr_pqr : q * r ≠ p * q * r := by
    rw [mul_assoc]; exact pqr_ne_mul_left hp1 (mul_pos hq.pos hr.pos)
  rw [divisors_pqr_erase_one hp hq hr,
    Finset.prod_insert (by simp [hpq, hpr, hp_pq, hp_pr, hp_qr, hp_pqr]),
    Finset.prod_insert (by simp [hqr, hq_pq, hq_pr, hq_qr, hq_pqr]),
    Finset.prod_insert (by simp [hr_pq, hr_pr, hr_qr, hr_pqr]),
    Finset.prod_insert (by simp [hpq_pr, hpq_qr, hpq_pqr]),
    Finset.prod_insert (by simp [hpr_qr, hpr_pqr]),
    Finset.prod_insert (by simp [hqr_pqr]), Finset.prod_singleton]
  simp only [mul_assoc]

/-- Generating polynomial of the standard `(p * q * r)`-sided die equals `pqrPoly p q r 1 1 1 1`. -/
theorem genPoly_standardDie_pqr_eq {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (standardDie (p * q * r)).genPoly = pqrPoly p q r 1 1 1 1 := by
  have hpqr_pos : 0 < p * q * r := mul_pos (mul_pos hp.pos hq.pos) hr.pos
  rw [genPoly_standardDie_eq_X_mul_prod_cyclotomic hpqr_pos,
    prod_divisors_pqr_erase_one hp hq hr hpq hpr hqr, pqrPoly_def, pqrCore_def]
  simp only [pow_one, mul_assoc]

/-- Product of `pqrPoly` with its dual `(2 - a, 2 - b, 2 - c, 2 - d)` equals
`freqPoly 2 (p * q * r)` whenever `a, b, c, d ≤ 2`. -/
theorem pqrPoly_mul_dual {p q r a b c d : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) :
    pqrPoly p q r a b c d * pqrPoly p q r (2 - a) (2 - b) (2 - c) (2 - d) =
      freqPoly 2 (p * q * r) := by
  have hpqr_pos : 0 < p * q * r := mul_pos (mul_pos hp.pos hq.pos) hr.pos
  rw [freqPoly_eq_X_pow_mul_prod_cyclotomic hpqr_pos,
    prod_divisors_pqr_erase_one hp hq hr hpq hpr hqr]
  simp only [pqrPoly_def, pqrCore_def]
  have h1 : a + (2 - a) = 2 := by lia
  have h2 : b + (2 - b) = 2 := by lia
  have h3 : c + (2 - c) = 2 := by lia
  have h4 : d + (2 - d) = 2 := by lia
  calc
    (Polynomial.X * (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic q ℤ *
        Polynomial.cyclotomic r ℤ * Polynomial.cyclotomic (p * q) ℤ ^ a *
        Polynomial.cyclotomic (p * r) ℤ ^ b * Polynomial.cyclotomic (q * r) ℤ ^ c *
        Polynomial.cyclotomic (p * q * r) ℤ ^ d)) *
      (Polynomial.X * (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic q ℤ *
        Polynomial.cyclotomic r ℤ * Polynomial.cyclotomic (p * q) ℤ ^ (2 - a) *
        Polynomial.cyclotomic (p * r) ℤ ^ (2 - b) * Polynomial.cyclotomic (q * r) ℤ ^ (2 - c) *
        Polynomial.cyclotomic (p * q * r) ℤ ^ (2 - d)))
        = Polynomial.X ^ 2 * (Polynomial.cyclotomic p ℤ ^ 2 * (Polynomial.cyclotomic q ℤ ^ 2 *
            (Polynomial.cyclotomic r ℤ ^ 2 *
              ((Polynomial.cyclotomic (p * q) ℤ ^ a *
                  Polynomial.cyclotomic (p * q) ℤ ^ (2 - a)) *
                ((Polynomial.cyclotomic (p * r) ℤ ^ b *
                    Polynomial.cyclotomic (p * r) ℤ ^ (2 - b)) *
                  ((Polynomial.cyclotomic (q * r) ℤ ^ c *
                      Polynomial.cyclotomic (q * r) ℤ ^ (2 - c)) *
                    (Polynomial.cyclotomic (p * q * r) ℤ ^ d *
                      Polynomial.cyclotomic (p * q * r) ℤ ^ (2 - d)))))))) := by ring
    _ = _ := by simp only [← pow_add, h1, h2, h3, h4]; ring

private def pqrExpFn (p q r a b c d k : ℕ) : ℕ :=
  if k = p then 1 else if k = q then 1 else if k = r then 1
  else if k = p * q then a else if k = p * r then b else if k = q * r then c else d

private lemma pqrCore_eq_prod_divisors {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (a b c d : ℕ) :
    pqrCore p q r a b c d =
      ∏ k ∈ (p * q * r).divisors.erase 1,
        Polynomial.cyclotomic k ℤ ^ pqrExpFn p q r a b c d k := by
  have hp1 := hp.one_lt; have hq1 := hq.one_lt; have hr1 := hr.one_lt
  have hp_pq := pqr_ne_mul_right hp.pos hq1; have hp_pr := pqr_ne_mul_right hp.pos hr1
  have hp_qr := pqr_prime_ne_mul hp hq hr
  have hp_pqr : p ≠ p * q * r := by
    rw [mul_assoc]; exact pqr_ne_mul_right hp.pos (one_lt_mul_of_lt_of_le hq1 hr.pos)
  have hq_pq := pqr_ne_mul_left hp1 hq.pos; have hq_pr := pqr_prime_ne_mul hq hp hr
  have hq_qr := pqr_ne_mul_right hq.pos hr1
  have hq_pqr : q ≠ p * q * r := by
    rw [mul_right_comm, mul_comm p r]
    exact pqr_ne_mul_left (one_lt_mul_of_lt_of_le hr1 hp.pos) hq.pos
  have hr_pq := pqr_prime_ne_mul hr hp hq; have hr_pr := pqr_ne_mul_left hp1 hr.pos
  have hr_qr := pqr_ne_mul_left hq1 hr.pos
  have hr_pqr := pqr_ne_mul_left (one_lt_mul_of_lt_of_le hp1 hq.pos) hr.pos
  have hpq_pr : p * q ≠ p * r := fun h ↦ hqr (mul_left_cancel₀ hp.ne_zero h)
  have hpq_qr : p * q ≠ q * r := fun h ↦ hpr (mul_right_cancel₀ hq.ne_zero (by linarith))
  have hpq_pqr := pqr_ne_mul_right (mul_pos hp.pos hq.pos) hr1
  have hpr_qr : p * r ≠ q * r := fun h ↦ hpq (mul_right_cancel₀ hr.ne_zero h)
  have hpr_pqr : p * r ≠ p * q * r := by
    rw [mul_right_comm]; exact pqr_ne_mul_right (mul_pos hp.pos hr.pos) hq1
  have hqr_pqr : q * r ≠ p * q * r := by
    rw [mul_assoc]; exact pqr_ne_mul_left hp1 (mul_pos hq.pos hr.pos)
  rw [prod_divisors_pqr_erase_one hp hq hr hpq hpr hqr]
  simp only [pqrExpFn, ↓reduceIte, hpq.symm, hpr.symm, hqr.symm, hp_pq.symm, hp_pr.symm,
    hp_qr.symm, hp_pqr.symm, hq_pq.symm, hq_pr.symm, hq_qr.symm, hq_pqr.symm, hr_pq.symm,
    hr_pr.symm, hr_qr.symm, hr_pqr.symm, hpq_pr.symm, hpq_qr.symm, hpq_pqr.symm, hpr_qr.symm,
    hpr_pqr.symm, hqr_pqr.symm, pow_one, pqrCore_def]

/-- The map `(a, b, c, d) ↦ pqrPoly p q r a b c d` is injective for pairwise distinct primes
`p, q, r`. -/
theorem pqrPoly_inj {p q r a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℕ}
    (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (h : pqrPoly p q r a₁ b₁ c₁ d₁ = pqrPoly p q r a₂ b₂ c₂ d₂) :
    a₁ = a₂ ∧ b₁ = b₂ ∧ c₁ = c₂ ∧ d₁ = d₂ := by
  rw [pqrPoly_def, pqrPoly_def] at h
  have hcore := mul_left_cancel₀ (Polynomial.X_ne_zero (R := ℤ)) h
  rw [pqrCore_eq_prod_divisors hp hq hr hpq hpr hqr,
    pqrCore_eq_prod_divisors hp hq hr hpq hpr hqr] at hcore
  have hpos : ∀ k ∈ (p * q * r).divisors.erase 1, 0 < k := fun k hk ↦ by
    rw [Finset.mem_erase, Nat.mem_divisors] at hk
    exact Nat.pos_of_ne_zero fun h0 ↦ hk.2.2 (zero_dvd_iff.mp (h0 ▸ hk.2.1))
  have hinj := prod_cyclotomic_pow_injective hpos hcore
  have hS := divisors_pqr_erase_one hp hq hr
  have hp1 := hp.one_lt; have hq1 := hq.one_lt; have hr1 := hr.one_lt
  have hp_pq := pqr_ne_mul_right hp.pos hq1; have hp_pr := pqr_ne_mul_right hp.pos hr1
  have hp_qr := pqr_prime_ne_mul hp hq hr; have hq_pq := pqr_ne_mul_left hp1 hq.pos
  have hq_pr := pqr_prime_ne_mul hq hp hr; have hq_qr := pqr_ne_mul_right hq.pos hr1
  have hr_pq := pqr_prime_ne_mul hr hp hq; have hr_pr := pqr_ne_mul_left hp1 hr.pos
  have hr_qr := pqr_ne_mul_left hq1 hr.pos
  have hpq_pr : p * q ≠ p * r := fun h ↦ hqr (mul_left_cancel₀ hp.ne_zero h)
  have hpq_qr : p * q ≠ q * r := fun h ↦ hpr (mul_right_cancel₀ hq.ne_zero (by linarith))
  have hpr_qr : p * r ≠ q * r := fun h ↦ hpq (mul_right_cancel₀ hr.ne_zero h)
  have hp_pqr : p ≠ p * q * r := by
    rw [mul_assoc]; exact pqr_ne_mul_right hp.pos (one_lt_mul_of_lt_of_le hq1 hr.pos)
  have hq_pqr : q ≠ p * q * r := by
    rw [mul_right_comm, mul_comm p r]
    exact pqr_ne_mul_left (one_lt_mul_of_lt_of_le hr1 hp.pos) hq.pos
  have hr_pqr := pqr_ne_mul_left (one_lt_mul_of_lt_of_le hp1 hq.pos) hr.pos
  have hpq_pqr := pqr_ne_mul_right (mul_pos hp.pos hq.pos) hr1
  have hpr_pqr : p * r ≠ p * q * r := by
    rw [mul_right_comm]; exact pqr_ne_mul_right (mul_pos hp.pos hr.pos) hq1
  have hqr_pqr : q * r ≠ p * q * r := by
    rw [mul_assoc]; exact pqr_ne_mul_left hp1 (mul_pos hq.pos hr.pos)
  have hpq_eq := hinj (p * q) (by rw [hS]; simp)
  have hpr_eq := hinj (p * r) (by rw [hS]; simp)
  have hqr_eq := hinj (q * r) (by rw [hS]; simp)
  have hpqr_eq := hinj (p * q * r) (by rw [hS]; simp)
  simp only [pqrExpFn, ↓reduceIte, hp_pq.symm, hq_pq.symm, hr_pq.symm, hp_pr.symm, hq_pr.symm,
    hr_pr.symm, hpq_pr.symm, hp_qr.symm, hq_qr.symm, hr_qr.symm, hpq_qr.symm, hpr_qr.symm,
    hp_pqr.symm, hq_pqr.symm, hr_pqr.symm, hpq_pqr.symm, hpr_pqr.symm, hqr_pqr.symm]
    at hpq_eq hpr_eq hqr_eq hpqr_eq
  exact ⟨hpq_eq, hpr_eq, hqr_eq, hpqr_eq⟩

private lemma pqr_prime_pow_eq_one {p q r k a b : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (heq : p ^ k * q ^ a * r ^ b = p * q * r) : k = 1 := by
  have hcop_p : p.Coprime (q ^ a * r ^ b) :=
    ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hpq (pqr_prime_eq hp hq hd)).pow_right a).mul_right
      ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hpr (pqr_prime_eq hp hr hd)).pow_right b)
  have hdvd_pqr : p ^ k ∣ p * (q * r) := by
    rw [← mul_assoc, ← heq, mul_assoc]; exact dvd_mul_right _ _
  have hcop_qr : (p ^ k).Coprime (q * r) :=
    ((hp.coprime_iff_not_dvd.mpr fun hd ↦ hpq (pqr_prime_eq hp hq hd)).mul_right
      (hp.coprime_iff_not_dvd.mpr fun hd ↦ hpr (pqr_prime_eq hp hr hd))).pow_left k
  have hk_le : k ≤ 1 := by
    have hdvd_p := hcop_qr.dvd_of_dvd_mul_right hdvd_pqr
    by_contra hgt
    have hp2 : p ^ 2 ∣ p ^ k := pow_dvd_pow p (by lia : 2 ≤ k)
    have hle := Nat.le_of_dvd hp.pos (hp2.trans hdvd_p)
    have := hp.two_le; nlinarith
  have hdvd_pk : p ∣ p ^ k := by
    have h1 : p ∣ p ^ k * (q ^ a * r ^ b) := by
      rw [← mul_assoc, heq]; exact ⟨q * r, by ring⟩
    exact hcop_p.dvd_of_dvd_mul_right h1
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (by simpa using hdvd_pk) hp.not_dvd_one
  · lia

/-- Any factorization `D₁.genPoly * D₂.genPoly = freqPoly 2 (p * q * r)` with `D₁.size = p * q * r`
forces `D₁.genPoly = pqrPoly p q r a b c d` and `D₂.genPoly = pqrPoly p q r (2-a) (2-b) (2-c) (2-d)`
for some `a, b, c, d ≤ 2`. -/
theorem genPoly_mul_eq_pqrPoly {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {D₁ D₂ : Die}
    (hD₁ : D₁.size = p * q * r)
    (hprod : D₁.genPoly * D₂.genPoly = freqPoly 2 (p * q * r)) :
    ∃ a b c d : ℕ, a ≤ 2 ∧ b ≤ 2 ∧ c ≤ 2 ∧ d ≤ 2 ∧
      D₁.genPoly = pqrPoly p q r a b c d ∧
      D₂.genPoly = pqrPoly p q r (2 - a) (2 - b) (2 - c) (2 - d) := by
  have hpqr_pos : 0 < p * q * r := mul_pos (mul_pos hp.pos hq.pos) hr.pos
  rw [freqPoly_eq_X_pow_mul_prod_cyclotomic hpqr_pos] at hprod
  have hS_gt : ∀ d ∈ (p * q * r).divisors.erase 1, 1 < d := fun d hd ↦ by
    rw [Finset.mem_erase, Nat.mem_divisors] at hd
    have hpos : 0 < d := Nat.pos_of_ne_zero fun h0 ↦ hd.2.2 (zero_dvd_iff.mp (h0 ▸ hd.2.1))
    lia
  obtain ⟨c₁, c₂, hc₁, hc₂, hsum⟩ := genPoly_mul_eq_cyclotomic_factorization hS_gt hprod
  rw [prod_divisors_pqr_erase_one hp hq hr hpq hpr hqr] at hc₁ hc₂
  have heval := congrArg (Polynomial.eval 1) hc₁
  rw [eval_one_genPoly, hD₁] at heval
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_pow, one_mul,
    eval_one_cyclotomic_prime_int hp, eval_one_cyclotomic_prime_int hq,
    eval_one_cyclotomic_prime_int hr, eval_one_cyclotomic_mul_primes hp hq hpq,
    eval_one_cyclotomic_mul_primes hp hr hpr, eval_one_cyclotomic_mul_primes hq hr hqr,
    eval_one_cyclotomic_mul_three_primes hp hq hr hpq, one_pow, mul_one] at heval
  have hnat : p ^ c₁ p * q ^ c₁ q * r ^ c₁ r = p * q * r := by
    exact_mod_cast heval.symm
  have hcp : c₁ p = 1 := pqr_prime_pow_eq_one hp hq hr hpq hpr hnat
  have hcq : c₁ q = 1 := pqr_prime_pow_eq_one hq hp hr hpq.symm hqr (by
    rw [mul_comm (q ^ c₁ q) (p ^ c₁ p), mul_comm q p]; exact hnat)
  have hcr : c₁ r = 1 := pqr_prime_pow_eq_one hr hp hq hpr.symm hqr.symm (by
    calc r ^ c₁ r * p ^ c₁ p * q ^ c₁ q = p ^ c₁ p * q ^ c₁ q * r ^ c₁ r := by ring
      _ = p * q * r := hnat
      _ = r * p * q := by ring)
  have hS := divisors_pqr_erase_one hp hq hr
  have hp_sum : c₁ p + c₂ p = 2 := hsum p (by rw [hS]; simp)
  have hq_sum : c₁ q + c₂ q = 2 := hsum q (by rw [hS]; simp)
  have hr_sum : c₁ r + c₂ r = 2 := hsum r (by rw [hS]; simp)
  have hpq_sum : c₁ (p * q) + c₂ (p * q) = 2 := hsum (p * q) (by rw [hS]; simp)
  have hpr_sum : c₁ (p * r) + c₂ (p * r) = 2 := hsum (p * r) (by rw [hS]; simp)
  have hqr_sum : c₁ (q * r) + c₂ (q * r) = 2 := hsum (q * r) (by rw [hS]; simp)
  have hpqr_sum : c₁ (p * q * r) + c₂ (p * q * r) = 2 := hsum (p * q * r) (by rw [hS]; simp)
  refine ⟨c₁ (p * q), c₁ (p * r), c₁ (q * r), c₁ (p * q * r),
    by lia, by lia, by lia, by lia, ?_, ?_⟩
  · rw [hc₁, hcp, hcq, hcr, pow_one, pqrPoly_def, pqrCore_def]; ring
  · rw [hc₂, show c₂ p = 1 by lia, show c₂ q = 1 by lia, show c₂ r = 1 by lia,
      show c₂ (p * q) = 2 - c₁ (p * q) by lia, show c₂ (p * r) = 2 - c₁ (p * r) by lia,
      show c₂ (q * r) = 2 - c₁ (q * r) by lia,
      show c₂ (p * q * r) = 2 - c₁ (p * q * r) by lia,
      pow_one, pqrPoly_def, pqrCore_def]; ring

/-! ### 2. Corollary 5.2 Discrepancy Counterexamples and Repaired Reduction Rule -/

private lemma cyclotomic_2_eq : Polynomial.cyclotomic 2 ℤ = Polynomial.X + 1 := by
  rw [cyclotomic_prime_eq_geom_sum Nat.prime_two, Finset.sum_range_succ, Finset.sum_range_one]
  ring

private lemma cyclotomic_3_eq :
    Polynomial.cyclotomic 3 ℤ = Polynomial.X ^ 2 + Polynomial.X + 1 := by
  rw [cyclotomic_prime_eq_geom_sum Nat.prime_three]
  simp [Finset.sum_range_succ]; ring

private lemma cyclotomic_5_eq :
    Polynomial.cyclotomic 5 ℤ =
      Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 := by
  rw [cyclotomic_prime_eq_geom_sum (by decide : Nat.Prime 5)]
  simp [Finset.sum_range_succ]; ring

private lemma cyclotomic_6_eq :
    Polynomial.cyclotomic 6 ℤ = Polynomial.X ^ 2 - Polynomial.X + 1 := by
  have h := cyclotomic_mul_cyclotomic_prime_mul Nat.prime_two (by decide : ¬ 2 ∣ 3)
  rw [show 2 * 3 = 6 by rfl, cyclotomic_3_eq] at h
  have hexp : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).expand ℤ 2 =
      (Polynomial.X ^ 2 + Polynomial.X + 1) * (Polynomial.X ^ 2 - Polynomial.X + 1) := by
    simp only [map_add, map_pow, map_one, Polynomial.expand_X]; ring
  rw [hexp] at h
  exact mul_left_cancel₀ (cyclotomic_3_eq ▸ Polynomial.cyclotomic_ne_zero 3 ℤ) h

private lemma cyclotomic_10_eq :
    Polynomial.cyclotomic 10 ℤ =
      Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1 := by
  have h := cyclotomic_mul_cyclotomic_prime_mul Nat.prime_two (by decide : ¬ 2 ∣ 5)
  rw [show 2 * 5 = 10 by rfl, cyclotomic_5_eq] at h
  have hexp :
      (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1 :
          Polynomial ℤ).expand ℤ 2 =
        (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
          (Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1) := by
    simp only [map_add, map_pow, map_one, Polynomial.expand_X]; ring
  rw [hexp] at h
  exact mul_left_cancel₀ (cyclotomic_5_eq ▸ Polynomial.cyclotomic_ne_zero 5 ℤ) h

private lemma cyclotomic_15_eq :
    Polynomial.cyclotomic 15 ℤ =
      Polynomial.X ^ 8 - Polynomial.X ^ 7 + Polynomial.X ^ 5 - Polynomial.X ^ 4 +
        Polynomial.X ^ 3 - Polynomial.X + 1 := by
  have h := cyclotomic_mul_cyclotomic_prime_mul (by decide : Nat.Prime 5) (by decide : ¬ 5 ∣ 3)
  rw [show 5 * 3 = 15 by rfl, cyclotomic_3_eq] at h
  have hexp : (Polynomial.X ^ 2 + Polynomial.X + 1 : Polynomial ℤ).expand ℤ 5 =
      (Polynomial.X ^ 2 + Polynomial.X + 1) *
        (Polynomial.X ^ 8 - Polynomial.X ^ 7 + Polynomial.X ^ 5 - Polynomial.X ^ 4 +
          Polynomial.X ^ 3 - Polynomial.X + 1) := by
    simp only [map_add, map_pow, map_one, Polynomial.expand_X]; ring
  rw [hexp] at h
  exact mul_left_cancel₀ (cyclotomic_3_eq ▸ Polynomial.cyclotomic_ne_zero 3 ℤ) h

private lemma cyclotomic_30_eq :
    Polynomial.cyclotomic 30 ℤ =
      Polynomial.X ^ 8 + Polynomial.X ^ 7 - Polynomial.X ^ 5 - Polynomial.X ^ 4 -
        Polynomial.X ^ 3 + Polynomial.X + 1 := by
  have h := cyclotomic_mul_three_primes Nat.prime_two Nat.prime_three (by decide : Nat.Prime 5)
    (by decide) (by decide) (by decide)
  rw [show 2 * 3 = 6 by rfl, show 2 * 5 = 10 by rfl, show 6 * 5 = 30 by rfl,
    show 3 * 5 = 15 by rfl, cyclotomic_2_eq, cyclotomic_6_eq, cyclotomic_10_eq] at h
  have hprod_ne :
      ((Polynomial.X + 1) * (Polynomial.X ^ 2 - Polynomial.X + 1) *
        (Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1) :
        Polynomial ℤ) ≠ 0 := by
    rw [← cyclotomic_2_eq, ← cyclotomic_6_eq, ← cyclotomic_10_eq]
    exact mul_ne_zero (mul_ne_zero (Polynomial.cyclotomic_ne_zero 2 ℤ)
      (Polynomial.cyclotomic_ne_zero 6 ℤ)) (Polynomial.cyclotomic_ne_zero 10 ℤ)
  have hexp : (Polynomial.X + 1 : Polynomial ℤ).expand ℤ 15 =
      ((Polynomial.X + 1) * (Polynomial.X ^ 2 - Polynomial.X + 1) *
        (Polynomial.X ^ 4 - Polynomial.X ^ 3 + Polynomial.X ^ 2 - Polynomial.X + 1)) *
        (Polynomial.X ^ 8 + Polynomial.X ^ 7 - Polynomial.X ^ 5 - Polynomial.X ^ 4 -
          Polynomial.X ^ 3 + Polynomial.X + 1) := by
    simp only [map_add, map_one, Polynomial.expand_X]; ring
  rw [hexp] at h
  exact mul_left_cancel₀ hprod_ne h

/-- First counterexample to literal Corollary 5.2 at `(p, q, r) = (2, 3, 5)`: subtracting
`(1, 1, 0, 1)` once from `(1, 1, 0, 2)` yields `(0, 0, 0, 1)`, which has only one `1` and zero `2`s,
yet both `pqrCore 2 3 5 1 1 0 2` (at `X^5`) and `pqrCore 2 3 5 0 0 0 1` (at `X^6`) have strictly
negative coefficients. -/
theorem counterexample_cor53_1102 :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧
      ((1 : ℕ) - 1, (1 : ℕ) - 1, (0 : ℕ) - 0, (2 : ℕ) - 1) = (0, 0, 0, 1) ∧
      (pqrCore 2 3 5 1 1 0 2).coeff 5 = -1 ∧
      ¬ IsNonnegPoly (pqrPoly 2 3 5 1 1 0 2) ∧
      (pqrCore 2 3 5 0 0 0 1).coeff 6 = -6 ∧
      ¬ IsNonnegPoly (pqrPoly 2 3 5 0 0 0 1) := by
  have h1102 : pqrCore 2 3 5 1 1 0 2 =
      (Polynomial.X ^ 15 + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) *
        (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
        (Polynomial.X ^ 8 + Polynomial.X ^ 7 - Polynomial.X ^ 5 - Polynomial.X ^ 4 -
          Polynomial.X ^ 3 + Polynomial.X + 1) := by
    rw [pqrCore_def, show 2 * 3 = 6 by rfl, show 2 * 5 = 10 by rfl, show 6 * 5 = 30 by rfl,
      cyclotomic_2_eq, cyclotomic_3_eq, cyclotomic_5_eq, cyclotomic_6_eq, cyclotomic_10_eq,
      cyclotomic_30_eq]
    ring
  have h0001 : pqrCore 2 3 5 0 0 0 1 =
      (Polynomial.X + 1) * (Polynomial.X ^ 2 + Polynomial.X + 1) *
        (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
        (Polynomial.X ^ 8 + Polynomial.X ^ 7 - Polynomial.X ^ 5 - Polynomial.X ^ 4 -
          Polynomial.X ^ 3 + Polynomial.X + 1) := by
    rw [pqrCore_def, show 2 * 3 * 5 = 30 by rfl, cyclotomic_2_eq, cyclotomic_3_eq,
      cyclotomic_5_eq, cyclotomic_30_eq]
    ring
  have hc5 : (pqrCore 2 3 5 1 1 0 2).coeff 5 = -1 := by
    have hexp : pqrCore 2 3 5 1 1 0 2 =
        Polynomial.X ^ 15 * ((Polynomial.X ^ 2 + Polynomial.X + 1) *
          (Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X ^ 2 + Polynomial.X + 1) *
          (Polynomial.X ^ 8 + Polynomial.X ^ 7 - Polynomial.X ^ 5 - Polynomial.X ^ 4 -
            Polynomial.X ^ 3 + Polynomial.X + 1)) +
        (1 + 3 * Polynomial.X + 5 * Polynomial.X ^ 2 + 5 * Polynomial.X ^ 3 +
          3 * Polynomial.X ^ 4 - Polynomial.X ^ 5 - 5 * Polynomial.X ^ 6 - 7 * Polynomial.X ^ 7 -
          5 * Polynomial.X ^ 8 - Polynomial.X ^ 9 + 3 * Polynomial.X ^ 10 +
          5 * Polynomial.X ^ 11 + 5 * Polynomial.X ^ 12 + 3 * Polynomial.X ^ 13 +
          Polynomial.X ^ 14) := by rw [h1102]; ring
    rw [hexp, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ite_eq_right (by lia), zero_add]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
    norm_num
  have hc6 : (pqrCore 2 3 5 0 0 0 1).coeff 6 = -6 := by
    have hexp : pqrCore 2 3 5 0 0 0 1 =
        1 + 4 * Polynomial.X + 8 * Polynomial.X ^ 2 + 10 * Polynomial.X ^ 3 +
          8 * Polynomial.X ^ 4 + 2 * Polynomial.X ^ 5 - 6 * Polynomial.X ^ 6 -
          12 * Polynomial.X ^ 7 - 12 * Polynomial.X ^ 8 - 6 * Polynomial.X ^ 9 +
          2 * Polynomial.X ^ 10 + 8 * Polynomial.X ^ 11 + 10 * Polynomial.X ^ 12 +
          8 * Polynomial.X ^ 13 + 4 * Polynomial.X ^ 14 + Polynomial.X ^ 15 := by rw [h0001]; ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
    norm_num
  refine ⟨Nat.prime_two, Nat.prime_three, by decide, rfl, hc5, ?_, hc6, ?_⟩
  · rw [isNonnegPoly_pqrPoly_iff, isNonnegPoly_iff]; intro h; have := h 5; lia
  · rw [isNonnegPoly_pqrPoly_iff, isNonnegPoly_iff]; intro h; have := h 6; lia

/-- Second counterexample to literal Corollary 5.2 at `(p, q, r) = (2, 3, 5)`: subtracting
`(0, 1, 1, 1)` twice from `(0, 2, 2, 2)` yields `(0, 0, 0, 0)` (zero `1`s and zero `2`s), yet
`(pqrCore 2 3 5 0 2 2 2).coeff 3 = -1 < 0`. -/
theorem counterexample_cor53_0222 :
    Nat.Prime 2 ∧ Nat.Prime 3 ∧ Nat.Prime 5 ∧
      ((0 : ℕ) - 2 * 0, (2 : ℕ) - 2 * 1, (2 : ℕ) - 2 * 1, (2 : ℕ) - 2 * 1) = (0, 0, 0, 0) ∧
      (pqrCore 2 3 5 0 2 2 2).coeff 3 = -1 ∧
      ¬ IsNonnegPoly (pqrPoly 2 3 5 0 2 2 2) := by
  have hc3 : (pqrCore 2 3 5 0 2 2 2).coeff 3 = -1 := by
    have hmod_mul : ∀ {A B A₀ B₀ : Polynomial ℤ},
        (∃ R, A = A₀ + Polynomial.X ^ 4 * R) → (∃ R, B = B₀ + Polynomial.X ^ 4 * R) →
        ∃ R, A * B = A₀ * B₀ + Polynomial.X ^ 4 * R := by
      rintro A B A₀ B₀ ⟨R₁, rfl⟩ ⟨R₂, rfl⟩
      exact ⟨A₀ * R₂ + B₀ * R₁ + Polynomial.X ^ 4 * R₁ * R₂, by ring⟩
    have h235 : ∃ R, Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ *
        Polynomial.cyclotomic 5 ℤ =
        1 + 3 * Polynomial.X + 5 * Polynomial.X ^ 2 + 6 * Polynomial.X ^ 3 +
          Polynomial.X ^ 4 * R := by
      refine ⟨6 + 5 * Polynomial.X + 3 * Polynomial.X ^ 2 + Polynomial.X ^ 3, ?_⟩
      rw [cyclotomic_2_eq, cyclotomic_3_eq, cyclotomic_5_eq]; ring
    have h10sq : ∃ R, Polynomial.cyclotomic 10 ℤ ^ 2 =
        1 - 2 * Polynomial.X + 3 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3 +
          Polynomial.X ^ 4 * R := by
      refine ⟨5 - 4 * Polynomial.X + 3 * Polynomial.X ^ 2 - 2 * Polynomial.X ^ 3 +
        Polynomial.X ^ 4, ?_⟩
      rw [cyclotomic_10_eq]; ring
    have h1530 : ∃ R, Polynomial.cyclotomic 15 ℤ * Polynomial.cyclotomic 30 ℤ =
        1 - Polynomial.X ^ 2 + Polynomial.X ^ 4 * R := by
      refine ⟨Polynomial.X ^ 2 - Polynomial.X ^ 4 + Polynomial.X ^ 6 - Polynomial.X ^ 10 +
        Polynomial.X ^ 12, ?_⟩
      rw [cyclotomic_15_eq, cyclotomic_30_eq]; ring
    have h1530sq : ∃ R, (Polynomial.cyclotomic 15 ℤ * Polynomial.cyclotomic 30 ℤ) ^ 2 =
        1 - 2 * Polynomial.X ^ 2 + Polynomial.X ^ 4 * R := by
      rcases h1530 with ⟨R, hR⟩
      exact ⟨2 * (1 - Polynomial.X ^ 2) * R + Polynomial.X ^ 4 * R ^ 2 + 1, by
        rw [hR]; ring⟩
    have hcore_eq : pqrCore 2 3 5 0 2 2 2 =
        (Polynomial.cyclotomic 2 ℤ * Polynomial.cyclotomic 3 ℤ * Polynomial.cyclotomic 5 ℤ) *
          (Polynomial.cyclotomic 10 ℤ ^ 2 *
            (Polynomial.cyclotomic 15 ℤ * Polynomial.cyclotomic 30 ℤ) ^ 2) := by
      rw [pqrCore_def, show 2 * 5 = 10 by rfl, show 3 * 5 = 15 by rfl,
        show 2 * 3 * 5 = 30 by rfl]; ring
    obtain ⟨R, hR⟩ := hmod_mul h235 (hmod_mul h10sq h1530sq)
    rw [hcore_eq, hR, Polynomial.coeff_add, Polynomial.coeff_X_pow_mul', ite_eq_right (by lia),
      add_zero]
    have hprod : ((1 : Polynomial ℤ) + 3 * Polynomial.X + 5 * Polynomial.X ^ 2 +
          6 * Polynomial.X ^ 3) *
        (((1 : Polynomial ℤ) - 2 * Polynomial.X + 3 * Polynomial.X ^ 2 - 4 * Polynomial.X ^ 3) *
          ((1 : Polynomial ℤ) - 2 * Polynomial.X ^ 2)) =
        1 + Polynomial.X - Polynomial.X ^ 3 - 13 * Polynomial.X ^ 4 - 4 * Polynomial.X ^ 5 -
          6 * Polynomial.X ^ 6 + 4 * Polynomial.X ^ 7 + 48 * Polynomial.X ^ 8 := by ring
    rw [hprod]
    simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_one,
      Polynomial.coeff_X, Polynomial.coeff_ofNat_mul, Polynomial.coeff_X_pow]
    norm_num
  refine ⟨Nat.prime_two, Nat.prime_three, by decide, rfl, hc3, ?_⟩
  rw [isNonnegPoly_pqrPoly_iff, isNonnegPoly_iff]; intro h; have := h 3; lia

/-- Universal negation of the literal statement of Corollary 5.2:
for distinct primes `p, q, r` and exponent vector `(a, b, c, d) ∈ {0, 1, 2}^4`, legally
subtracting a positive multiple of `(1, 1, 0, 1)`, `(1, 0, 1, 1)`, or `(0, 1, 1, 1)` to leave
at most one `1` and no `2`s does not guarantee `IsNonnegPoly (pqrPoly p q r a b c d)`.
Refuted directly by `counterexample_cor53_0222` at `(2, 3, 5)` and `(0, 2, 2, 2)` (`k = 2`). -/
theorem not_cor52_literal :
    ¬ (∀ p q r : ℕ, p.Prime → q.Prime → r.Prime → p ≠ q → p ≠ r → q ≠ r →
      ∀ a b c d : ℕ, a ≤ 2 → b ≤ 2 → c ≤ 2 → d ≤ 2 →
        (∃ k : ℕ, 1 ≤ k ∧
          ((k ≤ a ∧ k ≤ b ∧ k ≤ d ∧
            a - k ≤ 1 ∧ b - k ≤ 1 ∧ c ≤ 1 ∧ d - k ≤ 1 ∧
            (a - k) + (b - k) + c + (d - k) ≤ 1) ∨
           (k ≤ a ∧ k ≤ c ∧ k ≤ d ∧
            a - k ≤ 1 ∧ b ≤ 1 ∧ c - k ≤ 1 ∧ d - k ≤ 1 ∧
            (a - k) + b + (c - k) + (d - k) ≤ 1) ∨
           (k ≤ b ∧ k ≤ c ∧ k ≤ d ∧
            a ≤ 1 ∧ b - k ≤ 1 ∧ c - k ≤ 1 ∧ d - k ≤ 1 ∧
            a + (b - k) + (c - k) + (d - k) ≤ 1))) →
        IsNonnegPoly (pqrPoly p q r a b c d)) := by
  intro h
  obtain ⟨hp2, hp3, hp5, _, _, hneg⟩ := counterexample_cor53_0222
  exact hneg (h 2 3 5 hp2 hp3 hp5 (by decide) (by decide) (by decide)
    0 2 2 2 (by decide) (by decide) (by decide) (by decide)
    ⟨2, by decide, Or.inr (Or.inr (by decide))⟩)

private lemma isNonnegPoly_cyclotomic_mul_prime {x y : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hxy : x ≠ y) :
    IsNonnegPoly (Polynomial.cyclotomic x ℤ * Polynomial.cyclotomic (x * y) ℤ) := by
  have hndvd : ¬ y ∣ x := fun hd ↦ hxy (pqr_prime_eq hy hx hd).symm
  rw [mul_comm x y, cyclotomic_mul_cyclotomic_prime_mul hy hndvd]
  exact (isNonnegPoly_cyclotomic_prime hx).expand y

private lemma isNonnegPoly_primeTripleFactor {x y z s u v : ℕ} (hx : x.Prime) (hy : y.Prime)
    (hz : z.Prime) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hs : s ≤ 1) (huv : u + v ≤ 1 - s) :
    IsNonnegPoly (Polynomial.cyclotomic x ℤ * Polynomial.cyclotomic (x * y) ℤ ^ s *
      Polynomial.cyclotomic (x * z) ℤ ^ s * Polynomial.cyclotomic (x * y * z) ℤ ^ s *
      Polynomial.cyclotomic (x * y) ℤ ^ u * Polynomial.cyclotomic (x * z) ℤ ^ v) := by
  have hcases : (s = 1 ∧ u = 0 ∧ v = 0) ∨ (s = 0 ∧ u = 0 ∧ v = 0) ∨
      (s = 0 ∧ u = 1 ∧ v = 0) ∨ (s = 0 ∧ u = 0 ∧ v = 1) := by lia
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · simpa using isNonnegPoly_cyclotomic_mul_three_primes hx hy hz hxy hxz hyz
  · simpa using isNonnegPoly_cyclotomic_prime hx
  · simpa [mul_assoc] using isNonnegPoly_cyclotomic_mul_prime hx hy hxy
  · simpa [mul_assoc] using isNonnegPoly_cyclotomic_mul_prime hx hz hxz

private lemma isNonnegPoly_pqrCore_of_triple_decomp {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    {a b c u_pq u_pr v_pq v_qr w_pr w_qr : ℕ} (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hu : u_pq + u_pr ≤ 1 - a) (hv : v_pq + v_qr ≤ 1 - b) (hw : w_pr + w_qr ≤ 1 - c) :
    IsNonnegPoly (pqrCore p q r (a + b + u_pq + v_pq) (a + c + u_pr + w_pr)
      (b + c + v_qr + w_qr) (a + b + c)) := by
  have h1 := isNonnegPoly_primeTripleFactor hp hq hr hpq hpr hqr ha hu
  have h2 := isNonnegPoly_primeTripleFactor hq hp hr hpq.symm hqr hpr hb hv
  have h3 := isNonnegPoly_primeTripleFactor hr hp hq hpr.symm hqr.symm hpq hc hw
  have hprod : pqrCore p q r (a + b + u_pq + v_pq) (a + c + u_pr + w_pr)
      (b + c + v_qr + w_qr) (a + b + c) =
      (Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic (p * q) ℤ ^ a *
        Polynomial.cyclotomic (p * r) ℤ ^ a * Polynomial.cyclotomic (p * q * r) ℤ ^ a *
        Polynomial.cyclotomic (p * q) ℤ ^ u_pq * Polynomial.cyclotomic (p * r) ℤ ^ u_pr) *
      ((Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic (q * p) ℤ ^ b *
        Polynomial.cyclotomic (q * r) ℤ ^ b * Polynomial.cyclotomic (q * p * r) ℤ ^ b *
        Polynomial.cyclotomic (q * p) ℤ ^ v_pq * Polynomial.cyclotomic (q * r) ℤ ^ v_qr) *
      (Polynomial.cyclotomic r ℤ * Polynomial.cyclotomic (r * p) ℤ ^ c *
        Polynomial.cyclotomic (r * q) ℤ ^ c * Polynomial.cyclotomic (r * p * q) ℤ ^ c *
        Polynomial.cyclotomic (r * p) ℤ ^ w_pr * Polynomial.cyclotomic (r * q) ℤ ^ w_qr)) := by
    rw [pqrCore_def, mul_comm q p, mul_comm r p, mul_comm r q,
      show p * r * q = p * q * r by ring]
    simp only [pow_add]; ring
  rw [hprod]
  exact h1.mul (h2.mul h3)

/-- Sharp repaired Corollary 5.2: if `v = a • (1,1,0,1) + b • (1,0,1,1) + c • (0,1,1,1) +
(r_pq, r_pr, r_qr, 0)` with each three-prime triple applied at most once (`a, b, c ≤ 1`) and the
residual `(r_pq, r_pr, r_qr)` absorbable into the remaining `1 - a` copies of `Φ_p`, `1 - b` copies
of `Φ_q`, and `1 - c` copies of `Φ_r`, then `pqrCore p q r v` has nonnegative coefficients. -/
theorem isNonnegPoly_pqrCore_of_repaired_reduction {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {a b c r_pq r_pr r_qr : ℕ}
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (hpq_le : r_pq ≤ (1 - a) + (1 - b))
    (hpr_le : r_pr ≤ (1 - a) + (1 - c))
    (hqr_le : r_qr ≤ (1 - b) + (1 - c))
    (hsum_le : r_pq + r_pr + r_qr ≤ (1 - a) + (1 - b) + (1 - c)) :
    IsNonnegPoly (pqrCore p q r (a + b + r_pq) (a + c + r_pr) (b + c + r_qr) (a + b + c)) := by
  have halloc : ∃ u_pq u_pr v_pq v_qr w_pr w_qr : ℕ,
      u_pq + u_pr ≤ 1 - a ∧ v_pq + v_qr ≤ 1 - b ∧ w_pr + w_qr ≤ 1 - c ∧
      u_pq + v_pq = r_pq ∧ u_pr + w_pr = r_pr ∧ v_qr + w_qr = r_qr := by
    rcases (by lia : a = 0 ∨ a = 1) with rfl | rfl <;>
      rcases (by lia : b = 0 ∨ b = 1) with rfl | rfl <;>
      rcases (by lia : c = 0 ∨ c = 1) with rfl | rfl
    · by_cases h2pq : r_pq = 2
      · refine ⟨1, 0, 1, 0, r_pr, r_qr, by lia, by lia, by lia, by lia, by lia, by lia⟩
      · by_cases h2pr : r_pr = 2
        · refine ⟨0, 1, r_pq, r_qr, 1, 0, by lia, by lia, by lia, by lia, by lia, by lia⟩
        · by_cases h2qr : r_qr = 2
          · refine ⟨r_pq, r_pr, 0, 1, 0, 1, by lia, by lia, by lia, by lia, by lia, by lia⟩
          · refine ⟨r_pq, 0, 0, r_qr, r_pr, 0, by lia, by lia, by lia, by lia, by lia, by lia⟩
    · refine ⟨min (1 - r_pr) r_pq, r_pr, r_pq - min (1 - r_pr) r_pq, r_qr, 0, 0,
        by lia, by lia, by lia, by lia, by lia, by lia⟩
    · refine ⟨r_pq, min (1 - r_pq) r_pr, 0, 0, r_pr - min (1 - r_pq) r_pr, r_qr,
        by lia, by lia, by lia, by lia, by lia, by lia⟩
    · refine ⟨r_pq, r_pr, 0, 0, 0, 0, by lia, by lia, by lia, by lia, by lia, by lia⟩
    · refine ⟨0, 0, r_pq, min (1 - r_pq) r_qr, r_pr, r_qr - min (1 - r_pq) r_qr,
        by lia, by lia, by lia, by lia, by lia, by lia⟩
    · refine ⟨0, 0, r_pq, r_qr, 0, 0, by lia, by lia, by lia, by lia, by lia, by lia⟩
    · refine ⟨0, 0, 0, 0, r_pr, r_qr, by lia, by lia, by lia, by lia, by lia, by lia⟩
    · refine ⟨0, 0, 0, 0, 0, 0, by lia, by lia, by lia, by lia, by lia, by lia⟩
  rcases halloc with ⟨u_pq, u_pr, v_pq, v_qr, w_pr, w_qr, hu, hv, hw, hpq_eq, hpr_eq, hqr_eq⟩
  have h := isNonnegPoly_pqrCore_of_triple_decomp hp hq hr hpq hpr hqr ha hb hc hu hv hw
  rwa [show a + b + u_pq + v_pq = a + b + r_pq by lia,
    show a + c + u_pr + w_pr = a + c + r_pr by lia,
    show b + c + v_qr + w_qr = b + c + r_qr by lia] at h


end Papers.arxiv_2408_10331
