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

public import Papers.arxiv_2408_10331.PowerSeriesUnits
public import Papers.arxiv_2408_10331.Solutions

/-!
# Elimination Criteria for Two-Dice Relabeling of Size `p^2 q`

This module formalizes the `(1 - X^d)` linear-coefficient elimination criterion and the explicit
negative-coefficient eliminations for the exponent vectors `(1, 1, 0, 2)`, `(2, 0, 2, 2)`, and
`(2, 0, 1, 2)` in the `n = 2`, `m = p^2 q` case (`p ≠ q` distinct primes), in Lean with standard
axioms, following Yikai Chao, Josh Gabel, Carlye Larson, and George David Nasr, *Revisiting Dice
Relabeling using Cyclotomic Polynomials* (`arXiv:2408.10331v2`).

## Main declarations

* `Papers.arxiv_2408_10331.p2qCore`, `Papers.arxiv_2408_10331.p2qPoly`: cyclotomic
  polynomial products `Φ_q Φ_p^{c_p} Φ_{p^2}^{c_{p^2}} Φ_{p q}^{c_{pq}} Φ_{p^2 q}^{c_{p^2 q}}`
  and `X * p2qCore` with `eval_one_p2qPoly`.
* `Papers.arxiv_2408_10331.p2qSupport`, `Papers.arxiv_2408_10331.p2qExponent`,
  `Papers.arxiv_2408_10331.polyToPowerSeries_p2qCore`,
  `Papers.arxiv_2408_10331.p2qExponent_one_pos_iff`,
  `Papers.arxiv_2408_10331.coeff_one_p2qCore_neg`,
  `Papers.arxiv_2408_10331.not_isNonnegPoly_p2qPoly_of_lt`: unique `(1 - X^d)` unit
  representation and linear-coefficient negativity whenever `c_p + 1 < c_pq`.
* `Papers.arxiv_2408_10331.polyToPowerSeries_p2qCore_1102`,
  `Papers.arxiv_2408_10331.polyToPowerSeries_p2qCore_2022`,
  `Papers.arxiv_2408_10331.polyToPowerSeries_p2qCore_2012`: formal power-series identities for
  `A_{1102}`, `A_{2022}`, and `A_{2012}`.
* `Papers.arxiv_2408_10331.coeff_p2qCore_1102_neg`,
  `Papers.arxiv_2408_10331.not_isNonnegPoly_p2qPoly_1102`,
  `Papers.arxiv_2408_10331.coeff_p2qCore_2022_neg`,
  `Papers.arxiv_2408_10331.not_isNonnegPoly_p2qPoly_2022`,
  `Papers.arxiv_2408_10331.coeff_p2qCore_2012_neg`,
  `Papers.arxiv_2408_10331.not_isNonnegPoly_p2qPoly_2012`: negative-coefficient proofs for
  `A_{1102}`, `A_{2022}`, and `A_{2012}`.

## Source correspondence

* Section 4, candidate polynomial form: `p2qCore`, `p2qPoly`,
  `eval_one_p2qPoly`.
* Corollary 4.2: `polyToPowerSeries_p2qCore`,
  `p2qExponent_one`, `p2qExponent_one_pos_iff`, `coeff_one_p2qCore_neg`,
  `not_isNonnegPoly_p2qPoly_of_lt`.
* Appendix A.1: `polyToPowerSeries_p2qCore_1102`,
  `polyToPowerSeries_p2qCore_2022`, `polyToPowerSeries_p2qCore_2012`.
* Lemma 4.3 (`A_{1102}`): `coeff_p2qCore_1102_neg`, `not_isNonnegPoly_p2qPoly_1102`.
* Lemma 4.4 (`A_{2022}`): `coeff_p2qCore_2022_of_lt`, `coeff_p2qCore_2022_of_gt`,
  `coeff_p2qCore_2022_neg`, `not_isNonnegPoly_p2qPoly_2022`.
* Lemma 4.5 (`A_{2012}`): `coeff_p2qCore_2012`, `coeff_p2qCore_2012_neg`,
  `not_isNonnegPoly_p2qPoly_2012`.

## Formalization notes

None for the formalized statements (`Corollary 4.2`, `Appendix A.1`, and `Lemmas 4.3–4.5` all hold
unconditionally for distinct primes `p ≠ q`). Note that inside the proof of Lemma 4.3
(`arXiv:2408.10331v2`, `Revisiting_Dice_Cyclotomic.tex:484`), the algebraic simplification in the
case `p^2 ≤ q - 1 < p^2 + p` yields `p^2 - q < 0` rather than `-q - 3 p^2`; the proof here
establishes `[X^(p+q-1)] A_{1102} < 0` uniformly via single-index interval cancellation.
-/

public section

namespace Papers.arxiv_2408_10331

/-! ### 1. Candidate Cyclotomic Polynomials for Size `p^2 q` -/

/-- Cyclotomic core `Φ_q Φ_p^{c_p} Φ_{p^2}^{c_p2} Φ_{p q}^{c_pq} Φ_{p^2 q}^{c_p2q}` for a
potential two-dice factor of size `p^2 q`. -/
noncomputable def p2qCore (p q c_p c_p2 c_pq c_p2q : ℕ) : Polynomial ℤ :=
  Polynomial.cyclotomic q ℤ *
    Polynomial.cyclotomic p ℤ ^ c_p *
    Polynomial.cyclotomic (p ^ 2) ℤ ^ c_p2 *
    Polynomial.cyclotomic (p * q) ℤ ^ c_pq *
    Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ c_p2q

theorem p2qCore_def (p q c_p c_p2 c_pq c_p2q : ℕ) :
    p2qCore p q c_p c_p2 c_pq c_p2q =
      Polynomial.cyclotomic q ℤ *
        Polynomial.cyclotomic p ℤ ^ c_p *
        Polynomial.cyclotomic (p ^ 2) ℤ ^ c_p2 *
        Polynomial.cyclotomic (p * q) ℤ ^ c_pq *
        Polynomial.cyclotomic (p ^ 2 * q) ℤ ^ c_p2q := by rfl

/-- Candidate generating polynomial `X * p2qCore p q c_p c_p2 c_pq c_p2q` for a size-`p^2 q`
solution die. -/
noncomputable def p2qPoly (p q c_p c_p2 c_pq c_p2q : ℕ) : Polynomial ℤ :=
  Polynomial.X * p2qCore p q c_p c_p2 c_pq c_p2q

theorem p2qPoly_def (p q c_p c_p2 c_pq c_p2q : ℕ) :
    p2qPoly p q c_p c_p2 c_pq c_p2q = Polynomial.X * p2qCore p q c_p c_p2 c_pq c_p2q := by rfl

@[simp, grind =] theorem coeff_zero_p2qPoly (p q c_p c_p2 c_pq c_p2q : ℕ) :
    (p2qPoly p q c_p c_p2 c_pq c_p2q).coeff 0 = 0 := by
  simp [p2qPoly]

@[simp, grind =] theorem coeff_succ_p2qPoly (p q c_p c_p2 c_pq c_p2q k : ℕ) :
    (p2qPoly p q c_p c_p2 c_pq c_p2q).coeff (k + 1) =
      (p2qCore p q c_p c_p2 c_pq c_p2q).coeff k := by
  simp [p2qPoly, Polynomial.coeff_X_mul]

/-- A candidate polynomial `p2qPoly` is a die polynomial iff its core `p2qCore` has nonnegative
coefficients. -/
theorem isDiePoly_p2qPoly_iff (p q c_p c_p2 c_pq c_p2q : ℕ) :
    IsDiePoly (p2qPoly p q c_p c_p2 c_pq c_p2q) ↔
      IsNonnegPoly (p2qCore p q c_p c_p2 c_pq c_p2q) := by
  rw [p2qPoly, isDiePoly_X_mul_iff]

/-- If `p2qCore` has a strictly negative coefficient, then `p2qPoly` fails `IsNonnegPoly`. -/
theorem not_isNonnegPoly_p2qPoly_of_core_coeff_neg {p q c_p c_p2 c_pq c_p2q k : ℕ}
    (h : (p2qCore p q c_p c_p2 c_pq c_p2q).coeff k < 0) :
    ¬ IsNonnegPoly (p2qPoly p q c_p c_p2 c_pq c_p2q) := by
  rw [isNonnegPoly_iff]
  intro hnonneg
  have hge := hnonneg (k + 1)
  rw [coeff_succ_p2qPoly] at hge
  lia

/-- Evaluating `p2qCore` at `1` for distinct primes `p ≠ q` gives `q * p^(c_p + c_p2)`. -/
theorem eval_one_p2qCore {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c_p c_p2 c_pq c_p2q : ℕ) :
    (p2qCore p q c_p c_p2 c_pq c_p2q).eval 1 = (q : ℤ) * (p : ℤ) ^ (c_p + c_p2) := by
  rw [p2qCore_def, Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_pow, Polynomial.eval_pow,
    Polynomial.eval_pow, eval_one_cyclotomic_prime_int hq, eval_one_cyclotomic_prime_int hp,
    eval_one_cyclotomic_prime_pow_int (by decide : 1 ≤ 2) hp,
    eval_one_cyclotomic_mul_primes hp hq hpq, eval_one_cyclotomic_sq_mul_prime hp hq hpq,
    one_pow, one_pow, mul_one, mul_one, pow_add]
  ring

/-- Evaluating `p2qPoly` at `1` for distinct primes `p ≠ q` gives `q * p^(c_p + c_p2)`. -/
theorem eval_one_p2qPoly {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c_p c_p2 c_pq c_p2q : ℕ) :
    (p2qPoly p q c_p c_p2 c_pq c_p2q).eval 1 = (q : ℤ) * (p : ℤ) ^ (c_p + c_p2) := by
  rw [p2qPoly_def, Polynomial.eval_mul, Polynomial.eval_X, one_mul,
    eval_one_p2qCore hp hq hpq]

/-! ### 2. `(1 - X^d)` Power-Series Product and Linear-Coefficient Elimination -/

/-- The six positive divisor indices `{1, p, q, p^2, p * q, p^2 * q}` appearing in the
`(1 - X^d)` factorization of `p2qCore`. -/
def p2qSupport (p q : ℕ) : Finset ℕ := {1, p, q, p ^ 2, p * q, p ^ 2 * q}

theorem p2qSupport_def (p q : ℕ) :
    p2qSupport p q = {1, p, q, p ^ 2, p * q, p ^ 2 * q} := by rfl

/-- Zero does not belong to `p2qSupport p q` whenever `p, q > 0`. -/
theorem zero_notMem_p2qSupport {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    0 ∉ p2qSupport p q := by
  have hsq : 0 < p ^ 2 := pow_pos hp 2
  have hpq : 0 < p * q := mul_pos hp hq
  have hp2q : 0 < p ^ 2 * q := mul_pos hsq hq
  simp only [p2qSupport, Finset.mem_insert, Finset.mem_singleton]
  omega

/-- Every element of `p2qSupport p q` is nonzero whenever `0 < p` and `0 < q`. -/
theorem ne_zero_of_mem_p2qSupport {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    ∀ d ∈ p2qSupport p q, d ≠ 0 :=
  fun _ hd h0 ↦ zero_notMem_p2qSupport hp hq (h0 ▸ hd)

/-- `1` always belongs to `p2qSupport p q`. -/
theorem one_mem_p2qSupport (p q : ℕ) : 1 ∈ p2qSupport p q := by simp [p2qSupport]

/-- Net exponent of `(1 - X^d)` in the formal power-series factorization of
`p2qCore p q c_p c_p2 c_pq c_p2q`. -/
def p2qExponent (p q c_p c_p2 c_pq c_p2q d : ℕ) : ℤ :=
  if d = 1 then (c_pq : ℤ) - (c_p : ℤ) - 1
  else if d = p then (c_p : ℤ) - (c_p2 : ℤ) - (c_pq : ℤ) + (c_p2q : ℤ)
  else if d = q then 1 - (c_pq : ℤ)
  else if d = p ^ 2 then (c_p2 : ℤ) - (c_p2q : ℤ)
  else if d = p * q then (c_pq : ℤ) - (c_p2q : ℤ)
  else if d = p ^ 2 * q then (c_p2q : ℤ)
  else 0

theorem p2qExponent_def (p q c_p c_p2 c_pq c_p2q d : ℕ) :
    p2qExponent p q c_p c_p2 c_pq c_p2q d =
      if d = 1 then (c_pq : ℤ) - (c_p : ℤ) - 1
      else if d = p then (c_p : ℤ) - (c_p2 : ℤ) - (c_pq : ℤ) + (c_p2q : ℤ)
      else if d = q then 1 - (c_pq : ℤ)
      else if d = p ^ 2 then (c_p2 : ℤ) - (c_p2q : ℤ)
      else if d = p * q then (c_pq : ℤ) - (c_p2q : ℤ)
      else if d = p ^ 2 * q then (c_p2q : ℤ)
      else 0 := by rfl

private lemma p2q_q_ne_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) : q ≠ p ^ 2 := fun heq ↦ by
  rcases hq.eq_one_or_self_of_dvd p ⟨p, by rw [heq, sq]⟩ with h1 | hself
  · exact hp.ne_one h1
  · have := hp.two_le; rw [sq] at heq; nlinarith

private lemma p2q_sq_ne_mul {p q : ℕ} (hp : p.Prime) (hpq : p ≠ q) : p ^ 2 ≠ p * q :=
  fun heq ↦ hpq (Nat.eq_of_mul_eq_mul_left hp.pos (by simpa [sq] using heq))

private lemma p2q_lt_mul_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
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

/-- At `d = 1`, `p2qExponent` equals `(c_pq : ℤ) - (c_p : ℤ) - 1`. -/
@[simp] theorem p2qExponent_one (p q c_p c_p2 c_pq c_p2q : ℕ) :
    p2qExponent p q c_p c_p2 c_pq c_p2q 1 = (c_pq : ℤ) - (c_p : ℤ) - 1 := by
  simp [p2qExponent]

private lemma p2qExponent_p {p q : ℕ} (hp : p.Prime) (c_p c_p2 c_pq c_p2q : ℕ) :
    p2qExponent p q c_p c_p2 c_pq c_p2q p =
      (c_p : ℤ) - (c_p2 : ℤ) - (c_pq : ℤ) + (c_p2q : ℤ) := by
  rw [p2qExponent_def, ite_eq_right hp.ne_one, ite_eq_left rfl]

private lemma p2qExponent_q {p q : ℕ} (hq : q.Prime) (hpq : p ≠ q) (c_p c_p2 c_pq c_p2q : ℕ) :
    p2qExponent p q c_p c_p2 c_pq c_p2q q = 1 - (c_pq : ℤ) := by
  rw [p2qExponent_def, ite_eq_right hq.ne_one, ite_eq_right hpq.symm, ite_eq_left rfl]

private lemma p2qExponent_p_sq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (c_p c_p2 c_pq c_p2q : ℕ) :
    p2qExponent p q c_p c_p2 c_pq c_p2q (p ^ 2) = (c_p2 : ℤ) - (c_p2q : ℤ) := by
  rcases p2q_lt_mul_sq hp hq with ⟨h1p, _, hp_p2, _⟩
  rw [p2qExponent_def, ite_eq_right (by omega), ite_eq_right hp_p2.ne',
    ite_eq_right (p2q_q_ne_sq hp hq).symm, ite_eq_left rfl]

private lemma p2qExponent_pq {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c_p c_p2 c_pq c_p2q : ℕ) :
    p2qExponent p q c_p c_p2 c_pq c_p2q (p * q) = (c_pq : ℤ) - (c_p2q : ℤ) := by
  rcases p2q_lt_mul_sq hp hq with ⟨h1p, _, _, hp_pq, hq_pq, _⟩
  rw [p2qExponent_def, ite_eq_right (by omega), ite_eq_right hp_pq.ne',
    ite_eq_right hq_pq.ne', ite_eq_right (p2q_sq_ne_mul hp hpq).symm, ite_eq_left rfl]

private lemma p2qExponent_p2q {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (c_p c_p2 c_pq c_p2q : ℕ) :
    p2qExponent p q c_p c_p2 c_pq c_p2q (p ^ 2 * q) = (c_p2q : ℤ) := by
  rcases p2q_lt_mul_sq hp hq with ⟨h1p, _, _, _, _, hp2_p2q, hpq_p2q, hq_p2q⟩
  rw [p2qExponent_def, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right hq_p2q.ne', ite_eq_right hp2_p2q.ne', ite_eq_right hpq_p2q.ne', ite_eq_left rfl]

private lemma prod_p2qSupport {M : Type*} [CommMonoid M] {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (f : ℕ → M) :
    ∏ d ∈ p2qSupport p q, f d =
      f 1 * f p * f q * f (p ^ 2) * f (p * q) * f (p ^ 2 * q) := by
  rcases p2q_lt_mul_sq hp hq with ⟨h1p, h1q, hp_p2, hp_pq, hq_pq, hp2_p2q, hpq_p2q, hq_p2q⟩
  have hmem1 : (1 : ℕ) ∉ ({p, q, p ^ 2, p * q, p ^ 2 * q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]; rintro (e | e | e | e | e) <;> omega
  have hmemp : p ∉ ({q, p ^ 2, p * q, p ^ 2 * q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e | e)
    · exact hpq e
    · omega
    · omega
    · omega
  have hmemq : q ∉ ({p ^ 2, p * q, p ^ 2 * q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e | e)
    · exact p2q_q_ne_sq hp hq e
    · omega
    · omega
  have hmemp2 : p ^ 2 ∉ ({p * q, p ^ 2 * q} : Finset ℕ) := by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro (e | e)
    · exact p2q_sq_ne_mul hp hpq e
    · omega
  have hmempq : p * q ∉ ({p ^ 2 * q} : Finset ℕ) := by simp only [Finset.mem_singleton]; omega
  rw [p2qSupport_def, Finset.prod_insert hmem1, Finset.prod_insert hmemp, Finset.prod_insert hmemq,
    Finset.prod_insert hmemp2, Finset.prod_insert hmempq, Finset.prod_singleton]
  simp only [mul_assoc]

private lemma commMonoid_rearrange14 {M : Type*} [CommMonoid M]
    (a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : M) :
    (a1 * a2) * (a3 * a4) * (a5 * a6) * (a7 * a8 * a9 * a10) * (a11 * a12 * a13 * a14) =
      (a2 * a4 * a7) * (a3 * a6 * a9 * a11) * (a1 * a10) * (a5 * a13) * (a8 * a14) * a12 := by
  ac_rfl

private lemma p2qCore_unit_expanded {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c_p c_p2 c_pq c_p2q : ℕ) :
    polyToPowerSeries (p2qCore p q c_p c_p2 c_pq c_p2q) =
      (PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero ^
          p2qExponent p q c_p c_p2 c_pq c_p2q 1 *
        PowerSeries.oneSubXPowUnit ℤ p hp.ne_zero ^
          p2qExponent p q c_p c_p2 c_pq c_p2q p *
        PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero ^
          p2qExponent p q c_p c_p2 c_pq c_p2q q *
        PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero) ^
          p2qExponent p q c_p c_p2 c_pq c_p2q (p ^ 2) *
        PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero) ^
          p2qExponent p q c_p c_p2 c_pq c_p2q (p * q) *
        PowerSeries.oneSubXPowUnit ℤ (p ^ 2 * q)
          (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero) ^
          p2qExponent p q c_p c_p2 c_pq c_p2q (p ^ 2 * q)).val := by
  rw [p2qCore_def, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, map_pow,
    polyToPowerSeries_cyclotomic_prime hq, polyToPowerSeries_cyclotomic_prime hp,
    polyToPowerSeries_cyclotomic_prime_sq hp, polyToPowerSeries_cyclotomic_mul_primes hp hq hpq,
    polyToPowerSeries_cyclotomic_sq_mul_prime hp hq hpq]
  simp only [← Units.val_pow_eq_pow_val, ← Units.val_mul]
  congr 1
  rw [p2qExponent_one, p2qExponent_p hp, p2qExponent_q hq hpq, p2qExponent_p_sq hp hq,
    p2qExponent_pq hp hq hpq, p2qExponent_p2q hp hq]
  set u1 := PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero
  set up := PowerSeries.oneSubXPowUnit ℤ p hp.ne_zero
  set uq := PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero
  set up2 := PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero)
  set upq := PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero)
  set up2q := PowerSeries.oneSubXPowUnit ℤ (p ^ 2 * q)
    (mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero)
  have hz1 : u1 ^ ((c_pq : ℤ) - c_p - 1) = u1⁻¹ * (u1⁻¹) ^ c_p * u1 ^ c_pq := by
    rw [sub_sub, add_comm (c_p : ℤ) 1, zpow_sub, zpow_add, zpow_one, mul_inv, zpow_natCast,
      zpow_natCast, ← inv_pow, mul_comm (u1 ^ c_pq), mul_assoc]
  have hzp : up ^ ((c_p : ℤ) - c_p2 - c_pq + c_p2q) =
      up ^ c_p * (up⁻¹) ^ c_p2 * (up⁻¹) ^ c_pq * up ^ c_p2q := by
    rw [zpow_add, zpow_sub, zpow_sub, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      ← inv_pow, ← inv_pow]
  have hzq : uq ^ (1 - (c_pq : ℤ)) = uq * (uq⁻¹) ^ c_pq := by
    rw [zpow_sub, zpow_one, zpow_natCast, ← inv_pow]
  have hzp2 : up2 ^ ((c_p2 : ℤ) - c_p2q) = up2 ^ c_p2 * (up2⁻¹) ^ c_p2q := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow]
  have hzpq : upq ^ ((c_pq : ℤ) - c_p2q) = upq ^ c_pq * (upq⁻¹) ^ c_p2q := by
    rw [zpow_sub, zpow_natCast, zpow_natCast, ← inv_pow]
  rw [hz1, hzp, hzq, hzp2, hzpq, zpow_natCast]
  simp only [mul_pow]
  exact commMonoid_rearrange14 uq u1⁻¹ (up ^ c_p) ((u1⁻¹) ^ c_p) (up2 ^ c_p2) ((up⁻¹) ^ c_p2)
    (u1 ^ c_pq) (upq ^ c_pq) ((up⁻¹) ^ c_pq) ((uq⁻¹) ^ c_pq)
    (up ^ c_p2q) (up2q ^ c_p2q) ((up2⁻¹) ^ c_p2q) ((upq⁻¹) ^ c_p2q)

/-- Formal power-series `(1 - X^d)` unit factorization of `p2qCore` over `p2qSupport p q` for
distinct primes `p ≠ q`. -/
theorem polyToPowerSeries_p2qCore {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c_p c_p2 c_pq c_p2q : ℕ) :
    polyToPowerSeries (p2qCore p q c_p c_p2 c_pq c_p2q) =
      (∏ d ∈ (p2qSupport p q).attach,
        PowerSeries.oneSubXPowUnit ℤ d.1 (ne_zero_of_mem_p2qSupport hp.pos hq.pos d.1 d.2) ^
          p2qExponent p q c_p c_p2 c_pq c_p2q d.1).val := by
  rw [p2qCore_unit_expanded hp hq hpq]
  congr 1
  let u : ℕ → (PowerSeries ℤ)ˣ := fun d ↦
    if hd : d ≠ 0 then PowerSeries.oneSubXPowUnit ℤ d hd else 1
  have hattach :
      (∏ d ∈ (p2qSupport p q).attach,
        PowerSeries.oneSubXPowUnit ℤ d.1 (ne_zero_of_mem_p2qSupport hp.pos hq.pos d.1 d.2) ^
          p2qExponent p q c_p c_p2 c_pq c_p2q d.1) =
        ∏ d ∈ p2qSupport p q, u d ^ p2qExponent p q c_p c_p2 c_pq c_p2q d := by
    rw [← Finset.prod_attach (p2qSupport p q)
      (fun d ↦ u d ^ p2qExponent p q c_p c_p2 c_pq c_p2q d)]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    simp [u, ne_zero_of_mem_p2qSupport hp.pos hq.pos d.1 d.2]
  rw [hattach, prod_p2qSupport hp hq hpq]
  simp [u, one_ne_zero, hp.ne_zero, hq.ne_zero,
    mul_ne_zero hp.ne_zero hq.ne_zero, mul_ne_zero (pow_ne_zero 2 hp.ne_zero) hq.ne_zero]

/-- Uniqueness of the `(1 - X^d)` exponents representing `p2qCore` over `p2qSupport p q`. -/
theorem p2qExponent_eq_of_polyToPowerSeries_eq {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) (c_p c_p2 c_pq c_p2q : ℕ) {e : ℕ → ℤ}
    (he : polyToPowerSeries (p2qCore p q c_p c_p2 c_pq c_p2q) =
      (∏ d ∈ (p2qSupport p q).attach,
        PowerSeries.oneSubXPowUnit ℤ d.1 (ne_zero_of_mem_p2qSupport hp.pos hq.pos d.1 d.2) ^
          e d.1).val) :
    ∀ d ∈ p2qSupport p q, e d = p2qExponent p q c_p c_p2 c_pq c_p2q d := by
  refine prod_oneSubXPowUnit_zpow_injective (ne_zero_of_mem_p2qSupport hp.pos hq.pos) ?_
  apply Units.ext
  rw [← he, polyToPowerSeries_p2qCore hp hq hpq]

/-- Whenever `p2qCore` is expressed as `∏_{d ∈ p2qSupport p q} (1 - X^d)^{e(d)}`, the exponent
`e 1` of `1 - X` is strictly positive if and only if `c_p + 1 < c_pq`. -/
theorem p2qExponent_one_pos_iff {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c_p c_p2 c_pq c_p2q : ℕ) {e : ℕ → ℤ}
    (he : polyToPowerSeries (p2qCore p q c_p c_p2 c_pq c_p2q) =
      (∏ d ∈ (p2qSupport p q).attach,
        PowerSeries.oneSubXPowUnit ℤ d.1 (ne_zero_of_mem_p2qSupport hp.pos hq.pos d.1 d.2) ^
          e d.1).val) :
    0 < e 1 ↔ c_p + 1 < c_pq := by
  have he1 := p2qExponent_eq_of_polyToPowerSeries_eq hp hq hpq c_p c_p2 c_pq c_p2q he 1
    (one_mem_p2qSupport p q)
  rw [he1, p2qExponent_one]
  omega

/-- Exact linear coefficient `[X^1]` of `p2qCore p q c_p c_p2 c_pq c_p2q`. -/
theorem coeff_one_p2qCore {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (c_p c_p2 c_pq c_p2q : ℕ) :
    (p2qCore p q c_p c_p2 c_pq c_p2q).coeff 1 = (c_p : ℤ) + 1 - (c_pq : ℤ) := by
  rw [← coeff_polyToPowerSeries, polyToPowerSeries_p2qCore hp hq hpq,
    coeff_one_prod_Finset_oneSubXPowUnit_zpow (ne_zero_of_mem_p2qSupport hp.pos hq.pos),
    ite_eq_left (one_mem_p2qSupport p q), p2qExponent_one]
  ring

/-- If `c_p + 1 < c_pq`, then `[X^1] p2qCore < 0`. -/
theorem coeff_one_p2qCore_neg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {c_p c_p2 c_pq c_p2q : ℕ} (hlt : c_p + 1 < c_pq) :
    (p2qCore p q c_p c_p2 c_pq c_p2q).coeff 1 < 0 := by
  rw [coeff_one_p2qCore hp hq hpq]; lia

/-- If `c_p + 1 < c_pq`, then `p2qPoly p q c_p c_p2 c_pq c_p2q` has a negative coefficient and is
not a valid die polynomial. -/
theorem not_isNonnegPoly_p2qPoly_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    {c_p c_p2 c_pq c_p2q : ℕ} (hlt : c_p + 1 < c_pq) :
    ¬ IsNonnegPoly (p2qPoly p q c_p c_p2 c_pq c_p2q) :=
  not_isNonnegPoly_p2qPoly_of_core_coeff_neg (coeff_one_p2qCore_neg hp hq hpq hlt)

/-! ### 3. Appendix Power-Series Identities for `A_{1102}`, `A_{2022}`, and `A_{2012}` -/

private lemma unit_zpow_neg_one (u : (PowerSeries ℤ)ˣ) : (u ^ (-1 : ℤ)).val = (u⁻¹).val :=
  zpow_neg_one u ▸ rfl

private lemma unit_zpow_neg_two (u : (PowerSeries ℤ)ˣ) : (u ^ (-2 : ℤ)).val = (u⁻¹).val ^ 2 := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

private lemma unit_zpow_two (u : (PowerSeries ℤ)ˣ) : (u ^ (2 : ℤ)).val = u.val ^ 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, Units.val_pow_eq_pow_val]

private lemma unit_zpow_three (u : (PowerSeries ℤ)ˣ) : (u ^ (3 : ℤ)).val = u.val ^ 3 := by
  rw [show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Power-series product identity for `A_{1102} = p2qCore p q 1 1 0 2`. -/
theorem polyToPowerSeries_p2qCore_1102 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    polyToPowerSeries (p2qCore p q 1 1 0 2) =
      (1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ p) ^ 2 *
        (1 - PowerSeries.X ^ (p ^ 2 * q)) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
          PowerSeries ℤ) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 := by
  rw [p2qCore_unit_expanded hp hq hpq, p2qExponent_one, p2qExponent_p hp, p2qExponent_q hq hpq,
    p2qExponent_p_sq hp hq, p2qExponent_pq hp hq hpq, p2qExponent_p2q hp hq]
  norm_num only
  simp only [Units.val_mul, zpow_one, unit_zpow_neg_one, unit_zpow_neg_two, unit_zpow_two,
    PowerSeries.val_oneSubXPowUnit]
  ac_rfl

/-- Power-series product identity for `A_{2022} = p2qCore p q 2 0 2 2`. -/
theorem polyToPowerSeries_p2qCore_2022 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    polyToPowerSeries (p2qCore p q 2 0 2 2) =
      (1 - PowerSeries.X ^ p) ^ 2 * (1 - PowerSeries.X ^ (p ^ 2 * q)) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 := by
  rw [p2qCore_unit_expanded hp hq hpq, p2qExponent_one, p2qExponent_p hp, p2qExponent_q hq hpq,
    p2qExponent_p_sq hp hq, p2qExponent_pq hp hq hpq, p2qExponent_p2q hp hq]
  norm_num only
  simp only [Units.val_mul, zpow_zero, mul_one, unit_zpow_neg_one, unit_zpow_neg_two, unit_zpow_two,
    PowerSeries.val_oneSubXPowUnit]
  ac_rfl

/-- Power-series product identity for `A_{2012} = p2qCore p q 2 0 1 2`. -/
theorem polyToPowerSeries_p2qCore_2012 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    polyToPowerSeries (p2qCore p q 2 0 1 2) =
      (1 - PowerSeries.X ^ p) ^ 3 * (1 - PowerSeries.X ^ (p ^ 2 * q)) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
          PowerSeries ℤ) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  rw [p2qCore_unit_expanded hp hq hpq, p2qExponent_one, p2qExponent_p hp, p2qExponent_q hq hpq,
    p2qExponent_p_sq hp hq, p2qExponent_pq hp hq hpq, p2qExponent_p2q hp hq]
  norm_num only
  simp only [Units.val_mul, zpow_zero, mul_one, unit_zpow_neg_one, unit_zpow_neg_two, unit_zpow_two,
    unit_zpow_three, PowerSeries.val_oneSubXPowUnit]
  ac_rfl

/-! ### 4. Reusable Power-Series Coefficient Extraction Helpers -/

private lemma coeff_mul_eq_left_of_coeff_zero {f g : PowerSeries ℤ} {k : ℕ}
    (hg0 : PowerSeries.constantCoeff g = 1)
    (hgz : ∀ j : ℕ, 1 ≤ j → j ≤ k → PowerSeries.coeff j g = 0) :
    PowerSeries.coeff k (f * g) = PowerSeries.coeff k f := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (k, 0)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, hg0, mul_one]
  · intro p hp hpne; rw [Finset.mem_antidiagonal] at hp
    have hp2_pos : 1 ≤ p.2 := by by_contra h0; apply hpne; ext <;> lia
    rw [hgz p.2 hp2_pos (by lia), mul_zero]
  · intro hnot; exfalso; apply hnot; rw [Finset.mem_antidiagonal]; exact add_zero k

private lemma coeff_pow_eq_one_and_zero {g : PowerSeries ℤ} {k : ℕ}
    (hg0 : PowerSeries.constantCoeff g = 1)
    (hgz : ∀ j : ℕ, 1 ≤ j → j ≤ k → PowerSeries.coeff j g = 0) (n : ℕ) :
    PowerSeries.constantCoeff (g ^ n) = 1 ∧
      (∀ j : ℕ, 1 ≤ j → j ≤ k → PowerSeries.coeff j (g ^ n) = 0) := by
  induction n with
  | zero => exact ⟨map_one _, fun j hj _ ↦ by simp [PowerSeries.coeff_one, (by lia : j ≠ 0)]⟩
  | succ n ih =>
    refine ⟨by rw [pow_succ, map_mul, ih.1, hg0, mul_one], fun j hj1 hjk ↦ ?_⟩
    rw [pow_succ, PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
    rcases Nat.eq_zero_or_pos p.1 with hp1 | hp1
    · rw [hgz p.2 (by lia) (by lia), mul_zero]
    · rw [ih.2 p.1 hp1 (by lia), zero_mul]

private lemma coeff_mul_one_sub_X_pow_pow_of_lt (f : PowerSeries ℤ) {k d : ℕ} (hk : k < d)
    (n : ℕ) :
    PowerSeries.coeff k (f * (1 - PowerSeries.X ^ d) ^ n) = PowerSeries.coeff k f := by
  have hd_pos : 0 < d := by lia
  have h0 : PowerSeries.constantCoeff (1 - PowerSeries.X ^ d : PowerSeries ℤ) = 1 := by
    simp [PowerSeries.constantCoeff_X, hd_pos.ne']
  have hz : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      PowerSeries.coeff j (1 - PowerSeries.X ^ d : PowerSeries ℤ) = 0 := fun j hj1 hjk ↦ by
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_X_pow,
      ite_eq_right (by lia), ite_eq_right (by lia), sub_zero]
  have hpow := coeff_pow_eq_one_and_zero h0 hz n
  exact coeff_mul_eq_left_of_coeff_zero hpow.1 hpow.2

private lemma coeff_mul_inv_oneSubXPowUnit_pow_of_lt (f : PowerSeries ℤ) {k d : ℕ} (hk : k < d)
    {hd : d ≠ 0} (n : ℕ) :
    PowerSeries.coeff k
        (f * (((PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ n) =
      PowerSeries.coeff k f := by
  have h0 : PowerSeries.constantCoeff
      (((PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 1 :=
    constantCoeff_val_inv_oneSubXPowUnit hd
  have hz : ∀ j : ℕ, 1 ≤ j → j ≤ k →
      PowerSeries.coeff j
        (((PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) = 0 := by
    intro j hj1 hjk
    rw [coeff_val_inv_oneSubXPowUnit hd, ite_eq_right]
    intro hdvd
    exact not_le_of_gt (by lia : j < d) (Nat.le_of_dvd (by lia) hdvd)
  have hpow := coeff_pow_eq_one_and_zero h0 hz n
  exact coeff_mul_eq_left_of_coeff_zero hpow.1 hpow.2

private lemma coeff_mul_inv_oneSubXPowUnit_of_lt (f : PowerSeries ℤ) {k d : ℕ} (hk : k < d)
    {hd : d ≠ 0} :
    PowerSeries.coeff k
        (f * (((PowerSeries.oneSubXPowUnit ℤ d hd)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
      PowerSeries.coeff k f := by
  simpa using coeff_mul_inv_oneSubXPowUnit_pow_of_lt f hk (hd := hd) 1

private lemma coeff_mul_X_pow (f : PowerSeries ℤ) (d k : ℕ) :
    PowerSeries.coeff k (f * PowerSeries.X ^ d) =
      if d ≤ k then PowerSeries.coeff (k - d) f else 0 := by
  rw [PowerSeries.coeff_mul]
  split_ifs with hle
  · rw [Finset.sum_eq_single (k - d, d)]
    · rw [PowerSeries.coeff_X_pow_self, mul_one]
    · intro p hp hpne; rw [Finset.mem_antidiagonal] at hp
      rw [PowerSeries.coeff_X_pow, ite_eq_right (fun h ↦ hpne (by ext <;> lia)), mul_zero]
    · intro hn; exfalso; apply hn; rw [Finset.mem_antidiagonal]; lia
  · refine Finset.sum_eq_zero fun p hp ↦ ?_; rw [Finset.mem_antidiagonal] at hp
    rw [PowerSeries.coeff_X_pow, ite_eq_right (by lia), mul_zero]

private lemma coeff_inv_oneSubXPowUnit_one_sq (k : ℕ) :
    PowerSeries.coeff k
        ((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
          PowerSeries ℤ) ^ 2) =
      (k : ℤ) + 1 := by
  rw [sq, PowerSeries.coeff_mul]
  have hsum : (∑ p ∈ Finset.antidiagonal k,
      PowerSeries.coeff p.1
          (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
            PowerSeries ℤ) *
        PowerSeries.coeff p.2
          (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
            PowerSeries ℤ)) =
      ∑ _ ∈ Finset.antidiagonal k, (1 : ℤ) :=
    Finset.sum_congr rfl fun p _ ↦ by
      rw [coeff_val_inv_oneSubXPowUnit, coeff_val_inv_oneSubXPowUnit]
      simp
  rw [hsum, Finset.sum_const, Finset.Nat.card_antidiagonal, nsmul_eq_mul, mul_one]
  push_cast; ring

private lemma coeff_mul_inv_oneSubXPowUnit {d : ℕ} {hd' : d ≠ 0} (hd : 0 < d) (f : PowerSeries ℤ)
    (k : ℕ) :
    PowerSeries.coeff k
        (f * (((PowerSeries.oneSubXPowUnit ℤ d hd')⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
      ∑ i ∈ Finset.range (k / d + 1), PowerSeries.coeff (k - i * d) f := by
  rw [PowerSeries.coeff_mul]
  have hsum : (∑ p ∈ Finset.antidiagonal k,
      PowerSeries.coeff p.1 f *
        PowerSeries.coeff p.2
          (((PowerSeries.oneSubXPowUnit ℤ d hd')⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
      ∑ p ∈ (Finset.antidiagonal k).filter (fun p ↦ d ∣ p.2), PowerSeries.coeff p.1 f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [coeff_val_inv_oneSubXPowUnit hd']
    split_ifs <;> simp
  rw [hsum]
  refine Finset.sum_bij (fun p _ ↦ p.2 / d) ?_ ?_ ?_ ?_
  · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpa, _⟩
    rw [Finset.mem_antidiagonal] at hpa; rw [Finset.mem_range, Nat.lt_succ_iff]
    exact Nat.div_le_div_right (by lia)
  · intro p₁ hp₁ p₂ hp₂ heq
    rcases Finset.mem_filter.mp hp₁ with ⟨hpa₁, hd₁⟩
    rcases Finset.mem_filter.mp hp₂ with ⟨hpa₂, hd₂⟩
    rw [Finset.mem_antidiagonal] at hpa₁ hpa₂
    have hp2_eq : p₁.2 = p₂.2 := by
      rw [← Nat.div_mul_cancel hd₁, ← Nat.div_mul_cancel hd₂, heq]
    ext <;> lia
  · intro i hi; rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd] at hi
    exact ⟨(k - i * d, i * d), Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr (by lia),
      dvd_mul_left d i⟩, Nat.mul_div_cancel i hd⟩
  · intro p hp; rcases Finset.mem_filter.mp hp with ⟨hpa, hdvd⟩
    rw [Finset.mem_antidiagonal] at hpa; rw [Nat.div_mul_cancel hdvd, show p.1 = k - p.2 by lia]

/-! ### 5. Elimination of `A_{1102}`, `A_{2022}`, and `A_{2012}` -/

private lemma coeff_inv1_sq_mul_inv_le {d n N : ℕ} {hd' : d ≠ 0} (hd : 0 < d) (hn : n ≤ N) :
    PowerSeries.coeff n
        ((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
            PowerSeries ℤ) ^ 2 *
          (((PowerSeries.oneSubXPowUnit ℤ d hd')⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
      ∑ i ∈ Finset.range (N / d + 1),
        if i * d ≤ n then (n : ℤ) - ((i * d : ℕ) : ℤ) + 1 else 0 := by
  rw [coeff_mul_inv_oneSubXPowUnit hd]
  have hsub : Finset.range (n / d + 1) ⊆ Finset.range (N / d + 1) :=
    Finset.range_mono (Nat.succ_le_succ (Nat.div_le_div_right hn))
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd] at hi
    rw [ite_eq_left hi, coeff_inv_oneSubXPowUnit_one_sq, Nat.cast_sub hi]
  · intro i _ hnot; rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le hd] at hnot
    rw [ite_eq_right hnot]

private lemma coeff_1102_reduced {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p2qCore p q 1 1 0 2).coeff (p + q - 1) =
      PowerSeries.coeff (p + q - 1)
        (((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
              PowerSeries ℤ) ^ 2 *
            (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
              (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) *
          ((1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ p) ^ 2)) := by
  have hp2 : 2 ≤ p := hp.two_le; have hq2 : 2 ≤ q := hq.two_le
  have hpq_le : p + q ≤ p * q := by nlinarith
  have hp2q_le : p + q ≤ p ^ 2 * q := by rw [sq]; nlinarith
  rw [← coeff_polyToPowerSeries, polyToPowerSeries_p2qCore_1102 hp hq hpq]
  rw [show (1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ p) ^ 2 *
      (1 - PowerSeries.X ^ (p ^ 2 * q)) ^ 2 *
      (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
        PowerSeries ℤ) ^ 2 *
      (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
      (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 =
    (((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
        PowerSeries ℤ) ^ 2 *
      (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) *
      ((1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ p) ^ 2)) *
      (1 - PowerSeries.X ^ (p ^ 2 * q)) ^ 2 *
      (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 by ac_rfl,
    coeff_mul_inv_oneSubXPowUnit_pow_of_lt _ (by omega : p + q - 1 < p * q),
    coeff_mul_one_sub_X_pow_pow_of_lt _ (by omega : p + q - 1 < p ^ 2 * q)]

private lemma coeff_1102_expand {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (f : PowerSeries ℤ) :
    PowerSeries.coeff (p + q - 1)
        (f * ((1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ p) ^ 2)) =
      PowerSeries.coeff (p + q - 1) f - 2 * PowerSeries.coeff (q - 1) f +
        (if p < q then PowerSeries.coeff (q - p - 1) f else 0) -
        PowerSeries.coeff (p - 1) f := by
  have hp2 : 2 ≤ p := hp.two_le; have hq2 : 2 ≤ q := hq.two_le
  rw [show f * ((1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ p) ^ 2) =
      f - 2 • (f * PowerSeries.X ^ p) + f * PowerSeries.X ^ (2 * p) - f * PowerSeries.X ^ q +
        2 • (f * PowerSeries.X ^ (p + q)) - f * PowerSeries.X ^ (2 * p + q) by
    rw [two_smul, two_smul, show 2 * p = p + p by ring, pow_add, pow_add, pow_add]; ring]
  rw [map_sub, map_add, map_sub, map_add, map_sub, map_nsmul, map_nsmul,
    coeff_mul_X_pow, coeff_mul_X_pow, coeff_mul_X_pow, coeff_mul_X_pow, coeff_mul_X_pow]
  by_cases hlt : p < q
  · rw [ite_eq_left (by lia : p ≤ p + q - 1), ite_eq_left (by lia : 2 * p ≤ p + q - 1),
      ite_eq_left (by lia : q ≤ p + q - 1), ite_eq_right (by lia : ¬ p + q ≤ p + q - 1),
      ite_eq_right (by lia : ¬ 2 * p + q ≤ p + q - 1), ite_eq_left hlt,
      show p + q - 1 - p = q - 1 by lia, show p + q - 1 - 2 * p = q - p - 1 by lia,
      show p + q - 1 - q = p - 1 by lia]
    simp only [smul_zero, add_zero, sub_zero, nsmul_eq_mul]; ring
  · rw [ite_eq_left (by lia : p ≤ p + q - 1), ite_eq_right (by lia : ¬ 2 * p ≤ p + q - 1),
      ite_eq_left (by lia : q ≤ p + q - 1), ite_eq_right (by lia : ¬ p + q ≤ p + q - 1),
      ite_eq_right (by lia : ¬ 2 * p + q ≤ p + q - 1), ite_eq_right hlt,
      show p + q - 1 - p = q - 1 by lia, show p + q - 1 - q = p - 1 by lia]
    simp only [smul_zero, add_zero, sub_zero, nsmul_eq_mul]; ring

/-- The coefficient `[X^(p+q-1)]` of `A_{1102} = p2qCore p q 1 1 0 2` is strictly negative for all
distinct primes `p ≠ q`. -/
theorem coeff_p2qCore_1102_neg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p2qCore p q 1 1 0 2).coeff (p + q - 1) < 0 := by
  rw [coeff_1102_reduced hp hq hpq, coeff_1102_expand hp hq]
  have hp2 : 2 ≤ p := hp.two_le; have hq2 : 2 ≤ q := hq.two_le
  have hp_sq : p ^ 2 = p * p := sq p
  set N := p + q - 1
  have hp_le_p2 : p ≤ p ^ 2 := by rw [hp_sq]; nlinarith
  have hp_geom : PowerSeries.coeff (p - 1)
      ((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) = (p : ℤ) := by
    rw [coeff_mul_inv_oneSubXPowUnit_of_lt _ (by omega : p - 1 < p ^ 2),
      coeff_inv_oneSubXPowUnit_one_sq]
    omega
  rw [hp_geom]
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · rw [ite_eq_left hlt, coeff_inv1_sq_mul_inv_le (pow_pos hp.pos 2) (le_refl N),
      coeff_inv1_sq_mul_inv_le (pow_pos hp.pos 2) (by lia : q - 1 ≤ N),
      coeff_inv1_sq_mul_inv_le (pow_pos hp.pos 2) (by lia : q - p - 1 ≤ N)]
    let term : ℕ → ℤ := fun i ↦
      (if i * p ^ 2 ≤ N then (N : ℤ) - ((i * p ^ 2 : ℕ) : ℤ) + 1 else 0) -
      2 * (if i * p ^ 2 ≤ q - 1 then ((q - 1 : ℕ) : ℤ) - ((i * p ^ 2 : ℕ) : ℤ) + 1 else 0) +
      (if i * p ^ 2 ≤ q - p - 1 then ((q - p - 1 : ℕ) : ℤ) - ((i * p ^ 2 : ℕ) : ℤ) + 1 else 0)
    have hsum_eq :
        (∑ i ∈ Finset.range (N / p ^ 2 + 1),
            if i * p ^ 2 ≤ N then (N : ℤ) - ((i * p ^ 2 : ℕ) : ℤ) + 1 else 0) -
          2 * (∑ i ∈ Finset.range (N / p ^ 2 + 1),
            if i * p ^ 2 ≤ q - 1 then ((q - 1 : ℕ) : ℤ) - ((i * p ^ 2 : ℕ) : ℤ) + 1 else 0) +
          (∑ i ∈ Finset.range (N / p ^ 2 + 1),
            if i * p ^ 2 ≤ q - p - 1 then
              ((q - p - 1 : ℕ) : ℤ) - ((i * p ^ 2 : ℕ) : ℤ) + 1 else 0) =
          ∑ i ∈ Finset.range (N / p ^ 2 + 1), term i := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    rw [hsum_eq, ← Finset.add_sum_erase _ term (Finset.mem_range.mpr (Nat.succ_pos _))]
    have h1N : (N : ℤ) = (p : ℤ) + (q : ℤ) - 1 := by simp [N]; omega
    have h1q : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    have h1qp : ((q - p - 1 : ℕ) : ℤ) = (q : ℤ) - (p : ℤ) - 1 := by omega
    have hterm_le : ∀ i, i * p ^ 2 ≤ q - p - 1 → term i = 0 := fun i hi ↦ by
      simp only [term, ite_eq_left (by omega : i * p ^ 2 ≤ N),
        ite_eq_left (by omega : i * p ^ 2 ≤ q - 1), ite_eq_left hi, h1N, h1q, h1qp]; ring
    have hterm_gt : ∀ i, N < i * p ^ 2 → term i = 0 := fun i hi ↦ by
      simp [term, ite_eq_right (not_le_of_gt hi), ite_eq_right (by omega : ¬ i * p ^ 2 ≤ q - 1),
        ite_eq_right (by omega : ¬ i * p ^ 2 ≤ q - p - 1)]
    rw [hterm_le 0 (by lia), zero_add]
    have h2p_le_p2 : 2 * p ≤ p ^ 2 := by rw [hp_sq]; nlinarith
    by_cases hhit : ∃ i ∈ (Finset.range (N / p ^ 2 + 1)).erase 0,
        q - p - 1 < i * p ^ 2 ∧ i * p ^ 2 ≤ N
    · rcases hhit with ⟨i₀, hi₀_mem, hi₀_lo, hi₀_hi⟩
      have hi₀_ne : i₀ ≠ 0 := (Finset.mem_erase.mp hi₀_mem).1
      rw [Finset.sum_eq_single i₀]
      · by_cases hmid : i₀ * p ^ 2 ≤ q - 1
        · have hterm : term i₀ = ((i₀ * p ^ 2 : ℕ) : ℤ) + (p : ℤ) - (q : ℤ) := by
            simp only [term, ite_eq_left hi₀_hi, ite_eq_left hmid,
              ite_eq_right (not_le_of_gt hi₀_lo), h1N, h1q]; ring
          rw [hterm]; omega
        · have hterm : term i₀ = (p : ℤ) + (q : ℤ) - ((i₀ * p ^ 2 : ℕ) : ℤ) := by
            simp only [term, ite_eq_left hi₀_hi, ite_eq_right hmid,
              ite_eq_right (not_le_of_gt hi₀_lo), h1N]; ring
          have hq_ne : q ≠ i₀ * p ^ 2 := fun heq ↦ by
            rcases hq.eq_one_or_self_of_dvd p ⟨i₀ * p, by rw [heq, hp_sq]; ring⟩ with h1 | hs
            · exact hp.ne_one h1
            · exact hpq hs
          rw [hterm]; omega
      · intro i _ hne
        rcases lt_or_gt_of_ne hne with hil | hig
        · have hstep : i * p ^ 2 + p ^ 2 ≤ i₀ * p ^ 2 := by
            calc i * p ^ 2 + p ^ 2 = (i + 1) * p ^ 2 := by ring
              _ ≤ i₀ * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) hil
          exact hterm_le i (by omega)
        · have hstep : i₀ * p ^ 2 + p ^ 2 ≤ i * p ^ 2 := by
            calc i₀ * p ^ 2 + p ^ 2 = (i₀ + 1) * p ^ 2 := by ring
              _ ≤ i * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) hig
          exact hterm_gt i (by omega)
      · intro hnot; exact absurd hi₀_mem hnot
    · have hsum_zero : ∑ i ∈ (Finset.range (N / p ^ 2 + 1)).erase 0, term i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          by_cases hle : i * p ^ 2 ≤ q - p - 1
          · exact hterm_le i hle
          · exact hterm_gt i (by by_contra hn; exact hhit ⟨i, hi, by omega, by omega⟩)
      rw [hsum_zero]; omega
  · rw [ite_eq_right (not_lt_of_gt hgt), add_zero]
    have hp3 : 3 ≤ p := by omega
    have h2p_le_p2 : 2 * p ≤ p ^ 2 := by rw [hp_sq]; nlinarith
    rw [coeff_mul_inv_oneSubXPowUnit_of_lt _ (by simp only [N]; omega : N < p ^ 2),
      coeff_mul_inv_oneSubXPowUnit_of_lt _ (by omega : q - 1 < p ^ 2),
      coeff_inv_oneSubXPowUnit_one_sq, coeff_inv_oneSubXPowUnit_one_sq]
    omega

/-- The candidate polynomial `p2qPoly p q 1 1 0 2` has a negative coefficient for all distinct
primes `p ≠ q`. -/
theorem not_isNonnegPoly_p2qPoly_1102 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ IsNonnegPoly (p2qPoly p q 1 1 0 2) :=
  not_isNonnegPoly_p2qPoly_of_core_coeff_neg (coeff_p2qCore_1102_neg hp hq hpq)

private lemma coeff_mul_one_sub_X_pow_sq_of_lt {k p : ℕ} (hk : k < 2 * p) (f : PowerSeries ℤ) :
    PowerSeries.coeff k (f * (1 - PowerSeries.X ^ p) ^ 2) =
      PowerSeries.coeff k f - 2 * (if p ≤ k then PowerSeries.coeff (k - p) f else 0) := by
  rw [show f * (1 - PowerSeries.X ^ p) ^ 2 =
      f - 2 • (f * PowerSeries.X ^ p) + f * PowerSeries.X ^ (2 * p) by
    rw [two_smul, show 2 * p = p + p by ring, pow_add]; ring]
  rw [map_add, map_sub, map_nsmul, coeff_mul_X_pow, coeff_mul_X_pow,
    ite_eq_right (not_le_of_gt hk), add_zero]
  simp

private lemma coeff_inv1_mul_inv {q : ℕ} {hq' : q ≠ 0} (hq : 0 < q) (k : ℕ) :
    PowerSeries.coeff k
        ((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          (((PowerSeries.oneSubXPowUnit ℤ q hq')⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
      ((k / q : ℕ) : ℤ) + 1 := by
  rw [coeff_mul_inv_oneSubXPowUnit hq]
  simp only [coeff_val_inv_oneSubXPowUnit one_ne_zero, one_dvd, ↓reduceIte, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

/-- When `p < q`, `[X^p] A_{2022} = -1`. -/
theorem coeff_p2qCore_2022_of_lt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hlt : p < q) :
    (p2qCore p q 2 0 2 2).coeff p = -1 := by
  have hp2 : 2 ≤ p := hp.two_le; have hq2 : 2 ≤ q := hq.two_le
  have hlt_p2 : p < p ^ 2 := by rw [sq]; nlinarith
  have hlt_p2q : p < p ^ 2 * q := by rw [sq]; nlinarith
  rw [← coeff_polyToPowerSeries, polyToPowerSeries_p2qCore_2022 hp hq hlt.ne]
  rw [show (1 - PowerSeries.X ^ p) ^ 2 * (1 - PowerSeries.X ^ (p ^ 2 * q)) ^ 2 *
      (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
      (((PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
      (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 =
    (((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
      (1 - PowerSeries.X ^ p) ^ 2) *
      (1 - PowerSeries.X ^ (p ^ 2 * q)) ^ 2 *
      (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2) *
      (((PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) by
      ac_rfl,
    coeff_mul_inv_oneSubXPowUnit_of_lt _ hlt, coeff_mul_inv_oneSubXPowUnit_pow_of_lt _ hlt_p2 2,
    coeff_mul_one_sub_X_pow_pow_of_lt _ hlt_p2q 2,
    coeff_mul_one_sub_X_pow_sq_of_lt (by lia : p < 2 * p), ite_eq_left (le_refl p), Nat.sub_self,
    coeff_val_inv_oneSubXPowUnit one_ne_zero, coeff_val_inv_oneSubXPowUnit one_ne_zero,
    ite_eq_left (one_dvd p), ite_eq_left (one_dvd 0)]
  ring

/-- When `q < p`, `[X^(p + (p / q) * q)] A_{2022} = -1`. -/
theorem coeff_p2qCore_2022_of_gt {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hgt : q < p) :
    (p2qCore p q 2 0 2 2).coeff (p + (p / q) * q) = -1 := by
  have hq_ndvd : ¬ q ∣ p := fun hdvd ↦ by
    rcases hp.eq_one_or_self_of_dvd q hdvd with h1 | hself
    · exact hq.ne_one h1
    · exact hgt.ne hself
  have hmul_lt : (p / q) * q < p := by
    have hmod := Nat.div_add_mod p q
    have hpos : 0 < p % q := Nat.pos_of_ne_zero fun hz ↦ hq_ndvd (Nat.dvd_of_mod_eq_zero hz)
    nlinarith
  set m := p + (p / q) * q
  have hm_lt_2p : m < 2 * p := by simp [m]; omega
  have hq2 : 2 ≤ q := hq.two_le; have hp3 : 3 ≤ p := by omega
  have h2p_lt_p2 : 2 * p < p ^ 2 := by rw [sq]; nlinarith
  have hp2_le_p2q : p ^ 2 ≤ p ^ 2 * q := by rw [sq]; nlinarith
  rw [← coeff_polyToPowerSeries, polyToPowerSeries_p2qCore_2022 hp hq hgt.ne']
  rw [show (1 - PowerSeries.X ^ p) ^ 2 * (1 - PowerSeries.X ^ (p ^ 2 * q)) ^ 2 *
      (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
      (((PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
      (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 =
    (((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
      (((PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
      (1 - PowerSeries.X ^ p) ^ 2) * (1 - PowerSeries.X ^ (p ^ 2 * q)) ^ 2) *
      (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 by ac_rfl,
    coeff_mul_inv_oneSubXPowUnit_pow_of_lt _ (by omega : m < p ^ 2) 2,
    coeff_mul_one_sub_X_pow_pow_of_lt _ (by omega : m < p ^ 2 * q) 2,
    coeff_mul_one_sub_X_pow_sq_of_lt hm_lt_2p,
    ite_eq_left (by simp [m]), show m - p = (p / q) * q by simp [m],
    coeff_inv1_mul_inv hq.pos, coeff_inv1_mul_inv hq.pos,
    show m / q = p / q + p / q by simpa [m] using Nat.add_mul_div_right p (p / q) hq.pos,
    Nat.mul_div_cancel _ hq.pos]
  push_cast; ring

/-- The polynomial `A_{2022} = p2qCore p q 2 0 2 2` has coefficient `-1` (hence `< 0`) at degree `p`
when `p < q` and at degree `p + (p / q) * q` when `q < p`. -/
theorem coeff_p2qCore_2022_neg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p2qCore p q 2 0 2 2).coeff (if p < q then p else p + (p / q) * q) < 0 := by
  rcases lt_or_gt_of_ne hpq with hlt | hgt
  · rw [ite_eq_left hlt, coeff_p2qCore_2022_of_lt hp hq hlt]; omega
  · rw [ite_eq_right (not_lt_of_gt hgt), coeff_p2qCore_2022_of_gt hp hq hgt]; omega

/-- The candidate polynomial `p2qPoly p q 2 0 2 2` has a negative coefficient for all distinct
primes `p ≠ q`. -/
theorem not_isNonnegPoly_p2qPoly_2022 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ IsNonnegPoly (p2qPoly p q 2 0 2 2) :=
  not_isNonnegPoly_p2qPoly_of_core_coeff_neg (coeff_p2qCore_2022_neg hp hq hpq)

private lemma mul_one_sub_X_pow_cube (f : PowerSeries ℤ) (p : ℕ) :
    f * (1 - PowerSeries.X ^ p) ^ 3 =
      f - 3 • (f * PowerSeries.X ^ p) + 3 • (f * PowerSeries.X ^ (2 * p)) -
        f * PowerSeries.X ^ (3 * p) := by
  rw [nsmul_eq_mul, nsmul_eq_mul, show 2 * p = p + p by ring, show 3 * p = p + p + p by ring,
    pow_add, pow_add]
  push_cast
  ring

/-- Exact coefficient `[X^(2*p-1)] A_{2012} = -p` for all distinct primes `p ≠ q`. -/
theorem coeff_p2qCore_2012 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p2qCore p q 2 0 1 2).coeff (2 * p - 1) = -(p : ℤ) := by
  have hp2 : 2 ≤ p := hp.two_le; have hq2 : 2 ≤ q := hq.two_le
  have h2p_le_p2 : 2 * p ≤ p ^ 2 := by rw [sq]; nlinarith
  have h2p_le_pq : 2 * p ≤ p * q := by nlinarith
  have h2p_le_p2q : 2 * p ≤ p ^ 2 * q := by rw [sq]; nlinarith
  rw [← coeff_polyToPowerSeries, polyToPowerSeries_p2qCore_2012 hp hq hpq]
  rw [show (1 - PowerSeries.X ^ p) ^ 3 * (1 - PowerSeries.X ^ (p ^ 2 * q)) ^ 2 *
      (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
        PowerSeries ℤ) ^ 2 *
      (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 *
      (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
    (((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
        PowerSeries ℤ) ^ 2 * (1 - PowerSeries.X ^ p) ^ 3) *
      (1 - PowerSeries.X ^ (p ^ 2 * q)) ^ 2 *
      (((PowerSeries.oneSubXPowUnit ℤ (p ^ 2) (pow_ne_zero 2 hp.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2) *
      (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) by ac_rfl,
    coeff_mul_inv_oneSubXPowUnit_of_lt _ (by omega : 2 * p - 1 < p * q),
    coeff_mul_inv_oneSubXPowUnit_pow_of_lt _ (by omega : 2 * p - 1 < p ^ 2) 2,
    coeff_mul_one_sub_X_pow_pow_of_lt _ (by omega : 2 * p - 1 < p ^ 2 * q) 2,
    mul_one_sub_X_pow_cube, map_sub, map_add, map_sub, map_nsmul, map_nsmul,
    coeff_mul_X_pow, coeff_mul_X_pow, coeff_mul_X_pow,
    ite_eq_left (by lia : p ≤ 2 * p - 1), ite_eq_right (by lia : ¬ 2 * p ≤ 2 * p - 1),
    ite_eq_right (by lia : ¬ 3 * p ≤ 2 * p - 1),
    show 2 * p - 1 - p = p - 1 by lia,
    coeff_inv_oneSubXPowUnit_one_sq, coeff_inv_oneSubXPowUnit_one_sq]
  simp only [smul_zero, add_zero, sub_zero, nsmul_eq_mul]
  omega

/-- The coefficient `[X^(2*p-1)]` of `A_{2012} = p2qCore p q 2 0 1 2` is strictly negative for all
distinct primes `p ≠ q`. -/
theorem coeff_p2qCore_2012_neg {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    (p2qCore p q 2 0 1 2).coeff (2 * p - 1) < 0 := by
  rw [coeff_p2qCore_2012 hp hq hpq]; have := hp.two_le; omega

/-- The candidate polynomial `p2qPoly p q 2 0 1 2` has a negative coefficient for all distinct
primes `p ≠ q`. -/
theorem not_isNonnegPoly_p2qPoly_2012 {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    ¬ IsNonnegPoly (p2qPoly p q 2 0 1 2) :=
  not_isNonnegPoly_p2qPoly_of_core_coeff_neg (coeff_p2qCore_2012_neg hp hq hpq)

end Papers.arxiv_2408_10331
