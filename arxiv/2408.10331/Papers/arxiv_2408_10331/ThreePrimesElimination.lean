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

import Mathlib.Algebra.Ring.GeomSum

/-!
# Three-Prime Exponent Elimination and Negative-Coefficient Lemmas

This module formalizes the `1 - X` exponent criterion and negative-coefficient elimination lemmas
for two-dice relabeling of `p q r`-sided dice (`p, q, r` pairwise distinct primes) in Lean with
standard axioms, following Yikai Chao, Josh Gabel, Carlye Larson, and George David Nasr,
*Revisiting Dice Relabeling using Cyclotomic Polynomials* (`arXiv:2408.10331v2`).

## Main declarations

* `pqrCore`, `pqrPoly`, `eval_one_pqrPoly`: core cyclotomic product and candidate polynomial.
* `pqrDivisorSet`, `pqrUnitExp`, `polyToPowerSeries_pqrCore_eq_prod`,
  `pqrOneSubXExponent_pos_iff`, `coeff_one_pqrCore_neg_of_lt`, `not_isNonnegPoly_pqrPoly_of_lt`:
  `(1 - X^d)`-unit representation and the `1 - X` elimination criterion.
* `polyToPowerSeries_pqrCore_0222`, `polyToPowerSeries_pqrCore_0122`,
  `polyToPowerSeries_pqrCore_2001`, `polyToPowerSeries_pqrCore_1112`: series identities.
* `exists_coeff_pqrCore_0222_neg`, `coeff_pqrCore_0122_neg`, `coeff_pqrCore_2001_neg`,
  `exists_coeff_pqrCore_1112_neg`, `not_isNonnegPoly_pqrPoly_*`: elimination of `(0, 2, 2, 2)`,
  `(0, 1, 2, 2)`, `(2, 0, 0, 1)`, and `(1, 1, 1, 2)`.

## Source correspondence

* Section 5, Corollary 5.1: `pqrCore`, `pqrPoly`,
  `eval_one_pqrPoly`, `pqrDivisorSet`, `pqrUnitExp`, `polyToPowerSeries_pqrCore_eq_prod`,
  `pqrOneSubXExponent_pos_iff`, `coeff_one_pqrCore_neg_of_lt`, `not_isNonnegPoly_pqrPoly_of_lt`.
* Appendix A.2: `polyToPowerSeries_pqrCore_*`.
* Lemmas 5.3–5.6: `exists_coeff_pqrCore_0222_neg`,
  `coeff_pqrCore_0122_neg`, `coeff_pqrCore_2001_neg`, `exists_coeff_pqrCore_1112_neg`,
  `not_isNonnegPoly_pqrPoly_*`.

## Formalization notes

The four lemma statements are true; the proofs in `arXiv:2408.10331v2` have minor typos/gaps:
* Lemma 5.3 omits `^2` on `∑ x^{ipq}` (present in Appendix A.2); Lemma 5.4 prints `(1 - x^p)` for
  `(1 - x^q)` in its Case 1 expansion.
* Lemma 5.5's Case 1 bound fails at `(2, 3, 5)` (`[x^{10}] A_{2001} = -4 > -9`), and Case 2 omits
  cross terms `x^{ipr + jqr}` (`i, j ≥ 1`, e.g. at `(3, 5, 2)`); `[x^{pq+r-1}] A_{2001} < 0`
  holds uniformly.
* Lemma 5.6's Case 2 omits `i ≥ 1` terms (`x^{p+r}`, `x^{q+r}`, `x^{p+q}`), so minimal equal
  floor can give `0` (e.g. `(2, 3, 7)`); `∃ j < p + q, [x^{r+j}] A_{1112} < 0` holds directly.
-/

public section

namespace Papers.arxiv_2408_10331

/-! ### 1. Core Polynomials and Evaluations for the Three-Prime Case -/

/-- The cyclotomic product
`Φ_p Φ_q Φ_r Φ_{pq}^{c_pq} Φ_{pr}^{c_pr} Φ_{qr}^{c_qr} Φ_{pqr}^{c_pqr}` in `ℤ[X]`. -/
noncomputable def pqrCore (p q r c_pq c_pr c_qr c_pqr : ℕ) : Polynomial ℤ :=
  Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic r ℤ *
    Polynomial.cyclotomic (p * q) ℤ ^ c_pq * Polynomial.cyclotomic (p * r) ℤ ^ c_pr *
    Polynomial.cyclotomic (q * r) ℤ ^ c_qr * Polynomial.cyclotomic (p * q * r) ℤ ^ c_pqr

theorem pqrCore_def (p q r c_pq c_pr c_qr c_pqr : ℕ) :
    pqrCore p q r c_pq c_pr c_qr c_pqr =
      Polynomial.cyclotomic p ℤ * Polynomial.cyclotomic q ℤ * Polynomial.cyclotomic r ℤ *
        Polynomial.cyclotomic (p * q) ℤ ^ c_pq * Polynomial.cyclotomic (p * r) ℤ ^ c_pr *
        Polynomial.cyclotomic (q * r) ℤ ^ c_qr *
        Polynomial.cyclotomic (p * q * r) ℤ ^ c_pqr := by rfl

/-- The candidate die generating polynomial `X * pqrCore p q r c_pq c_pr c_qr c_pqr` in `ℤ[X]`. -/
noncomputable def pqrPoly (p q r c_pq c_pr c_qr c_pqr : ℕ) : Polynomial ℤ :=
  Polynomial.X * pqrCore p q r c_pq c_pr c_qr c_pqr

theorem pqrPoly_def (p q r c_pq c_pr c_qr c_pqr : ℕ) :
    pqrPoly p q r c_pq c_pr c_qr c_pqr =
      Polynomial.X * pqrCore p q r c_pq c_pr c_qr c_pqr := by rfl

/-- Evaluating `pqrCore` at `1` gives `p * q * r` for pairwise distinct primes `p, q, r`. -/
theorem eval_one_pqrCore {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (c_pq c_pr c_qr c_pqr : ℕ) :
    (pqrCore p q r c_pq c_pr c_qr c_pqr).eval 1 = (p : ℤ) * q * r := by
  rw [pqrCore_def]; simp only [Polynomial.eval_mul, Polynomial.eval_pow,
    eval_one_cyclotomic_prime_int hp, eval_one_cyclotomic_prime_int hq,
    eval_one_cyclotomic_prime_int hr, eval_one_cyclotomic_mul_primes hp hq hpq,
    eval_one_cyclotomic_mul_primes hp hr hpr, eval_one_cyclotomic_mul_primes hq hr hqr,
    eval_one_cyclotomic_mul_three_primes hp hq hr hpq, one_pow, mul_one]

/-- Evaluating `pqrPoly` at `1` gives `p * q * r` for pairwise distinct primes `p, q, r`. -/
theorem eval_one_pqrPoly {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (c_pq c_pr c_qr c_pqr : ℕ) :
    (pqrPoly p q r c_pq c_pr c_qr c_pqr).eval 1 = (p : ℤ) * q * r := by
  rw [pqrPoly_def, Polynomial.eval_mul, Polynomial.eval_X, one_mul,
    eval_one_pqrCore hp hq hr hpq hpr hqr]

/-- `pqrPoly` has nonnegative coefficients iff `pqrCore` does. -/
theorem isNonnegPoly_pqrPoly_iff (p q r c_pq c_pr c_qr c_pqr : ℕ) :
    IsNonnegPoly (pqrPoly p q r c_pq c_pr c_qr c_pqr) ↔
      IsNonnegPoly (pqrCore p q r c_pq c_pr c_qr c_pqr) := by
  rw [pqrPoly_def]
  exact ⟨fun h ↦ isDiePoly_X_mul_iff.mp (isDiePoly_iff.mpr ⟨h, by simp⟩),
    fun h ↦ (isDiePoly_iff.mp (isDiePoly_X_mul_iff.mpr h)).1⟩

private theorem not_isNonnegPoly_pqrPoly_of_coeff_neg {p q r c_pq c_pr c_qr c_pqr j : ℕ}
    (hneg : (pqrCore p q r c_pq c_pr c_qr c_pqr).coeff j < 0) :
    ¬ IsNonnegPoly (pqrPoly p q r c_pq c_pr c_qr c_pqr) := by
  rw [isNonnegPoly_pqrPoly_iff, isNonnegPoly_iff]; exact fun h ↦ absurd (h j) (not_le_of_gt hneg)

/-- Swapping `p` and `q` swaps `c_pr` and `c_qr` in `pqrCore`. -/
theorem pqrCore_swap_pq (p q r c_pq c_pr c_qr c_pqr : ℕ) :
    pqrCore q p r c_pq c_qr c_pr c_pqr = pqrCore p q r c_pq c_pr c_qr c_pqr := by
  rw [pqrCore_def, pqrCore_def, mul_comm q p]; ring

/-- Swapping `q` and `r` swaps `c_pq` and `c_pr` in `pqrCore`. -/
theorem pqrCore_swap_qr (p q r c_pq c_pr c_qr c_pqr : ℕ) :
    pqrCore p r q c_pr c_pq c_qr c_pqr = pqrCore p q r c_pq c_pr c_qr c_pqr := by
  rw [pqrCore_def, pqrCore_def, mul_comm r q, show p * r * q = p * q * r by ring]; ring

/-! ### 2. The `(1 - X^d)`-Unit Product and `1 - X` Elimination Criterion -/

/-- The eight divisors `{1, p, q, r, p*q, p*r, q*r, p*q*r}` of `p * q * r`. -/
def pqrDivisorSet (p q r : ℕ) : Finset ℕ := {1, p, q, r, p * q, p * r, q * r, p * q * r}

theorem pqrDivisorSet_def (p q r : ℕ) :
    pqrDivisorSet p q r = {1, p, q, r, p * q, p * r, q * r, p * q * r} := by rfl

theorem one_mem_pqrDivisorSet (p q r : ℕ) : 1 ∈ pqrDivisorSet p q r := by
  rw [pqrDivisorSet_def]; simp

theorem zero_notMem_pqrDivisorSet {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    0 ∉ pqrDivisorSet p q r := by
  rw [pqrDivisorSet_def]; simp [hp.ne_zero, hq.ne_zero, hr.ne_zero, eq_comm]

/-- Every element of `pqrDivisorSet p q r` is nonzero for primes `p, q, r`. -/
theorem ne_zero_of_mem_pqrDivisorSet {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime) :
    ∀ d ∈ pqrDivisorSet p q r, d ≠ 0 :=
  fun _ hd h0 ↦ zero_notMem_pqrDivisorSet hp hq hr (h0 ▸ hd)

/-- Net exponent of `(1 - X^d)` in `pqrCore p q r c_pq c_pr c_qr c_pqr`. -/
def pqrUnitExp (p q r c_pq c_pr c_qr c_pqr d : ℕ) : ℤ :=
  if d = 1 then (c_pq + c_pr + c_qr : ℤ) - c_pqr - 3
  else if d = p then 1 - (c_pq : ℤ) - c_pr + c_pqr
  else if d = q then 1 - (c_pq : ℤ) - c_qr + c_pqr
  else if d = r then 1 - (c_pr : ℤ) - c_qr + c_pqr
  else if d = p * q then (c_pq : ℤ) - c_pqr else if d = p * r then (c_pr : ℤ) - c_pqr
  else if d = q * r then (c_qr : ℤ) - c_pqr else if d = p * q * r then (c_pqr : ℤ) else 0

theorem pqrUnitExp_def (p q r c_pq c_pr c_qr c_pqr d : ℕ) :
    pqrUnitExp p q r c_pq c_pr c_qr c_pqr d =
      if d = 1 then (c_pq + c_pr + c_qr : ℤ) - c_pqr - 3
      else if d = p then 1 - (c_pq : ℤ) - c_pr + c_pqr
      else if d = q then 1 - (c_pq : ℤ) - c_qr + c_pqr
      else if d = r then 1 - (c_pr : ℤ) - c_qr + c_pqr
      else if d = p * q then (c_pq : ℤ) - c_pqr else if d = p * r then (c_pr : ℤ) - c_pqr
      else if d = q * r then (c_qr : ℤ) - c_pqr else if d = p * q * r then (c_pqr : ℤ) else 0 :=
  by rfl

/-- Value of `pqrUnitExp` at `d = 1`. -/
theorem pqrUnitExp_one (p q r c_pq c_pr c_qr c_pqr : ℕ) :
    pqrUnitExp p q r c_pq c_pr c_qr c_pqr 1 = (c_pq + c_pr + c_qr : ℤ) - c_pqr - 3 := by
  rw [pqrUnitExp_def]; simp

private lemma dvd_prime_eq {a b : ℕ} (ha : a.Prime) (hb : b.Prime) (hd : a ∣ b) : a = b :=
  (hb.eq_one_or_self_of_dvd a hd).resolve_left ha.ne_one

private lemma prime_mul_ne_prime {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime) :
    a * b ≠ c := fun h ↦ by
  have ha2 := ha.two_le; have hb2 := hb.two_le
  rcases hc.eq_one_or_self_of_dvd a (h ▸ dvd_mul_right a b) with h1 | rfl <;> nlinarith

private lemma prime_not_dvd_mul {a b c : ℕ} (ha : a.Prime) (hb : b.Prime) (hc : c.Prime)
    (hac : a ≠ c) (hbc : b ≠ c) : ¬ c ∣ a * b := fun h ↦
  (hc.dvd_mul.mp h).elim (fun d ↦ hac (dvd_prime_eq hc ha d).symm)
    (fun d ↦ hbc (dvd_prime_eq hc hb d).symm)

private lemma commGroup_pqr_eq {G : Type*} [CommGroup G] (u1 up uq ur upq upr uqr upqr : G)
    (c_pq c_pr c_qr c_pqr : ℕ) :
    (up * u1⁻¹) * (uq * u1⁻¹) * (ur * u1⁻¹) * (u1 * upq * up⁻¹ * uq⁻¹) ^ c_pq *
        (u1 * upr * up⁻¹ * ur⁻¹) ^ c_pr * (u1 * uqr * uq⁻¹ * ur⁻¹) ^ c_qr *
        (up * uq * ur * upqr * u1⁻¹ * upq⁻¹ * upr⁻¹ * uqr⁻¹) ^ c_pqr =
      u1 ^ ((c_pq + c_pr + c_qr : ℤ) - c_pqr - 3) * up ^ (1 - (c_pq : ℤ) - c_pr + c_pqr) *
        uq ^ (1 - (c_pq : ℤ) - c_qr + c_pqr) * ur ^ (1 - (c_pr : ℤ) - c_qr + c_pqr) *
        upq ^ ((c_pq : ℤ) - c_pqr) * upr ^ ((c_pr : ℤ) - c_pqr) *
        uqr ^ ((c_qr : ℤ) - c_pqr) * upqr ^ (c_pqr : ℤ) := by
  simp only [sub_eq_add_neg, zpow_add, zpow_neg, zpow_one, zpow_natCast, mul_pow, inv_pow,
    show (3 : ℤ) = 1 + 1 + 1 by rfl, mul_inv_rev]; ac_rfl

private lemma pqrCore_unit_eq {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (c_pq c_pr c_qr c_pqr : ℕ) :
    polyToPowerSeries (pqrCore p q r c_pq c_pr c_qr c_pqr) =
      (PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero ^ ((c_pq + c_pr + c_qr : ℤ) - c_pqr - 3) *
        PowerSeries.oneSubXPowUnit ℤ p hp.ne_zero ^ (1 - (c_pq : ℤ) - c_pr + c_pqr) *
        PowerSeries.oneSubXPowUnit ℤ q hq.ne_zero ^ (1 - (c_pq : ℤ) - c_qr + c_pqr) *
        PowerSeries.oneSubXPowUnit ℤ r hr.ne_zero ^ (1 - (c_pr : ℤ) - c_qr + c_pqr) *
        PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero) ^
          ((c_pq : ℤ) - c_pqr) *
        PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero) ^
          ((c_pr : ℤ) - c_pqr) *
        PowerSeries.oneSubXPowUnit ℤ (q * r) (mul_ne_zero hq.ne_zero hr.ne_zero) ^
          ((c_qr : ℤ) - c_pqr) *
        PowerSeries.oneSubXPowUnit ℤ (p * q * r)
          (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero) ^ (c_pqr : ℤ)).val := by
  rw [pqrCore_def]; simp only [map_mul, map_pow, polyToPowerSeries_cyclotomic_prime hp,
    polyToPowerSeries_cyclotomic_prime hq, polyToPowerSeries_cyclotomic_prime hr,
    polyToPowerSeries_cyclotomic_mul_primes hp hq hpq,
    polyToPowerSeries_cyclotomic_mul_primes hp hr hpr,
    polyToPowerSeries_cyclotomic_mul_primes hq hr hqr,
    polyToPowerSeries_cyclotomic_mul_three_primes hp hq hr hpq hpr hqr,
    ← Units.val_pow_eq_pow_val, ← Units.val_mul]
  exact congrArg Units.val (commGroup_pqr_eq _ _ _ _ _ _ _ _ c_pq c_pr c_qr c_pqr)

private lemma ne_of_mul_right_gt {a b : ℕ} (ha : 0 < a) (hb : 1 < b) : a ≠ a * b :=
  fun h ↦ by nlinarith

private lemma ne_of_mul_left_gt {a b : ℕ} (ha : 1 < a) (hb : 0 < b) : b ≠ a * b :=
  fun h ↦ by nlinarith

/-- Expresses `polyToPowerSeries (pqrCore p q r c_pq c_pr c_qr c_pqr)` as a product of
`PowerSeries.oneSubXPowUnit ℤ d _ ^ pqrUnitExp ... d` over `(pqrDivisorSet p q r).attach`. -/
theorem polyToPowerSeries_pqrCore_eq_prod {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (c_pq c_pr c_qr c_pqr : ℕ) :
    polyToPowerSeries (pqrCore p q r c_pq c_pr c_qr c_pqr) =
      (∏ d ∈ (pqrDivisorSet p q r).attach,
        PowerSeries.oneSubXPowUnit ℤ d.1 (ne_zero_of_mem_pqrDivisorSet hp hq hr d.1 d.2) ^
          pqrUnitExp p q r c_pq c_pr c_qr c_pqr d.1).val := by
  let u : ℕ → (PowerSeries ℤ)ˣ := fun d ↦
    if hd : d ≠ 0 then PowerSeries.oneSubXPowUnit ℤ d hd else 1
  have hattach :
      (∏ d ∈ (pqrDivisorSet p q r).attach,
        PowerSeries.oneSubXPowUnit ℤ d.1 (ne_zero_of_mem_pqrDivisorSet hp hq hr d.1 d.2) ^
          pqrUnitExp p q r c_pq c_pr c_qr c_pqr d.1) =
        ∏ d ∈ pqrDivisorSet p q r, u d ^ pqrUnitExp p q r c_pq c_pr c_qr c_pqr d := by
    rw [← Finset.prod_attach (pqrDivisorSet p q r)
      (fun d ↦ u d ^ pqrUnitExp p q r c_pq c_pr c_qr c_pqr d)]
    refine Finset.prod_congr rfl fun d _ ↦ ?_
    simp [u, ne_zero_of_mem_pqrDivisorSet hp hq hr d.1 d.2]
  rw [hattach, pqrCore_unit_eq hp hq hr hpq hpr hqr, pqrDivisorSet_def]
  have hp1 := hp.one_lt; have hq1 := hq.one_lt; have hr1 := hr.one_lt
  have h1p := hp.ne_one.symm; have h1q := hq.ne_one.symm; have h1r := hr.ne_one.symm
  have h1pq := (one_lt_mul_of_lt_of_le hp1 hq.pos).ne
  have h1pr := (one_lt_mul_of_lt_of_le hp1 hr.pos).ne
  have h1qr := (one_lt_mul_of_lt_of_le hq1 hr.pos).ne
  have h1pqr := (one_lt_mul_of_lt_of_le (one_lt_mul_of_lt_of_le hp1 hq.pos) hr.pos).ne
  have hp_pq := ne_of_mul_right_gt hp.pos hq1; have hp_pr := ne_of_mul_right_gt hp.pos hr1
  have hp_qr := (prime_mul_ne_prime hq hr hp).symm
  have hp_pqr : p ≠ p * q * r := by
    rw [mul_assoc]; exact ne_of_mul_right_gt hp.pos (one_lt_mul_of_lt_of_le hq1 hr.pos)
  have hq_pq := ne_of_mul_left_gt hp1 hq.pos; have hq_pr := (prime_mul_ne_prime hp hr hq).symm
  have hq_qr := ne_of_mul_right_gt hq.pos hr1
  have hq_pqr : q ≠ p * q * r := by
    rw [mul_right_comm, mul_comm p r]
    exact ne_of_mul_left_gt (one_lt_mul_of_lt_of_le hr1 hp.pos) hq.pos
  have hr_pq := (prime_mul_ne_prime hp hq hr).symm; have hr_pr := ne_of_mul_left_gt hp1 hr.pos
  have hr_qr := ne_of_mul_left_gt hq1 hr.pos
  have hr_pqr := ne_of_mul_left_gt (one_lt_mul_of_lt_of_le hp1 hq.pos) hr.pos
  have hpq_pr : p * q ≠ p * r := fun h ↦ hqr (mul_left_cancel₀ hp.ne_zero h)
  have hpq_qr : p * q ≠ q * r := fun h ↦ hpr (mul_right_cancel₀ hq.ne_zero (by linarith))
  have hpq_pqr := ne_of_mul_right_gt (mul_pos hp.pos hq.pos) hr1
  have hpr_qr : p * r ≠ q * r := fun h ↦ hpq (mul_right_cancel₀ hr.ne_zero h)
  have hpr_pqr : p * r ≠ p * q * r := by
    rw [mul_right_comm]; exact ne_of_mul_right_gt (mul_pos hp.pos hr.pos) hq1
  have hqr_pqr : q * r ≠ p * q * r := by
    rw [mul_assoc]; exact ne_of_mul_left_gt hp1 (mul_pos hq.pos hr.pos)
  rw [Finset.prod_insert (by simp [h1p, h1q, h1r, h1pq, h1pr, h1qr, h1pqr]),
    Finset.prod_insert (by simp [hpq, hpr, hp_pq, hp_pr, hp_qr, hp_pqr]),
    Finset.prod_insert (by simp [hqr, hq_pq, hq_pr, hq_qr, hq_pqr]),
    Finset.prod_insert (by simp [hr_pq, hr_pr, hr_qr, hr_pqr]),
    Finset.prod_insert (by simp [hpq_pr, hpq_qr, hpq_pqr]),
    Finset.prod_insert (by simp [hpr_qr, hpr_pqr]),
    Finset.prod_insert (by simp [hqr_pqr]), Finset.prod_singleton]
  simp only [pqrUnitExp, ↓reduceIte, h1p.symm, h1q.symm, h1r.symm, h1pq.symm, h1pr.symm, h1qr.symm,
    h1pqr.symm, hpq.symm, hpr.symm, hp_pq.symm, hp_pr.symm, hp_qr.symm, hp_pqr.symm, hqr.symm,
    hq_pq.symm, hq_pr.symm, hq_qr.symm, hq_pqr.symm, hr_pq.symm, hr_pr.symm, hr_qr.symm,
    hr_pqr.symm, hpq_pr.symm, hpq_qr.symm, hpq_pqr.symm, hpr_qr.symm, hpr_pqr.symm, hqr_pqr.symm]
  simp only [u, dite_eq_left one_ne_zero, dite_eq_left hp.ne_zero, dite_eq_left hq.ne_zero,
    dite_eq_left hr.ne_zero, dite_eq_left (mul_ne_zero hp.ne_zero hq.ne_zero),
    dite_eq_left (mul_ne_zero hp.ne_zero hr.ne_zero),
    dite_eq_left (mul_ne_zero hq.ne_zero hr.ne_zero),
    dite_eq_left (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero)]
  simp only [mul_assoc]

/-- Uniqueness of the `(1 - X^d)` exponents in `pqrCore` via
`prod_oneSubXPowUnit_zpow_injective`. -/
theorem pqrUnitExp_unique_of_prod_eq {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {c_pq c_pr c_qr c_pqr : ℕ} {e : ℕ → ℤ}
    (he : polyToPowerSeries (pqrCore p q r c_pq c_pr c_qr c_pqr) =
      (∏ d ∈ (pqrDivisorSet p q r).attach,
        PowerSeries.oneSubXPowUnit ℤ d.1 (ne_zero_of_mem_pqrDivisorSet hp hq hr d.1 d.2) ^
          e d.1).val) :
    ∀ d ∈ pqrDivisorSet p q r, e d = pqrUnitExp p q r c_pq c_pr c_qr c_pqr d := by
  rw [polyToPowerSeries_pqrCore_eq_prod hp hq hr hpq hpr hqr] at he
  exact prod_oneSubXPowUnit_zpow_injective (ne_zero_of_mem_pqrDivisorSet hp hq hr)
    (Units.ext he).symm

/-- Characterization of when `1 - X` has a positive exponent in `pqrCore`'s reduced rational
product. -/
theorem pqrOneSubXExponent_pos_iff {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {c_pq c_pr c_qr c_pqr : ℕ} {e : ℕ → ℤ}
    (he : polyToPowerSeries (pqrCore p q r c_pq c_pr c_qr c_pqr) =
      (∏ d ∈ (pqrDivisorSet p q r).attach,
        PowerSeries.oneSubXPowUnit ℤ d.1 (ne_zero_of_mem_pqrDivisorSet hp hq hr d.1 d.2) ^
          e d.1).val) :
    0 < e 1 ↔ c_pqr + 3 < c_pq + c_pr + c_qr := by
  rw [pqrUnitExp_unique_of_prod_eq hp hq hr hpq hpr hqr he 1 (one_mem_pqrDivisorSet p q r),
    pqrUnitExp_one]; lia

/-- When `c_pqr + 3 < c_pq + c_pr + c_qr`, `[X^1]` of `pqrCore` is strictly negative. -/
theorem coeff_one_pqrCore_neg_of_lt {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {c_pq c_pr c_qr c_pqr : ℕ}
    (hlt : c_pqr + 3 < c_pq + c_pr + c_qr) :
    (pqrCore p q r c_pq c_pr c_qr c_pqr).coeff 1 < 0 := by
  rw [← coeff_polyToPowerSeries, polyToPowerSeries_pqrCore_eq_prod hp hq hr hpq hpr hqr]
  exact coeff_one_prod_oneSubXPowUnit_zpow_neg (ne_zero_of_mem_pqrDivisorSet hp hq hr)
    (one_mem_pqrDivisorSet p q r) (by rw [pqrUnitExp_one]; lia)

/-- When `c_pqr + 3 < c_pq + c_pr + c_qr`, `pqrPoly` lacks nonnegative coefficients. -/
theorem not_isNonnegPoly_pqrPoly_of_lt {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) {c_pq c_pr c_qr c_pqr : ℕ}
    (hlt : c_pqr + 3 < c_pq + c_pr + c_qr) :
    ¬ IsNonnegPoly (pqrPoly p q r c_pq c_pr c_qr c_pqr) :=
  not_isNonnegPoly_pqrPoly_of_coeff_neg (coeff_one_pqrCore_neg_of_lt hp hq hr hpq hpr hqr hlt)

/-! ### 3. Power-Series Identities for the Four Candidate Families -/

private lemma unit_zpow_neg_one (u : (PowerSeries ℤ)ˣ) : (u ^ (-1 : ℤ)).val = (u⁻¹).val :=
  zpow_neg_one u ▸ rfl

private lemma unit_zpow_neg_two (u : (PowerSeries ℤ)ˣ) : (u ^ (-2 : ℤ)).val = (u⁻¹).val ^ 2 := by
  rw [show (-2 : ℤ) = -((2 : ℕ) : ℤ) by rfl, zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_pow_eq_pow_val]

private lemma unit_zpow_two (u : (PowerSeries ℤ)ˣ) : (u ^ (2 : ℤ)).val = u.val ^ 2 := by
  rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast, Units.val_pow_eq_pow_val]

/-- Power-series identity for `pqrCore p q r 0 2 2 2`. -/
theorem polyToPowerSeries_pqrCore_0222 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    polyToPowerSeries (pqrCore p q r 0 2 2 2) =
      (1 - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ (p * q * r)) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ r hr.ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 := by
  rw [pqrCore_unit_eq hp hq hr hpq hpr hqr 0 2 2 2]; norm_num only
  simp only [Units.val_mul, zpow_zero, zpow_one, mul_one, unit_zpow_neg_one, unit_zpow_neg_two,
    unit_zpow_two, PowerSeries.val_oneSubXPowUnit]; ring

/-- Power-series identity for `pqrCore p q r 0 1 2 2`. -/
theorem polyToPowerSeries_pqrCore_0122 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    polyToPowerSeries (pqrCore p q r 0 1 2 2) =
      (1 - PowerSeries.X ^ p) ^ 2 * (1 - PowerSeries.X ^ q) *
        (1 - PowerSeries.X ^ (p * q * r)) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
          PowerSeries ℤ) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 := by
  rw [pqrCore_unit_eq hp hq hr hpq hpr hqr 0 1 2 2]; norm_num only
  simp only [Units.val_mul, zpow_zero, zpow_one, mul_one, unit_zpow_neg_one, unit_zpow_neg_two,
    unit_zpow_two, PowerSeries.val_oneSubXPowUnit]; ring

/-- Power-series identity for `pqrCore p q r 2 0 0 1`. -/
theorem polyToPowerSeries_pqrCore_2001 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    polyToPowerSeries (pqrCore p q r 2 0 0 1) =
      (1 - PowerSeries.X ^ r) ^ 2 * (1 - PowerSeries.X ^ (p * q)) *
        (1 - PowerSeries.X ^ (p * q * r)) *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
          PowerSeries ℤ) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (q * r) (mul_ne_zero hq.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  rw [pqrCore_unit_eq hp hq hr hpq hpr hqr 2 0 0 1]; norm_num only
  simp only [Units.val_mul, zpow_zero, zpow_one, mul_one, unit_zpow_neg_one, unit_zpow_neg_two,
    unit_zpow_two, PowerSeries.val_oneSubXPowUnit]; ring

/-- Power-series identity for `pqrCore p q r 1 1 1 2`. -/
theorem polyToPowerSeries_pqrCore_1112 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    polyToPowerSeries (pqrCore p q r 1 1 1 2) =
      (1 - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ r) *
        (1 - PowerSeries.X ^ (p * q * r)) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
          PowerSeries ℤ) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (q * r) (mul_ne_zero hq.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) := by
  rw [pqrCore_unit_eq hp hq hr hpq hpr hqr 1 1 1 2]; norm_num only
  simp only [Units.val_mul, zpow_one, unit_zpow_neg_one, unit_zpow_neg_two, unit_zpow_two,
    PowerSeries.val_oneSubXPowUnit]; ring

/-! ### 4. Reusable Power-Series Coefficient Extraction and Floor-Sum Helpers -/

private def IsUnitTrunc (f : PowerSeries ℤ) (N : ℕ) : Prop :=
  PowerSeries.constantCoeff f = 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ N → PowerSeries.coeff k f = 0

private lemma isUnitTrunc_one_sub_X_pow {d N : ℕ} (hd : N < d) :
    IsUnitTrunc (1 - PowerSeries.X ^ d) N :=
  ⟨by rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (by lia), sub_zero],
   fun k _ _ ↦ by rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by lia), zero_sub,
     neg_eq_zero, PowerSeries.coeff_X_pow, ite_eq_right (by lia)]⟩

private lemma isUnitTrunc_inv_oneSubXPowUnit {d N : ℕ} (hd0 : d ≠ 0) (hd : N < d) :
    IsUnitTrunc
      (((PowerSeries.oneSubXPowUnit ℤ d hd0)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) N :=
  ⟨constantCoeff_val_inv_oneSubXPowUnit hd0, fun k hk1 _ ↦ by
    rw [coeff_val_inv_oneSubXPowUnit hd0, ite_eq_right]
    exact fun h ↦ absurd (Nat.le_of_dvd hk1 h) (by lia)⟩

private lemma coeff_mul_eq_left_of_isUnitTrunc {g f : PowerSeries ℤ} {N n : ℕ}
    (hf : IsUnitTrunc f N) (hn : n ≤ N) :
    PowerSeries.coeff n (g * f) = PowerSeries.coeff n g := by
  rw [PowerSeries.coeff_mul, Finset.sum_eq_single (n, 0)]
  · rw [PowerSeries.coeff_zero_eq_constantCoeff, hf.1, mul_one]
  · intro a ha hne; rw [Finset.mem_antidiagonal] at ha
    rw [hf.2 a.2 (by by_contra h0; apply hne; ext <;> lia) (by lia), mul_zero]
  · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero n)) h

private lemma isUnitTrunc_mul {f g : PowerSeries ℤ} {N : ℕ}
    (hf : IsUnitTrunc f N) (hg : IsUnitTrunc g N) : IsUnitTrunc (f * g) N :=
  ⟨by rw [map_mul, hf.1, hg.1, mul_one], fun k hk1 hkN ↦ by
    rw [coeff_mul_eq_left_of_isUnitTrunc hg hkN, hf.2 k hk1 hkN]⟩

private lemma isUnitTrunc_pow {f : PowerSeries ℤ} {N : ℕ} (hf : IsUnitTrunc f N) (m : ℕ) :
    IsUnitTrunc (f ^ m) N := by
  induction m with
  | zero => exact ⟨map_one _, fun k _ _ ↦ by simp [PowerSeries.coeff_one, (by lia : k ≠ 0)]⟩
  | succ m ih => rw [pow_succ]; exact isUnitTrunc_mul ih hf

private lemma coeff_one_sub_X_pow_mul (a n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ a) * f) =
      PowerSeries.coeff n f - if a ≤ n then PowerSeries.coeff (n - a) f else 0 := by
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul']

private lemma coeff_one_sub_mul₂ (a b n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ a) * ((1 - PowerSeries.X ^ b) * f)) =
      PowerSeries.coeff n f - (if a ≤ n then PowerSeries.coeff (n - a) f else 0) -
        (if b ≤ n then PowerSeries.coeff (n - b) f else 0) +
        (if a + b ≤ n then PowerSeries.coeff (n - (a + b)) f else 0) := by
  rw [coeff_one_sub_X_pow_mul, coeff_one_sub_X_pow_mul]
  by_cases ha : a ≤ n
  · rw [ite_eq_left ha, coeff_one_sub_X_pow_mul]; split_ifs <;> lia
  · rw [ite_eq_right ha]; split_ifs <;> lia

private lemma coeff_one_sub_X_pow_sq_mul (a n : ℕ) (f : PowerSeries ℤ) :
    PowerSeries.coeff n ((1 - PowerSeries.X ^ a) ^ 2 * f) =
      PowerSeries.coeff n f - 2 * (if a ≤ n then PowerSeries.coeff (n - a) f else 0) +
        (if 2 * a ≤ n then PowerSeries.coeff (n - 2 * a) f else 0) := by
  rw [sq, mul_assoc, coeff_one_sub_mul₂]; split_ifs <;> lia

private lemma coeff_mul_inv_oneSubXPowUnit {d : ℕ} (hd : 0 < d) (f : PowerSeries ℤ) (n : ℕ) :
    PowerSeries.coeff n
        (f * (((PowerSeries.oneSubXPowUnit ℤ d hd.ne')⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
      ∑ i ∈ Finset.range (n / d + 1), PowerSeries.coeff (n - i * d) f := by
  rw [PowerSeries.coeff_mul]
  have hf : (∑ p ∈ Finset.antidiagonal n,
        PowerSeries.coeff p.1 f *
          PowerSeries.coeff p.2
            (((PowerSeries.oneSubXPowUnit ℤ d hd.ne')⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
      ∑ p ∈ (Finset.antidiagonal n).filter (fun p ↦ d ∣ p.2), PowerSeries.coeff p.1 f := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [coeff_val_inv_oneSubXPowUnit hd.ne']
    split_ifs <;> simp
  rw [hf]; refine (Finset.sum_bij (fun i _ ↦ (n - i * d, i * d))
    (fun i hi ↦ by
      rw [Finset.mem_range] at hi; rw [Finset.mem_filter, Finset.mem_antidiagonal]
      exact ⟨Nat.sub_add_cancel ((Nat.le_div_iff_mul_le hd).mp (by lia)), dvd_mul_left d i⟩)
    (fun _ _ _ _ h ↦ Nat.eq_of_mul_eq_mul_right hd (congrArg Prod.snd h))
    (fun p hp ↦ by
      rcases Finset.mem_filter.mp hp with ⟨hadd, k, hpk⟩; rw [Finset.mem_antidiagonal] at hadd
      exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_of_le
        ((Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm, ← hpk]; lia))), by ext <;> lia⟩)
    (fun _ _ ↦ rfl)).symm

private lemma coeff_inv_oneSubXPowUnit_one_mul {d : ℕ} (hd : 0 < d) (n : ℕ) :
    PowerSeries.coeff n
        ((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          (((PowerSeries.oneSubXPowUnit ℤ d hd.ne')⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
      ((n / d : ℕ) : ℤ) + 1 := by
  rw [coeff_mul_inv_oneSubXPowUnit hd]
  simp only [coeff_val_inv_oneSubXPowUnit one_ne_zero, one_dvd, ↓reduceIte, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one]

private def geomSqSum (d n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n / d + 1), ((n - i * d + 1 : ℕ) : ℤ)

private lemma coeff_inv_oneSubXPowUnit_one_sq_mul {d : ℕ} (hd : 0 < d) (n : ℕ) :
    PowerSeries.coeff n
        ((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
            PowerSeries ℤ) ^ 2 *
          (((PowerSeries.oneSubXPowUnit ℤ d hd.ne')⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
      geomSqSum d n := by
  rw [coeff_mul_inv_oneSubXPowUnit hd, geomSqSum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := coeff_inv_oneSubXPowUnit_one_mul one_pos (n - i * d)
  rw [Nat.div_one] at h; rw [sq]; push_cast at h ⊢; linarith

private lemma geomSqSum_of_lt {d n : ℕ} (hn : n < d) : geomSqSum d n = (n : ℤ) + 1 := by
  rw [geomSqSum, Nat.div_eq_of_lt hn]; simp

private lemma one_sub_X_pow_mul_inv_oneSubXPowUnit_one (r : ℕ) :
    (1 - PowerSeries.X ^ r) *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      polyToPowerSeries (∑ k ∈ Finset.range r, Polynomial.X ^ k) := by
  have h1 : (∑ k ∈ Finset.range r, (Polynomial.X : Polynomial ℤ) ^ k) * (1 - Polynomial.X) =
      1 - Polynomial.X ^ r := by linear_combination -geom_sum_mul (Polynomial.X : Polynomial ℤ) r
  have h2 := congrArg polyToPowerSeries h1
  simp only [map_mul, map_sub, map_one, map_pow, polyToPowerSeries_X] at h2
  calc (1 - PowerSeries.X ^ r) *
          (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
      = polyToPowerSeries (∑ k ∈ Finset.range r, Polynomial.X ^ k) *
          ((1 - PowerSeries.X ^ 1) *
            (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
              PowerSeries ℤ)) := by
        rw [← h2, pow_one]; ring
    _ = polyToPowerSeries (∑ k ∈ Finset.range r, Polynomial.X ^ k) := by
        rw [one_sub_X_pow_mul_val_inv_oneSubXPowUnit one_ne_zero, mul_one]

private lemma coeff_geomSumPoly (m k : ℕ) :
    (∑ i ∈ Finset.range m, (Polynomial.X : Polynomial ℤ) ^ i).coeff k = if k < m then 1 else 0 := by
  simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]
  by_cases hk : k < m
  · rw [ite_eq_left hk, Finset.sum_eq_single k (fun _ _ h ↦ ite_eq_right h.symm)
      (fun hn ↦ absurd (Finset.mem_range.mpr hk) hn), ite_eq_left rfl]
  · rw [ite_eq_right hk]
    exact Finset.sum_eq_zero fun i hi ↦
      ite_eq_right fun h ↦ hk (by subst h; exact Finset.mem_range.mp hi)

private lemma alternating_geomSqSum_neg {P M D : ℕ} (hP : 0 < P) (hPM : P < M)
    (hD_ge : 2 * P ≤ D) (hD_ndvd : ¬ D ∣ M) :
    -(P : ℤ) + geomSqSum D (M + P - 1) - 2 * geomSqSum D (M - 1) +
      geomSqSum D (M - P - 1) < 0 := by
  have hD : 0 < D := (by lia)
  let a := (M - P - 1) / D; let b := (M - 1) / D; let c := (M + P - 1) / D
  have hab : a ≤ b := Nat.div_le_div_right (by lia)
  have hbc : b ≤ c := Nat.div_le_div_right (by lia)
  have hca : c ≤ a + 1 := by
    by_contra hgt
    have hmul : (a + 2) * D ≤ M + P - 1 := (Nat.le_div_iff_mul_le hD).mp (by lia)
    have hdm := Nat.div_add_mod (M - P - 1) D; have := Nat.mod_lt (M - P - 1) hD
    have : M - P - 1 + 2 * P = M + P - 1 := (by lia)
    linarith [show (a + 2) * D = D * ((M - P - 1) / D) + 2 * D by ring]
  have hzero : (∑ i ∈ Finset.range (a + 1), ((M + P - 1 - i * D + 1 : ℕ) : ℤ)) -
      2 * (∑ i ∈ Finset.range (a + 1), ((M - 1 - i * D + 1 : ℕ) : ℤ)) +
      (∑ i ∈ Finset.range (a + 1), ((M - P - 1 - i * D + 1 : ℕ) : ℤ)) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have := (Nat.le_div_iff_mul_le hD).mp (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)); lia
  change -(P : ℤ) + ∑ i ∈ Finset.range (c + 1), ((M + P - 1 - i * D + 1 : ℕ) : ℤ) -
    2 * ∑ i ∈ Finset.range (b + 1), ((M - 1 - i * D + 1 : ℕ) : ℤ) +
    ∑ i ∈ Finset.range (a + 1), ((M - P - 1 - i * D + 1 : ℕ) : ℤ) < 0
  rcases eq_or_lt_of_le hab with hab_eq | _
  · rcases eq_or_lt_of_le hbc with hbc_eq | _
    · rw [← hbc_eq, ← hab_eq]; linarith [hzero]
    · have hc_eq : c = a + 1 := (by lia)
      have hc_le : (a + 1) * D ≤ M + P - 1 := by rw [← hc_eq, mul_comm]; exact Nat.mul_div_le _ D
      have hM_lt : M - 1 < (a + 1) * D := by
        have := Nat.div_add_mod (M - 1) D; have := Nat.mod_lt (M - 1) hD
        rw [show (M - 1) / D = a from hab_eq.symm] at *; nlinarith
      have : M ≠ (a + 1) * D := fun h ↦ hD_ndvd (h ▸ dvd_mul_left D (a + 1))
      rw [hc_eq, ← hab_eq, Finset.sum_range_succ _ (a + 1)]
      linarith [hzero, show ((M + P - 1 - (a + 1) * D + 1 : ℕ) : ℤ) < P by lia]
  · have hb_eq : b = a + 1 := (by lia); have hc_eq : c = a + 1 := (by lia)
    have hb_le : (a + 1) * D ≤ M - 1 := by rw [← hb_eq, mul_comm]; exact Nat.mul_div_le _ D
    rw [hc_eq, hb_eq, Finset.sum_range_succ _ (a + 1), Finset.sum_range_succ _ (a + 1)]
    linarith [hzero, show ((M + P - 1 - (a + 1) * D + 1 : ℕ) : ℤ) -
      2 * ((M - 1 - (a + 1) * D + 1 : ℕ) : ℤ) < P by lia]

/-! ### 5. Negative-Coefficient Elimination Lemmas -/

private lemma coeff_pqrCore_0222_eq_geom {p q r n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (hq_lt_p : q < p) (hp_le : p ≤ n) (hn_lt : n < p + q) :
    (pqrCore p q r 0 2 2 2).coeff n =
      ((n / r : ℕ) : ℤ) - (((n - p) / r : ℕ) : ℤ) - (((n - q) / r : ℕ) : ℤ) - 1 := by
  have hp2 := hp.two_le; have hq2 := hq.two_le
  have hn_pq : n < p * q := lt_of_lt_of_le hn_lt (by nlinarith)
  have htrunc := isUnitTrunc_mul
    (isUnitTrunc_pow (isUnitTrunc_one_sub_X_pow
      (lt_of_lt_of_le hn_pq (Nat.le_mul_of_pos_right _ hr.pos))) 2)
    (isUnitTrunc_pow (isUnitTrunc_inv_oneSubXPowUnit (mul_ne_zero hp.ne_zero hq.ne_zero) hn_pq) 2)
  rw [← coeff_polyToPowerSeries, polyToPowerSeries_pqrCore_0222 hp hq hr hpq hpr hqr,
    show (1 - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ (p * q * r)) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ r hr.ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 =
      ((1 - PowerSeries.X ^ p) * ((1 - PowerSeries.X ^ q) *
        ((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          (((PowerSeries.oneSubXPowUnit ℤ r hr.ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
            PowerSeries ℤ)))) *
        ((1 - PowerSeries.X ^ (p * q * r)) ^ 2 *
          (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
            (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2) by
      ring,
    coeff_mul_eq_left_of_isUnitTrunc htrunc le_rfl, coeff_one_sub_mul₂]
  simp only [coeff_inv_oneSubXPowUnit_one_mul hr.pos, ite_eq_left hp_le,
    ite_eq_left (hq_lt_p.le.trans hp_le), ite_eq_right hn_lt.not_ge]; ring

private lemma div_sub_min_mod_eq {a b r : ℕ} (hr : 0 < r) (ha : ¬ r ∣ a) (hb : ¬ r ∣ b) :
    let j := min (a % r) (b % r)
    0 < j ∧ j < r ∧ (a + b - j) / r = (a - j) / r + (b - j) / r := by
  have hmod : ∀ x : ℕ, ¬ r ∣ x → 0 < x % r :=
    fun x hx ↦ Nat.pos_of_ne_zero fun h ↦ hx (Nat.dvd_of_mod_eq_zero h)
  have hsub : ∀ x j : ℕ, j ≤ x % r → (x - j) / r = x / r := fun x j hj ↦ by
    have := Nat.div_add_mod x r; rw [mul_comm] at this
    rw [show x - j = x % r - j + (x / r) * r by lia, Nat.add_mul_div_right _ _ hr,
      Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt x hr)), zero_add]
  intro j; refine ⟨lt_min (hmod a ha) (hmod b hb),
    lt_of_le_of_lt (min_le_left _ _) (Nat.mod_lt a hr), ?_⟩
  wlog hle : a % r ≤ b % r generalizing a b
  · dsimp [j]; rw [add_comm a b, add_comm ((a - _) / r), min_comm]; exact this hb ha (by lia)
  have hja : j ≤ a := le_trans (min_le_left _ _) (Nat.mod_le a r)
  have ha_div : a - j = (a / r) * r := by have := Nat.div_add_mod a r; rw [mul_comm] at this; lia
  rw [show a + b - j = b + (a - j) by lia, ha_div, Nat.add_mul_div_right _ _ hr,
    hsub b j (min_le_right _ _), Nat.mul_div_cancel _ hr, add_comm]

private lemma exists_coeff_pqrCore_0222_neg_of_lt {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (hq_lt_p : q < p) :
    ∃ k : ℕ, (pqrCore p q r 0 2 2 2).coeff k < 0 := by
  have hq2 := hq.two_le; have hr2 := hr.two_le
  rcases lt_trichotomy r q with hrq | rfl | hqr_lt
  · obtain ⟨_, hj_lt, hdiv⟩ := div_sub_min_mod_eq hr.pos
      (fun h ↦ hqr (dvd_prime_eq hr hq h).symm) (fun h ↦ hpr (dvd_prime_eq hr hp h).symm)
    let j := min (q % r) (p % r)
    have hcoeff := coeff_pqrCore_0222_eq_geom hp hq hr hpq hpr hqr hq_lt_p (by lia) (by lia)
      (n := p + q - j)
    have hZ : (((p + q - j) / r : ℕ) : ℤ) = ((q - j) / r : ℕ) + ((p - j) / r : ℕ) := by
      exact_mod_cast (by rw [add_comm p q]; exact hdiv : (p + q - j) / r = _)
    exact ⟨p + q - j, by rw [hcoeff, show p + q - j - p = q - j by lia,
      show p + q - j - q = p - j by lia]; linarith⟩
  · exact absurd rfl hqr
  · rcases lt_trichotomy r p with hrp | rfl | hpr_lt
    · have hp_mod : 0 < p % r := Nat.pos_of_ne_zero
        fun h ↦ hpr (dvd_prime_eq hr hp (Nat.dvd_of_mod_eq_zero h)).symm
      let j := if q ≤ p % r then 0 else q - p % r
      have hj_lt : j < q := by dsimp [j]; split_ifs <;> lia
      have hcoeff := coeff_pqrCore_0222_eq_geom hp hq hr hpq hpr hqr hq_lt_p (by lia) (by lia)
        (n := p + j)
      have hj_div : (p + j - p) / r = 0 :=
        by rw [show p + j - p = j by lia]; exact Nat.div_eq_of_lt (by lia)
      have hsame : (p + j) / r = (p + j - q) / r := by
        have hdm := Nat.div_add_mod p r; rw [mul_comm] at hdm
        dsimp [j]; split_ifs with hq_le
        · rw [Nat.add_zero, show p - q = (p % r - q) + (p / r) * r by lia,
            Nat.add_mul_div_right _ _ hr.pos,
            Nat.div_eq_of_lt (lt_of_le_of_lt (Nat.sub_le _ _) (Nat.mod_lt p hr.pos)), zero_add]
        · rw [show p + (q - p % r) = q + (p / r) * r by lia, Nat.add_sub_cancel_left,
            Nat.add_mul_div_right _ _ hr.pos, Nat.div_eq_of_lt hqr_lt, zero_add,
            Nat.mul_div_cancel _ hr.pos]
      exact ⟨p + j, by rw [hcoeff, hj_div, hsame]; lia⟩
    · exact absurd rfl hpr
    · have hcoeff := coeff_pqrCore_0222_eq_geom hp hq hr hpq hpr hqr hq_lt_p (le_refl p) (by lia)
        (n := p)
      exact ⟨p, by
        rw [hcoeff, Nat.div_eq_of_lt hpr_lt, Nat.div_eq_of_lt (by lia : p - q < r)]; simp⟩

/-- `A_{0222} = pqrCore p q r 0 2 2 2` has a negative coefficient for all pairwise distinct
primes `p, q, r`. -/
theorem exists_coeff_pqrCore_0222_neg {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ k : ℕ, (pqrCore p q r 0 2 2 2).coeff k < 0 := by
  rcases lt_or_gt_of_ne hpq with hp_lt_q | hq_lt_p
  · rw [← pqrCore_swap_pq]
    exact exists_coeff_pqrCore_0222_neg_of_lt hq hp hr hpq.symm hqr hpr hp_lt_q
  · exact exists_coeff_pqrCore_0222_neg_of_lt hp hq hr hpq hpr hqr hq_lt_p

/-- `pqrPoly p q r 0 2 2 2` does not have nonnegative coefficients. -/
theorem not_isNonnegPoly_pqrPoly_0222 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ IsNonnegPoly (pqrPoly p q r 0 2 2 2) :=
  let ⟨_, hk⟩ := exists_coeff_pqrCore_0222_neg hp hq hr hpq hpr hqr
  not_isNonnegPoly_pqrPoly_of_coeff_neg hk

/-- The coefficient `[X^{p+q-1}]` of `A_{0122} = pqrCore p q r 0 1 2 2` is strictly negative for
all pairwise distinct primes `p, q, r`. -/
theorem coeff_pqrCore_0122_neg {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (pqrCore p q r 0 1 2 2).coeff (p + q - 1) < 0 := by
  have hp2 := hp.two_le; have hq2 := hq.two_le; have hr2 := hr.two_le
  have hlt_pq : p + q - 1 < p * q := lt_of_lt_of_le (by lia : p + q - 1 < p + q) (by nlinarith)
  have htrunc := isUnitTrunc_mul
    (isUnitTrunc_pow (isUnitTrunc_one_sub_X_pow
      (lt_of_lt_of_le hlt_pq (Nat.le_mul_of_pos_right _ hr.pos))) 2)
    (isUnitTrunc_pow
      (isUnitTrunc_inv_oneSubXPowUnit (mul_ne_zero hp.ne_zero hq.ne_zero) hlt_pq) 2)
  have hpr_pos : 0 < p * r := mul_pos hp.pos hr.pos
  have hp1_lt_pr : p - 1 < p * r := lt_of_lt_of_le (by lia : p - 1 < 2 * p) (by nlinarith)
  rw [← coeff_polyToPowerSeries, polyToPowerSeries_pqrCore_0122 hp hq hr hpq hpr hqr,
    show (1 - PowerSeries.X ^ p) ^ 2 * (1 - PowerSeries.X ^ q) *
        (1 - PowerSeries.X ^ (p * q * r)) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
          PowerSeries ℤ) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2 =
      ((1 - PowerSeries.X ^ p) ^ 2 * ((1 - PowerSeries.X ^ q) *
        ((((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
            PowerSeries ℤ) ^ 2 *
          (((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ :
            (PowerSeries ℤ)ˣ) : PowerSeries ℤ)))) *
        ((1 - PowerSeries.X ^ (p * q * r)) ^ 2 *
          (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
            (PowerSeries ℤ)ˣ) : PowerSeries ℤ) ^ 2) by
      ring,
    coeff_mul_eq_left_of_isUnitTrunc htrunc le_rfl, coeff_one_sub_X_pow_sq_mul,
    coeff_one_sub_X_pow_mul, coeff_one_sub_X_pow_mul, coeff_one_sub_X_pow_mul,
    ite_eq_left (by lia : p ≤ p + q - 1), ite_eq_left (by lia : q ≤ p + q - 1),
    ite_eq_right (by lia : ¬ q ≤ p + q - 1 - p), sub_zero]
  simp only [coeff_inv_oneSubXPowUnit_one_sq_mul hpr_pos, show p + q - 1 - q = p - 1 by lia,
    show p + q - 1 - p = q - 1 by lia, geomSqSum_of_lt hp1_lt_pr]
  rcases lt_or_gt_of_ne hpq with hp_lt_q | hq_lt_p
  · rw [ite_eq_left (by lia : 2 * p ≤ p + q - 1), ite_eq_right (by lia : ¬ q ≤ p + q - 1 - 2 * p),
      sub_zero, show p + q - 1 - 2 * p = q - p - 1 by lia]
    have hndvd : ¬ p * r ∣ q := fun hd ↦ hpq (dvd_prime_eq hp hq ((dvd_mul_right p r).trans hd))
    have hkey := alternating_geomSqSum_neg hp.pos hp_lt_q (by nlinarith : 2 * p ≤ p * r) hndvd
    rw [show q + p - 1 = p + q - 1 by lia] at hkey
    have hpc : ((p - 1 : ℕ) : ℤ) + 1 = (p : ℤ) := (by lia); linarith
  · rw [ite_eq_right (by lia : ¬ 2 * p ≤ p + q - 1), add_zero]
    have hlt_pr_all : p + q - 1 < p * r :=
      lt_of_lt_of_le (by lia : p + q - 1 < 2 * p) (by nlinarith)
    rw [geomSqSum_of_lt hlt_pr_all,
      geomSqSum_of_lt (lt_trans (by lia : q - 1 < p + q - 1) hlt_pr_all)]; lia

/-- `pqrPoly p q r 0 1 2 2` does not have nonnegative coefficients. -/
theorem not_isNonnegPoly_pqrPoly_0122 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ IsNonnegPoly (pqrPoly p q r 0 1 2 2) :=
  not_isNonnegPoly_pqrPoly_of_coeff_neg (coeff_pqrCore_0122_neg hp hq hr hpq hpr hqr)

private lemma coeff_tent_poly_sq (r m : ℕ) :
    ((∑ k ∈ Finset.range r, (Polynomial.X : Polynomial ℤ) ^ k) ^ 2).coeff m =
      ((min (m + 1) r - (m + 1 - r) : ℕ) : ℤ) := by
  let T : Polynomial ℤ := ∑ k ∈ Finset.range r, Polynomial.X ^ k
  rw [sq, Polynomial.coeff_mul]
  have hsum : (∑ p ∈ Finset.antidiagonal m, T.coeff p.1 * T.coeff p.2) =
      (((Finset.antidiagonal m).filter (fun p ↦ p.1 < r ∧ p.2 < r)).card : ℤ) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; simp only [T, coeff_geomSumPoly]
    by_cases h1 : p.1 < r <;> by_cases h2 : p.2 < r <;> simp [h1, h2]
  rw [hsum]; congr 1; rw [← Nat.card_Ico (m + 1 - r) (min (m + 1) r)]
  refine Finset.card_bij (fun p _ ↦ p.1)
    (fun p hp ↦ by
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at hp; rw [Finset.mem_Ico, lt_min_iff]; lia)
    (fun _ h1 _ h2 _ ↦ by
      rw [Finset.mem_filter, Finset.mem_antidiagonal] at h1 h2; ext <;> lia)
    (fun a ha ↦ by
      rw [Finset.mem_Ico, lt_min_iff] at ha
      exact ⟨(a, m - a), by rw [Finset.mem_filter, Finset.mem_antidiagonal]; lia, rfl⟩)

private lemma coeff_geom_pr_qr_mul_zero {p q r m : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) (hr : r ≠ 0)
    (hm_not : ¬ r ∣ m) :
    PowerSeries.coeff m
      ((((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp hr))⁻¹ : (PowerSeries ℤ)ˣ) :
          PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (q * r) (mul_ne_zero hq hr))⁻¹ : (PowerSeries ℤ)ˣ) :
          PowerSeries ℤ)) = 0 := by
  rw [PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun a ha ↦ ?_
  rw [Finset.mem_antidiagonal] at ha
  simp only [coeff_val_inv_oneSubXPowUnit (mul_ne_zero hp hr),
    coeff_val_inv_oneSubXPowUnit (mul_ne_zero hq hr)]
  split_ifs with h1 h2
  · exact absurd (ha ▸ dvd_add ((dvd_mul_left r p).trans h1) ((dvd_mul_left r q).trans h2)) hm_not
  all_goals simp only [mul_zero, zero_mul]

private lemma coeff_geom_pr_qr_mul_le_one {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hpq : p ≠ q) {k : ℕ} (hk : k < p * q) :
    let c := PowerSeries.coeff (k * r)
      ((((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (q * r) (mul_ne_zero hq.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ))
    (c = 0 ∨ c = 1) ∧ (c = 1 → ∃ i j : ℕ, i * p + j * q = k) := by
  intro c; have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hmul_k : ∀ {a₁ a₂ i j : ℕ}, a₁ + a₂ = k * r → a₁ = p * r * i → a₂ = q * r * j →
      i * p + j * q = k := fun {a₁ a₂ i j} ha h1 h2 ↦ Nat.eq_of_mul_eq_mul_right hr.pos
    (by rw [h1, h2] at ha; linarith [show (i * p + j * q) * r = p * r * i + q * r * j by ring])
  have huniq : ∀ {i₁ j₁ i₂ j₂ : ℕ}, i₁ * p + j₁ * q = k → i₂ * p + j₂ * q = k →
      i₁ = i₂ ∧ j₁ = j₂ := by
    intro i₁ j₁ i₂ j₂ h1 h2
    wlog hj : j₁ ≤ j₂ generalizing i₁ j₁ i₂ j₂
    · rcases this h2 h1 (by lia) with ⟨a, b⟩; exact ⟨a.symm, b.symm⟩
    have hj2 : j₂ < p := (by nlinarith [hq.pos]); have hi2 : i₂ ≤ i₁ := (by nlinarith [hp.pos])
    have hdvd : p ∣ (j₂ - j₁) * q := ⟨i₁ - i₂, by zify [hj, hi2]; linarith⟩
    have hj_eq : j₁ = j₂ := by
      have := Nat.eq_zero_of_dvd_of_lt (hcop.dvd_of_dvd_mul_right hdvd) (by lia); lia
    subst hj_eq; exact ⟨Nat.eq_of_mul_eq_mul_right hp.pos (by lia), rfl⟩
  have hc_eq : c = PowerSeries.coeff (k * r)
      ((((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (q * r) (mul_ne_zero hq.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) := rfl
  by_cases hex : ∃ i j : ℕ, i * p + j * q = k
  · rcases hex with ⟨i, j, hij⟩
    suffices h1 : c = 1 from ⟨Or.inr h1, fun _ ↦ ⟨i, j, hij⟩⟩
    rw [hc_eq, PowerSeries.coeff_mul, Finset.sum_eq_single (p * r * i, q * r * j)]
    · rw [coeff_val_inv_oneSubXPowUnit (mul_ne_zero hp.ne_zero hr.ne_zero),
        coeff_val_inv_oneSubXPowUnit (mul_ne_zero hq.ne_zero hr.ne_zero),
        ite_eq_left (dvd_mul_right _ _), ite_eq_left (dvd_mul_right _ _), mul_one]
    · intro a ha hne; rw [Finset.mem_antidiagonal] at ha
      simp only [coeff_val_inv_oneSubXPowUnit (mul_ne_zero hp.ne_zero hr.ne_zero),
        coeff_val_inv_oneSubXPowUnit (mul_ne_zero hq.ne_zero hr.ne_zero)]
      split_ifs with h1 h2
      · rcases h1 with ⟨i', hi'⟩; rcases h2 with ⟨j', hj'⟩
        obtain ⟨rfl, rfl⟩ := huniq (hmul_k ha hi' hj') hij; exact absurd (Prod.ext hi' hj') hne
      all_goals simp only [mul_zero, zero_mul]
    · intro hn
      exact absurd (Finset.mem_antidiagonal.mpr
        (by rw [← hij]; ring : p * r * i + q * r * j = k * r)) hn
  · suffices h0 : c = 0 from ⟨Or.inl h0, fun h ↦ absurd (h0 ▸ h) (by decide)⟩
    rw [hc_eq, PowerSeries.coeff_mul]; refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_antidiagonal] at ha
    simp only [coeff_val_inv_oneSubXPowUnit (mul_ne_zero hp.ne_zero hr.ne_zero),
      coeff_val_inv_oneSubXPowUnit (mul_ne_zero hq.ne_zero hr.ne_zero)]
    split_ifs with h1 h2
    · rcases h1 with ⟨i, hi⟩; rcases h2 with ⟨j, hj⟩
      exact absurd ⟨i, j, hmul_k ha hi hj⟩ hex
    all_goals simp only [mul_zero, zero_mul]

private lemma not_both_rep_floor_div {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ ((∃ i₁ j₁ : ℕ, i₁ * p + j₁ * q = (p * q) / r) ∧
      (∃ i₂ j₂ : ℕ, i₂ * p + j₂ * q = (p * q) / r + 1)) := by
  rintro ⟨⟨i₁, j₁, h1⟩, ⟨i₂, j₂, h2⟩⟩
  let s := (p * q) / r; let u := (p * q) % r
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h ↦
    prime_not_dvd_mul hp hq hr hpr hqr (Nat.dvd_of_mod_eq_zero h)
  have hru_pos : 0 < r - u := by have := Nat.mod_lt (p * q) hr.pos; lia
  have hdivmod : s * r + u = p * q := by rw [mul_comm]; exact Nat.div_add_mod (p * q) r
  let A := (r - u) * i₁ + u * i₂; let B := (r - u) * j₁ + u * j₂
  have hAB : A * p + B * q = p * q := by
    dsimp [A, B]
    calc ((r - u) * i₁ + u * i₂) * p + ((r - u) * j₁ + u * j₂) * q
        = (r - u) * (i₁ * p + j₁ * q) + u * (i₂ * p + j₂ * q) := by ring
      _ = (r - u + u) * s + u := by rw [h1, h2]; ring
      _ = p * q := by rw [show r - u + u = r by lia, mul_comm r s, hdivmod]
  have hA_le : A ≤ q := (by nlinarith [hp.pos]); have hB_le : B ≤ p := (by nlinarith [hq.pos])
  have hcop : p.Coprime q := (Nat.coprime_primes hp hq).mpr hpq
  have hpB : p ∣ B := hcop.dvd_of_dvd_mul_right ⟨q - A, by zify [hA_le]; linarith⟩
  have hqA : q ∣ A := hcop.symm.dvd_of_dvd_mul_right ⟨p - B, by zify [hB_le]; linarith⟩
  rcases Nat.eq_zero_or_pos A with hA0 | hApos
  · have hi1 : i₁ = 0 := by dsimp [A] at hA0; nlinarith
    have hi2 : i₂ = 0 := by dsimp [A] at hA0; nlinarith
    rw [hi1, zero_mul, zero_add] at h1; rw [hi2, zero_mul, zero_add] at h2
    exact hq.not_dvd_one ⟨j₂ - j₁, by zify [(by nlinarith [hq.pos] : j₁ ≤ j₂)]; linarith⟩
  · rcases Nat.eq_zero_or_pos B with hB0 | hBpos
    · have hj1 : j₁ = 0 := by dsimp [B] at hB0; nlinarith
      have hj2 : j₂ = 0 := by dsimp [B] at hB0; nlinarith
      rw [hj1, zero_mul, add_zero] at h1; rw [hj2, zero_mul, add_zero] at h2
      exact hp.not_dvd_one ⟨i₂ - i₁, by zify [(by nlinarith [hp.pos] : i₁ ≤ i₂)]; linarith⟩
    · have := Nat.le_of_dvd hApos hqA; have := Nat.le_of_dvd hBpos hpB; nlinarith

/-- The coefficient `[X^{p*q+r-1}]` of `A_{2001} = pqrCore p q r 2 0 0 1` is strictly negative for
all pairwise distinct primes `p, q, r`. -/
theorem coeff_pqrCore_2001_neg {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    (pqrCore p q r 2 0 0 1).coeff (p * q + r - 1) < 0 := by
  have hp2 := hp.two_le; have hq2 := hq.two_le; have hr2 := hr.two_le
  have hpq_ge6 : 6 ≤ p * q := by rcases lt_or_gt_of_ne hpq with h | h <;> nlinarith
  have hlt_pqr : p * q + r - 1 < p * q * r :=
    lt_of_lt_of_le (by lia : p * q + r - 1 < p * q + r) (by nlinarith)
  let T : Polynomial ℤ := ∑ k ∈ Finset.range r, Polynomial.X ^ k
  let G :=
    (((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
      (((PowerSeries.oneSubXPowUnit ℤ (q * r) (mul_ne_zero hq.ne_zero hr.ne_zero))⁻¹ :
        (PowerSeries ℤ)ˣ) : PowerSeries ℤ)
  rw [← coeff_polyToPowerSeries, polyToPowerSeries_pqrCore_2001 hp hq hr hpq hpr hqr,
    mul_assoc _ (((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ :
      (PowerSeries ℤ)ˣ) : PowerSeries ℤ),
    show (1 - PowerSeries.X ^ r) ^ 2 * (1 - PowerSeries.X ^ (p * q)) *
        (1 - PowerSeries.X ^ (p * q * r)) *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
          PowerSeries ℤ) ^ 2 * G =
      ((1 - PowerSeries.X ^ (p * q)) * (polyToPowerSeries (T ^ 2) * G)) *
        (1 - PowerSeries.X ^ (p * q * r)) by
      rw [map_pow, ← one_sub_X_pow_mul_inv_oneSubXPowUnit_one r]; ring,
    coeff_mul_eq_left_of_isUnitTrunc (isUnitTrunc_one_sub_X_pow hlt_pqr) le_rfl,
    coeff_one_sub_X_pow_mul, ite_eq_left (by lia : p * q ≤ p * q + r - 1),
    show p * q + r - 1 - p * q = r - 1 by lia]
  have hlow : PowerSeries.coeff (r - 1) (polyToPowerSeries (T ^ 2) * G) = (r : ℤ) := by
    rw [PowerSeries.coeff_mul, Finset.sum_eq_single (r - 1, 0)]
    · rw [coeff_polyToPowerSeries, coeff_tent_poly_sq r (r - 1),
        PowerSeries.coeff_zero_eq_constantCoeff,
        show min (r - 1 + 1) r - (r - 1 + 1 - r) = r by lia]
      simp only [G, map_mul, constantCoeff_val_inv_oneSubXPowUnit, mul_one]
    · intro a ha hne; rw [Finset.mem_antidiagonal] at ha
      have ha2 : 0 < a.2 := by by_contra h0; apply hne; ext <;> lia
      rw [coeff_geom_pr_qr_mul_zero hp.ne_zero hq.ne_zero hr.ne_zero
        fun hd ↦ absurd (Nat.le_of_dvd ha2 hd) (by lia), mul_zero]
    · exact fun h ↦ absurd (Finset.mem_antidiagonal.mpr (add_zero _)) h
  let s := (p * q) / r; let u := (p * q) % r
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h ↦
    prime_not_dvd_mul hp hq hr hpr hqr (Nat.dvd_of_mod_eq_zero h)
  have hu_lt : u < r := Nat.mod_lt _ hr.pos
  have hdivmod : s * r + u = p * q := by rw [mul_comm]; exact Nat.div_add_mod (p * q) r
  have hs1_lt : s + 1 < p * q := (by nlinarith); have hs_lt : s < p * q := (by lia)
  have hhigh : PowerSeries.coeff (p * q + r - 1) (polyToPowerSeries (T ^ 2) * G) =
      (u : ℤ) * PowerSeries.coeff ((s + 1) * r) G +
        ((r - u : ℕ) : ℤ) * PowerSeries.coeff (s * r) G := by
    rw [PowerSeries.coeff_mul]
    let P₁ : ℕ × ℕ := (u - 1, (s + 1) * r); let P₂ : ℕ × ℕ := (u - 1 + r, s * r)
    have hne : P₁ ≠ P₂ := fun h ↦ by have h1 := congrArg Prod.fst h; dsimp [P₁, P₂] at h1; lia
    rw [← Finset.sum_subset (Finset.insert_subset_iff.mpr
        ⟨(Finset.mem_antidiagonal (a := P₁)).mpr (by dsimp [P₁]; lia),
          Finset.singleton_subset_iff.mpr
            ((Finset.mem_antidiagonal (a := P₂)).mpr (by dsimp [P₂]; lia))⟩)]
    · rw [Finset.sum_pair hne]; dsimp [P₁, P₂, T]
      simp only [coeff_polyToPowerSeries, coeff_tent_poly_sq]
      rw [show min (u - 1 + 1) r - (u - 1 + 1 - r) = u by lia,
        show min (u - 1 + r + 1) r - (u - 1 + r + 1 - r) = r - u by lia]
    · intro a ha hnot; rw [Finset.mem_antidiagonal] at ha
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      by_cases ha_le : 2 * r - 1 ≤ a.1
      · rw [coeff_polyToPowerSeries]; dsimp [T]; rw [coeff_tent_poly_sq,
          show min (a.1 + 1) r - (a.1 + 1 - r) = 0 by lia, Nat.cast_zero, zero_mul]
      · by_cases hdvd : r ∣ a.2
        · rcases hdvd with ⟨k, hk⟩
          have ha_eq : a.1 + k * r = s * r + r + (u - 1) := by
            rw [mul_comm k r, ← hk, ha, ← hdivmod]; lia
          have hk_lt : k < s + 2 := Nat.lt_of_mul_lt_mul_right
            (by rw [show (s + 2) * r = s * r + 2 * r by ring]; lia : k * r < (s + 2) * r)
          have hk_gt : s + 1 < k + 2 := Nat.lt_of_mul_lt_mul_right
            (by rw [add_mul, add_mul]; lia : (s + 1) * r < (k + 2) * r)
          rcases (by lia : k = s ∨ k = s + 1) with rfl | rfl
          · exact absurd (by ext <;> lia) hnot.2
          · exact absurd (by ext <;> lia) hnot.1
        · rw [coeff_geom_pr_qr_mul_zero hp.ne_zero hq.ne_zero hr.ne_zero hdvd, mul_zero]
  obtain ⟨hc1_01, hc1_imp⟩ := coeff_geom_pr_qr_mul_le_one hp hq hr hpq hs1_lt
  obtain ⟨hc0_01, hc0_imp⟩ := coeff_geom_pr_qr_mul_le_one hp hq hr hpq hs_lt
  rw [hhigh, hlow]
  (rcases hc1_01 with h1 | h1 <;> rcases hc0_01 with h0 | h0) <;>
    first | (rw [h1, h0]; lia) |
      exact absurd ⟨hc0_imp h0, hc1_imp h1⟩ (not_both_rep_floor_div hp hq hr hpq hpr hqr)

/-- `pqrPoly p q r 2 0 0 1` does not have nonnegative coefficients. -/
theorem not_isNonnegPoly_pqrPoly_2001 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ IsNonnegPoly (pqrPoly p q r 2 0 0 1) :=
  not_isNonnegPoly_pqrPoly_of_coeff_neg (coeff_pqrCore_2001_neg hp hq hr hpq hpr hqr)

private lemma exists_coeff_pqrCore_1112_neg_of_lt {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (hp_lt_q : p < q) (hq_lt_r : q < r) :
    ∃ j < p + q, (pqrCore p q r 1 1 1 2).coeff (r + j) < 0 := by
  have hpq : p ≠ q := hp_lt_q.ne; have hpr : p ≠ r := (lt_trans hp_lt_q hq_lt_r).ne
  have hqr : q ≠ r := hq_lt_r.ne; have hp2 := hp.two_le; have hq2 := hq.two_le
  have hr2 := hr.two_le
  have hr_ge : q + 2 ≤ r := by
    have hq2' : ¬ 2 ∣ q := fun h ↦ (by lia : 2 ≠ q) (dvd_prime_eq Nat.prime_two hq h)
    have hr2' : ¬ 2 ∣ r := fun h ↦ (by lia : 2 ≠ r) (dvd_prime_eq Nat.prime_two hr h); lia
  have hbound : r + p + q - 1 < p * r := lt_of_lt_of_le (by lia : r + p + q - 1 < r + p + q)
    (by rcases eq_or_lt_of_le hp2 with rfl | _ <;> nlinarith)
  have hpq_lt : p + q - 1 < p * q := lt_of_lt_of_le (by lia : p + q - 1 < p + q) (by nlinarith)
  let Tp : Polynomial ℤ := ∑ a ∈ Finset.range p, Polynomial.X ^ a
  let Tq : Polynomial ℤ := ∑ b ∈ Finset.range q, Polynomial.X ^ b
  let F : Polynomial ℤ := Tp * Tq
  have hF_zero : ∀ k : ℕ, p + q - 1 ≤ k → F.coeff k = 0 := fun k hk ↦ by
    rw [show F = Tp * Tq by rfl, Polynomial.coeff_mul]; refine Finset.sum_eq_zero fun a ha ↦ ?_
    rw [Finset.mem_antidiagonal] at ha; simp only [Tp, Tq, coeff_geomSumPoly]; split_ifs <;> lia
  have hF_pos : ∀ k ≤ p + q - 2, 1 ≤ F.coeff k := fun k hk ↦ by
    let a₀ := min k (p - 1); rw [show F = Tp * Tq by rfl, Polynomial.coeff_mul]
    refine le_trans ?_ (Finset.single_le_sum (fun x _ ↦ by
        simp only [Tp, Tq, coeff_geomSumPoly]; split_ifs <;> lia)
      ((Finset.mem_antidiagonal (a := (a₀, k - a₀))).mpr (by dsimp [a₀]; lia)))
    simp [Tp, Tq, show a₀ < p by dsimp [a₀]; lia, show k - a₀ < q by dsimp [a₀]; lia]
  have hFG : ∀ m : ℕ,
      PowerSeries.coeff m (polyToPowerSeries F *
        (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) =
        F.coeff (m % (p * q)) := fun m ↦ by
    rw [coeff_mul_inv_oneSubXPowUnit (mul_pos hp.pos hq.pos), Finset.sum_range_succ,
      Finset.sum_eq_zero (fun i hi ↦ ?_), zero_add, coeff_polyToPowerSeries]
    · have hm := Nat.div_add_mod m (p * q)
      rw [show m - m / (p * q) * (p * q) = m % (p * q) by rw [mul_comm] at hm; lia]
    · have hge : (i + 1) * (p * q) ≤ m := le_trans
        (Nat.mul_le_mul_right _ (Finset.mem_range.mp hi)) (Nat.div_mul_le_self m (p * q))
      rw [add_mul, one_mul] at hge; rw [coeff_polyToPowerSeries]; exact hF_zero _ (by lia)
  have hndvd : ¬ p * q ∣ r := fun hd ↦ hpr (dvd_prime_eq hp hr ((dvd_mul_right p q).trans hd))
  let u := r % (p * q)
  have hu_pos : 0 < u := Nat.pos_of_ne_zero fun h ↦ hndvd (Nat.dvd_of_mod_eq_zero h)
  have hu_lt : u < p * q := Nat.mod_lt r (mul_pos hp.pos hq.pos)
  let j := if p + q - 1 ≤ u then 0 else p + q - 1 - u
  refine ⟨j, by dsimp [j]; split_ifs <;> lia, ?_⟩
  have hrj_lt_pr : r + j < p * r := by dsimp [j]; split_ifs <;> lia
  have hrj_lt_qr : r + j < q * r := lt_of_lt_of_le hrj_lt_pr (Nat.mul_le_mul_right r hp_lt_q.le)
  have hrj_lt_pqr : r + j < p * q * r := lt_of_lt_of_le hrj_lt_qr (by nlinarith [hp.pos])
  have htrunc := isUnitTrunc_mul (isUnitTrunc_mul
      (isUnitTrunc_pow (isUnitTrunc_one_sub_X_pow hrj_lt_pqr) 2)
      (isUnitTrunc_inv_oneSubXPowUnit (mul_ne_zero hp.ne_zero hr.ne_zero) hrj_lt_pr))
    (isUnitTrunc_inv_oneSubXPowUnit (mul_ne_zero hq.ne_zero hr.ne_zero) hrj_lt_qr)
  rw [← coeff_polyToPowerSeries, polyToPowerSeries_pqrCore_1112 hp hq hr hpq hpr hqr,
    show (1 - PowerSeries.X ^ p) * (1 - PowerSeries.X ^ q) * (1 - PowerSeries.X ^ r) *
        (1 - PowerSeries.X ^ (p * q * r)) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ 1 one_ne_zero)⁻¹ : (PowerSeries ℤ)ˣ) :
          PowerSeries ℤ) ^ 2 *
        (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
        (((PowerSeries.oneSubXPowUnit ℤ (q * r) (mul_ne_zero hq.ne_zero hr.ne_zero))⁻¹ :
          (PowerSeries ℤ)ˣ) : PowerSeries ℤ) =
      ((1 - PowerSeries.X ^ r) *
        (polyToPowerSeries F *
          (((PowerSeries.oneSubXPowUnit ℤ (p * q) (mul_ne_zero hp.ne_zero hq.ne_zero))⁻¹ :
            (PowerSeries ℤ)ˣ) : PowerSeries ℤ))) *
        ((1 - PowerSeries.X ^ (p * q * r)) ^ 2 *
          (((PowerSeries.oneSubXPowUnit ℤ (p * r) (mul_ne_zero hp.ne_zero hr.ne_zero))⁻¹ :
            (PowerSeries ℤ)ˣ) : PowerSeries ℤ) *
          (((PowerSeries.oneSubXPowUnit ℤ (q * r) (mul_ne_zero hq.ne_zero hr.ne_zero))⁻¹ :
            (PowerSeries ℤ)ˣ) : PowerSeries ℤ)) by
      rw [show F = Tp * Tq by rfl, map_mul, ← one_sub_X_pow_mul_inv_oneSubXPowUnit_one p,
        ← one_sub_X_pow_mul_inv_oneSubXPowUnit_one q]; ring,
    coeff_mul_eq_left_of_isUnitTrunc htrunc le_rfl, coeff_one_sub_X_pow_mul,
    ite_eq_left (by lia : r ≤ r + j), show r + j - r = j by lia, hFG (r + j), hFG j,
    Nat.mod_eq_of_lt (by dsimp [j]; split_ifs <;> lia : j < p * q)]
  have hF_mod : F.coeff ((r + j) % (p * q)) = 0 := by
    refine hF_zero _ ?_; dsimp [j, u]; split_ifs with hle
    · simp only [add_zero]; exact hle
    · rw [Nat.add_mod, Nat.mod_eq_of_lt (by lia : p + q - 1 - r % (p * q) < p * q),
        Nat.mod_eq_of_lt (by lia : r % (p * q) + (p + q - 1 - r % (p * q)) < p * q)]; lia
  rw [hF_mod, zero_sub]; linarith [hF_pos j (by dsimp [j]; split_ifs <;> lia)]

/-- `A_{1112} = pqrCore p q r 1 1 1 2` has a negative coefficient for all pairwise distinct
primes `p, q, r`. -/
theorem exists_coeff_pqrCore_1112_neg {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ∃ k : ℕ, (pqrCore p q r 1 1 1 2).coeff k < 0 := by
  wlog hpq_lt : p < q generalizing p q
  · rw [← pqrCore_swap_pq]
    exact this hq hp hpq.symm hqr hpr (lt_of_le_of_ne (not_lt.mp hpq_lt) hpq.symm)
  rcases lt_or_gt_of_ne hqr with hqr_lt | hrq_lt
  · obtain ⟨j, _, hj⟩ := exists_coeff_pqrCore_1112_neg_of_lt hp hq hr hpq_lt hqr_lt
    exact ⟨r + j, hj⟩
  · rcases lt_or_gt_of_ne hpr with hpr_lt | hrp_lt
    · rw [← pqrCore_swap_qr]
      obtain ⟨j, _, hj⟩ := exists_coeff_pqrCore_1112_neg_of_lt hp hr hq hpr_lt hrq_lt
      exact ⟨q + j, hj⟩
    · rw [← pqrCore_swap_qr, ← pqrCore_swap_pq]
      obtain ⟨j, _, hj⟩ := exists_coeff_pqrCore_1112_neg_of_lt hr hp hq hrp_lt hpq_lt
      exact ⟨q + j, hj⟩

/-- `pqrPoly p q r 1 1 1 2` does not have nonnegative coefficients. -/
theorem not_isNonnegPoly_pqrPoly_1112 {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) :
    ¬ IsNonnegPoly (pqrPoly p q r 1 1 1 2) :=
  let ⟨_, hk⟩ := exists_coeff_pqrCore_1112_neg hp hq hr hpq hpr hqr
  not_isNonnegPoly_pqrPoly_of_coeff_neg hk

end Papers.arxiv_2408_10331
