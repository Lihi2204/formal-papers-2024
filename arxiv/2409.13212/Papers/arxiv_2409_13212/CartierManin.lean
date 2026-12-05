module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shushi Harashita, Yuya Yamamoto, "The
   multiplicity-one theorem for the superspeciality of curves of genus two", arXiv:2409.13212,
   https://arxiv.org/abs/2409.13212. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Papers.arxiv_2409_13212.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.CharP.Basic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cartier–Manin Coefficients and Truncated Lauricella Polynomials

Explicit binomial expansion of the genus-two Cartier–Manin entries $c_k$, the Ohashi–Harashita
formula expressing $c_{ip - j}$ in $\mathbb{F}_p[z_1, z_2, z_3]$ as a scalar multiple of the
truncated Lauricella polynomial $\widetilde{\mathcal{F}}_{i, j}$, the prefactor simplification
$(c'; d') / (a'; d') \equiv (-1)^{(p-1)/2} j / i \pmod{p}$, and degree/linear-independence
properties of the Cartier–Manin generators.

## Source correspondence

- `Proof_ver.tex:744-745`: `not_dvd_den_truncPrefactorQ`, `not_dvd_den_truncCoeffQ`.
- `Fact` (`Proof_ver.tex:751-758`, Ohashi–Harashita): `cartierManinCoeff_eq_truncPrefactor_mul`.
- `eq:Const_OH` (`Proof_ver.tex:761-764`): `truncPrefactorQ_eq_doubleFactorial`.
- `lem:simplification` (`Proof_ver.tex:766-867`): `ratToZMod_truncPrefactorQ`,
  `cartierManinCoeff_eq_smul_truncLauricella`.
- Degree bounds and linear independence for `lem:same_j`:
  `degreeOf_cartierManinCoeff_le`, `cartierManinCoeff_linearIndependent_same_j`.
-/

@[expose] public section

namespace Papers.arxiv_2409_13212

open MvPolynomial Finsupp

section RatToZMod

private theorem zmod_natCast_ne_zero {p n : ℕ} [Fact p.Prime] (h : ¬ p ∣ n) :
    (n : ZMod p) ≠ 0 := by rwa [Ne, ZMod.natCast_eq_zero_iff]

private theorem zmod_intCast_ne_zero {p : ℕ} [Fact p.Prime] {a : ℤ} (h : ¬ (p : ℤ) ∣ a) :
    (a : ZMod p) ≠ 0 := by rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]

private theorem rat_num_mul_eq {q : ℚ} {a b : ℤ} (h : q * b = a) :
    q.num * b = a * (q.den : ℤ) := by
  exact_mod_cast
    (show (q.num : ℚ) * b = a * q.den by rw [← Rat.mul_den_eq_num, mul_right_comm, h])

private theorem not_dvd_int_den_mul {p : ℕ} [Fact p.Prime] {a b : ℚ}
    (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) : ¬ (p : ℤ) ∣ (a.den : ℤ) * (b.den : ℤ) := fun h ↦
  ((Nat.prime_iff_prime_int.mp Fact.out).dvd_or_dvd h).elim
    (fun h1 ↦ ha (Int.natCast_dvd_natCast.mp h1)) (fun h2 ↦ hb (Int.natCast_dvd_natCast.mp h2))

/-- If `q * b = a` for integers `a, b` with `p ∤ b`, then `q` is `p`-integral (`p ∤ q.den`). -/
theorem not_dvd_den_of_mul_eq {p : ℕ} [Fact p.Prime] {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (h : q * b = a) : ¬ p ∣ q.den := fun hp_den ↦ by
  have hdvd : (p : ℤ) ∣ q.num * b :=
    rat_num_mul_eq h ▸ dvd_mul_of_dvd_right (Int.natCast_dvd_natCast.mpr hp_den) a
  have hp_num := ((Nat.prime_iff_prime_int.mp Fact.out).dvd_or_dvd hdvd).resolve_right hb
  exact (Fact.out : p.Prime).not_dvd_one
    (q.reduced ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hp_num) hp_den)

/-- If `q * b = a` for integers `a, b` with `p ∤ b`, then `ratToZMod p q = a / b` in `ZMod p`. -/
theorem ratToZMod_eq_of_mul_eq {p : ℕ} [Fact p.Prime] {q : ℚ} {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (h : q * b = a) : ratToZMod p q = (a : ZMod p) / (b : ZMod p) := by
  have hq_zmod := congrArg (Int.cast : ℤ → ZMod p) (rat_num_mul_eq h); push_cast at hq_zmod
  rw [ratToZMod_eq_div, div_eq_div_iff (zmod_natCast_ne_zero (not_dvd_den_of_mul_eq hb h))
    (zmod_intCast_ne_zero hb)]; exact hq_zmod

/-- Reduction of `0 : ℚ` to `ZMod p` is `0`. -/
@[simp] theorem ratToZMod_zero (p : ℕ) : ratToZMod p 0 = 0 := by simp [ratToZMod_def]

/-- Reduction of `1 : ℚ` to `ZMod p` is `1`. -/
@[simp] theorem ratToZMod_one (p : ℕ) [Fact p.Prime] :
    ratToZMod p 1 = 1 := by simp [ratToZMod_def]

/-- Reduction of a natural number cast to `ℚ` agrees with its cast to `ZMod p`. -/
@[simp] theorem ratToZMod_natCast (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ratToZMod p m = (m : ZMod p) := by simp [ratToZMod_def]

/-- Reduction of an integer cast to `ℚ` agrees with its cast to `ZMod p`. -/
@[simp] theorem ratToZMod_intCast (p : ℕ) [Fact p.Prime] (m : ℤ) :
    ratToZMod p m = (m : ZMod p) := by simp [ratToZMod_def]

/-- Reduction modulo `p` commutes with negation on `ℚ`. -/
@[simp] theorem ratToZMod_neg (p : ℕ) (a : ℚ) : ratToZMod p (-a) = -ratToZMod p a := by
  simp [ratToZMod_def, neg_mul]

private theorem mul_mul_den_eq (a b : ℚ) :
    (a * b) * ((a.den : ℤ) * (b.den : ℤ) : ℤ) = (a.num * b.num : ℤ) := by
  push_cast; rw [← Rat.mul_den_eq_num a, ← Rat.mul_den_eq_num b]; ring

/-- Reduction modulo `p` is additive on `p`-integral rationals. -/
theorem ratToZMod_add {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ratToZMod p (a + b) = ratToZMod p a + ratToZMod p b := by
  have hmul : (a + b) * ((a.den : ℤ) * (b.den : ℤ) : ℤ) =
      (a.num * (b.den : ℤ) + b.num * (a.den : ℤ) : ℤ) := by
    push_cast; rw [← Rat.mul_den_eq_num a, ← Rat.mul_den_eq_num b]; ring
  rw [ratToZMod_eq_of_mul_eq (not_dvd_int_den_mul ha hb) hmul, ratToZMod_eq_div, ratToZMod_eq_div]
  have := zmod_natCast_ne_zero ha; have := zmod_natCast_ne_zero hb; push_cast; field_simp

/-- Reduction modulo `p` preserves subtraction on `p`-integral rationals. -/
theorem ratToZMod_sub {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ratToZMod p (a - b) = ratToZMod p a - ratToZMod p b := by
  rw [sub_eq_add_neg, ratToZMod_add ha (by simpa using hb), ratToZMod_neg, sub_eq_add_neg]

/-- The product of two `p`-integral rationals is `p`-integral. -/
theorem not_dvd_den_mul {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ¬ p ∣ (a * b).den :=
  not_dvd_den_of_mul_eq (not_dvd_int_den_mul ha hb) (mul_mul_den_eq a b)

/-- Reduction modulo `p` is multiplicative on `p`-integral rationals. -/
theorem ratToZMod_mul {p : ℕ} [Fact p.Prime] {a b : ℚ} (ha : ¬ p ∣ a.den) (hb : ¬ p ∣ b.den) :
    ratToZMod p (a * b) = ratToZMod p a * ratToZMod p b := by
  rw [ratToZMod_eq_of_mul_eq (not_dvd_int_den_mul ha hb) (mul_mul_den_eq a b),
    ratToZMod_eq_div, ratToZMod_eq_div]
  have := zmod_natCast_ne_zero ha; have := zmod_natCast_ne_zero hb; push_cast; field_simp

/-- Reduction modulo `p` of a quotient of natural numbers with `p ∤ b`. -/
theorem ratToZMod_div_of_nat {p : ℕ} [Fact p.Prime] {a b : ℕ} (hb : ¬ p ∣ b) :
    ratToZMod p ((a : ℚ) / b) = (a : ZMod p) / (b : ZMod p) := by
  simpa using ratToZMod_eq_of_mul_eq (a := (a : ℤ)) (b := (b : ℤ))
    (fun h ↦ hb (Int.natCast_dvd_natCast.mp h))
    (by push_cast; exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr fun h ↦ hb (h ▸ dvd_zero p)))

/-- The inverse of a rational with nonzero reduction mod `p` is `p`-integral. -/
theorem not_dvd_den_inv {p : ℕ} [Fact p.Prime] {a : ℚ} (h0 : ratToZMod p a ≠ 0) :
    ¬ p ∣ a⁻¹.den := by
  have hnum : ¬ (p : ℤ) ∣ a.num := fun h ↦
    h0 (by rw [ratToZMod_eq_div, (ZMod.intCast_zmod_eq_zero_iff_dvd a.num p).mpr h, zero_div])
  refine not_dvd_den_of_mul_eq (a := (a.den : ℤ)) (b := a.num) hnum ?_
  push_cast; rw [← Rat.mul_den_eq_num, ← mul_assoc, inv_mul_cancel₀ (fun h ↦ hnum (by simp [h])),
    one_mul]

end RatToZMod

section BinomialExpansion

private theorem multiDeg_eq (n : Fin 3 →₀ ℕ) : multiDeg n = n 0 + n 1 + n 2 := by
  rw [multiDeg_eq_sum, Fin.sum_univ_three]

private theorem rosenhainPoly_eq (R : Type*) [CommRing R] (g : ℕ) :
    rosenhainPoly R g = Polynomial.X * (Polynomial.X - 1) *
      ∏ k : Fin (2 * g - 1), (Polynomial.X - Polynomial.C (MvPolynomial.X k)) := rfl

private theorem cartierManinCoeff_eq (R : Type*) [CommRing R] (p g k : ℕ) :
    cartierManinCoeff R p g k = ((rosenhainPoly R g) ^ ((p - 1) / 2)).coeff k := rfl

private theorem truncParamD_eq (p : ℕ) (i j : Fin 2) :
    truncParamD p i j = (p - 1) / 2 * 5 + (j.val + 1) - (i.val + 1) * p := rfl

private theorem poly_sub_C_pow {A : Type*} [CommRing A] (a : A) (e : ℕ) :
    (Polynomial.X - Polynomial.C a) ^ e =
      ∑ m ∈ Finset.range (e + 1),
        Polynomial.C ((-a) ^ m * (Nat.choose e m : A)) * Polynomial.X ^ (e - m) := by
  rw [sub_eq_add_neg, add_comm, ← Polynomial.C_neg, add_pow]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [← Polynomial.C_pow, ← Polynomial.C_eq_natCast, Polynomial.C_mul]; ring

private theorem toMultiIndex_eq_iff (a b c : ℕ) (n : Fin 3 →₀ ℕ) :
    toMultiIndex (a, b, c) = n ↔ a = n 0 ∧ b = n 1 ∧ c = n 2 := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg (· 0) h, by simpa using congrArg (· 1) h,
    by simpa using congrArg (· 2) h⟩, fun ⟨h0, h1, h2⟩ ↦ ?_⟩
  subst h0; subst h1; subst h2; ext r; fin_cases r <;> simp

private theorem rosenhainPoly_genus2_pow (R : Type*) [CommRing R] (e : ℕ) :
    (rosenhainPoly R 2) ^ e =
      ∑ n₀ ∈ Finset.range (e + 1), ∑ n₁ ∈ Finset.range (e + 1),
      ∑ n₂ ∈ Finset.range (e + 1), ∑ n₃ ∈ Finset.range (e + 1),
        Polynomial.C (MvPolynomial.monomial (toMultiIndex (n₁, n₂, n₃))
          ((-1 : R) ^ (n₀ + n₁ + n₂ + n₃) * (Nat.choose e n₀ : R) *
            (Nat.choose e n₁ : R) * (Nat.choose e n₂ : R) * (Nat.choose e n₃ : R))) *
        Polynomial.X ^ (e + (e - n₀) + (e - n₁) + (e - n₂) + (e - n₃)) := by
  rw [show (rosenhainPoly R 2) ^ e =
      (Polynomial.X - Polynomial.C (1 : MvPolynomial (Fin 3) R)) ^ e *
        ((Polynomial.X - Polynomial.C (MvPolynomial.X 0)) ^ e *
        ((Polynomial.X - Polynomial.C (MvPolynomial.X 1)) ^ e *
        ((Polynomial.X - Polynomial.C (MvPolynomial.X 2)) ^ e * Polynomial.X ^ e))) by
      rw [rosenhainPoly_eq, Fin.prod_univ_three, ← map_one Polynomial.C]
      simp only [mul_pow]; ring,
    poly_sub_C_pow, poly_sub_C_pow, poly_sub_C_pow, poly_sub_C_pow, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n₀ _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun n₁ _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun n₂ _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n₃ _ ↦ ?_
  have hneg : ∀ (r : Fin 3) (m : ℕ), (-MvPolynomial.X r : MvPolynomial (Fin 3) R) ^ m =
      MvPolynomial.C ((-1 : R) ^ m) * MvPolynomial.X r ^ m := fun r m ↦ by
    rw [neg_eq_neg_one_mul, mul_pow, ← map_one MvPolynomial.C, ← map_neg, ← map_pow]
  rw [← mul_one ((-1 : R) ^ _ * _ * _ * _ * _), ← MvPolynomial.C_mul_monomial,
    ← show (MvPolynomial.X 0 : MvPolynomial (Fin 3) R) ^ n₁ * MvPolynomial.X 1 ^ n₂ *
      MvPolynomial.X 2 ^ n₃ = MvPolynomial.monomial (toMultiIndex (n₁, n₂, n₃)) (1 : R) by
        simp only [MvPolynomial.X_pow_eq_monomial, monomial_mul_monomial, one_mul]; rfl,
    hneg 0 n₁, hneg 1 n₂, hneg 2 n₃]
  simp only [pow_add, map_mul, map_pow, map_neg, map_one, map_natCast]; ring

/-- Explicit binomial formula for the coefficient of a monomial `n` in the genus-two
Cartier–Manin polynomial `cartierManinCoeff R p 2 k`. -/
theorem coeff_cartierManinCoeff_genus2 (R : Type*) [CommRing R] (p k : ℕ) (n : Fin 3 →₀ ℕ) :
    (cartierManinCoeff R p 2 k).coeff n =
      if (∀ r : Fin 3, n r ≤ (p - 1) / 2) ∧ k + multiDeg n ≤ 5 * ((p - 1) / 2) ∧
          5 * ((p - 1) / 2) ≤ k + multiDeg n + (p - 1) / 2 then
        (-1 : R) ^ (5 * ((p - 1) / 2) - k) *
          (Nat.choose ((p - 1) / 2) (5 * ((p - 1) / 2) - k - multiDeg n) : R) *
          ∏ r : Fin 3, (Nat.choose ((p - 1) / 2) (n r) : R)
      else 0 := by
  rw [cartierManinCoeff_eq]; set e := (p - 1) / 2
  rw [rosenhainPoly_genus2_pow, ← Polynomial.lcoeff_apply]
  simp only [map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow, coeff_sum]
  have hterm : ∀ n₀ n₁ n₂ n₃,
      (if k = e + (e - n₀) + (e - n₁) + (e - n₂) + (e - n₃) then
        MvPolynomial.monomial (toMultiIndex (n₁, n₂, n₃))
          ((-1 : R) ^ (n₀ + n₁ + n₂ + n₃) * (Nat.choose e n₀ : R) * (Nat.choose e n₁ : R) *
            (Nat.choose e n₂ : R) * (Nat.choose e n₃ : R)) else 0).coeff n =
      if n₁ = n 0 then if n₂ = n 1 then if n₃ = n 2 then
        if k = e + (e - n₀) + (e - n₁) + (e - n₂) + (e - n₃) then
          (-1 : R) ^ (n₀ + n₁ + n₂ + n₃) * (Nat.choose e n₀ : R) * (Nat.choose e n₁ : R) *
            (Nat.choose e n₂ : R) * (Nat.choose e n₃ : R)
        else 0 else 0 else 0 else 0 := fun n₀ n₁ n₂ n₃ ↦ by
    by_cases hk : k = e + (e - n₀) + (e - n₁) + (e - n₂) + (e - n₃)
    · simp only [hk, ↓reduceIte, MvPolynomial.coeff_monomial, toMultiIndex_eq_iff]
      split_ifs <;> tauto
    · simp only [hk, ↓reduceIte, AddMonoidAlgebra.coeff_zero]; split_ifs <;> rfl
  simp only [hterm, Finset.sum_ite_eq', Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.mem_range]
  have hbd_iff : (∀ r : Fin 3, n r ≤ e) ↔ n 0 < e + 1 ∧ n 1 < e + 1 ∧ n 2 < e + 1 :=
    ⟨fun h ↦ ⟨Nat.lt_succ_of_le (h 0), Nat.lt_succ_of_le (h 1), Nat.lt_succ_of_le (h 2)⟩,
      fun ⟨h0, h1, h2⟩ r ↦ by
        fin_cases r; exacts [Nat.le_of_lt_succ h0, Nat.le_of_lt_succ h1, Nat.le_of_lt_succ h2]⟩
  by_cases hbd : ∀ r : Fin 3, n r ≤ e
  · rcases hbd_iff.mp hbd with ⟨h0, h1, h2⟩
    simp only [h0, h1, h2, ↓reduceIte]
    have hb0 := hbd 0; have hb1 := hbd 1; have hb2 := hbd 2; have hmd := multiDeg_eq n
    by_cases hkr : k + multiDeg n ≤ 5 * e ∧ 5 * e ≤ k + multiDeg n + e
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hbd, hkr⟩ h,
        Finset.sum_eq_single (5 * e - k - multiDeg n)]
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (by omega) h),
          show 5 * e - k - multiDeg n + n 0 + n 1 + n 2 = 5 * e - k by omega,
          Fin.prod_univ_three]; ring
      · intro n₀ hn₀ hne; have := Nat.le_of_lt_succ (Finset.mem_range.mp hn₀)
        exact ite_eq_right_iff.mpr fun hk ↦ absurd (by omega) hne
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hkr]
      refine Finset.sum_eq_zero fun n₀ hn₀ ↦ ?_
      have := Nat.le_of_lt_succ (Finset.mem_range.mp hn₀)
      exact ite_eq_right_iff.mpr fun hk ↦ absurd (by constructor <;> omega) hkr
  · simp only [hbd, false_and, ↓reduceIte]
    split_ifs with h0 h1 h2 <;> try rfl
    exact absurd (hbd_iff.mpr ⟨h0, h1, h2⟩) hbd

private theorem odd_prime_two_mul_half {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    2 * ((p - 1) / 2) + 1 = p ∧ 3 ≤ p := by
  have := (Fact.out : p.Prime).eq_two_or_odd.resolve_left hp2
  have := (Fact.out : p.Prime).two_le; exact ⟨by omega, by omega⟩

private theorem truncParamD_eq_five_mul_sub {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i j : Fin 2) :
    truncParamD p i j = 5 * ((p - 1) / 2) - ((i.val + 1) * p - (j.val + 1)) ∧
      (i.val + 1) * p - (j.val + 1) ≤ 5 * ((p - 1) / 2) := by
  obtain ⟨h2e, hge3⟩ := odd_prime_two_mul_half hp2
  fin_cases i <;> fin_cases j <;> simp only [truncParamD_eq] <;> omega

/-- Coefficients of `c_{ip - j}` vanish outside the truncation support `truncSupport p i j`. -/
theorem coeff_cartierManinCoeff_eq_zero_of_not_mem (R : Type*) [CommRing R]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {i j : Fin 2} {n : Fin 3 →₀ ℕ}
    (hn : n ∉ truncSupport p i j) :
    (cartierManinCoeff R p 2 ((i.val + 1) * p - (j.val + 1))).coeff n = 0 := by
  rw [coeff_cartierManinCoeff_genus2]
  obtain ⟨hd, hk_le⟩ := truncParamD_eq_five_mul_sub hp2 i j
  exact ite_eq_right_iff.mpr fun ⟨hbd, hlo, hhi⟩ ↦
    absurd (mem_truncSupport_iff.mpr ⟨hbd, by omega, by omega⟩) hn

/-- Explicit binomial formula for the coefficients of `c_{ip - j}` inside `truncSupport p i j`. -/
theorem coeff_cartierManinCoeff_of_mem (R : Type*) [CommRing R]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {i j : Fin 2} {n : Fin 3 →₀ ℕ}
    (hn : n ∈ truncSupport p i j) :
    (cartierManinCoeff R p 2 ((i.val + 1) * p - (j.val + 1))).coeff n =
      (-1 : R) ^ truncParamD p i j *
        (Nat.choose ((p - 1) / 2) (truncParamD p i j - multiDeg n) : R) *
        ∏ r : Fin 3, (Nat.choose ((p - 1) / 2) (n r) : R) := by
  rcases mem_truncSupport_iff.mp hn with ⟨hbd, hlo, hhi⟩
  obtain ⟨hd, hk_le⟩ := truncParamD_eq_five_mul_sub hp2 i j
  rw [coeff_cartierManinCoeff_genus2,
    ite_eq_left_iff.mpr fun h ↦ absurd ⟨hbd, by omega, by omega⟩ h, ← hd]

end BinomialExpansion

section PrefactorSimplification

private theorem poch_eq_prod {R : Type*} [CommSemiring R] (x : R) (k : ℕ) :
    poch x k = ∏ t ∈ Finset.range k, (x + t) := by
  induction k with | zero => simp | succ m ih => rw [poch_succ, ih, Finset.prod_range_succ]

private theorem poch_add {R : Type*} [CommSemiring R] (x : R) (m k : ℕ) :
    poch x (m + k) = poch x m * poch (x + m) k := by
  rw [poch_eq_prod, poch_eq_prod, poch_eq_prod, Finset.prod_range_add]
  congr 1; exact Finset.prod_congr rfl fun t _ ↦ by push_cast; ring

private theorem poch_pos_of_pos {x : ℚ} (hx : 0 < x) (k : ℕ) : 0 < poch x k := by
  induction k with | zero => simp | succ m ih => rw [poch_succ]; positivity

private theorem poch_two (d : ℕ) : poch (2 : ℚ) d = ((d + 1).factorial : ℚ) := by
  have h := poch_succ_left (1 : ℚ) d
  rw [poch_one, one_mul, (by norm_num : (1 : ℚ) + 1 = 2)] at h; exact h.symm

private theorem doubleFactorial_two_mul_sub_one : ∀ m : ℕ,
    (2 * m - 1).doubleFactorial = ∏ t ∈ Finset.range m, (2 * t + 1)
  | 0 => by simp
  | 1 => by simp
  | r + 2 => by
    rw [show 2 * (r + 2) - 1 = (2 * (r + 1) - 1) + 2 by omega, Nat.doubleFactorial_add_two,
      show (2 * (r + 1) - 1) + 2 = 2 * (r + 1) + 1 by omega,
      doubleFactorial_two_mul_sub_one (r + 1), mul_comm, ← Finset.prod_range_succ]

private theorem poch_half (d : ℕ) :
    poch (1 / 2 : ℚ) d = ((2 * d - 1).doubleFactorial : ℚ) / (2 : ℚ) ^ d := by
  rw [poch_eq_prod, doubleFactorial_two_mul_sub_one]; push_cast
  rw [eq_div_iff (pow_ne_zero d (by norm_num : (2 : ℚ) ≠ 0)),
    show (2 : ℚ) ^ d = ∏ _t ∈ Finset.range d, (2 : ℚ) by simp, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun t _ ↦ by ring

private theorem poch_three_halves (d : ℕ) :
    poch (3 / 2 : ℚ) d = ((2 * d + 1).doubleFactorial : ℚ) / (2 : ℚ) ^ d := by
  have h := poch_succ_left (1 / 2 : ℚ) d
  rw [poch_half (d + 1), (by norm_num : (1 / 2 : ℚ) + 1 = 3 / 2),
    show 2 * (d + 1) - 1 = 2 * d + 1 by omega, pow_succ'] at h
  have : (2 : ℚ) ^ d ≠ 0 := pow_ne_zero d (by norm_num); field_simp at h ⊢; linarith

private theorem truncPrefactorQ_eq (p : ℕ) (i j : Fin 2) :
    truncPrefactorQ p i j =
      poch (truncParamC j) (truncParamD p i j) / poch (truncParamA j) (truncParamD p i j) := rfl

/-- Double-factorial formula for the Ohashi–Harashita rational prefactor `(c'; d') / (a'; d')`. -/
theorem truncPrefactorQ_eq_doubleFactorial {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i j : Fin 2) :
    truncPrefactorQ p i j =
      (((p * (5 - 2 * (i.val + 1)) - 1).doubleFactorial : ℚ) /
        ((p * (5 - 2 * (i.val + 1)) - 2).doubleFactorial : ℚ)) *
      ((j.val + 1 : ℚ) / 2) := by
  obtain ⟨h2e, hge3⟩ := odd_prime_two_mul_half hp2; rw [truncPrefactorQ_eq]
  have hpos : ∀ k : ℕ, (k.doubleFactorial : ℚ) ≠ 0 :=
    fun k ↦ Nat.cast_ne_zero.mpr (Nat.doubleFactorial_pos k).ne'
  have h2p : ∀ k : ℕ, (2 : ℚ) ^ k ≠ 0 := fun k ↦ pow_ne_zero k (by norm_num)
  fin_cases j
  · simp only [Fin.zero_eta, Fin.isValue, truncParamC_zero, truncParamA_zero, poch_two,
      poch_three_halves, Nat.cast_zero, zero_add]
    rw [← show 2 * (truncParamD p i 0 + 1) = p * (5 - 2 * (i.val + 1)) - 1 by
        fin_cases i <;> simp only [truncParamD_eq] <;> omega,
      ← show 2 * truncParamD p i 0 + 1 = p * (5 - 2 * (i.val + 1)) - 2 by
        fin_cases i <;> simp only [truncParamD_eq] <;> omega, Nat.doubleFactorial_two_mul]
    push_cast; rw [pow_succ']
    have := hpos (2 * truncParamD p i 0 + 1); have := h2p (truncParamD p i 0); field_simp
  · simp only [Fin.mk_one, Fin.isValue, truncParamC_one, truncParamA_one, poch_one, poch_half,
      Nat.cast_one]
    rw [← show 2 * truncParamD p i 1 = p * (5 - 2 * (i.val + 1)) - 1 by
        fin_cases i <;> simp only [truncParamD_eq] <;> omega,
      ← show 2 * truncParamD p i 1 - 1 = p * (5 - 2 * (i.val + 1)) - 2 by
        fin_cases i <;> simp only [truncParamD_eq] <;> omega, Nat.doubleFactorial_two_mul]
    push_cast; have := hpos (2 * truncParamD p i 1 - 1); have := h2p (truncParamD p i 1)
    field_simp; norm_num

private theorem not_dvd_den_div_of_nat {p a b : ℕ} [Fact p.Prime] (hb : ¬ p ∣ b) :
    ¬ p ∣ ((a : ℚ) / b).den :=
  not_dvd_den_of_mul_eq (a := (a : ℤ)) (b := (b : ℤ))
    (fun h ↦ hb (Int.natCast_dvd_natCast.mp h)) (by
      push_cast; exact div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr fun h0 ↦ hb (h0 ▸ dvd_zero p)))

private theorem not_dvd_doubleFactorial_sub_one_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ p ∣ (p - 1).doubleFactorial ∧ ¬ p ∣ (p - 2).doubleFactorial := by
  obtain ⟨_, hge3⟩ := odd_prime_two_mul_half hp2
  have hfac : ¬ p ∣ (p - 1).factorial := by rw [(Fact.out : p.Prime).dvd_factorial]; omega
  have h := Nat.factorial_eq_mul_doubleFactorial (p - 2)
  rw [show p - 2 + 1 = p - 1 by omega] at h; rw [h] at hfac
  exact ⟨fun hd ↦ hfac (dvd_mul_of_dvd_left hd _), fun hd ↦ hfac (dvd_mul_of_dvd_right hd _)⟩

private theorem zmod_doubleFactorial_sub_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ((p - 1).doubleFactorial : ZMod p) =
      (-1 : ZMod p) ^ ((p - 1) / 2) * ((p - 2).doubleFactorial : ZMod p) := by
  obtain ⟨h2e, hge3⟩ := odd_prime_two_mul_half hp2; set e := (p - 1) / 2
  rw [show p - 1 = 2 * e by omega, show p - 2 = 2 * e - 1 by omega,
    Nat.doubleFactorial_eq_prod_even, doubleFactorial_two_mul_sub_one]; push_cast
  rw [← Finset.prod_range_reflect (fun t ↦ (2 * (t + 1) : ZMod p)) e,
    show (-1 : ZMod p) ^ e = ∏ _t ∈ Finset.range e, (-1 : ZMod p) by simp,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun t ht ↦ ?_
  have := Finset.mem_range.mp ht
  have hsum : ((2 * (e - 1 - t + 1) : ℕ) : ZMod p) + ((2 * t + 1 : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_add, show 2 * (e - 1 - t + 1) + (2 * t + 1) = p by omega, ZMod.natCast_self]
  have hneg := eq_neg_of_add_eq_zero_left hsum; push_cast at hneg ⊢; rw [hneg]; ring

private theorem doubleFactorial_ratio_three_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ p ∣ (((3 * p - 1).doubleFactorial : ℚ) / ((3 * p - 2).doubleFactorial : ℚ)).den ∧
      ratToZMod p (((3 * p - 1).doubleFactorial : ℚ) / ((3 * p - 2).doubleFactorial : ℚ)) =
        2 * (-1 : ZMod p) ^ ((p - 1) / 2) := by
  obtain ⟨h2e, hge3⟩ := odd_prime_two_mul_half hp2; set e := (p - 1) / 2
  set N := 2 * (p - 1).doubleFactorial * (∏ t ∈ Finset.range e, (1 * p + (2 * t + 1))) *
    (∏ t ∈ Finset.range e, (2 * p + 2 * (t + 1)))
  set D := (p - 2).doubleFactorial * (∏ t ∈ Finset.range e, (1 * p + 2 * (t + 1))) *
    (∏ t ∈ Finset.range e, (2 * p + (2 * t + 1)))
  have hN : (3 * p - 1).doubleFactorial = p * N := by
    simp only [N]; rw [show 3 * p - 1 = 2 * (e + e + 1 + e) by omega,
      Nat.doubleFactorial_eq_prod_even, Finset.prod_range_add, Finset.prod_range_succ,
      Finset.prod_range_add, show p - 1 = 2 * e by omega, Nat.doubleFactorial_eq_prod_even,
      Finset.prod_congr rfl (fun t _ ↦ show 2 * (e + t + 1) = 1 * p + (2 * t + 1) by omega),
      Finset.prod_congr rfl
        (fun t _ ↦ show 2 * (e + e + 1 + t + 1) = 2 * p + 2 * (t + 1) by omega),
      show 2 * (e + e + 1) = 2 * p by omega]; ring
  have hD : (3 * p - 2).doubleFactorial = p * D := by
    simp only [D]; rw [show 3 * p - 2 = 2 * (e + 1 + e + e) - 1 by omega,
      doubleFactorial_two_mul_sub_one, Finset.prod_range_add, Finset.prod_range_add,
      Finset.prod_range_succ, show p - 2 = 2 * e - 1 by omega, doubleFactorial_two_mul_sub_one,
      Finset.prod_congr rfl (fun t _ ↦ show 2 * (e + 1 + t) + 1 = 1 * p + 2 * (t + 1) by omega),
      Finset.prod_congr rfl
        (fun t _ ↦ show 2 * (e + 1 + e + t) + 1 = 2 * p + (2 * t + 1) by omega),
      show 2 * e + 1 = p by omega]; ring
  have hme (c : ℕ) : ((∏ t ∈ Finset.range e, (c * p + 2 * (t + 1)) : ℕ) : ZMod p) =
      ((p - 1).doubleFactorial : ZMod p) := by
    rw [show p - 1 = 2 * e by omega, Nat.doubleFactorial_eq_prod_even]
    push_cast; exact Finset.prod_congr rfl fun t _ ↦ by simp
  have hmo (c : ℕ) : ((∏ t ∈ Finset.range e, (c * p + (2 * t + 1)) : ℕ) : ZMod p) =
      ((p - 2).doubleFactorial : ZMod p) := by
    rw [show p - 2 = 2 * e - 1 by omega, doubleFactorial_two_mul_sub_one]
    push_cast; exact Finset.prod_congr rfl fun t _ ↦ by simp
  have hNz : (N : ZMod p) = 2 * ((p - 1).doubleFactorial : ZMod p) *
      ((p - 2).doubleFactorial : ZMod p) * ((p - 1).doubleFactorial : ZMod p) := by
    simp only [N, Nat.cast_mul, Nat.cast_ofNat]; rw [hmo 1, hme 2]
  have hDz : (D : ZMod p) = ((p - 2).doubleFactorial : ZMod p) *
      ((p - 1).doubleFactorial : ZMod p) * ((p - 2).doubleFactorial : ZMod p) := by
    simp only [D, Nat.cast_mul]; rw [hme 1, hmo 2]
  obtain ⟨hnd1, hnd2⟩ := not_dvd_doubleFactorial_sub_one_two hp2
  have h1ne := zmod_natCast_ne_zero hnd1; have h2ne := zmod_natCast_ne_zero hnd2
  have hD_ndvd : ¬ p ∣ D := fun h ↦
    (mul_ne_zero (mul_ne_zero h2ne h1ne) h2ne) (hDz ▸ (ZMod.natCast_eq_zero_iff D p).mpr h)
  rw [show ((3 * p - 1).doubleFactorial : ℚ) / ((3 * p - 2).doubleFactorial : ℚ) = (N : ℚ) / D by
    rw [hN, hD]; push_cast
    exact mul_div_mul_left _ _ (Nat.cast_ne_zero (R := ℚ).mpr (Fact.out : p.Prime).ne_zero)]
  refine ⟨not_dvd_den_div_of_nat hD_ndvd, ?_⟩
  rw [ratToZMod_div_of_nat hD_ndvd, hNz, hDz, zmod_doubleFactorial_sub_one hp2]; field_simp; rfl

private theorem not_dvd_two {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) : ¬ p ∣ 2 := fun h ↦
  hp2 (le_antisymm (Nat.le_of_dvd (by decide) h) (Fact.out : p.Prime).two_le)

private theorem zmod_two_ne_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) ≠ 0 := by simpa using zmod_natCast_ne_zero (not_dvd_two hp2)

private theorem truncPrefactorQ_p_int {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i j : Fin 2) :
    ¬ p ∣ (truncPrefactorQ p i j).den ∧
      ratToZMod p (truncPrefactorQ p i j) =
        (-1 : ZMod p) ^ ((p - 1) / 2) *
          (((j.val + 1 : ℕ) : ZMod p) / ((i.val + 1 : ℕ) : ZMod p)) := by
  rw [truncPrefactorQ_eq_doubleFactorial hp2 i j]
  have h2_ndvd := not_dvd_two hp2; have h2_ne := zmod_two_ne_zero hp2
  have hfac2_eq : ((j.val + 1 : ℚ) / 2) = (((j.val + 1 : ℕ) : ℚ) / (2 : ℕ)) := by push_cast; rfl
  have hfac2_den : ¬ p ∣ ((j.val + 1 : ℚ) / 2).den := hfac2_eq ▸ not_dvd_den_div_of_nat h2_ndvd
  have hfac2_val : ratToZMod p ((j.val + 1 : ℚ) / 2) = (((j.val + 1 : ℕ) : ZMod p) / 2) := by
    rw [hfac2_eq, ratToZMod_div_of_nat h2_ndvd]; norm_cast
  fin_cases i <;> dsimp only
  · rw [show p * (5 - 2 * (0 + 1)) - 1 = 3 * p - 1 by omega,
      show p * (5 - 2 * (0 + 1)) - 2 = 3 * p - 2 by omega]
    obtain ⟨hd, hv⟩ := doubleFactorial_ratio_three_mul hp2
    exact ⟨not_dvd_den_mul hd hfac2_den,
      by rw [ratToZMod_mul hd hfac2_den, hv, hfac2_val]; push_cast; field_simp⟩
  · rw [show p * (5 - 2 * (1 + 1)) - 1 = p - 1 by omega,
      show p * (5 - 2 * (1 + 1)) - 2 = p - 2 by omega]
    obtain ⟨_, hnd2⟩ := not_dvd_doubleFactorial_sub_one_two hp2
    have h2ne' := zmod_natCast_ne_zero hnd2
    have hd := not_dvd_den_div_of_nat (a := (p - 1).doubleFactorial) hnd2
    exact ⟨not_dvd_den_mul hd hfac2_den,
      by rw [ratToZMod_mul hd hfac2_den, ratToZMod_div_of_nat hnd2,
        zmod_doubleFactorial_sub_one hp2, hfac2_val]; push_cast; field_simp⟩

/-- The Ohashi–Harashita rational prefactor `truncPrefactorQ p i j` is `p`-integral for odd
primes `p`. -/
theorem not_dvd_den_truncPrefactorQ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i j : Fin 2) :
    ¬ p ∣ (truncPrefactorQ p i j).den := (truncPrefactorQ_p_int hp2 i j).1

/-- Simplification of the Ohashi–Harashita prefactor modulo an odd prime `p`:
`(c'; d') / (a'; d') ≡ (-1)^((p - 1) / 2) * (j + 1) / (i + 1) (mod p)`. -/
theorem ratToZMod_truncPrefactorQ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i j : Fin 2) :
    ratToZMod p (truncPrefactorQ p i j) =
      (-1 : ZMod p) ^ ((p - 1) / 2) *
        (((j.val + 1 : ℕ) : ZMod p) / ((i.val + 1 : ℕ) : ZMod p)) :=
  (truncPrefactorQ_p_int hp2 i j).2

end PrefactorSimplification

section OhashiHarashitaFact

private theorem zmod_neg_two_pow_eq_prod (p k : ℕ) :
    (-1 : ZMod p) ^ k * (2 : ZMod p) ^ k = ∏ _t ∈ Finset.range k, ((-1 : ZMod p) * 2) := by
  rw [← mul_pow]; simp

private theorem factor_half_poch {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {k : ℕ}
    (hk : k ≤ (p - 1) / 2) :
    ¬ p ∣ (poch (1 / 2 : ℚ) k / (k.factorial : ℚ)).den ∧
      ratToZMod p (poch (1 / 2 : ℚ) k / (k.factorial : ℚ)) =
        (-1 : ZMod p) ^ k * (Nat.choose ((p - 1) / 2) k : ZMod p) := by
  obtain ⟨h2e, hge3⟩ := odd_prime_two_mul_half hp2; set e := (p - 1) / 2
  have hp : p.Prime := Fact.out
  have hfac_ndvd : ¬ p ∣ k.factorial := by rw [hp.dvd_factorial]; omega
  have hden_int : ¬ (p : ℤ) ∣ ((2 ^ k * k.factorial : ℕ) : ℤ) := fun h ↦
    (hp.dvd_mul.mp (Int.natCast_dvd_natCast.mp h)).elim
      (fun h1 ↦ not_dvd_two hp2 (hp.dvd_of_dvd_pow h1)) hfac_ndvd
  have hmul : (poch (1 / 2 : ℚ) k / (k.factorial : ℚ)) * ((2 ^ k * k.factorial : ℕ) : ℤ) =
      ((∏ t ∈ Finset.range k, (2 * t + 1) : ℕ) : ℤ) := by
    rw [poch_half, doubleFactorial_two_mul_sub_one]; push_cast
    have : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have : (2 : ℚ) ^ k ≠ 0 := pow_ne_zero k (by norm_num); field_simp
  refine ⟨not_dvd_den_of_mul_eq hden_int hmul, ?_⟩
  rw [ratToZMod_eq_of_mul_eq hden_int hmul]
  have hprod_eq : ((∏ t ∈ Finset.range k, (2 * t + 1) : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ k * (2 : ZMod p) ^ k * ((e.descFactorial k : ℕ) : ZMod p) := by
    rw [Nat.descFactorial_eq_prod_range]; push_cast
    rw [zmod_neg_two_pow_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht ↦ ?_
    have hsum : ((2 * (e - t) : ℕ) : ZMod p) + ((2 * t + 1 : ℕ) : ZMod p) = 0 := by
      have := Finset.mem_range.mp ht
      rw [← Nat.cast_add, show 2 * (e - t) + (2 * t + 1) = p by omega, ZMod.natCast_self]
    have hneg := eq_neg_of_add_eq_zero_right hsum; push_cast at hneg ⊢; rw [hneg]; ring
  have h2ne := zmod_two_ne_zero hp2; have hfac_ne := zmod_natCast_ne_zero hfac_ndvd
  rw [Int.cast_natCast, hprod_eq, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast; field_simp

private theorem factor_tail_poch {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i j : Fin 2) {m n₀ : ℕ} (hm : m + n₀ = truncParamD p i j) (hn₀ : n₀ ≤ (p - 1) / 2) :
    ¬ p ∣ (poch (truncParamC j + m) n₀ / poch (truncParamA j + m) n₀).den ∧
      ratToZMod p (poch (truncParamC j + m) n₀ / poch (truncParamA j + m) n₀) =
        (-1 : ZMod p) ^ n₀ * (Nat.choose ((p - 1) / 2) n₀ : ZMod p) := by
  obtain ⟨h2e, hge3⟩ := odd_prime_two_mul_half hp2; set e := (p - 1) / 2
  have hcd : truncParamC j + (truncParamD p i j : ℚ) = ((1 - i.val : ℕ) : ℚ) * p + e + 1 := by
    have hq := congrArg (Nat.cast : ℕ → ℚ)
      (show (3 - (j.val + 1)) + truncParamD p i j = (1 - i.val) * p + e + 1 by
        fin_cases i <;> fin_cases j <;> simp only [truncParamD_eq] <;> omega)
    rw [show truncParamC j = ((3 - (j.val + 1) : ℕ) : ℚ) by fin_cases j <;> norm_num]
    push_cast at hq ⊢; exact hq
  have had : 2 * (truncParamA j + (truncParamD p i j : ℚ)) = ((3 - 2 * i.val : ℕ) : ℚ) * p := by
    have hq2 := congrArg (Nat.cast : ℕ → ℚ) (show 2 * ((1 - i.val) * p + e + 1) =
      (3 - 2 * i.val) * p + 1 by fin_cases i <;> dsimp only <;> omega)
    push_cast at hq2
    rw [show truncParamA j = truncParamC j - 1 / 2 by fin_cases j <;> norm_num]; linarith [hcd]
  let b : ℕ → ℤ := fun s ↦ (((3 - 2 * i.val) * p : ℕ) : ℤ) - 2 * (s + 1 : ℤ)
  let c : ℕ → ℕ := fun s ↦ (1 - i.val) * p + (e - s)
  have hm_shift (s : ℕ) (hs : s < n₀) :
      (m : ℚ) + ((n₀ - 1 - s : ℕ) : ℚ) = (truncParamD p i j : ℚ) - (s + 1 : ℚ) := by
    have hq := congrArg (Nat.cast : ℕ → ℚ)
      (show m + (n₀ - 1 - s) + (s + 1) = truncParamD p i j by omega)
    push_cast at hq; linarith
  have hnum_eq : poch (truncParamC j + m) n₀ = ∏ s ∈ Finset.range n₀, (c s : ℚ) := by
    rw [poch_eq_prod, ← Finset.prod_range_reflect (fun t ↦ truncParamC j + (m : ℚ) + (t : ℚ)) n₀]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    have hqc := congrArg (Nat.cast : ℕ → ℚ) (show c s + (s + 1) = (1 - i.val) * p + e + 1 by
      have := Finset.mem_range.mp hs; simp only [c]; omega)
    push_cast at hqc; linarith [hm_shift s (Finset.mem_range.mp hs), hcd]
  have hden_eq : poch (truncParamA j + m) n₀ * (2 : ℚ) ^ n₀ =
      ∏ s ∈ Finset.range n₀, (b s : ℚ) := by
    rw [poch_eq_prod, ← Finset.prod_range_reflect (fun t ↦ truncParamA j + (m : ℚ) + (t : ℚ)) n₀,
      show (2 : ℚ) ^ n₀ = ∏ _t ∈ Finset.range n₀, (2 : ℚ) by simp, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s hs ↦ ?_
    simp only [b]; push_cast; linarith [hm_shift s (Finset.mem_range.mp hs), had]
  have hden_z : ((∏ s ∈ Finset.range n₀, b s : ℤ) : ZMod p) =
      (-1 : ZMod p) ^ n₀ * (2 : ZMod p) ^ n₀ * (n₀.factorial : ZMod p) := by
    rw [Int.cast_prod, ← Finset.prod_range_add_one_eq_factorial n₀, Nat.cast_prod,
      zmod_neg_two_pow_eq_prod, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun s _ ↦ by simp [b]
  have h2ne := zmod_two_ne_zero hp2; have hne : (-1 : ZMod p) ^ n₀ ≠ 0 := pow_ne_zero n₀ (by simp)
  have hfac_ne := zmod_natCast_ne_zero
    (by rw [(Fact.out : p.Prime).dvd_factorial]; omega : ¬ p ∣ n₀.factorial)
  have hprod_b_ndvd : ¬ (p : ℤ) ∣ ∏ s ∈ Finset.range n₀, b s := fun h ↦
    mul_ne_zero (mul_ne_zero hne (pow_ne_zero n₀ h2ne)) hfac_ne
      (hden_z ▸ (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h)
  have hmul : (poch (truncParamC j + m) n₀ / poch (truncParamA j + m) n₀) *
      ((∏ s ∈ Finset.range n₀, b s : ℤ) : ℚ) =
      (((2 ^ n₀ * ∏ s ∈ Finset.range n₀, c s : ℕ) : ℤ) : ℚ) := by
    have : 0 < truncParamA j := by fin_cases j <;> norm_num
    have := (poch_pos_of_pos (by positivity : 0 < truncParamA j + m) n₀).ne'
    rw [Int.cast_prod, ← hden_eq, hnum_eq]; push_cast; field_simp
  refine ⟨not_dvd_den_of_mul_eq hprod_b_ndvd hmul, ?_⟩
  rw [ratToZMod_eq_of_mul_eq hprod_b_ndvd hmul]
  have hnum_z : ((((2 ^ n₀ * ∏ s ∈ Finset.range n₀, c s : ℕ) : ℤ) : ZMod p)) =
      (2 : ZMod p) ^ n₀ * ((e.descFactorial n₀ : ℕ) : ZMod p) := by
    push_cast [Nat.descFactorial_eq_prod_range]
    congr 1; exact Finset.prod_congr rfl fun s _ ↦ by simp [c]
  rw [hnum_z, hden_z, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]; field_simp
  rw [show ((-1 : ZMod p) ^ n₀) ^ 2 = 1 by rw [← pow_mul, mul_comm, pow_mul]; simp, mul_one]

private theorem truncParamB_eq : truncParamB = (1 : ℚ) / 2 := rfl

private theorem prefactor_mul_truncCoeffQ_p_int {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {i j : Fin 2} {n : Fin 3 →₀ ℕ} (hn : n ∈ truncSupport p i j) :
    ¬ p ∣ (truncPrefactorQ p i j * truncCoeffQ i j n).den ∧
      ratToZMod p (truncPrefactorQ p i j * truncCoeffQ i j n) =
        (cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - (j.val + 1))).coeff n := by
  rcases mem_truncSupport_iff.mp hn with ⟨hbd, hlo, hhi⟩; have hsplit := Nat.add_sub_of_le hhi
  have hrew : truncPrefactorQ p i j * truncCoeffQ i j n =
      (poch (truncParamC j + multiDeg n) (truncParamD p i j - multiDeg n) /
        poch (truncParamA j + multiDeg n) (truncParamD p i j - multiDeg n)) *
      ∏ r : Fin 3, (poch (1 / 2 : ℚ) (n r) / ((n r).factorial : ℚ)) := by
    rw [truncPrefactorQ_eq, truncCoeffQ_def, lauricellaCoeff_def, truncParamB_eq,
      ← hsplit, poch_add (truncParamC j), poch_add (truncParamA j), Nat.add_sub_cancel_left,
      Finset.prod_div_distrib]; simp only [poch_one]
    have ha : 0 < truncParamA j := by fin_cases j <;> norm_num
    have hc : 0 < truncParamC j := by fin_cases j <;> norm_num
    have := (poch_pos_of_pos ha (multiDeg n)).ne'; have := (poch_pos_of_pos hc (multiDeg n)).ne'
    have := (poch_pos_of_pos (by positivity : 0 < truncParamA j + multiDeg n)
      (truncParamD p i j - multiDeg n)).ne'
    have : (∏ r : Fin 3, ((n r).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun r _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp
  rw [hrew, Fin.prod_univ_three]
  have htail := factor_tail_poch hp2 i j hsplit (by omega)
  have h0 := factor_half_poch hp2 (hbd 0); have h1 := factor_half_poch hp2 (hbd 1)
  have h2 := factor_half_poch hp2 (hbd 2); have h01 := not_dvd_den_mul h0.1 h1.1
  have h012 := not_dvd_den_mul h01 h2.1
  refine ⟨not_dvd_den_mul htail.1 h012, ?_⟩
  rw [ratToZMod_mul htail.1 h012, htail.2, ratToZMod_mul h01 h2.1, ratToZMod_mul h0.1 h1.1,
    h0.2, h1.2, h2.2, coeff_cartierManinCoeff_of_mem (ZMod p) hp2 hn, Fin.prod_univ_three,
    ← show (-1 : ZMod p) ^ (truncParamD p i j - multiDeg n) * (-1 : ZMod p) ^ (n 0) *
      (-1 : ZMod p) ^ (n 1) * (-1 : ZMod p) ^ (n 2) = (-1 : ZMod p) ^ truncParamD p i j by
      have := multiDeg_eq n
      rw [← pow_add, ← pow_add, ← pow_add,
        show truncParamD p i j - multiDeg n + n 0 + n 1 + n 2 = truncParamD p i j by omega]]
  ring

/-- Every coefficient of the truncated Lauricella polynomial `truncLauricellaQ p i j` on
`truncSupport p i j` is `p`-integral for odd primes `p`. -/
theorem not_dvd_den_truncCoeffQ {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {i j : Fin 2} {n : Fin 3 →₀ ℕ} (hn : n ∈ truncSupport p i j) :
    ¬ p ∣ (truncCoeffQ i j n).den := by
  have hP_ne_z : ratToZMod p (truncPrefactorQ p i j) ≠ 0 := by
    rw [ratToZMod_truncPrefactorQ hp2 i j]; obtain ⟨_, hge3⟩ := odd_prime_two_mul_half hp2
    have hne (k : Fin 2) : (((k.val + 1 : ℕ) : ZMod p)) ≠ 0 := zmod_natCast_ne_zero fun h ↦ by
      have := Nat.le_of_dvd (Nat.succ_pos _) h; have := k.isLt; omega
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (div_ne_zero (hne j) (hne i))
  rw [show truncCoeffQ i j n = (truncPrefactorQ p i j)⁻¹ *
      (truncPrefactorQ p i j * truncCoeffQ i j n)
      by rw [inv_mul_cancel_left₀ (fun h0 ↦ hP_ne_z (by simp [h0]))]]
  exact not_dvd_den_mul (not_dvd_den_inv hP_ne_z) (prefactor_mul_truncCoeffQ_p_int hp2 hn).1

/-- The Ohashi–Harashita relation between genus-two Cartier–Manin entries and truncated Lauricella
polynomials over `ZMod p`. -/
theorem cartierManinCoeff_eq_truncPrefactor_mul {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i j : Fin 2) :
    cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - (j.val + 1)) =
      MvPolynomial.C (ratToZMod p (truncPrefactorQ p i j)) * truncLauricella p i j := by
  ext n; rw [MvPolynomial.coeff_C_mul, coeff_truncLauricella]
  by_cases hn : n ∈ truncSupport p i j
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hn h),
      ← ratToZMod_mul (not_dvd_den_truncPrefactorQ hp2 i j) (not_dvd_den_truncCoeffQ hp2 hn),
      (prefactor_mul_truncCoeffQ_p_int hp2 hn).2]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hn), mul_zero,
      coeff_cartierManinCoeff_eq_zero_of_not_mem (ZMod p) hp2 hn]

/-- Combined formula expressing each genus-two Cartier–Manin entry `c_{ip - j}` over `ZMod p` as
an explicit nonzero scalar multiple of `truncLauricella p i j`. -/
theorem cartierManinCoeff_eq_smul_truncLauricella {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (i j : Fin 2) :
    cartierManinCoeff (ZMod p) p 2 ((i.val + 1) * p - (j.val + 1)) =
      MvPolynomial.C ((-1 : ZMod p) ^ ((p - 1) / 2) *
        (((j.val + 1 : ℕ) : ZMod p) / ((i.val + 1 : ℕ) : ZMod p))) *
      truncLauricella p i j := by
  rw [cartierManinCoeff_eq_truncPrefactor_mul hp2 i j, ratToZMod_truncPrefactorQ hp2 i j]

end OhashiHarashitaFact

section DegreeAndIndependence

/-- Each genus-two Cartier–Manin entry `c_{ip - j}` has partial degree at most `(p - 1) / 2` in
each variable `z_k`. -/
theorem degreeOf_cartierManinCoeff_le (R : Type*) [CommRing R]
    {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (i j : Fin 2) (k : Fin 3) :
    (cartierManinCoeff R p 2 ((i.val + 1) * p - (j.val + 1))).degreeOf k ≤ (p - 1) / 2 := by
  refine MvPolynomial.degreeOf_le_iff.mpr fun n hn ↦
    (mem_truncSupport_iff.mp (?_ : n ∈ truncSupport p i j)).1 k
  by_contra hnot
  exact MvPolynomial.mem_support_iff.mp hn (coeff_cartierManinCoeff_eq_zero_of_not_mem R hp2 hnot)

/-- For fixed `j : Fin 2`, the polynomials `c_{p - j - 1}` and `c_{2p - j - 1}` are linearly
independent over any field `K` of odd prime characteristic `p`. -/
theorem cartierManinCoeff_linearIndependent_same_j {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {K : Type*} [Field K] [CharP K p] (j : Fin 2) {α β : K}
    (h : MvPolynomial.C α * cartierManinCoeff K p 2 (p - (j.val + 1)) +
        MvPolynomial.C β * cartierManinCoeff K p 2 (2 * p - (j.val + 1)) = 0) :
    α = 0 ∧ β = 0 := by
  obtain ⟨h2e, hge3⟩ := odd_prime_two_mul_half hp2; set e := (p - 1) / 2
  have he_ne : (e : K) ≠ 0 := fun h0 ↦ by
    have := Nat.le_of_dvd (by omega) ((CharP.cast_eq_zero_iff K p e).mp h0); omega
  have ⟨hd0, hd1⟩ : truncParamD p 0 j = 3 * e + j.val ∧ truncParamD p 1 j = e - 1 + j.val := by
    fin_cases j <;> simp only [truncParamD_eq] <;> constructor <;> omega
  let n_hi : Fin 3 →₀ ℕ := toMultiIndex (e, e, e)
  have hmd_hi : multiDeg n_hi = 3 * e := by rw [multiDeg_eq]; simp [n_hi]; omega
  have hα : α = 0 := by
    have hhi1 : (cartierManinCoeff K p 2 (2 * p - (j.val + 1))).coeff n_hi = 0 := by
      simpa using coeff_cartierManinCoeff_eq_zero_of_not_mem K hp2
        (fun hm ↦ by have := (mem_truncSupport_iff.mp hm).2.2; have := j.isLt; omega :
          n_hi ∉ truncSupport p 1 j)
    have hc := congrArg (fun f : MvPolynomial (Fin 3) K ↦ f.coeff n_hi) h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_C_mul,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hhi1, mul_zero, add_zero] at hc
    refine (mul_eq_zero.mp hc).resolve_right ?_
    have h1 := coeff_cartierManinCoeff_of_mem K hp2 (mem_truncSupport_iff.mpr
      ⟨fun r ↦ by fin_cases r <;> simp [n_hi, e], by have := j.isLt; omega, by omega⟩ :
        n_hi ∈ truncSupport p 0 j)
    simp only [Fin.val_zero, zero_add, one_mul, hd0, hmd_hi, Fin.prod_univ_three] at h1
    rw [h1, show 3 * e + j.val - 3 * e = j.val by omega]
    simp only [n_hi, e, toMultiIndex_apply_0, toMultiIndex_apply_1, toMultiIndex_apply_2,
      Nat.choose_self, Nat.cast_one, mul_one]
    exact mul_ne_zero (pow_ne_zero _ (by simp)) (by fin_cases j <;> simp [e, he_ne])
  refine ⟨hα, ?_⟩
  have hc := congrArg (fun f : MvPolynomial (Fin 3) K ↦ f.coeff 0) h
  simp only [hα, map_zero, zero_mul, zero_add, coeff_C_mul, AddMonoidAlgebra.coeff_zero,
    Finsupp.zero_apply] at hc
  refine (mul_eq_zero.mp hc).resolve_right ?_
  have h1 := coeff_cartierManinCoeff_of_mem K hp2 (mem_truncSupport_iff.mpr
    ⟨fun _ ↦ by simp, by simp only [multiDeg_zero, zero_add]; have := j.isLt; omega, by simp⟩ :
      (0 : Fin 3 →₀ ℕ) ∈ truncSupport p 1 j)
  simp only [Fin.val_one, Nat.reduceAdd, hd1, multiDeg_zero, tsub_zero, Finsupp.zero_apply,
    Nat.choose_zero_right, Nat.cast_one, Finset.prod_const_one, mul_one] at h1
  rw [h1]; refine mul_ne_zero (pow_ne_zero _ (by simp)) ?_
  fin_cases j
  · change (Nat.choose e (e - 1 + 0) : K) ≠ 0
    rw [add_zero, ← Nat.choose_symm (by omega : e - 1 ≤ e), show e - (e - 1) = 1 by omega,
      Nat.choose_one_right]; exact he_ne
  · change (Nat.choose e (e - 1 + 1) : K) ≠ 0; rw [show e - 1 + 1 = e by omega]; simp

end DegreeAndIndependence

end Papers.arxiv_2409_13212
