module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joaquim Cera Da Conceição, "Primitive Divisors of Lucas Sequences in Polynomial Rings",
arXiv:2410.04957, https://arxiv.org/abs/2410.04957. Original paper copyright (c) 2025 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Papers.arxiv_2410_04957.IntegralDomain

import Mathlib.Algebra.Field.ZMod
import Papers.arxiv_2410_04957.CyclotomicBase

/-!
# Valuation Formulas for Lucas Sequences in Unique Factorization Domains

This module formalizes the prime-power multiplicity and `p`-adic valuation theory for Lucas
sequences `LinearRecurrence.lucasU` and `LinearRecurrence.lucasV` over unique factorization domains
(and polynomial rings over characteristic-zero UFDs) from Section 2.2 of `arXiv:2410.04957`:

1. **UFD multiplicity and ideal-gcd helpers**: in a unique factorization domain `R`, an irreducible
   element `ϖ : R` is prime, giving finite multiplicity and additivity on nonzero products and
   powers, together with `multiplicity_eq_min_of_span_sup_eq_span` relating `(x) ⊔ (y) = (z)` to
   `multiplicity ϖ z = min (multiplicity ϖ x) (multiplicity ϖ y)`.
2. **Prime-power index identity (`\label{LemmaUpn=}`)**: over an integral domain `R` of prime
   characteristic `p > 0`, `lucasU P Q (p ^ i * n) = (P ^ 2 - 4 * Q) ^ ((p ^ i - 1) / 2) *
   lucasU P Q n ^ (p ^ i)` for `p ≠ 2`, `lucasU P Q (2 ^ i * n) = P ^ (2 ^ i - 1) *
   lucasU P Q n ^ (2 ^ i)` for `p = 2` (where `P ^ 2 - 4 * Q = P ^ 2`), and the uniform squared
   identity `lucasU P Q (p ^ i * n) ^ 2 = (P ^ 2 - 4 * Q) ^ (p ^ i - 1) *
   (lucasU P Q n ^ 2) ^ (p ^ i)` for all primes `p > 0`, yielding the multiplicity formula.
3. **Discriminant divisibility iff rank equals characteristic (`\label{LemmaRho=p}`)**: for a
   regular Lucas sequence over a UFD of positive characteristic `p`, an irreducible element `ϖ`
   of finite rank satisfies `ϖ ∣ P ^ 2 - 4 * Q ↔ lucasIdealRank P Q (Ideal.span {ϖ}) = p`.
4. **Positive-characteristic valuation formula (`\label{THMvaluationLucas}`)**: for a regular
   Lucas sequence over a UFD of characteristic `p > 0`, if `lucasIdealRank P Q (Ideal.span {ϖ}) = r`
   and `1 ≤ n`, then `multiplicity ϖ (lucasU P Q (r * n)) = p ^ padicValNat p n *
   multiplicity ϖ (lucasU P Q r) + ((p ^ padicValNat p n - 1) * multiplicity ϖ (P ^ 2 - 4 * Q)) / 2`
   (and `((p ^ padicValNat p n - 1) / 2) * multiplicity ϖ (P ^ 2 - 4 * Q)` when `2 < p`).
5. **Binomial companion expansion (`\eqref{EdForm1}`)**: over any commutative ring `R`,
   `(2 : R) ^ (n - 1) * lucasU P Q (k * n)` expands as a binomial sum in `Δ = P ^ 2 - 4 * Q`,
   `lucasU P Q k`, and `lucasV P Q k`, giving `2 ^ (n - 1) * lucasU P Q (k * n) ≡
   n * lucasU P Q k * lucasV P Q k ^ (n - 1) [mod lucasU P Q k ^ 2]`.
6. **Characteristic-zero polynomial-ring valuation formula (`\label{ThmValp=0}`) and sharp
   constant-prime counterexample**: over `A[X]` with `A` a UFD of characteristic `0`, if `ϖ : A[X]`
   is irreducible of **positive degree** (`0 < ϖ.natDegree`) with finite rank `r`, then
   `multiplicity ϖ (lucasU P Q (r * n)) = multiplicity ϖ (lucasU P Q r)` for all `1 ≤ n`; over
   `ℤ[X]` the constant prime `ϖ = C 2` provides a counterexample when `0 < ϖ.natDegree` is
   dropped.

## Main declarations (in `Papers.«arxiv-2410.04957»`)

* `finiteMultiplicity_of_irreducible`, `multiplicity_mul_of_ne_zero`,
  `multiplicity_pow_of_ne_zero`, `multiplicity_eq_min_of_span_sup_eq_span`.
* `lucasU_prime_pow_mul_of_char_ne_two`, `lucasU_two_pow_mul_of_char_two`,
  `lucasU_prime_pow_mul_sq`,
  `discriminant_ne_zero_of_ringChar_pos_of_not_isDegenerate`,
  `two_mul_multiplicity_lucasU_prime_pow_mul`, `multiplicity_lucasU_prime_pow_mul`.
* `dvd_discriminant_iff_lucasIdealRank_eq_ringChar`.
* `two_dvd_prime_pow_sub_one_mul_multiplicity_discriminant`,
  `multiplicity_lucasU_rank_mul_of_pos_ringChar`,
  `multiplicity_lucasU_rank_mul_of_two_lt_ringChar`.
* `two_pow_mul_lucasU_mul`, `two_pow_mul_lucasU_mul_sub_eq_mul_sq`.
* `multiplicity_lucasU_rank_mul_of_charZero`,
  `exists_counterexample_multiplicity_lucasU_rank_mul_charZero_const_prime`.

## Source correspondence

* `arXiv:2410.04957`, Section 2.2 (`\label{LemmaUpn=}`):
  `lucasU_prime_pow_mul_of_char_ne_two`, `lucasU_two_pow_mul_of_char_two`,
  `lucasU_prime_pow_mul_sq`, `two_mul_multiplicity_lucasU_prime_pow_mul`,
  `multiplicity_lucasU_prime_pow_mul`.
* `arXiv:2410.04957`, Section 2.2 (`\label{LemmaRho=p}`):
  `dvd_discriminant_iff_lucasIdealRank_eq_ringChar`.
* `arXiv:2410.04957`, Section 2.2 (`\label{THMvaluationLucas}`):
  `multiplicity_lucasU_rank_mul_of_pos_ringChar`,
  `multiplicity_lucasU_rank_mul_of_two_lt_ringChar`.
* `arXiv:2410.04957`, Section 2.2 (`\eqref{EdForm1}`):
  `two_pow_mul_lucasU_mul`, `two_pow_mul_lucasU_mul_sub_eq_mul_sq`.
* `arXiv:2410.04957`, Section 2.2 (`\label{ThmValp=0}`):
  `multiplicity_lucasU_rank_mul_of_charZero`,
  `exists_counterexample_multiplicity_lucasU_rank_mul_charZero_const_prime`.
-/

public section

namespace Papers.arxiv_2410_04957

open LinearRecurrence

/-! ### UFD multiplicity and strong divisibility helpers -/

section UfdMultiplicity

variable {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]

/-- In a unique factorization domain, an irreducible element has finite multiplicity in any nonzero
element. -/
theorem finiteMultiplicity_of_irreducible {ϖ x : R} (hϖ : Irreducible ϖ) (hx : x ≠ 0) :
    FiniteMultiplicity ϖ x :=
  FiniteMultiplicity.of_prime_left (UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ) hx

/-- Multiplicity of an irreducible element `ϖ` in a product `x * y` of nonzero elements in a UFD. -/
theorem multiplicity_mul_of_ne_zero {ϖ x y : R} (hϖ : Irreducible ϖ)
    (hx : x ≠ 0) (hy : y ≠ 0) :
    multiplicity ϖ (x * y) = multiplicity ϖ x + multiplicity ϖ y := by
  have hϖp : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ
  exact multiplicity_mul hϖp (FiniteMultiplicity.of_prime_left hϖp (mul_ne_zero hx hy))

/-- Multiplicity of an irreducible element `ϖ` in a power `x ^ k` of a nonzero element in a UFD. -/
theorem multiplicity_pow_of_ne_zero {ϖ x : R} (hϖ : Irreducible ϖ) (hx : x ≠ 0) (k : ℕ) :
    multiplicity ϖ (x ^ k) = k * multiplicity ϖ x := by
  have _ := hx
  have hϖp : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ
  exact multiplicity_pow hϖp

/-- In a unique factorization domain, if `(x) ⊔ (y) = (z)` for nonzero elements `x, y, z` and `ϖ`
is irreducible, then `multiplicity ϖ z = min (multiplicity ϖ x) (multiplicity ϖ y)`. -/
theorem multiplicity_eq_min_of_span_sup_eq_span {ϖ x y z : R} (hϖ : Irreducible ϖ)
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (hsup : Ideal.span ({x} : Set R) ⊔ Ideal.span ({y} : Set R) = Ideal.span ({z} : Set R)) :
    multiplicity ϖ z = min (multiplicity ϖ x) (multiplicity ϖ y) := by
  have hfx : FiniteMultiplicity ϖ x := finiteMultiplicity_of_irreducible hϖ hx
  have hfy : FiniteMultiplicity ϖ y := finiteMultiplicity_of_irreducible hϖ hy
  have hfz : FiniteMultiplicity ϖ z := finiteMultiplicity_of_irreducible hϖ hz
  have hzx : z ∣ x := Ideal.span_singleton_le_span_singleton.mp (le_sup_left.trans hsup.le)
  have hzy : z ∣ y := Ideal.span_singleton_le_span_singleton.mp (le_sup_right.trans hsup.le)
  have hle_x : multiplicity ϖ z ≤ multiplicity ϖ x :=
    hfx.le_multiplicity_of_pow_dvd ((pow_multiplicity_dvd ϖ z).trans hzx)
  have hle_y : multiplicity ϖ z ≤ multiplicity ϖ y :=
    hfy.le_multiplicity_of_pow_dvd ((pow_multiplicity_dvd ϖ z).trans hzy)
  have hmin_le : min (multiplicity ϖ x) (multiplicity ϖ y) ≤ multiplicity ϖ z := by
    set m := min (multiplicity ϖ x) (multiplicity ϖ y)
    have hmx : ϖ ^ m ∣ x := pow_dvd_of_le_multiplicity (min_le_left _ _)
    have hmy : ϖ ^ m ∣ y := pow_dvd_of_le_multiplicity (min_le_right _ _)
    have hspan_le : Ideal.span ({z} : Set R) ≤ Ideal.span ({ϖ ^ m} : Set R) := by
      rw [← hsup]
      exact sup_le (Ideal.span_singleton_le_span_singleton.mpr hmx)
        (Ideal.span_singleton_le_span_singleton.mpr hmy)
    exact hfz.le_multiplicity_of_pow_dvd (Ideal.span_singleton_le_span_singleton.mp hspan_le)
  exact le_antisymm (le_min hle_x hle_y) hmin_le

end UfdMultiplicity

/-! ### Prime-power index identities -/

section PrimePowerIndex

private theorem algebraMap_injective_algebraicClosure {R : Type*} [CommRing R] [IsDomain R] :
    Function.Injective (algebraMap R (AlgebraicClosure (FractionRing R))) := by
  rw [IsScalarTower.algebraMap_eq R (FractionRing R) (AlgebraicClosure (FractionRing R)),
    RingHom.coe_comp]
  exact (RingHom.injective _).comp (IsFractionRing.injective R (FractionRing R))

private theorem sub_pow_char_pow_of_prime {L : Type*} [CommRing L] {p : ℕ}
    (hp : p.Prime) (hc : CharP L p) (x y : L) (i : ℕ) :
    (x - y) ^ p ^ i = x ^ p ^ i - y ^ p ^ i :=
  @sub_pow_char_pow L _ x y i p ⟨hp⟩ hc

private theorem discriminant_eq_sq_of_char_two {R : Type*} [CommRing R] [CharP R 2]
    (P Q : R) :
    P ^ 2 - 4 * Q = P ^ 2 := by
  have h4 : (4 : R) = 0 := by
    rw [show (4 : R) = 2 * 2 by norm_num, CharTwo.two_eq_zero, zero_mul]
  rw [h4, zero_mul, sub_zero]

/-- In characteristic `2`, `lucasU P Q (2 ^ i * n) = P ^ (2 ^ i - 1) * lucasU P Q n ^ (2 ^ i)`
(with discriminant `P ^ 2 - 4 * Q = P ^ 2`). -/
theorem lucasU_two_pow_mul_of_char_two {R : Type*} [CommRing R] [CharP R 2]
    (P Q : R) (i n : ℕ) :
    lucasU P Q (2 ^ i * n) = P ^ (2 ^ i - 1) * lucasU P Q n ^ (2 ^ i) := by
  have htwo : ∀ m : ℕ, lucasU P Q (2 * m) = P * lucasU P Q m ^ 2 := by
    intro m
    rw [lucasU_two_mul]
    have hV : lucasV P Q m = P * lucasU P Q m := by
      have h2 := two_mul_lucasU_succ P Q m
      rw [CharTwo.two_eq_zero, zero_mul] at h2
      exact (CharTwo.add_eq_zero.mp h2.symm).symm
    rw [hV]
    ring
  induction i with
  | zero => simp
  | succ k ih =>
    have hexp : (2 ^ k - 1) * 2 + 1 = 2 ^ (k + 1) - 1 := by
      have hpow1 : 1 ≤ 2 ^ k := Nat.one_le_pow k 2 (by decide)
      rw [pow_succ']
      omega
    calc
      lucasU P Q (2 ^ (k + 1) * n)
        = lucasU P Q (2 * (2 ^ k * n)) := by rw [pow_succ', mul_assoc]
      _ = P * (P ^ (2 ^ k - 1) * lucasU P Q n ^ (2 ^ k)) ^ 2 := by rw [htwo, ih]
      _ = P ^ ((2 ^ k - 1) * 2 + 1) * lucasU P Q n ^ (2 * 2 ^ k) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, pow_succ, mul_comm (2 ^ k) 2]
          ring
      _ = P ^ (2 ^ (k + 1) - 1) * lucasU P Q n ^ (2 ^ (k + 1)) := by rw [hexp, ← pow_succ']

/-- Over an integral domain `R` of odd prime characteristic `p` (`p ≠ 0`, `p ≠ 2`),
`lucasU P Q (p ^ i * n) = (P ^ 2 - 4 * Q) ^ ((p ^ i - 1) / 2) * lucasU P Q n ^ (p ^ i)`. -/
theorem lucasU_prime_pow_mul_of_char_ne_two {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} [CharP R p] (hp0 : p ≠ 0) (hp2 : p ≠ 2) (P Q : R) (i n : ℕ) :
    lucasU P Q (p ^ i * n) = (P ^ 2 - 4 * Q) ^ ((p ^ i - 1) / 2) * lucasU P Q n ^ (p ^ i) := by
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero R p).resolve_right hp0
  let Kbar := AlgebraicClosure (FractionRing R)
  have hinj : Function.Injective (algebraMap R Kbar) := algebraMap_injective_algebraicClosure
  have hchar_kbar : CharP Kbar p := charP_of_injective_algebraMap hinj p
  apply hinj
  obtain ⟨a, b, hsum, hprod⟩ := exists_charRoots_lucas P Q
  have hΔ : algebraMap R Kbar (P ^ 2 - 4 * Q) = (a - b) ^ 2 := by
    rw [map_sub, map_pow, map_mul, map_ofNat, ← hsum, ← hprod]
    ring
  by_cases heq : a = b
  · cases i with
    | zero => simp
    | succ j =>
      have hp3 : 3 ≤ p := by
        have := hp_prime.two_le
        omega
      have hpow3 : 3 ≤ p ^ (j + 1) := by
        calc
          3 ≤ p := hp3
          _ = p ^ 1 := (pow_one p).symm
          _ ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp_prime.pos (by omega)
      have hexp_ne : (p ^ (j + 1) - 1) / 2 ≠ 0 := by omega
      have hΔ0 : algebraMap R Kbar (P ^ 2 - 4 * Q) = 0 := by
        rw [hΔ, heq, sub_self, zero_pow two_ne_zero]
      have hlhs : algebraMap R Kbar (lucasU P Q (p ^ (j + 1) * n)) = 0 := by
        rw [algebraMap_lucasU_eq_nsmul_pow_of_eq hsum hprod heq (p ^ (j + 1) * n)]
        have hp_cast : (p : Kbar) = 0 :=
          @CharP.cast_eq_zero _ _ p hchar_kbar
        have hmul_cast : ((p ^ (j + 1) * n : ℕ) : Kbar) = 0 := by
          rw [pow_succ', mul_assoc, Nat.cast_mul, hp_cast, zero_mul]
        rw [hmul_cast, zero_mul]
      rw [hlhs, map_mul, map_pow, hΔ0, zero_pow hexp_ne, zero_mul]
  · have hsub_ne : a - b ≠ 0 := sub_ne_zero.mpr heq
    apply mul_left_cancel₀ hsub_ne
    have hodd : Odd (p ^ i) := (hp_prime.odd_of_ne_two hp2).pow
    rcases hodd with ⟨k, hk⟩
    have hexp : 1 + 2 * ((p ^ i - 1) / 2) = p ^ i := by omega
    calc
      (a - b) * algebraMap R Kbar (lucasU P Q (p ^ i * n))
        = a ^ (p ^ i * n) - b ^ (p ^ i * n) :=
          sub_mul_algebraMap_lucasU_eq_sub_pow hsum hprod (p ^ i * n)
      _ = (a ^ n) ^ (p ^ i) - (b ^ n) ^ (p ^ i) := by rw [mul_comm (p ^ i) n, pow_mul, pow_mul]
      _ = (a ^ n - b ^ n) ^ (p ^ i) :=
          (sub_pow_char_pow_of_prime hp_prime hchar_kbar (a ^ n) (b ^ n) i).symm
      _ = ((a - b) * algebraMap R Kbar (lucasU P Q n)) ^ (p ^ i) := by
          rw [sub_mul_algebraMap_lucasU_eq_sub_pow hsum hprod n]
      _ = (a - b) ^ (p ^ i) * algebraMap R Kbar (lucasU P Q n) ^ (p ^ i) := mul_pow _ _ _
      _ = (a - b) * (((a - b) ^ 2) ^ ((p ^ i - 1) / 2) *
            algebraMap R Kbar (lucasU P Q n) ^ (p ^ i)) := by
          rw [← pow_mul, ← mul_assoc, ← pow_succ', add_comm _ 1, hexp]
      _ = (a - b) * algebraMap R Kbar
            ((P ^ 2 - 4 * Q) ^ ((p ^ i - 1) / 2) * lucasU P Q n ^ (p ^ i)) := by
          rw [← hΔ, map_mul, map_pow, map_pow]

/-- Uniform squared prime-power index identity holding for every prime characteristic `p ≠ 0`,
including `p = 2`:
`lucasU P Q (p ^ i * n) ^ 2 = (P ^ 2 - 4 * Q) ^ (p ^ i - 1) * (lucasU P Q n ^ 2) ^ (p ^ i)`. -/
theorem lucasU_prime_pow_mul_sq {R : Type*} [CommRing R] [IsDomain R]
    {p : ℕ} [CharP R p] (hp0 : p ≠ 0) (P Q : R) (i n : ℕ) :
    lucasU P Q (p ^ i * n) ^ 2 =
      (P ^ 2 - 4 * Q) ^ (p ^ i - 1) * (lucasU P Q n ^ 2) ^ (p ^ i) := by
  by_cases hp2 : p = 2
  · subst hp2
    rw [lucasU_two_pow_mul_of_char_two P Q i n, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm (2 ^ i) 2, mul_comm (2 ^ i - 1) 2, pow_mul, discriminant_eq_sq_of_char_two]
  · have hp_prime : p.Prime := (CharP.char_is_prime_or_zero R p).resolve_right hp0
    have hodd : Odd (p ^ i) := (hp_prime.odd_of_ne_two hp2).pow
    rcases hodd with ⟨k, hk⟩
    have hexp : (p ^ i - 1) / 2 * 2 = p ^ i - 1 := by omega
    rw [lucasU_prime_pow_mul_of_char_ne_two hp0 hp2 P Q i n, mul_pow, ← pow_mul, ← pow_mul,
      ← pow_mul, mul_comm (p ^ i) 2, hexp]

/-- Over an integral domain `R` of positive characteristic `0 < ringChar R`, a non-degenerate Lucas
sequence has nonzero discriminant `P ^ 2 - 4 * Q ≠ 0`. -/
theorem discriminant_ne_zero_of_ringChar_pos_of_not_isDegenerate
    {R : Type*} [CommRing R] [IsDomain R] {P Q : R}
    (hp : 0 < ringChar R) (hnd : ¬ IsDegenerateLucas P Q) :
    P ^ 2 - 4 * Q ≠ 0 := by
  let Kbar := AlgebraicClosure (FractionRing R)
  obtain ⟨a, b, hsum, hprod⟩ := exists_charRoots_lucas P Q
  have hne : a ≠ b :=
    charRoots_ne_of_ringChar_ne_zero_of_not_isDegenerate hp.ne' hnd hsum hprod
  intro hΔ
  have hsq : (a - b) ^ 2 = 0 := by
    calc
      (a - b) ^ 2 = (a + b) ^ 2 - 4 * (a * b) := by ring
      _ = algebraMap R Kbar (P ^ 2 - 4 * Q) := by
          rw [hsum, hprod, map_sub, map_pow, map_mul, map_ofNat]
      _ = 0 := by rw [hΔ, map_zero]
  exact sub_ne_zero.mpr hne (eq_zero_of_pow_eq_zero hsq)

/-- Twice the multiplicity of an irreducible element `ϖ` in `lucasU P Q ((ringChar R) ^ i * n)`
for a non-degenerate Lucas sequence in positive characteristic `0 < ringChar R`. -/
theorem two_mul_multiplicity_lucasU_prime_pow_mul
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hnd : ¬ IsDegenerateLucas P Q) (hp : 0 < ringChar R)
    {ϖ : R} (hϖ : Irreducible ϖ) (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    2 * multiplicity ϖ (lucasU P Q ((ringChar R) ^ i * n)) =
      ((ringChar R) ^ i - 1) * multiplicity ϖ (P ^ 2 - 4 * Q) +
        2 * (ringChar R) ^ i * multiplicity ϖ (lucasU P Q n) := by
  let p := ringChar R
  have hp0 : p ≠ 0 := hp.ne'
  have hΔ : P ^ 2 - 4 * Q ≠ 0 :=
    discriminant_ne_zero_of_ringChar_pos_of_not_isDegenerate hp hnd
  have hpow_ge : 1 ≤ p ^ i := Nat.one_le_pow i p hp
  have hpin_ge : 1 ≤ p ^ i * n := by nlinarith
  have hUn : lucasU P Q n ≠ 0 := lucasU_ne_zero_of_not_isDegenerateLucas hnd hn
  have hUpin : lucasU P Q (p ^ i * n) ≠ 0 :=
    lucasU_ne_zero_of_not_isDegenerateLucas hnd hpin_ge
  have hsq := lucasU_prime_pow_mul_sq (p := p) hp0 P Q i n
  have hmult := congrArg (multiplicity ϖ) hsq
  have hΔ_pow : (P ^ 2 - 4 * Q) ^ (p ^ i - 1) ≠ 0 := pow_ne_zero _ hΔ
  have hUn_sq : lucasU P Q n ^ 2 ≠ 0 := pow_ne_zero _ hUn
  have hUn_pow : (lucasU P Q n ^ 2) ^ (p ^ i) ≠ 0 := pow_ne_zero _ hUn_sq
  rw [multiplicity_pow_of_ne_zero hϖ hUpin 2,
    multiplicity_mul_of_ne_zero hϖ hΔ_pow hUn_pow,
    multiplicity_pow_of_ne_zero hϖ hΔ (p ^ i - 1),
    multiplicity_pow_of_ne_zero hϖ hUn_sq (p ^ i),
    multiplicity_pow_of_ne_zero hϖ hUn 2] at hmult
  rw [hmult]
  ring

/-- Multiplicity of an irreducible element `ϖ` in `lucasU P Q ((ringChar R) ^ i * n)` for a
non-degenerate Lucas sequence over a UFD of positive characteristic `0 < ringChar R`. -/
theorem multiplicity_lucasU_prime_pow_mul
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hnd : ¬ IsDegenerateLucas P Q) (hp : 0 < ringChar R)
    {ϖ : R} (hϖ : Irreducible ϖ) (i : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    multiplicity ϖ (lucasU P Q ((ringChar R) ^ i * n)) =
      (ringChar R) ^ i * multiplicity ϖ (lucasU P Q n) +
        (((ringChar R) ^ i - 1) * multiplicity ϖ (P ^ 2 - 4 * Q)) / 2 := by
  have h2 := two_mul_multiplicity_lucasU_prime_pow_mul hnd hp hϖ i hn
  rw [mul_assoc 2 ((ringChar R) ^ i)] at h2
  obtain ⟨q, hq⟩ :
      ∃ q : ℕ, ((ringChar R) ^ i - 1) * multiplicity ϖ (P ^ 2 - 4 * Q) = 2 * q :=
    ⟨multiplicity ϖ (lucasU P Q ((ringChar R) ^ i * n)) -
      (ringChar R) ^ i * multiplicity ϖ (lucasU P Q n), by omega⟩
  rw [hq, Nat.mul_div_cancel_left _ (by decide)]
  omega

end PrimePowerIndex

/-! ### Rank equals characteristic iff prime divides discriminant -/

section RankEqChar

/-- Over a unique factorization domain `R` of positive characteristic `p = ringChar R`, if
`(P, Q)` is a regular Lucas sequence and `ϖ : R` is an irreducible element of finite rank of
appearance, then `ϖ ∣ P ^ 2 - 4 * Q` if and only if
`lucasIdealRank P Q (Ideal.span {ϖ}) = (ringChar R : ℕ∞)`. -/
theorem dvd_discriminant_iff_lucasIdealRank_eq_ringChar
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hreg : IsRegularLucas P Q) (hp : 0 < ringChar R)
    {ϖ : R} (hϖ : Irreducible ϖ)
    (hr : lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) < ⊤) :
    ϖ ∣ P ^ 2 - 4 * Q ↔
      lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = (ringChar R : ℕ∞) := by
  let p := ringChar R
  have hp0 : p ≠ 0 := hp.ne'
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero R p).resolve_right hp0
  have hϖ_prime : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ
  have hI_prime : (Ideal.span ({ϖ} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ_prime
  have hI_lt : Ideal.span ({ϖ} : Set R) < ⊤ := by
    rw [lt_top_iff_ne_top, Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
    exact fun h1 ↦ hϖ.not_isUnit (isUnit_of_dvd_one h1)
  have hD : (Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R)) ⊔
      Ideal.span ({ϖ} : Set R) = ⊤ := by
    rw [hreg.span_sup_eq_top, top_sup_eq]
  have hUp_sq : lucasU P Q p ^ 2 = (P ^ 2 - 4 * Q) ^ (p - 1) := by
    have hsq := lucasU_prime_pow_mul_sq (p := p) hp0 P Q 1 1
    simpa [pow_one, mul_one, lucasU_one, one_pow] using hsq
  constructor
  · intro hdvd_Δ
    have hdvd_pow : P ^ 2 - 4 * Q ∣ (P ^ 2 - 4 * Q) ^ (p - 1) :=
      dvd_pow_self _ (Nat.sub_ne_zero_of_lt hp_prime.one_lt)
    have hdvd_sq : ϖ ∣ lucasU P Q p ^ 2 := hUp_sq ▸ hdvd_Δ.trans hdvd_pow
    have hdvd_Up : ϖ ∣ lucasU P Q p := hϖ_prime.dvd_of_dvd_pow hdvd_sq
    have hle_span : Ideal.span ({lucasU P Q p} : Set R) ≤ Ideal.span ({ϖ} : Set R) :=
      Ideal.span_singleton_le_span_singleton.mpr hdvd_Up
    have hr_dvd : (lucasIdealRank P Q (Ideal.span ({ϖ} : Set R))).toNat ∣ p :=
      (span_lucasU_le_iff_toNat_rank_dvd hreg.not_isDegenerate hI_prime hD hr p).mp hle_span
    have hr_eq : lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) =
        ((lucasIdealRank P Q (Ideal.span ({ϖ} : Set R))).toNat : ℕ∞) :=
      (ENat.natCast_toNat hr.ne).symm
    have h2_le : 2 ≤ (lucasIdealRank P Q (Ideal.span ({ϖ} : Set R))).toNat :=
      two_le_of_lucasIdealRank_eq hI_lt hr_eq
    rcases (Nat.dvd_prime hp_prime).mp hr_dvd with h1 | hp_eq
    · omega
    · rw [hr_eq, hp_eq]
  · intro hrank
    have hdvd_Up : ϖ ∣ lucasU P Q p :=
      Ideal.span_singleton_le_span_singleton.mp (lucasIdealRank_spec hrank).2.1
    have hdvd_sq : ϖ ∣ lucasU P Q p ^ 2 := dvd_pow hdvd_Up two_ne_zero
    rw [hUp_sq] at hdvd_sq
    exact hϖ_prime.dvd_of_dvd_pow hdvd_sq

end RankEqChar

/-! ### Valuation theorem in positive characteristic -/

section PosCharValuation

/-- Over a unique factorization domain `R` of positive characteristic `p = ringChar R`, for any
non-degenerate Lucas sequence `(P, Q)`, irreducible `ϖ : R`, and `k : ℕ`, the product
`(p ^ k - 1) * multiplicity ϖ (P ^ 2 - 4 * Q)` is even (including when `p = 2`). -/
theorem two_dvd_prime_pow_sub_one_mul_multiplicity_discriminant
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hnd : ¬ IsDegenerateLucas P Q) (hp : 0 < ringChar R)
    {ϖ : R} (hϖ : Irreducible ϖ) (k : ℕ) :
    2 ∣ ((ringChar R) ^ k - 1) * multiplicity ϖ (P ^ 2 - 4 * Q) := by
  have h2 := two_mul_multiplicity_lucasU_prime_pow_mul hnd hp hϖ k (le_rfl : 1 ≤ 1)
  rw [lucasU_one, multiplicity_one_right, mul_zero, add_zero] at h2
  exact ⟨multiplicity ϖ (lucasU P Q ((ringChar R) ^ k * 1)), h2.symm⟩

/-- **Valuation formula for Lucas sequences in positive characteristic**
(`\label{THMvaluationLucas}`): over a UFD `R` of positive characteristic `p = ringChar R`, if
`(P, Q)` is a regular Lucas sequence, `ϖ : R` is irreducible with
`lucasIdealRank P Q (Ideal.span {ϖ}) = r`, and `1 ≤ n`, then
`multiplicity ϖ (lucasU P Q (r * n)) =`
`p ^ padicValNat p n * multiplicity ϖ (lucasU P Q r) +`
`((p ^ padicValNat p n - 1) * multiplicity ϖ (P ^ 2 - 4 * Q)) / 2`. -/
theorem multiplicity_lucasU_rank_mul_of_pos_ringChar
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hreg : IsRegularLucas P Q) (hp : 0 < ringChar R)
    {ϖ : R} (hϖ : Irreducible ϖ)
    {r : ℕ} (hr : lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = r)
    {n : ℕ} (hn : 1 ≤ n) :
    multiplicity ϖ (lucasU P Q (r * n)) =
      (ringChar R) ^ padicValNat (ringChar R) n * multiplicity ϖ (lucasU P Q r) +
        (((ringChar R) ^ padicValNat (ringChar R) n - 1) *
          multiplicity ϖ (P ^ 2 - 4 * Q)) / 2 := by
  set p := ringChar R
  have hp_prime : p.Prime := (CharP.char_is_prime_or_zero R p).resolve_right hp.ne'
  let u := padicValNat p n
  let lam := n.divMaxPow p
  have hfac : lam * p ^ u = n := Nat.divMaxPow_mul_pow_padicValNat p n
  have hndvd : ¬ p ∣ lam := Nat.not_dvd_divMaxPow hp_prime.one_lt (by omega)
  have hcop : Nat.Coprime lam p := (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm
  have hgcd : Nat.gcd (r * n) (r * p ^ (u + 1)) = r * p ^ u := by
    calc
      Nat.gcd (r * n) (r * p ^ (u + 1))
        = Nat.gcd ((r * p ^ u) * lam) ((r * p ^ u) * p) := by
          rw [← hfac, pow_succ]
          ring_nf
      _ = (r * p ^ u) * Nat.gcd lam p := Nat.gcd_mul_left _ _ _
      _ = r * p ^ u := by rw [hcop.gcd_eq_one, mul_one]
  have hr1 : 1 ≤ r := (lucasIdealRank_spec hr).1
  have hr_dvd : ϖ ∣ lucasU P Q r :=
    Ideal.span_singleton_le_span_singleton.mp (lucasIdealRank_spec hr).2.1
  have hUr0 : lucasU P Q r ≠ 0 := hreg.lucasU_ne_zero hr1
  have hUr_mult_pos : 1 ≤ multiplicity ϖ (lucasU P Q r) :=
    multiplicity_pos_of_dvd hr_dvd (finiteMultiplicity_of_irreducible hϖ hUr0)
  have hrn_ge : 1 ≤ r * n := Nat.mul_pos hr1 hn
  have hpu_ge : 1 ≤ p ^ u := Nat.one_le_pow u p hp
  have hpu1_ge : 1 ≤ p ^ (u + 1) := Nat.one_le_pow (u + 1) p hp
  have hrpu_ge : 1 ≤ r * p ^ u := Nat.mul_pos hr1 hpu_ge
  have hrpu1_ge : 1 ≤ r * p ^ (u + 1) := Nat.mul_pos hr1 hpu1_ge
  have hUrn0 : lucasU P Q (r * n) ≠ 0 := hreg.lucasU_ne_zero hrn_ge
  have hUrpu0 : lucasU P Q (r * p ^ u) ≠ 0 := hreg.lucasU_ne_zero hrpu_ge
  have hUrpu10 : lucasU P Q (r * p ^ (u + 1)) ≠ 0 := hreg.lucasU_ne_zero hrpu1_ge
  have hspan :
      Ideal.span ({lucasU P Q (r * n)} : Set R) ⊔
          Ideal.span ({lucasU P Q (r * p ^ (u + 1))} : Set R) =
        Ideal.span ({lucasU P Q (r * p ^ u)} : Set R) := by
    rw [hreg.span_lucasU_sup_eq_gcd (r * n) (r * p ^ (u + 1)), hgcd]
  have hmin := multiplicity_eq_min_of_span_sup_eq_span hϖ hUrn0 hUrpu10 hUrpu0 hspan
  have h2u := two_mul_multiplicity_lucasU_prime_pow_mul hreg.not_isDegenerate hp hϖ u hr1
  have h2u1 := two_mul_multiplicity_lucasU_prime_pow_mul hreg.not_isDegenerate hp hϖ (u + 1) hr1
  rw [mul_comm (p ^ u) r, mul_assoc 2 (p ^ u)] at h2u
  rw [mul_comm (p ^ (u + 1)) r, mul_assoc 2 (p ^ (u + 1))] at h2u1
  have hpow_lt : p ^ u < p ^ (u + 1) := by
    rw [pow_succ]
    exact lt_mul_of_one_lt_right hpu_ge hp_prime.one_lt
  have h2lt :
      2 * multiplicity ϖ (lucasU P Q (r * p ^ u)) <
        2 * multiplicity ϖ (lucasU P Q (r * p ^ (u + 1))) := by
    rw [h2u, h2u1]
    have hΔ_le : (p ^ u - 1) * multiplicity ϖ (P ^ 2 - 4 * Q) ≤
        (p ^ (u + 1) - 1) * multiplicity ϖ (P ^ 2 - 4 * Q) :=
      Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hpow_lt.le 1)
    have hUr_lt : 2 * (p ^ u * multiplicity ϖ (lucasU P Q r)) <
        2 * (p ^ (u + 1) * multiplicity ϖ (lucasU P Q r)) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_right hpow_lt hUr_mult_pos) (by decide)
    exact add_lt_add_of_le_of_lt hΔ_le hUr_lt
  have hlt : multiplicity ϖ (lucasU P Q (r * p ^ u)) <
      multiplicity ϖ (lucasU P Q (r * p ^ (u + 1))) := by
    omega
  have heq_pu : multiplicity ϖ (lucasU P Q (r * n)) = multiplicity ϖ (lucasU P Q (r * p ^ u)) := by
    rcases le_total (multiplicity ϖ (lucasU P Q (r * n)))
        (multiplicity ϖ (lucasU P Q (r * p ^ (u + 1)))) with hle | hle
    · rw [min_eq_left hle] at hmin
      exact hmin.symm
    · rw [min_eq_right hle] at hmin
      omega
  rw [heq_pu, mul_comm r (p ^ u)]
  exact multiplicity_lucasU_prime_pow_mul hreg.not_isDegenerate hp hϖ u hr1

/-- Exact odd-characteristic form of `multiplicity_lucasU_rank_mul_of_pos_ringChar` when
`2 < ringChar R`. -/
theorem multiplicity_lucasU_rank_mul_of_two_lt_ringChar
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hreg : IsRegularLucas P Q) (hp : 2 < ringChar R)
    {ϖ : R} (hϖ : Irreducible ϖ)
    {r : ℕ} (hr : lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = r)
    {n : ℕ} (hn : 1 ≤ n) :
    multiplicity ϖ (lucasU P Q (r * n)) =
      (ringChar R) ^ padicValNat (ringChar R) n * multiplicity ϖ (lucasU P Q r) +
        ((ringChar R) ^ padicValNat (ringChar R) n - 1) / 2 *
          multiplicity ϖ (P ^ 2 - 4 * Q) := by
  have hp_pos : 0 < ringChar R := by omega
  have hp_prime : (ringChar R).Prime := (CharP.char_is_prime_or_zero R (ringChar R)).resolve_right
    hp_pos.ne'
  have hodd : Odd ((ringChar R) ^ padicValNat (ringChar R) n) :=
    (hp_prime.odd_of_ne_two (by omega)).pow
  rcases hodd with ⟨k, hk⟩
  have hform := multiplicity_lucasU_rank_mul_of_pos_ringChar hreg hp_pos hϖ hr hn
  rw [hform, hk]
  congr 1
  have h2k : (2 * k + 1 - 1) = 2 * k := by omega
  rw [h2k, mul_assoc, Nat.mul_div_cancel_left _ (by decide),
    Nat.mul_div_cancel_left _ (by decide)]

end PosCharValuation

/-! ### Binomial companion expansion \eqref{EdForm1} -/

section BinomialExpansion

private theorem esymm_fin_two_vec {R : Type*} [CommSemiring R] :
    (fun i : Fin 2 ↦ MvPolynomial.esymm (Fin 2) R (i + 1)) =
      ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1] := by
  ext i
  fin_cases i
  · simp [MvPolynomial.esymm_one, Fin.sum_univ_two]
  · have hpow : Finset.powersetCard 2 (Finset.univ : Finset (Fin 2)) = {{0, 1}} := by decide
    simp [MvPolynomial.esymm, hpow, Finset.prod_pair (by decide : (0 : Fin 2) ≠ 1)]

private theorem eval₂_add_mul_injective :
    Function.Injective
      (MvPolynomial.eval₂ (Int.castRingHom (MvPolynomial (Fin 2) ℤ))
        ![MvPolynomial.X 0 + MvPolynomial.X 1, MvPolynomial.X 0 * MvPolynomial.X 1]) := by
  have hinj := MvPolynomial.esymmAlgHom_injective (σ := Fin 2) ℤ (n := 2) (by decide)
  intro p q hpq
  apply hinj
  ext1
  rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply, esymm_fin_two_vec,
    MvPolynomial.aeval_def, MvPolynomial.aeval_def]
  have hcomp :
      algebraMap ℤ (MvPolynomial (Fin 2) ℤ) =
        Int.castRingHom (MvPolynomial (Fin 2) ℤ) :=
    Subsingleton.elim _ _
  rw [hcomp]
  exact hpq

private theorem add_pow_sub_sub_pow {S : Type*} [CommRing S] (X Y : S)
    {n : ℕ} (hn : 1 ≤ n) :
    (X + Y) ^ n - (X - Y) ^ n =
      2 * ∑ i ∈ Finset.range ((n - 1) / 2 + 1),
        (Nat.choose n (2 * i + 1) : S) * Y ^ (2 * i + 1) * X ^ (n - (2 * i + 1)) := by
  have hadd : (X + Y) ^ n = ∑ j ∈ Finset.range (n + 1),
      Y ^ j * X ^ (n - j) * (Nat.choose n j : S) := by
    rw [add_comm, add_pow]
  have hsub : (X - Y) ^ n = ∑ j ∈ Finset.range (n + 1),
      (-Y) ^ j * X ^ (n - j) * (Nat.choose n j : S) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
  rw [hadd, hsub, ← Finset.sum_sub_distrib]
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (n + 1)) (fun j ↦ j % 2 = 1)]
  have heven : ∑ j ∈ (Finset.range (n + 1)).filter (fun j ↦ ¬ j % 2 = 1),
      (Y ^ j * X ^ (n - j) * (Nat.choose n j : S) -
        (-Y) ^ j * X ^ (n - j) * (Nat.choose n j : S)) = 0 := by
    refine Finset.sum_eq_zero fun j hj ↦ ?_
    rw [Finset.mem_filter] at hj
    have hmod : j % 2 = 0 := by omega
    have hj_even : Even j := Nat.even_iff.mpr hmod
    rw [hj_even.neg_pow, sub_self]
  rw [heven, add_zero, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun i _ ↦ 2 * i + 1) ?_ ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, by omega⟩
  · intro i₁ _ i₂ _ h
    omega
  · intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact ⟨j / 2, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    have hodd : (-Y) ^ (2 * i + 1) = - Y ^ (2 * i + 1) :=
      Odd.neg_pow ⟨i, rfl⟩ Y
    rw [hodd]
    ring

private theorem two_pow_mul_lucasU_mul_universal (k n : ℕ) :
    (2 : MvPolynomial (Fin 2) ℤ) ^ (n - 1) *
        lucasU (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1) (k * n) =
      ∑ i ∈ Finset.range ((n - 1) / 2 + 1),
        (Nat.choose n (2 * i + 1) : MvPolynomial (Fin 2) ℤ) *
          (MvPolynomial.X (0 : Fin 2) ^ 2 - 4 * MvPolynomial.X 1) ^ i *
          lucasU (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1) k ^ (2 * i + 1) *
          lucasV (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1) k ^ (n - (2 * i + 1)) := by
  let R₀ := MvPolynomial (Fin 2) ℤ
  let a : R₀ := MvPolynomial.X 0
  let b : R₀ := MvPolynomial.X 1
  cases n with
  | zero => simp
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    apply eval₂_add_mul_injective
    have hab_ne : a - b ≠ 0 := by
      intro h
      have hc := congrArg (fun f : R₀ ↦ f.coeff (Finsupp.single 0 1)) h
      rw [MvPolynomial.coeff_sub] at hc
      dsimp [a, b] at hc
      rw [MvPolynomial.coeff_X, MvPolynomial.coeff_X] at hc
      simp [Finsupp.ext_iff] at hc
    have h2_ne : (2 : R₀) ≠ 0 := by
      intro h
      have hc := congrArg (fun f : R₀ ↦ f.coeff 0) h
      simp at hc
    have h2ab_ne : (2 : R₀) * (a - b) ≠ 0 := mul_ne_zero h2_ne hab_ne
    apply mul_left_cancel₀ h2ab_ne
    have hmap_lhs :
        MvPolynomial.eval₂ (Int.castRingHom R₀) ![a + b, a * b]
            ((2 : R₀) ^ ((m + 1) - 1) *
              lucasU (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1) (k * (m + 1))) =
          (2 : R₀) ^ m * lucasU (a + b) (a * b) (k * (m + 1)) := by
      rw [← MvPolynomial.coe_eval₂Hom, map_mul, map_pow, map_ofNat, map_lucasU]
      simp [a, b]
    have hmap_rhs :
        MvPolynomial.eval₂ (Int.castRingHom R₀) ![a + b, a * b]
            (∑ i ∈ Finset.range ((m + 1 - 1) / 2 + 1),
              (Nat.choose (m + 1) (2 * i + 1) : R₀) *
                (MvPolynomial.X (0 : Fin 2) ^ 2 - 4 * MvPolynomial.X 1) ^ i *
                lucasU (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1) k ^ (2 * i + 1) *
                lucasV (MvPolynomial.X (0 : Fin 2)) (MvPolynomial.X 1) k ^
                  (m + 1 - (2 * i + 1))) =
          ∑ i ∈ Finset.range (m / 2 + 1),
            (Nat.choose (m + 1) (2 * i + 1) : R₀) * ((a - b) ^ 2) ^ i *
              lucasU (a + b) (a * b) k ^ (2 * i + 1) *
              lucasV (a + b) (a * b) k ^ (m + 1 - (2 * i + 1)) := by
      rw [← MvPolynomial.coe_eval₂Hom, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [map_mul, map_pow, map_natCast, map_sub, map_ofNat, MvPolynomial.coe_eval₂Hom,
        MvPolynomial.eval₂_X, Matrix.cons_val_zero, Matrix.cons_val_one, map_lucasU, map_lucasV]
      have hdisc : (a + b) ^ 2 - 4 * (a * b) = (a - b) ^ 2 := by ring
      rw [hdisc]
    rw [hmap_lhs, hmap_rhs]
    let U := lucasU (a + b) (a * b) k
    let V := lucasV (a + b) (a * b) k
    have h2a : 2 * a ^ k = V + (a - b) * U := by
      have hU := sub_mul_lucasU_eq_sub_pow a b k
      have hV := lucasV_eq_add_pow a b k
      dsimp [U, V]
      rw [hU, hV]
      ring
    have h2b : 2 * b ^ k = V - (a - b) * U := by
      have hU := sub_mul_lucasU_eq_sub_pow a b k
      have hV := lucasV_eq_add_pow a b k
      dsimp [U, V]
      rw [hU, hV]
      ring
    have h2_lhs :
        (2 : R₀) * (a - b) * ((2 : R₀) ^ m * lucasU (a + b) (a * b) (k * (m + 1))) =
          (V + (a - b) * U) ^ (m + 1) - (V - (a - b) * U) ^ (m + 1) := by
      calc
        (2 : R₀) * (a - b) * ((2 : R₀) ^ m * lucasU (a + b) (a * b) (k * (m + 1)))
          = (2 : R₀) ^ (m + 1) * ((a - b) * lucasU (a + b) (a * b) (k * (m + 1))) := by
              rw [pow_succ']; ring
        _ = (2 : R₀) ^ (m + 1) * (a ^ (k * (m + 1)) - b ^ (k * (m + 1))) := by
              rw [sub_mul_lucasU_eq_sub_pow]
        _ = (2 * a ^ k) ^ (m + 1) - (2 * b ^ k) ^ (m + 1) := by
              rw [pow_mul, pow_mul, mul_sub, ← mul_pow, ← mul_pow]
        _ = (V + (a - b) * U) ^ (m + 1) - (V - (a - b) * U) ^ (m + 1) := by
              rw [h2a, h2b]
    rw [h2_lhs, add_pow_sub_sub_pow V ((a - b) * U) hn, Nat.add_sub_cancel]
    calc
      (2 : R₀) * ∑ i ∈ Finset.range (m / 2 + 1),
          (Nat.choose (m + 1) (2 * i + 1) : R₀) * ((a - b) * U) ^ (2 * i + 1) *
            V ^ (m + 1 - (2 * i + 1))
        = (2 : R₀) * (a - b) * ∑ i ∈ Finset.range (m / 2 + 1),
            (Nat.choose (m + 1) (2 * i + 1) : R₀) * ((a - b) ^ 2) ^ i *
              U ^ (2 * i + 1) * V ^ (m + 1 - (2 * i + 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [mul_pow, ← pow_mul, mul_comm 2 i, pow_succ']
          ring

/-- Binomial expansion (`\eqref{EdForm1}`) for `(2 : R) ^ (n - 1) * lucasU P Q (k * n)` over any
commutative ring `R`. -/
theorem two_pow_mul_lucasU_mul {R : Type*} [CommRing R] (P Q : R) (k n : ℕ) :
    (2 : R) ^ (n - 1) * lucasU P Q (k * n) =
      ∑ i ∈ Finset.range ((n - 1) / 2 + 1),
        (Nat.choose n (2 * i + 1) : R) * (P ^ 2 - 4 * Q) ^ i *
          lucasU P Q k ^ (2 * i + 1) * lucasV P Q k ^ (n - (2 * i + 1)) := by
  have h := congrArg (MvPolynomial.eval₂Hom (Int.castRingHom R) ![P, Q])
    (two_pow_mul_lucasU_mul_universal k n)
  simp only [map_mul, map_pow, map_ofNat, map_lucasU, map_sum, map_natCast, map_sub, map_lucasV,
    MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_X, Matrix.cons_val_zero,
    Matrix.cons_val_one] at h
  exact h

/-- Congruence extraction from `two_pow_mul_lucasU_mul` modulo `lucasU P Q k ^ 2`:
`(2 : R) ^ (n - 1) * lucasU P Q (k * n) = (n : R) * lucasU P Q k * lucasV P Q k ^ (n - 1) +
C * lucasU P Q k ^ 2` for some `C : R`. -/
theorem two_pow_mul_lucasU_mul_sub_eq_mul_sq {R : Type*} [CommRing R]
    (P Q : R) (k n : ℕ) :
    ∃ C : R,
      (2 : R) ^ (n - 1) * lucasU P Q (k * n) =
        (n : R) * lucasU P Q k * lucasV P Q k ^ (n - 1) + C * lucasU P Q k ^ 2 := by
  let f : ℕ → R := fun i ↦
    (Nat.choose n (2 * i + 1) : R) * (P ^ 2 - 4 * Q) ^ i *
      lucasU P Q k ^ (2 * i + 1) * lucasV P Q k ^ (n - (2 * i + 1))
  have hsplit : ∑ i ∈ Finset.range ((n - 1) / 2 + 1), f i =
      f 0 + ∑ i ∈ Finset.range ((n - 1) / 2), f (i + 1) := by
    rw [Finset.sum_range_succ', add_comm]
  have hf0 : f 0 = (n : R) * lucasU P Q k * lucasV P Q k ^ (n - 1) := by
    simp [f, Nat.choose_one_right]
  refine ⟨∑ i ∈ Finset.range ((n - 1) / 2),
      (Nat.choose n (2 * (i + 1) + 1) : R) * (P ^ 2 - 4 * Q) ^ (i + 1) *
        lucasU P Q k ^ (2 * i + 1) * lucasV P Q k ^ (n - (2 * (i + 1) + 1)), ?_⟩
  rw [two_pow_mul_lucasU_mul P Q k n]
  change ∑ i ∈ Finset.range ((n - 1) / 2 + 1), f i = _
  rw [hsplit, hf0, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  dsimp [f]
  have hpow : lucasU P Q k ^ (2 * (i + 1) + 1) =
      lucasU P Q k ^ (2 * i + 1) * lucasU P Q k ^ 2 := by
    rw [show 2 * (i + 1) + 1 = (2 * i + 1) + 2 by omega, pow_add]
  rw [hpow]
  ring

end BinomialExpansion

/-! ### Characteristic-zero polynomial rings and constant-prime counterexample -/

section CharZeroPoly

open Polynomial

private theorem not_dvd_C_of_pos_natDegree {A : Type*} [CommRing A] [IsDomain A]
    {ϖ : A[X]} (hdeg : 0 < ϖ.natDegree) {c : A} (hc : c ≠ 0) :
    ¬ ϖ ∣ Polynomial.C c := by
  intro hdvd
  have hCc0 : Polynomial.C c ≠ 0 := Polynomial.C_ne_zero.mpr hc
  have hle := Polynomial.natDegree_le_of_dvd hdvd hCc0
  rw [Polynomial.natDegree_C] at hle
  omega

/-- **Valuation theorem for polynomial rings of characteristic zero** (`\label{ThmValp=0}`,
repaired with the required positive-degree hypothesis `0 < ϖ.natDegree`): over `A[X]` where `A` is
a UFD of characteristic `0`, if `(P, Q)` is a regular Lucas sequence, `ϖ : A[X]` is irreducible with
`0 < ϖ.natDegree` and `lucasIdealRank P Q (Ideal.span {ϖ}) = r`, and `1 ≤ n`, then
`multiplicity ϖ (lucasU P Q (r * n)) = multiplicity ϖ (lucasU P Q r)`. -/
theorem multiplicity_lucasU_rank_mul_of_charZero
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CharZero A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    {ϖ : A[X]} (hϖ : Irreducible ϖ) (hdeg : 0 < ϖ.natDegree)
    {r : ℕ} (hr : lucasIdealRank P Q (Ideal.span ({ϖ} : Set A[X])) = r)
    {n : ℕ} (hn : 1 ≤ n) :
    multiplicity ϖ (lucasU P Q (r * n)) = multiplicity ϖ (lucasU P Q r) := by
  have hϖ_prime : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ
  have hnot_dvd_four : ¬ ϖ ∣ (4 : A[X]) := by
    rw [← Polynomial.C_ofNat]
    exact not_dvd_C_of_pos_natDegree hdeg (by norm_num)
  have hnot_dvd_n : ¬ ϖ ∣ (n : A[X]) := by
    rw [← Polynomial.C_eq_natCast]
    exact not_dvd_C_of_pos_natDegree hdeg (Nat.cast_ne_zero.mpr (by omega))
  have hr1 : 1 ≤ r := (lucasIdealRank_spec hr).1
  have hr_dvd : ϖ ∣ lucasU P Q r :=
    Ideal.span_singleton_le_span_singleton.mp (lucasIdealRank_spec hr).2.1
  have hnot_dvd_V : ¬ ϖ ∣ lucasV P Q r := by
    intro hV
    have hdvd_4Qr : ϖ ∣ 4 * Q ^ r := by
      rw [← lucasV_sq_sub_discriminant_mul_lucasU_sq P Q r]
      exact dvd_sub (dvd_pow hV two_ne_zero) (dvd_mul_of_dvd_right (dvd_pow hr_dvd two_ne_zero) _)
    rcases hϖ_prime.dvd_mul.mp hdvd_4Qr with h4 | hQr
    · exact hnot_dvd_four h4
    · have hQ : ϖ ∣ Q := hϖ_prime.dvd_of_dvd_pow hQr
      have hI_lt : Ideal.span ({ϖ} : Set A[X]) < ⊤ := by
        rw [lt_top_iff_ne_top, Ideal.ne_top_iff_one, Ideal.mem_span_singleton]
        exact fun h1 ↦ hϖ.not_isUnit (isUnit_of_dvd_one h1)
      have hD : (Ideal.span ({P} : Set A[X]) ⊔ Ideal.span ({Q} : Set A[X])) ⊔
          Ideal.span ({ϖ} : Set A[X]) = ⊤ := by
        rw [hreg.span_sup_eq_top, top_sup_eq]
      rcases span_Q_sup_eq_top_or_lucasIdealRank_eq_top
          hreg.not_isDegenerate hI_lt hD with hsup | htop
      · have hle : Ideal.span ({Q} : Set A[X]) ≤ Ideal.span ({ϖ} : Set A[X]) :=
          Ideal.span_singleton_le_span_singleton.mpr hQ
        rw [sup_of_le_right hle] at hsup
        exact hI_lt.ne hsup
      · rw [hr] at htop
        exact ENat.natCast_ne_top r htop
  have hnot_dvd_Vpow : ¬ ϖ ∣ lucasV P Q r ^ (n - 1) :=
    fun h ↦ hnot_dvd_V (hϖ_prime.dvd_of_dvd_pow h)
  have hUr0 : lucasU P Q r ≠ 0 := hreg.lucasU_ne_zero hr1
  have hUrn0 : lucasU P Q (r * n) ≠ 0 := hreg.lucasU_ne_zero (Nat.mul_pos hr1 hn)
  have hfz : FiniteMultiplicity ϖ (lucasU P Q r) := finiteMultiplicity_of_irreducible hϖ hUr0
  have hfzn : FiniteMultiplicity ϖ (lucasU P Q (r * n)) :=
    finiteMultiplicity_of_irreducible hϖ hUrn0
  set m := multiplicity ϖ (lucasU P Q r)
  have hm_ge : 1 ≤ m := multiplicity_pos_of_dvd hr_dvd hfz
  have hm_le : m ≤ multiplicity ϖ (lucasU P Q (r * n)) :=
    hfzn.le_multiplicity_of_pow_dvd
      ((pow_multiplicity_dvd ϖ (lucasU P Q r)).trans (lucasU_dvd_lucasU_mul P Q r n))
  have hnot_dvd_Urn : ¬ ϖ ^ (m + 1) ∣ lucasU P Q (r * n) := by
    intro hdvd_succ
    obtain ⟨C, hC⟩ := two_pow_mul_lucasU_mul_sub_eq_mul_sq P Q r n
    have hdvd_lhs : ϖ ^ (m + 1) ∣ (2 : A[X]) ^ (n - 1) * lucasU P Q (r * n) :=
      dvd_mul_of_dvd_right hdvd_succ _
    have hdvd_sq : ϖ ^ (m + 1) ∣ C * lucasU P Q r ^ 2 := by
      have hpow_le : ϖ ^ (m + 1) ∣ ϖ ^ (2 * m) := pow_dvd_pow ϖ (by omega)
      have hpow_sq : ϖ ^ (2 * m) ∣ lucasU P Q r ^ 2 := by
        rw [mul_comm 2 m, pow_mul]
        exact pow_dvd_pow_of_dvd (pow_multiplicity_dvd ϖ (lucasU P Q r)) 2
      exact (hpow_le.trans hpow_sq).trans (dvd_mul_left _ _)
    have hdvd_term : ϖ ^ (m + 1) ∣ (n : A[X]) * lucasU P Q r * lucasV P Q r ^ (n - 1) := by
      have hsub : (n : A[X]) * lucasU P Q r * lucasV P Q r ^ (n - 1) =
          (2 : A[X]) ^ (n - 1) * lucasU P Q (r * n) - C * lucasU P Q r ^ 2 := by
        rw [hC]
        ring
      rw [hsub]
      exact dvd_sub hdvd_lhs hdvd_sq
    have hn_ne : (n : A[X]) ≠ 0 := by
      intro h0
      exact hnot_dvd_n (h0 ▸ dvd_zero ϖ)
    have hVpow_ne : lucasV P Q r ^ (n - 1) ≠ 0 := by
      intro h0
      exact hnot_dvd_Vpow (h0 ▸ dvd_zero ϖ)
    have hfin_prod : FiniteMultiplicity ϖ
        ((n : A[X]) * lucasU P Q r * lucasV P Q r ^ (n - 1)) :=
      finiteMultiplicity_of_irreducible hϖ (mul_ne_zero (mul_ne_zero hn_ne hUr0) hVpow_ne)
    have hmult_le : m + 1 ≤
        multiplicity ϖ ((n : A[X]) * lucasU P Q r * lucasV P Q r ^ (n - 1)) :=
      hfin_prod.le_multiplicity_of_pow_dvd hdvd_term
    have hmult_eq : multiplicity ϖ ((n : A[X]) * lucasU P Q r * lucasV P Q r ^ (n - 1)) = m := by
      rw [multiplicity_mul_of_ne_zero hϖ (mul_ne_zero hn_ne hUr0) hVpow_ne,
        multiplicity_mul_of_ne_zero hϖ hn_ne hUr0,
        multiplicity_eq_zero_of_not_dvd hnot_dvd_n,
        multiplicity_eq_zero_of_not_dvd hnot_dvd_Vpow, zero_add, add_zero]
    omega
  have hlt_succ : multiplicity ϖ (lucasU P Q (r * n)) < m + 1 :=
    hfzn.multiplicity_lt_iff_not_dvd.mpr hnot_dvd_Urn
  omega

private theorem not_C_two_dvd_of_eval_zero_eq_one {f : ℤ[X]} (hf : f.eval 0 = 1) :
    ¬ Polynomial.C (2 : ℤ) ∣ f := by
  rintro ⟨q, hq⟩
  have hev := congrArg (Polynomial.eval 0) hq
  simp only [hf, Polynomial.eval_mul, Polynomial.eval_C] at hev
  omega

/-- Sharpness counterexample showing that `0 < ϖ.natDegree` cannot be omitted from
`multiplicity_lucasU_rank_mul_of_charZero`: over `ℤ[X]`, for `P = 1 + 2 * X`, `Q = -1`, and the
constant irreducible polynomial `ϖ = C 2`, `(P, Q)` satisfies `P ≠ 0`, `Q ≠ 0`, `0 < P.natDegree`,
and `IsRegularLucas P Q`, `lucasIdealRank P Q (Ideal.span {ϖ}) = 3`, and
`multiplicity ϖ (lucasU P Q (3 * 2)) = 3 ≠ 1 = multiplicity ϖ (lucasU P Q 3)`. -/
theorem exists_counterexample_multiplicity_lucasU_rank_mul_charZero_const_prime :
    ∃ (P Q ϖ : ℤ[X]),
      P ≠ 0 ∧ Q ≠ 0 ∧ 0 < P.natDegree ∧
        IsRegularLucas P Q ∧ Irreducible ϖ ∧ ϖ.natDegree = 0 ∧
        lucasIdealRank P Q (Ideal.span ({ϖ} : Set ℤ[X])) = 3 ∧
        multiplicity ϖ (lucasU P Q (3 * 2)) = 3 ∧
        multiplicity ϖ (lucasU P Q 3) = 1 ∧
        multiplicity ϖ (lucasU P Q (3 * 2)) ≠ multiplicity ϖ (lucasU P Q 3) := by
  let P : ℤ[X] := 1 + 2 * Polynomial.X
  let Q : ℤ[X] := -1
  let ϖ : ℤ[X] := Polynomial.C 2
  have hPdeg : 0 < P.natDegree := by
    by_contra h0
    have hc := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < 1)
    simp [P, Polynomial.coeff_one] at hc
  have hP0 : P ≠ 0 := fun h ↦ by simp [h] at hPdeg
  have hQ0 : Q ≠ 0 := by simp [Q]
  have hreg : IsRegularLucas P Q := by
    rw [isRegularLucas_iff_isCoprime, not_isDegenerateLucas_iff]
    refine ⟨fun n hn hUn ↦ ?_, isCoprime_one_right.neg_right⟩
    have hev := congrArg (Polynomial.eval (0 : ℤ)) hUn
    have hmap : Polynomial.eval (0 : ℤ) (lucasU P Q n) = lucasU (1 : ℤ) (-1) n := by
      have hm := map_lucasU (Polynomial.evalRingHom (0 : ℤ)) P Q n
      simp only [Polynomial.coe_evalRingHom, P, Q, Polynomial.eval_add, Polynomial.eval_one,
        Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, mul_zero, add_zero,
        Polynomial.eval_neg] at hm
      exact hm
    rw [hmap, lucasU_one_neg_one_eq_fib] at hev
    simp only [Polynomial.eval_zero, Nat.cast_eq_zero] at hev
    exact (Nat.fib_pos.mpr hn).ne' hev
  have hϖ_prime : Prime ϖ :=
    Polynomial.prime_C_iff.mpr (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)
  have hϖ : Irreducible ϖ := hϖ_prime.irreducible
  have hU2 : lucasU P Q 2 = 1 + 2 * Polynomial.X := by
    simp [lucasU_add_two, P]
  have hU3 : lucasU P Q 3 = ϖ * (2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1) := by
    have h3 : lucasU P Q 3 = P * lucasU P Q 2 - Q * lucasU P Q 1 := lucasU_add_two P Q 1
    rw [hU2, lucasU_one] at h3
    rw [h3]
    have hC2 : ϖ = 2 := by simp [ϖ]
    rw [hC2]
    dsimp [P, Q]
    ring
  have hV2 : lucasV P Q 2 = 4 * Polynomial.X ^ 2 + 4 * Polynomial.X + 3 := by
    have h2 : lucasV P Q 2 = P * lucasV P Q 1 - Q * lucasV P Q 0 := lucasV_add_two P Q 0
    rw [lucasV_zero, lucasV_one] at h2
    rw [h2]
    dsimp [P, Q]
    ring
  have hV3 : lucasV P Q 3 =
      ϖ ^ 2 * ((1 + 2 * Polynomial.X) * (Polynomial.X ^ 2 + Polynomial.X + 1)) := by
    have h3 : lucasV P Q 3 = P * lucasV P Q 2 - Q * lucasV P Q 1 := lucasV_add_two P Q 1
    rw [hV2, lucasV_one] at h3
    rw [h3]
    have hC2 : ϖ = 2 := by simp [ϖ]
    rw [hC2]
    dsimp [P, Q]
    ring
  have hU6 : lucasU P Q (3 * 2) =
      ϖ ^ 3 * ((2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1) *
        (1 + 2 * Polynomial.X) * (Polynomial.X ^ 2 + Polynomial.X + 1)) := by
    rw [mul_comm 3 2, lucasU_two_mul P Q 3, hU3, hV3]
    ring
  have hnot1 : ¬ ϖ ∣ lucasU P Q 1 := by
    rw [lucasU_one]
    exact fun h ↦ hϖ.not_isUnit (isUnit_of_dvd_one h)
  have hnot2 : ¬ ϖ ∣ lucasU P Q 2 := by
    rw [hU2]
    exact not_C_two_dvd_of_eval_zero_eq_one (by simp)
  have hdvd3 : ϖ ∣ lucasU P Q 3 := ⟨2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1, hU3⟩
  have hrank : lucasIdealRank P Q (Ideal.span ({ϖ} : Set ℤ[X])) = 3 := by
    refine (lucasIdealRank_span_singleton_eq_natCast_iff P Q ϖ 3).mpr
      ⟨by omega, hdvd3, fun k hk1 hk3 ↦ ?_⟩
    have hk : k = 1 ∨ k = 2 := by omega
    rcases hk with rfl | rfl
    · exact hnot1
    · exact hnot2
  have hmult3 : multiplicity ϖ (lucasU P Q 3) = 1 := by
    refine multiplicity_eq_of_dvd_of_not_dvd (by simpa using hdvd3) ?_
    intro h
    rw [pow_two, hU3, mul_dvd_mul_iff_left hϖ.ne_zero] at h
    exact not_C_two_dvd_of_eval_zero_eq_one (by simp) h
  have hmult6 : multiplicity ϖ (lucasU P Q (3 * 2)) = 3 := by
    refine multiplicity_eq_of_dvd_of_not_dvd ⟨_, hU6⟩ ?_
    intro h
    rw [pow_succ, hU6, mul_dvd_mul_iff_left (pow_ne_zero 3 hϖ.ne_zero)] at h
    exact not_C_two_dvd_of_eval_zero_eq_one (by simp) h
  refine ⟨P, Q, ϖ, hP0, hQ0, hPdeg, hreg, hϖ, by simp [ϖ], hrank, hmult6, hmult3, ?_⟩
  omega

end CharZeroPoly

/-! ### Concrete benchmarks in characteristic `2`, odd prime characteristic, and `ℤ[X]` -/

section Benchmarks

open Polynomial

/-- Characteristic `2` benchmark on `(ZMod 2)[X]`: for `P = X + 1`, `Q = X`, and `ϖ = X + 1`,
`multiplicity ϖ (lucasU P Q (2 * 2)) = 3`, `multiplicity ϖ (lucasU P Q 2) = 1`, and
`multiplicity ϖ (P ^ 2 - 4 * Q) = 2`. -/
example :
    let P : (ZMod 2)[X] := X + 1
    let Q : (ZMod 2)[X] := X
    let ϖ : (ZMod 2)[X] := X + 1
    multiplicity ϖ (lucasU P Q (2 * 2)) = 3 ∧
      multiplicity ϖ (lucasU P Q 2) = 1 ∧
      multiplicity ϖ (P ^ 2 - 4 * Q) = 2 := by
  let P : (ZMod 2)[X] := X + 1
  let Q : (ZMod 2)[X] := X
  let ϖ : (ZMod 2)[X] := X + 1
  have hreg : IsRegularLucas P Q := by
    rw [isRegularLucas_iff_isCoprime, not_isDegenerateLucas_iff]
    refine ⟨fun n hn hUn ↦ ?_, ⟨1, -1, by dsimp [P, Q]; ring⟩⟩
    have hev := congrArg (eval (0 : ZMod 2)) hUn
    have hmap : eval (0 : ZMod 2) (lucasU P Q n) = lucasU (1 : ZMod 2) 0 n := by
      have hm := map_lucasU (evalRingHom (0 : ZMod 2)) P Q n
      simp only [coe_evalRingHom, P, Q, eval_add, eval_X, eval_one, zero_add] at hm
      exact hm
    have hU10 : ∀ m : ℕ, 1 ≤ m → lucasU (1 : ZMod 2) 0 m = 1 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        cases k with
        | zero => omega
        | succ j => simp [lucasU_add_two, ih]
    rw [hmap, hU10 n hn] at hev
    simp at hev
  have hϖ : Irreducible ϖ := by
    have hsub : ϖ = X - C (1 : ZMod 2) := by
      dsimp [ϖ]
      simp [CharTwo.sub_eq_add]
    rw [hsub]
    exact irreducible_X_sub_C (1 : ZMod 2)
  have hrank : lucasIdealRank P Q (Ideal.span ({ϖ} : Set (ZMod 2)[X])) = 2 := by
    refine (lucasIdealRank_span_singleton_eq_natCast_iff P Q ϖ 2).mpr ⟨by omega, ?_, ?_⟩
    · simp [lucasU_add_two, P, ϖ]
    · intro k hk1 hk2
      have hk : k = 1 := by omega
      subst hk
      rw [lucasU_one]
      exact fun hdvd ↦ hϖ.not_isUnit (isUnit_of_dvd_one hdvd)
  have hU2 : lucasU P Q 2 = ϖ := by simp [lucasU_add_two, P, ϖ]
  have hmU2 : multiplicity ϖ (lucasU P Q 2) = 1 := by
    rw [hU2]
    exact hϖ.multiplicity_self
  have hΔ : P ^ 2 - 4 * Q = ϖ ^ 2 := by
    have h4 : (4 : (ZMod 2)[X]) = 0 := by
      rw [show (4 : (ZMod 2)[X]) = C ((4 : ℕ) : ZMod 2) from rfl,
        show ((4 : ℕ) : ZMod 2) = 0 from by decide, C_0]
    rw [h4, zero_mul, sub_zero]
  have hmΔ : multiplicity ϖ (P ^ 2 - 4 * Q) = 2 := by
    rw [hΔ, multiplicity_pow_of_ne_zero hϖ hϖ.ne_zero 2, hϖ.multiplicity_self, mul_one]
  have hchar : ringChar (ZMod 2)[X] = 2 := ringChar.eq_iff.mpr inferInstance
  have hthm := multiplicity_lucasU_rank_mul_of_pos_ringChar hreg
    (by rw [hchar]; decide) hϖ hrank (by decide : 1 ≤ 2)
  rw [hchar, Nat.padicValNat_def, multiplicity_self (by decide), hmU2, hmΔ] at hthm
  exact ⟨by simpa using hthm, hmU2, hmΔ⟩

/-- Odd prime-characteristic discriminant-rank and valuation benchmark on `(ZMod 3)[X]`: for
`P = X + 1`, `Q = 1`, and `ϖ = X`, `ϖ ∣ P ^ 2 - 4 * Q`,
`lucasIdealRank P Q (Ideal.span {ϖ}) = 3`, and `multiplicity ϖ (lucasU P Q (3 * 3)) = 4`. -/
example :
    let P : (ZMod 3)[X] := X + 1
    let Q : (ZMod 3)[X] := 1
    let ϖ : (ZMod 3)[X] := X
    ϖ ∣ P ^ 2 - 4 * Q ∧
      lucasIdealRank P Q (Ideal.span ({ϖ} : Set (ZMod 3)[X])) = 3 ∧
      multiplicity ϖ (lucasU P Q (3 * 3)) = 4 := by
  let P : (ZMod 3)[X] := X + 1
  let Q : (ZMod 3)[X] := 1
  let ϖ : (ZMod 3)[X] := X
  have hdeg_succ : ∀ n : ℕ, lucasU P Q (n + 1) ≠ 0 ∧ (lucasU P Q (n + 1)).natDegree = n := by
    intro n
    induction n using Nat.twoStepInduction with
    | zero => simp
    | one =>
      have h2 : lucasU P Q 2 = X + 1 := by simp [lucasU_add_two, P]
      rw [h2]
      exact ⟨X_add_C_ne_zero 1, natDegree_X_add_C 1⟩
    | more k ih0 ih1 =>
      rw [lucasU_add_two]
      have hPdeg : P.natDegree = 1 := natDegree_X_add_C 1
      have hPne : P ≠ 0 := X_add_C_ne_zero 1
      have hmul_deg : (P * lucasU P Q (k + 2)).natDegree = k + 2 := by
        rw [natDegree_mul hPne ih1.1, hPdeg, ih1.2]
        ring
      have hQ_deg_lt :
          (Q * lucasU P Q (k + 1)).natDegree < (P * lucasU P Q (k + 2)).natDegree := by
        rw [hmul_deg]
        calc
          (Q * lucasU P Q (k + 1)).natDegree
            ≤ Q.natDegree + (lucasU P Q (k + 1)).natDegree := natDegree_mul_le
          _ = k := by rw [natDegree_one, zero_add, ih0.2]
          _ < k + 2 := by omega
      refine ⟨sub_ne_zero_of_ne (fun h ↦ hQ_deg_lt.ne' (congrArg natDegree h)), ?_⟩
      rw [sub_eq_add_neg, natDegree_add_eq_left_of_natDegree_lt (by simpa using hQ_deg_lt),
        hmul_deg]
  have hreg : IsRegularLucas P Q := by
    rw [isRegularLucas_iff_isCoprime, not_isDegenerateLucas_iff]
    refine ⟨fun n hn ↦ ?_, isCoprime_one_right⟩
    cases n with
    | zero => omega
    | succ m => exact (hdeg_succ m).1
  have hϖ : Irreducible ϖ := irreducible_X
  have h3z : (3 : (ZMod 3)[X]) = 0 := by
    rw [show (3 : (ZMod 3)[X]) = C ((3 : ℕ) : ZMod 3) from rfl,
      show ((3 : ℕ) : ZMod 3) = 0 from by decide, C_0]
  have hU3 : lucasU P Q 3 = X * (X + 2) := by
    have h2 : lucasU P Q 2 = X + 1 := by simp [lucasU_add_two, P]
    have h3 : lucasU P Q 3 = P * lucasU P Q 2 - Q * lucasU P Q 1 := lucasU_add_two P Q 1
    rw [h2, lucasU_one] at h3
    rw [h3]
    dsimp [P, Q]
    ring
  have hΔ : P ^ 2 - 4 * Q = X * (X + 2) := by
    dsimp [P, Q]
    calc
      (X + 1 : (ZMod 3)[X]) ^ 2 - 4 * 1 = X * (X + 2) - 3 := by ring
      _ = X * (X + 2) := by rw [h3z, sub_zero]
  have hdvd_Δ : ϖ ∣ P ^ 2 - 4 * Q := ⟨X + 2, hΔ⟩
  have hlt_top : lucasIdealRank P Q (Ideal.span ({ϖ} : Set (ZMod 3)[X])) < ⊤ :=
    (lucasIdealRank_span_singleton_lt_top_iff P Q ϖ).mpr ⟨3, by omega, ⟨X + 2, hU3⟩⟩
  have hchar : ringChar (ZMod 3)[X] = 3 := ringChar.eq_iff.mpr inferInstance
  have hrank := (dvd_discriminant_iff_lucasIdealRank_eq_ringChar hreg
    (by rw [hchar]; decide) hϖ hlt_top).mp hdvd_Δ
  rw [hchar] at hrank
  have hnot_X_dvd : ¬ X ∣ (X + 2 : (ZMod 3)[X]) := by
    rintro ⟨q, hq⟩
    have hev := congrArg (eval (0 : ZMod 3)) hq
    simp only [eval_add, eval_X, eval_ofNat, zero_add, eval_mul, zero_mul] at hev
    revert hev
    decide
  have hmU3 : multiplicity ϖ (lucasU P Q 3) = 1 := by
    refine multiplicity_eq_of_dvd_of_not_dvd (by rw [pow_one]; exact ⟨X + 2, hU3⟩) fun h ↦ ?_
    rw [pow_two, hU3, mul_dvd_mul_iff_left X_ne_zero] at h
    exact hnot_X_dvd h
  have hmΔ : multiplicity ϖ (P ^ 2 - 4 * Q) = 1 := by
    refine multiplicity_eq_of_dvd_of_not_dvd (by rw [pow_one]; exact hdvd_Δ) fun h ↦ ?_
    rw [pow_two, hΔ, mul_dvd_mul_iff_left X_ne_zero] at h
    exact hnot_X_dvd h
  have hmult9 := multiplicity_lucasU_rank_mul_of_two_lt_ringChar hreg
    (by rw [hchar]; decide) hϖ hrank (by decide : 1 ≤ 3)
  rw [hchar, Nat.padicValNat_def, multiplicity_self (by decide), hmU3, hmΔ,
    show 3 ^ 1 * 1 + (3 ^ 1 - 1) / 2 * 1 = 4 from by decide] at hmult9
  exact ⟨hdvd_Δ, hrank, hmult9⟩

/-- Positive characteristic-zero benchmark on `ℤ[X]`: for `P = X`, `Q = -1`, `ϖ = X`, and
any `1 ≤ n`, `multiplicity X (lucasU X (-1) (2 * n)) = 1`. -/
example {n : ℕ} (hn : 1 ≤ n) :
    multiplicity (X : ℤ[X]) (lucasU (X : ℤ[X]) (-1) (2 * n)) = 1 := by
  have hreg : IsRegularLucas (X : ℤ[X]) (-1) := isRegularLucas_X_neg_one_int
  have hrank : lucasIdealRank (X : ℤ[X]) (-1) (Ideal.span ({(X : ℤ[X])} : Set ℤ[X])) = 2 := by
    refine (lucasIdealRank_span_singleton_eq_natCast_iff _ _ _ 2).mpr ⟨by omega, ?_, ?_⟩
    · simp [lucasU_add_two]
    · intro k hk1 hk2 hdvd
      have hk : k = 1 := by omega
      subst hk
      rw [lucasU_one] at hdvd
      exact irreducible_X.not_isUnit (isUnit_of_dvd_one hdvd)
  have h := multiplicity_lucasU_rank_mul_of_charZero hreg irreducible_X (by simp) hrank hn
  have hU2 : lucasU (X : ℤ[X]) (-1) 2 = X := by simp [lucasU_add_two]
  rw [h, hU2, (irreducible_X (R := ℤ)).multiplicity_self]

/-- Sharpness check in characteristic `2`: for `(P, Q) = (X + 1, X)` and `ϖ = X + 1` over
`(ZMod 2)[X]`, `multiplicity ϖ (P ^ 2 - 4 * Q) = 2` and `padicValNat 2 2 = 1`, so
`((2 ^ 1 - 1) / 2) * 2 = 0 ≠ 1 = ((2 ^ 1 - 1) * 2) / 2`. -/
example :
    ((2 ^ padicValNat 2 2 - 1) / 2) * 2 ≠ ((2 ^ padicValNat 2 2 - 1) * 2) / 2 := by
  rw [Nat.padicValNat_def, multiplicity_self (by decide)]
  decide

end Benchmarks

end Papers.arxiv_2410_04957

