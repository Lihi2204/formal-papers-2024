module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Joaquim Cera Da Conceição, "Primitive Divisors of Lucas Sequences in Polynomial Rings",
arXiv:2410.04957, https://arxiv.org/abs/2410.04957. Original paper copyright (c) 2025 the author,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author
is implied. See README.md. -/

public import Papers.arxiv_2410_04957.CyclotomicBase
public import Papers.arxiv_2410_04957.UfdValuation

import Mathlib.Algebra.Field.ZMod

/-!
# Cyclotomic Divisibility and Primitive Prime Divisors of Polynomial Lucas Sequences

This module formalizes the first part of Section 3 of `arXiv:2410.04957` (`\label{Section3}`),
establishing `Δ`-regularity under the Section 3 polynomial hypotheses, non-vanishing and additive
Möbius inversion for `multiplicity ϖ (lucasCyclotomic P Q n)`, the divisibility equivalence with
rank of appearance (`\label{LemmaQnUn}`), a characteristic-zero constant-prime sharpness
counterexample, and the characterization of primitive prime divisors of `lucasU P Q n` via
`0 < (lucasCyclotomic P Q n).natDegree`.

## Main declarations (in `Papers.«arxiv-2410.04957»`)

* `discriminant_ne_zero_of_span_sup_eq_top_of_pos_natDegree`,
  `isDeltaRegularLucas_of_span_sup_eq_top_of_pos_natDegree`,
  `isRegularLucas_of_span_sup_eq_top_of_pos_natDegree`: non-vanishing of the discriminant
  `P ^ 2 - 4 * Q` and `Δ`-regularity (hence regularity) when `P, Q : A[X]` are nonzero coprime
  polynomials with `0 < P.natDegree ∨ 0 < Q.natDegree` over an integral domain `A`.
* `lucasCyclotomic_ne_zero`, `multiplicity_lucasU_eq_sum_divisors_lucasCyclotomic`,
  `intCast_multiplicity_lucasCyclotomic_eq_sum_moebius`,
  `intCast_multiplicity_lucasCyclotomic_eq_sum_divisors_moebius`: non-vanishing of
  `lucasCyclotomic P Q n` and Möbius inversion for prime-power multiplicities.
* `multiplicity_lucasCyclotomic_eq_ite_rank_of_pos_ringChar`,
  `dvd_lucasCyclotomic_iff_lucasIdealRank_eq_of_pos_ringChar`,
  `multiplicity_lucasCyclotomic_eq_ite_rank_of_charZero`,
  `dvd_lucasCyclotomic_iff_lucasIdealRank_eq_of_charZero`,
  `multiplicity_lucasCyclotomic_eq_ite_rank`,
  `dvd_lucasCyclotomic_iff_lucasIdealRank_eq`: characterization of
  `multiplicity ϖ (lucasCyclotomic P Q n)` and `ϖ ∣ lucasCyclotomic P Q n` via
  `lucasIdealRank P Q (Ideal.span {ϖ}) = n`.
* `exists_counterexample_dvd_lucasCyclotomic_charZero_const_prime`: sharpness witness in `ℤ[X]`
  showing that `0 < ϖ.natDegree` cannot be omitted in characteristic `0`.
* `isPrimitivePrimeDivisor_iff_dvd_lucasCyclotomic`,
  `exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic_of_not_dvd`,
  `exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic`: existence of a primitive
  prime divisor of `lucasU P Q n` over `A[X]` (`A` a UFD, `¬ ringChar A ∣ n`) if and only if
  `0 < (lucasCyclotomic P Q n).natDegree`.

## Source correspondence

* `arXiv:2410.04957`, Section 3 (`Section3`, line 369):
  `discriminant_ne_zero_of_span_sup_eq_top_of_pos_natDegree`,
  `isDeltaRegularLucas_of_span_sup_eq_top_of_pos_natDegree`,
  `isRegularLucas_of_span_sup_eq_top_of_pos_natDegree`.
* `arXiv:2410.04957`, Section 3 (`Section3`, lines 387–394):
  `lucasCyclotomic_ne_zero`, `multiplicity_lucasU_eq_sum_divisors_lucasCyclotomic`,
  `intCast_multiplicity_lucasCyclotomic_eq_sum_moebius`,
  `intCast_multiplicity_lucasCyclotomic_eq_sum_divisors_moebius`.
* `arXiv:2410.04957`, Section 3 (`\label{LemmaQnUn}`, lines 395–407):
  `multiplicity_lucasCyclotomic_eq_ite_rank_of_pos_ringChar`,
  `dvd_lucasCyclotomic_iff_lucasIdealRank_eq_of_pos_ringChar`,
  `multiplicity_lucasCyclotomic_eq_ite_rank_of_charZero`,
  `dvd_lucasCyclotomic_iff_lucasIdealRank_eq_of_charZero`,
  `multiplicity_lucasCyclotomic_eq_ite_rank`, `dvd_lucasCyclotomic_iff_lucasIdealRank_eq`,
  `exists_counterexample_dvd_lucasCyclotomic_charZero_const_prime`.
* `arXiv:2410.04957`, Section 3 (`Section3`, line 408):
  `exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic_of_not_dvd`,
  `exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic`.
-/

public section

namespace Papers.arxiv_2410_04957

open LinearRecurrence

/-! ### Non-degeneracy and `Δ`-regularity over polynomial domains -/

section PolynomialRegularity

open Polynomial

private theorem algebraMap_injective_algebraicClosure {R : Type*} [CommRing R] [IsDomain R] :
    Function.Injective (algebraMap R (AlgebraicClosure (FractionRing R))) := by
  rw [IsScalarTower.algebraMap_eq R (FractionRing R) (AlgebraicClosure (FractionRing R)),
    RingHom.coe_comp]
  exact (RingHom.injective _).comp (IsFractionRing.injective R (FractionRing R))

/-- Over any integral domain `A`, if `P, Q : A[X]` are nonzero coprime polynomials such that at
least one has positive degree, then the discriminant `P ^ 2 - 4 * Q` is nonzero. -/
theorem discriminant_ne_zero_of_span_sup_eq_top_of_pos_natDegree
    {A : Type*} [CommRing A] [IsDomain A] {P Q : A[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : Ideal.span ({P} : Set A[X]) ⊔ Ideal.span ({Q} : Set A[X]) = ⊤)
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree) :
    P ^ 2 - 4 * Q ≠ 0 := by
  intro hΔ
  have hsq : P ^ 2 = 4 * Q := sub_eq_zero.mp hΔ
  by_cases h4 : (4 : A) = 0
  · have h4poly : (4 : A[X]) = 0 := by
      rw [← C_ofNat, h4, C_0]
    rw [h4poly, zero_mul] at hsq
    exact hP (eq_zero_of_pow_eq_zero hsq)
  · have hC4 : (C (4 : A) : A[X]) ≠ 0 := C_ne_zero.mpr h4
    have hdeg_eq : 2 * P.natDegree = Q.natDegree := by
      have h := congrArg natDegree hsq
      rw [natDegree_pow, ← C_ofNat, natDegree_mul hC4 hQ, natDegree_C, zero_add] at h
      exact h
    have hQpos : 0 < Q.natDegree := by
      rcases hdeg with hPpos | hQpos
      · omega
      · exact hQpos
    have hPQ_cop : IsCoprime (P ^ 2) Q :=
      ((ideal_span_sup_eq_top_iff_isCoprime P Q).mp hcop).pow_left
    obtain ⟨u, v, huv⟩ := hPQ_cop
    have hQunit : IsUnit Q := by
      refine isUnit_of_dvd_one ⟨u * 4 + v, ?_⟩
      calc
        1 = u * P ^ 2 + v * Q := huv.symm
        _ = u * (4 * Q) + v * Q := by rw [hsq]
        _ = Q * (u * 4 + v) := by ring
    exact hQpos.ne' (natDegree_eq_zero_of_isUnit hQunit)

/-- Over any integral domain `A`, if `P, Q : A[X]` are nonzero coprime polynomials such that at
least one has positive degree, then `(P, Q)` defines a `Δ`-regular Lucas sequence. -/
theorem isDeltaRegularLucas_of_span_sup_eq_top_of_pos_natDegree
    {A : Type*} [CommRing A] [IsDomain A] {P Q : A[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : Ideal.span ({P} : Set A[X]) ⊔ Ideal.span ({Q} : Set A[X]) = ⊤)
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree) :
    IsDeltaRegularLucas P Q := by
  have hΔ : P ^ 2 - 4 * Q ≠ 0 :=
    discriminant_ne_zero_of_span_sup_eq_top_of_pos_natDegree hP hQ hcop hdeg
  refine (isDeltaRegularLucas_iff P Q).mpr ⟨(isRegularLucas_iff P Q).mpr ⟨?_, hcop⟩, hΔ⟩
  intro hdegen
  let Kbar := AlgebraicClosure (FractionRing A[X])
  let φ : A[X] →+* Kbar := algebraMap A[X] Kbar
  have hinj : Function.Injective φ := algebraMap_injective_algebraicClosure
  obtain ⟨a, b, hsum, hprod⟩ := exists_charRoots_lucas P Q
  have hne : a ≠ b := by
    intro heq
    have hsq : (a - b) ^ 2 = 0 := by rw [heq, sub_self, zero_pow two_ne_zero]
    have hφ : φ (P ^ 2 - 4 * Q) = 0 := by
      calc
        φ (P ^ 2 - 4 * Q) = (a + b) ^ 2 - 4 * (a * b) := by
          rw [hsum, hprod, map_sub, map_pow, map_mul, map_ofNat]
        _ = (a - b) ^ 2 := by ring
        _ = 0 := hsq
    exact hΔ (hinj (by simpa using hφ))
  have hab0 : a * b ≠ 0 := by
    rw [hprod]
    intro h0
    exact hQ (hinj (by simpa using h0))
  have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
  have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
  obtain ⟨k, hk1, hUk⟩ := (isDegenerateLucas_iff P Q).mp hdegen
  have hU_alg : φ (lucasU P Q k) = 0 := by simp [hUk]
  rw [algebraMap_lucasU_eq_div_of_ne hsum hprod hne k] at hU_alg
  have hpow_eq : a ^ k = b ^ k :=
    sub_eq_zero.mp ((div_eq_zero_iff.mp hU_alg).resolve_right (sub_ne_zero.mpr hne))
  let ζ : Kbar := a / b
  have hζk : ζ ^ k = 1 := by
    dsimp [ζ]
    rw [div_pow, hpow_eq, div_self (pow_ne_zero k hb0)]
  have hζ_int : IsIntegral ℤ ζ := by
    refine ⟨X ^ k - 1, monic_X_pow_sub_C 1 (by omega), ?_⟩
    simp [hζk]
  have hζ_inv : ζ⁻¹ = ζ ^ (k - 1) := by
    refine inv_eq_of_mul_eq_one_right ?_
    rw [← pow_succ', Nat.sub_add_cancel hk1, hζk]
  have hinv_int : IsIntegral ℤ ζ⁻¹ := by
    rw [hζ_inv]
    exact hζ_int.pow (k - 1)
  let x : Kbar := ζ + ζ⁻¹ + 2
  have hx_two : IsIntegral ℤ (2 : Kbar) := by
    simpa using isIntegral_algebraMap (R := ℤ) (A := Kbar) (x := (2 : ℤ))
  have hx_int : IsIntegral ℤ x := by
    simpa [x] using (hζ_int.add hinv_int).add hx_two
  have hQx : φ Q * x = φ (P ^ 2) := by
    dsimp [x, ζ]
    have hPφ : φ (P ^ 2) = (a + b) ^ 2 := by
      rw [map_pow]
      exact congrArg (· ^ 2) hsum.symm
    rw [hPφ, ← hprod]
    field_simp
    ring
  obtain ⟨f, hf_monic, hf_eval⟩ := hx_int
  let m := f.natDegree
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have hm_eq : m = 0 := by omega
    have hf1 : f = 1 := by
      have hc0 : f.coeff 0 = 1 := by
        simpa [m, hm_eq] using hf_monic.coeff_natDegree
      calc
        f = C (f.coeff 0) := eq_C_of_natDegree_eq_zero hm_eq
        _ = 1 := by rw [hc0, C_1]
    rw [hf1, eval₂_one] at hf_eval
    exact one_ne_zero hf_eval
  let term : ℕ → A[X] := fun i ↦ C (f.coeff i : A) * (P ^ 2) ^ i * Q ^ (m - i)
  have hsum_kbar : φ (∑ i ∈ Finset.range (m + 1), term i) = 0 := by
    rw [map_sum]
    calc
      ∑ i ∈ Finset.range (m + 1), φ (term i)
        = ∑ i ∈ Finset.range (m + 1),
            algebraMap ℤ Kbar (f.coeff i) * (φ (P ^ 2)) ^ i * (φ Q) ^ (m - i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hCint : φ (C (f.coeff i : A)) = algebraMap ℤ Kbar (f.coeff i) := by
            have hC_eq : C (f.coeff i : A) = ((f.coeff i : ℤ) : A[X]) := by
              rw [← C_eq_intCast]
            rw [hC_eq, map_intCast, eq_intCast]
          dsimp [term]
          rw [map_mul, map_mul, map_pow, map_pow, map_pow, hCint]
      _ = ∑ i ∈ Finset.range (m + 1),
            algebraMap ℤ Kbar (f.coeff i) * (φ Q * x) ^ i * (φ Q) ^ (m - i) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [hQx]
      _ = (φ Q) ^ m * ∑ i ∈ Finset.range (m + 1),
            algebraMap ℤ Kbar (f.coeff i) * x ^ i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i hi ↦ ?_
          have him : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          rw [mul_pow]
          have hpowQ : (φ Q) ^ m = (φ Q) ^ i * (φ Q) ^ (m - i) := by
            rw [← pow_add, Nat.add_sub_of_le him]
          rw [hpowQ]
          ring
      _ = (φ Q) ^ m * eval₂ (algebraMap ℤ Kbar) x f := by
          rw [eval₂_eq_sum_range]
      _ = 0 := by rw [hf_eval, mul_zero]
  have hsum_poly : ∑ i ∈ Finset.range (m + 1), term i = 0 := hinj (by simpa using hsum_kbar)
  have hm_term : term m = P ^ (2 * m) := by
    dsimp [term]
    rw [Nat.sub_self, pow_zero, mul_one, hf_monic.coeff_natDegree, Int.cast_one, C_1, one_mul,
      ← pow_mul]
  rw [Finset.sum_range_succ, hm_term] at hsum_poly
  have hQ_dvd_sum : Q ∣ ∑ i ∈ Finset.range m, term i := by
    refine Finset.dvd_sum fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    exact dvd_mul_of_dvd_right (dvd_pow_self Q (by omega)) _
  have hQ_dvd_P : Q ∣ P ^ (2 * m) := by
    have hneg : P ^ (2 * m) = -∑ i ∈ Finset.range m, term i :=
      eq_neg_of_add_eq_zero_right hsum_poly
    rw [hneg]
    exact hQ_dvd_sum.neg_right
  have hPQm_cop : IsCoprime (P ^ (2 * m)) Q :=
    ((ideal_span_sup_eq_top_iff_isCoprime P Q).mp hcop).pow_left
  obtain ⟨u, v, huv⟩ := hPQm_cop
  obtain ⟨w, hw⟩ := hQ_dvd_P
  have hQunit : IsUnit Q := by
    refine isUnit_of_dvd_one ⟨u * w + v, ?_⟩
    calc
      1 = u * P ^ (2 * m) + v * Q := huv.symm
      _ = u * (Q * w) + v * Q := by rw [hw]
      _ = Q * (u * w + v) := by ring
  have hQdeg : Q.natDegree = 0 := natDegree_eq_zero_of_isUnit hQunit
  have hPpos : 0 < P.natDegree := by
    rcases hdeg with hPpos | hQpos
    · exact hPpos
    · omega
  have hlt_deg : (∑ i ∈ Finset.range m, term i).natDegree < (P ^ (2 * m)).natDegree := by
    have hle : (∑ i ∈ Finset.range m, term i).natDegree ≤ (m - 1) * (2 * P.natDegree) := by
      refine natDegree_sum_le_of_forall_le (Finset.range m) term fun i hi ↦ ?_
      have him : i < m := Finset.mem_range.mp hi
      dsimp [term]
      calc
        (C (f.coeff i : A) * (P ^ 2) ^ i * Q ^ (m - i)).natDegree
          ≤ (C (f.coeff i : A) * (P ^ 2) ^ i).natDegree + (Q ^ (m - i)).natDegree :=
            natDegree_mul_le
        _ ≤ (C (f.coeff i : A)).natDegree + ((P ^ 2) ^ i).natDegree +
              (m - i) * Q.natDegree :=
            add_le_add natDegree_mul_le natDegree_pow_le
        _ = i * (2 * P.natDegree) := by
            rw [natDegree_C, zero_add, natDegree_pow, natDegree_pow, hQdeg, mul_zero, add_zero]
        _ ≤ (m - 1) * (2 * P.natDegree) := Nat.mul_le_mul_right _ (by omega)
    have hPm_deg : (P ^ (2 * m)).natDegree = 2 * m * P.natDegree := natDegree_pow P (2 * m)
    obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    have hmul_lt : (m - 1) * (2 * P.natDegree) < 2 * m * P.natDegree := by
      rw [hm', Nat.succ_sub_one]
      nlinarith
    exact lt_of_le_of_lt hle (hPm_deg ▸ hmul_lt)
  have heq_deg : (P ^ (2 * m)).natDegree = (∑ i ∈ Finset.range m, term i).natDegree := by
    have hneg : P ^ (2 * m) = -∑ i ∈ Finset.range m, term i :=
      eq_neg_of_add_eq_zero_right hsum_poly
    rw [hneg, natDegree_neg]
  omega

/-- Over any integral domain `A`, if `P, Q : A[X]` are nonzero coprime polynomials such that at
least one has positive degree, then `(P, Q)` defines a regular Lucas sequence. -/
theorem isRegularLucas_of_span_sup_eq_top_of_pos_natDegree
    {A : Type*} [CommRing A] [IsDomain A] {P Q : A[X]}
    (hP : P ≠ 0) (hQ : Q ≠ 0)
    (hcop : Ideal.span ({P} : Set A[X]) ⊔ Ideal.span ({Q} : Set A[X]) = ⊤)
    (hdeg : 0 < P.natDegree ∨ 0 < Q.natDegree) :
    IsRegularLucas P Q :=
  (isDeltaRegularLucas_of_span_sup_eq_top_of_pos_natDegree hP hQ hcop hdeg).isRegular

end PolynomialRegularity

/-! ### Non-vanishing and Möbius inversion for `lucasCyclotomic` -/

section MoebiusInversion

open scoped ArithmeticFunction.Moebius

private theorem multiplicity_finset_prod_of_ne_zero {R β : Type*}
    [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {ϖ : R} (hϖ : Irreducible ϖ) (s : Finset β) (f : β → R) (hf : ∀ x ∈ s, f x ≠ 0) :
    multiplicity ϖ (∏ x ∈ s, f x) = ∑ x ∈ s, multiplicity ϖ (f x) := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    have ha : f a ≠ 0 := hf a (Finset.mem_cons_self a s)
    have hs : ∀ x ∈ s, f x ≠ 0 := fun x hx ↦ hf x (Finset.mem_cons_of_mem hx)
    have hprod : ∏ x ∈ s, f x ≠ 0 := Finset.prod_ne_zero_iff.mpr hs
    rw [Finset.prod_cons, Finset.sum_cons, multiplicity_mul_of_ne_zero hϖ ha hprod, ih hs]

/-- For any non-degenerate Lucas sequence `(P, Q)` over an integral domain `R` and any `n : ℕ`,
`lucasCyclotomic P Q n ≠ 0`. -/
theorem lucasCyclotomic_ne_zero {R : Type*} [CommRing R] [IsDomain R] {P Q : R}
    (hnd : ¬ IsDegenerateLucas P Q) (n : ℕ) :
    lucasCyclotomic P Q n ≠ 0 := by
  cases n with
  | zero =>
    rw [lucasCyclotomic_zero]
    exact one_ne_zero
  | succ m =>
    have hn : 1 ≤ m + 1 := Nat.succ_pos m
    exact ne_zero_of_dvd_ne_zero (lucasU_ne_zero_of_not_isDegenerateLucas hnd hn)
      (lucasCyclotomic_dvd_lucasU P Q dvd_rfl hn)

/-- Over a unique factorization domain `R`, if `(P, Q)` is non-degenerate, `ϖ : R` is
irreducible, and `1 ≤ n`, then
`multiplicity ϖ (lucasU P Q n) = ∑ d ∈ n.divisors, multiplicity ϖ (lucasCyclotomic P Q d)`. -/
theorem multiplicity_lucasU_eq_sum_divisors_lucasCyclotomic
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hnd : ¬ IsDegenerateLucas P Q) {ϖ : R} (hϖ : Irreducible ϖ)
    {n : ℕ} (hn : 1 ≤ n) :
    multiplicity ϖ (lucasU P Q n) = ∑ d ∈ n.divisors, multiplicity ϖ (lucasCyclotomic P Q d) := by
  rw [← prod_divisors_lucasCyclotomic_eq_lucasU P Q hn]
  exact multiplicity_finset_prod_of_ne_zero hϖ n.divisors (fun d ↦ lucasCyclotomic P Q d)
    fun d _ ↦ lucasCyclotomic_ne_zero hnd d

/-- Additive Möbius inversion for prime-power multiplicities of `lucasCyclotomic P Q n` over a UFD
(antidiagonal form): for non-degenerate `(P, Q)`, irreducible `ϖ`, and `1 ≤ n`,
`(multiplicity ϖ (lucasCyclotomic P Q n) : ℤ) =`
`∑ x ∈ n.divisorsAntidiagonal, μ x.1 * (multiplicity ϖ (lucasU P Q x.2) : ℤ)`. -/
theorem intCast_multiplicity_lucasCyclotomic_eq_sum_moebius
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hnd : ¬ IsDegenerateLucas P Q) {ϖ : R} (hϖ : Irreducible ϖ)
    {n : ℕ} (hn : 1 ≤ n) :
    (multiplicity ϖ (lucasCyclotomic P Q n) : ℤ) =
      ∑ x ∈ n.divisorsAntidiagonal,
        ArithmeticFunction.moebius x.1 * (multiplicity ϖ (lucasU P Q x.2) : ℤ) := by
  have hsum : ∀ m > 0,
      ∑ d ∈ m.divisors, (multiplicity ϖ (lucasCyclotomic P Q d) : ℤ) =
        (multiplicity ϖ (lucasU P Q m) : ℤ) := by
    intro m hm
    rw [← Nat.cast_sum, multiplicity_lucasU_eq_sum_divisors_lucasCyclotomic hnd hϖ hm]
  have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq).mp hsum n hn
  simpa using hinv.symm

/-- Additive Möbius inversion for prime-power multiplicities of `lucasCyclotomic P Q n` over a UFD
(divisor-quotient form): for non-degenerate `(P, Q)`, irreducible `ϖ`, and `1 ≤ n`,
`(multiplicity ϖ (lucasCyclotomic P Q n) : ℤ) =`
`∑ d ∈ n.divisors, μ (n / d) * (multiplicity ϖ (lucasU P Q d) : ℤ)`. -/
theorem intCast_multiplicity_lucasCyclotomic_eq_sum_divisors_moebius
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hnd : ¬ IsDegenerateLucas P Q) {ϖ : R} (hϖ : Irreducible ϖ)
    {n : ℕ} (hn : 1 ≤ n) :
    (multiplicity ϖ (lucasCyclotomic P Q n) : ℤ) =
      ∑ d ∈ n.divisors,
        ArithmeticFunction.moebius (n / d) * (multiplicity ϖ (lucasU P Q d) : ℤ) := by
  rw [intCast_multiplicity_lucasCyclotomic_eq_sum_moebius hnd hϖ hn,
    Nat.sum_divisorsAntidiagonal' (fun x y ↦ ArithmeticFunction.moebius x *
      (multiplicity ϖ (lucasU P Q y) : ℤ))]

end MoebiusInversion

/-! ### Cyclotomic multiplicity and divisibility vs. rank of appearance (`LemmaQnUn`) -/

section LemmaQnUn

open scoped ArithmeticFunction.Moebius Polynomial

private theorem sum_divisors_moebius_div {k : ℕ} (hk : 2 ≤ k) :
    ∑ d ∈ k.divisors, μ (k / d) = 0 := by
  have h1 : ∑ d ∈ k.divisors, μ (k / d) = ∑ d ∈ k.divisors, μ d := by
    rw [← Nat.sum_divisorsAntidiagonal' (fun d _ ↦ μ d),
      Nat.sum_divisorsAntidiagonal (fun d _ ↦ μ d)]
  rw [h1]
  have h2 :
      (ArithmeticFunction.moebius * ArithmeticFunction.zeta : ArithmeticFunction ℤ) k = 0 := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta, ArithmeticFunction.one_apply]
    simp [show k ≠ 1 by omega]
  rwa [ArithmeticFunction.coe_mul_zeta_apply] at h2

private theorem multiplicity_lucasCyclotomic_eq_ite_rank_of_valuation
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hreg : IsRegularLucas P Q) {ϖ : R} (hϖ : Irreducible ϖ)
    {n : ℕ} (hn : 1 ≤ n)
    (hval : ∀ r : ℕ, lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = r → r ∣ n →
      ∀ d' : ℕ, 1 ≤ d' → d' ∣ n / r →
        multiplicity ϖ (lucasU P Q (r * d')) = multiplicity ϖ (lucasU P Q r)) :
    multiplicity ϖ (lucasCyclotomic P Q n) =
      if lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = n then
        multiplicity ϖ (lucasU P Q n)
      else 0 := by
  have hϖ_prime : Prime ϖ := UniqueFactorizationMonoid.irreducible_iff_prime.mp hϖ
  have hI_prime : (Ideal.span ({ϖ} : Set R)).IsPrime :=
    (Ideal.span_singleton_prime hϖ.ne_zero).mpr hϖ_prime
  have hD : (Ideal.span ({P} : Set R) ⊔ Ideal.span ({Q} : Set R)) ⊔
      Ideal.span ({ϖ} : Set R) = ⊤ := by
    rw [hreg.span_sup_eq_top, top_sup_eq]
  have hsum := intCast_multiplicity_lucasCyclotomic_eq_sum_divisors_moebius
    hreg.not_isDegenerate hϖ hn
  cases hrank : lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) with
  | top =>
    have hzero : ∀ d ∈ n.divisors, multiplicity ϖ (lucasU P Q d) = 0 := by
      intro d hd
      have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
      have hnot : ¬ ϖ ∣ lucasU P Q d :=
        (lucasIdealRank_span_singleton_eq_top_iff P Q ϖ).mp hrank d hd1
      exact multiplicity_eq_zero_of_not_dvd hnot
    have hsum0 : (multiplicity ϖ (lucasCyclotomic P Q n) : ℤ) = 0 := by
      rw [hsum]
      refine Finset.sum_eq_zero fun d hd ↦ ?_
      rw [hzero d hd, Nat.cast_zero, mul_zero]
    have hm0 : multiplicity ϖ (lucasCyclotomic P Q n) = 0 := Int.natCast_eq_zero.mp hsum0
    rw [hm0, ite_eq_right (fun h ↦ ENat.top_ne_natCast n h)]
  | coe r =>
    have hr1 : 1 ≤ r := (lucasIdealRank_spec hrank).1
    have hspan_iff : ∀ d : ℕ, ϖ ∣ lucasU P Q d ↔ r ∣ d := by
      intro d
      rw [← Ideal.span_singleton_le_span_singleton]
      exact span_lucasU_le_iff_rank_dvd hreg.not_isDegenerate hI_prime hD hrank d
    by_cases hrn : r ∣ n
    · let m := n / r
      have hn_eq : r * m = n := Nat.mul_div_cancel' hrn
      have hm1 : 1 ≤ m := Nat.div_pos (Nat.le_of_dvd hn hrn) hr1
      have hfilt :
          ∑ d ∈ n.divisors,
              ArithmeticFunction.moebius (n / d) * (multiplicity ϖ (lucasU P Q d) : ℤ) =
            ∑ d ∈ n.divisors.filter (r ∣ ·),
              ArithmeticFunction.moebius (n / d) * (multiplicity ϖ (lucasU P Q d) : ℤ) := by
        rw [← Finset.sum_filter_add_sum_filter_not n.divisors (r ∣ ·)]
        have hnot_zero :
            ∑ d ∈ n.divisors.filter (fun d ↦ ¬ r ∣ d),
              ArithmeticFunction.moebius (n / d) * (multiplicity ϖ (lucasU P Q d) : ℤ) = 0 := by
          refine Finset.sum_eq_zero fun d hd ↦ ?_
          rw [Finset.mem_filter] at hd
          have hndvd : ¬ ϖ ∣ lucasU P Q d := fun h ↦ hd.2 ((hspan_iff d).mp h)
          rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero, mul_zero]
        rw [hnot_zero, add_zero]
      have hbij :
          ∑ d ∈ n.divisors.filter (r ∣ ·),
              ArithmeticFunction.moebius (n / d) * (multiplicity ϖ (lucasU P Q d) : ℤ) =
            (multiplicity ϖ (lucasU P Q r) : ℤ) *
              ∑ d' ∈ m.divisors, ArithmeticFunction.moebius (m / d') := by
        rw [Finset.mul_sum]
        symm
        refine Finset.sum_bij (fun d' _ ↦ r * d') ?_ ?_ ?_ ?_
        · intro d' hd'
          rw [Nat.mem_divisors] at hd'
          rw [Finset.mem_filter, Nat.mem_divisors]
          refine ⟨⟨?_, by omega⟩, dvd_mul_right r d'⟩
          rw [← hn_eq]
          exact Nat.mul_dvd_mul_left r hd'.1
        · intro d₁ _ d₂ _ heq
          exact Nat.mul_left_cancel hr1 heq
        · intro d hd
          rw [Finset.mem_filter, Nat.mem_divisors] at hd
          obtain ⟨⟨hdn, _⟩, ⟨d', rfl⟩⟩ := hd
          refine ⟨d', Nat.mem_divisors.mpr ⟨?_, by omega⟩, rfl⟩
          rw [← hn_eq] at hdn
          exact (Nat.mul_dvd_mul_iff_left hr1).mp hdn
        · intro d' hd'
          have hd'1 : 1 ≤ d' := Nat.pos_of_mem_divisors hd'
          rw [Nat.mem_divisors] at hd'
          have hdiv_eq : n / (r * d') = m / d' := by
            rw [← hn_eq, Nat.mul_div_mul_left _ _ hr1]
          rw [hdiv_eq, hval r hrank hrn d' hd'1 hd'.1, mul_comm]
      rw [hfilt, hbij] at hsum
      by_cases hm_eq : m = 1
      · have hr_eq : r = n := by rw [← hn_eq, hm_eq, mul_one]
        subst hr_eq
        have hdiv1 : m.divisors = {1} := by rw [hm_eq]; decide
        rw [hdiv1, Finset.sum_singleton, hm_eq, Nat.div_self Nat.zero_lt_one,
          ArithmeticFunction.moebius_apply_one, mul_one] at hsum
        simp [Int.ofNat.inj hsum]
      · have hm2 : 2 ≤ m := by omega
        have hr_ne : r ≠ n := by
          intro h
          rw [← hn_eq] at h
          have hmul : r * m = r * 1 := by simpa using h.symm
          exact hm_eq (Nat.mul_left_cancel hr1 hmul)
        rw [sum_divisors_moebius_div hm2, mul_zero] at hsum
        have hm0 : multiplicity ϖ (lucasCyclotomic P Q n) = 0 := Int.natCast_eq_zero.mp hsum
        rw [hm0, ite_eq_right (by simpa [Nat.cast_inj] using hr_ne)]
    · have hr_ne : r ≠ n := fun h ↦ hrn (h ▸ dvd_rfl)
      have hzero : ∀ d ∈ n.divisors, multiplicity ϖ (lucasU P Q d) = 0 := by
        intro d hd
        have hdvd : d ∣ n := Nat.dvd_of_mem_divisors hd
        have hnot_r : ¬ r ∣ d := fun h ↦ hrn (h.trans hdvd)
        have hnot_ϖ : ¬ ϖ ∣ lucasU P Q d := fun h ↦ hnot_r ((hspan_iff d).mp h)
        exact multiplicity_eq_zero_of_not_dvd hnot_ϖ
      have hsum0 : (multiplicity ϖ (lucasCyclotomic P Q n) : ℤ) = 0 := by
        rw [hsum]
        refine Finset.sum_eq_zero fun d hd ↦ ?_
        rw [hzero d hd, Nat.cast_zero, mul_zero]
      have hm0 : multiplicity ϖ (lucasCyclotomic P Q n) = 0 := Int.natCast_eq_zero.mp hsum0
      rw [hm0, ite_eq_right (by simpa [Nat.cast_inj] using hr_ne)]

private theorem dvd_lucasCyclotomic_iff_rank_of_multiplicity
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hreg : IsRegularLucas P Q) {ϖ : R} (hϖ : Irreducible ϖ)
    {n : ℕ} (hn : 1 ≤ n)
    (hmult : multiplicity ϖ (lucasCyclotomic P Q n) =
      if lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = n then
        multiplicity ϖ (lucasU P Q n)
      else 0) :
    ϖ ∣ lucasCyclotomic P Q n ↔ lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = n := by
  have hQ0 : lucasCyclotomic P Q n ≠ 0 := lucasCyclotomic_ne_zero hreg.not_isDegenerate n
  have hfinQ : FiniteMultiplicity ϖ (lucasCyclotomic P Q n) :=
    finiteMultiplicity_of_irreducible hϖ hQ0
  by_cases hrank : lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = n
  · rw [ite_eq_left hrank] at hmult
    have hdvd_Un : ϖ ∣ lucasU P Q n :=
      Ideal.span_singleton_le_span_singleton.mp (lucasIdealRank_spec hrank).2.1
    have hUn0 : lucasU P Q n ≠ 0 := hreg.lucasU_ne_zero hn
    have hpos : 1 ≤ multiplicity ϖ (lucasU P Q n) :=
      multiplicity_pos_of_dvd hdvd_Un (finiteMultiplicity_of_irreducible hϖ hUn0)
    rw [← hmult] at hpos
    have hdvd_Qn : ϖ ∣ lucasCyclotomic P Q n := by
      simpa only [pow_one] using pow_dvd_of_le_multiplicity hpos
    exact ⟨fun _ ↦ hrank, fun _ ↦ hdvd_Qn⟩
  · rw [ite_eq_right hrank] at hmult
    refine ⟨fun hdvd ↦ ?_, fun h ↦ absurd h hrank⟩
    have hpos : 1 ≤ multiplicity ϖ (lucasCyclotomic P Q n) := multiplicity_pos_of_dvd hdvd hfinQ
    omega

/-- **Cyclotomic multiplicity formula in positive characteristic** (`\label{LemmaQnUn}`): over a
UFD `R` of characteristic `p = ringChar R > 0`, for a regular Lucas sequence `(P, Q)`, an
irreducible `ϖ : R`, and `1 ≤ n` with `¬ ringChar R ∣ n`,
`multiplicity ϖ (lucasCyclotomic P Q n)` equals `multiplicity ϖ (lucasU P Q n)` if
`lucasIdealRank P Q (Ideal.span {ϖ}) = n`, and `0` otherwise. -/
theorem multiplicity_lucasCyclotomic_eq_ite_rank_of_pos_ringChar
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hreg : IsRegularLucas P Q) (hp : 0 < ringChar R)
    {ϖ : R} (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n) (hpn : ¬ ringChar R ∣ n) :
    multiplicity ϖ (lucasCyclotomic P Q n) =
      if lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = n then
        multiplicity ϖ (lucasU P Q n)
      else 0 := by
  refine multiplicity_lucasCyclotomic_eq_ite_rank_of_valuation hreg hϖ hn ?_
  intro r hr hrn d' hd'1 hd'm
  have hd'_dvd_n : d' ∣ n := hd'm.trans (Nat.div_dvd_of_dvd hrn)
  have hpd' : ¬ ringChar R ∣ d' := fun h ↦ hpn (h.trans hd'_dvd_n)
  have hval0 : padicValNat (ringChar R) d' = 0 := by
    rw [Nat.padicValNat_def]
    exact multiplicity_eq_zero_of_not_dvd hpd'
  rw [multiplicity_lucasU_rank_mul_of_pos_ringChar hreg hp hϖ hr hd'1, hval0, pow_zero,
    one_mul, Nat.sub_self, zero_mul, Nat.zero_div, add_zero]

/-- **Cyclotomic divisibility characterization in positive characteristic** (`\label{LemmaQnUn}`):
over a UFD `R` of characteristic `p = ringChar R > 0`, for a regular Lucas sequence `(P, Q)`, an
irreducible `ϖ : R`, and `1 ≤ n` with `¬ ringChar R ∣ n`, `ϖ ∣ lucasCyclotomic P Q n` if and only
if `lucasIdealRank P Q (Ideal.span {ϖ}) = n`. -/
theorem dvd_lucasCyclotomic_iff_lucasIdealRank_eq_of_pos_ringChar
    {R : Type*} [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {P Q : R} (hreg : IsRegularLucas P Q) (hp : 0 < ringChar R)
    {ϖ : R} (hϖ : Irreducible ϖ) {n : ℕ} (hn : 1 ≤ n) (hpn : ¬ ringChar R ∣ n) :
    ϖ ∣ lucasCyclotomic P Q n ↔ lucasIdealRank P Q (Ideal.span ({ϖ} : Set R)) = n :=
  dvd_lucasCyclotomic_iff_rank_of_multiplicity hreg hϖ hn
    (multiplicity_lucasCyclotomic_eq_ite_rank_of_pos_ringChar hreg hp hϖ hn hpn)

/-- **Cyclotomic multiplicity formula in characteristic zero** (`\label{LemmaQnUn}`, with the
necessary nonconstancy hypothesis `0 < ϖ.natDegree`): over `A[X]` where `A` is a UFD of
characteristic `0`, for a regular Lucas sequence `(P, Q)`, an irreducible `ϖ : A[X]` with
`0 < ϖ.natDegree`, and `1 ≤ n`, `multiplicity ϖ (lucasCyclotomic P Q n)` equals
`multiplicity ϖ (lucasU P Q n)` if `lucasIdealRank P Q (Ideal.span {ϖ}) = n`, and `0`
otherwise. -/
theorem multiplicity_lucasCyclotomic_eq_ite_rank_of_charZero
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CharZero A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    {ϖ : A[X]} (hϖ : Irreducible ϖ) (hdeg : 0 < ϖ.natDegree)
    {n : ℕ} (hn : 1 ≤ n) :
    multiplicity ϖ (lucasCyclotomic P Q n) =
      if lucasIdealRank P Q (Ideal.span ({ϖ} : Set A[X])) = n then
        multiplicity ϖ (lucasU P Q n)
      else 0 := by
  refine multiplicity_lucasCyclotomic_eq_ite_rank_of_valuation hreg hϖ hn ?_
  intro r hr _ d' hd'1 _
  exact multiplicity_lucasU_rank_mul_of_charZero hreg hϖ hdeg hr hd'1

/-- **Cyclotomic divisibility characterization in characteristic zero** (`\label{LemmaQnUn}`,
with the necessary nonconstancy hypothesis `0 < ϖ.natDegree`): over `A[X]` where `A` is a UFD of
characteristic `0`, for a regular Lucas sequence `(P, Q)`, an irreducible `ϖ : A[X]` with
`0 < ϖ.natDegree`, and `1 ≤ n`, `ϖ ∣ lucasCyclotomic P Q n` if and only if
`lucasIdealRank P Q (Ideal.span {ϖ}) = n`. -/
theorem dvd_lucasCyclotomic_iff_lucasIdealRank_eq_of_charZero
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A] [CharZero A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    {ϖ : A[X]} (hϖ : Irreducible ϖ) (hdeg : 0 < ϖ.natDegree)
    {n : ℕ} (hn : 1 ≤ n) :
    ϖ ∣ lucasCyclotomic P Q n ↔ lucasIdealRank P Q (Ideal.span ({ϖ} : Set A[X])) = n :=
  dvd_lucasCyclotomic_iff_rank_of_multiplicity hreg hϖ hn
    (multiplicity_lucasCyclotomic_eq_ite_rank_of_charZero hreg hϖ hdeg hn)

/-- Unified polynomial-ring multiplicity formula (`\label{LemmaQnUn}`): over `A[X]` for any UFD
`A`, regular Lucas sequence `(P, Q)`, irreducible `ϖ : A[X]` with `0 < ϖ.natDegree`, and
`¬ ringChar A ∣ n` (which implies `1 ≤ n` in all characteristics),
`multiplicity ϖ (lucasCyclotomic P Q n)` equals `multiplicity ϖ (lucasU P Q n)` if
`lucasIdealRank P Q (Ideal.span {ϖ}) = n`, and `0` otherwise. -/
theorem multiplicity_lucasCyclotomic_eq_ite_rank
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    {ϖ : A[X]} (hϖ : Irreducible ϖ) (hdeg : 0 < ϖ.natDegree)
    {n : ℕ} (hpn : ¬ ringChar A ∣ n) :
    multiplicity ϖ (lucasCyclotomic P Q n) =
      if lucasIdealRank P Q (Ideal.span ({ϖ} : Set A[X])) = n then
        multiplicity ϖ (lucasU P Q n)
      else 0 := by
  have hn : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    exact hpn (dvd_zero _)
  by_cases hp0 : ringChar A = 0
  · have hchar0 : CharZero A := (CharP.ringChar_zero_iff_CharZero A).mp hp0
    exact multiplicity_lucasCyclotomic_eq_ite_rank_of_charZero hreg hϖ hdeg hn
  · have hchar_eq : ringChar A[X] = ringChar A := ringChar.eq A[X] (ringChar A)
    have hp_pos : 0 < ringChar A[X] := by rw [hchar_eq]; exact Nat.pos_of_ne_zero hp0
    have hpn_poly : ¬ ringChar A[X] ∣ n := by rwa [hchar_eq]
    exact multiplicity_lucasCyclotomic_eq_ite_rank_of_pos_ringChar hreg hp_pos hϖ hn hpn_poly

/-- Unified polynomial-ring cyclotomic divisibility characterization (`\label{LemmaQnUn}`): over
`A[X]` for any UFD `A`, regular Lucas sequence `(P, Q)`, irreducible `ϖ : A[X]` with
`0 < ϖ.natDegree`, and `¬ ringChar A ∣ n` (covering both characteristic `0` and positive
characteristic), `ϖ ∣ lucasCyclotomic P Q n` if and only if
`lucasIdealRank P Q (Ideal.span {ϖ}) = n`. -/
theorem dvd_lucasCyclotomic_iff_lucasIdealRank_eq
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    {ϖ : A[X]} (hϖ : Irreducible ϖ) (hdeg : 0 < ϖ.natDegree)
    {n : ℕ} (hpn : ¬ ringChar A ∣ n) :
    ϖ ∣ lucasCyclotomic P Q n ↔ lucasIdealRank P Q (Ideal.span ({ϖ} : Set A[X])) = n := by
  have hn : 1 ≤ n := by
    by_contra hn0
    have hn_eq : n = 0 := by omega
    subst hn_eq
    exact hpn (dvd_zero _)
  exact dvd_lucasCyclotomic_iff_rank_of_multiplicity hreg hϖ hn
    (multiplicity_lucasCyclotomic_eq_ite_rank hreg hϖ hdeg hpn)

/-- Sharpness counterexample showing that `0 < ϖ.natDegree` cannot be omitted from
`dvd_lucasCyclotomic_iff_lucasIdealRank_eq_of_charZero`: over `ℤ[X]`, for `P = 1 + 2 * X`,
`Q = -1`, and the constant prime `ϖ = C 2`, `(P, Q)` satisfies all Section 3 assumptions
(`P ≠ 0`, `Q ≠ 0`, `0 < P.natDegree ∨ 0 < Q.natDegree`, `IsRegularLucas P Q`),
`¬ ringChar ℤ ∣ 6`, and `ϖ ∣ lucasCyclotomic P Q 6`, yet
`lucasIdealRank P Q (Ideal.span {ϖ}) ≠ 6`. -/
theorem exists_counterexample_dvd_lucasCyclotomic_charZero_const_prime :
    ∃ (P Q ϖ : ℤ[X]),
      P ≠ 0 ∧ Q ≠ 0 ∧ (0 < P.natDegree ∨ 0 < Q.natDegree) ∧
        IsRegularLucas P Q ∧ Irreducible ϖ ∧ ϖ.natDegree = 0 ∧
        ¬ ringChar ℤ ∣ 6 ∧ ϖ ∣ lucasCyclotomic P Q 6 ∧
        lucasIdealRank P Q (Ideal.span ({ϖ} : Set ℤ[X])) ≠ 6 := by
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
  have hϖ : Irreducible ϖ :=
    (Polynomial.prime_C_iff.mpr Int.prime_two).irreducible
  have hϖ_eq : ϖ = 2 := by simp [ϖ]
  have hdvd_Q6 : ϖ ∣ lucasCyclotomic P Q 6 := by
    rw [lucasCyclotomic_six]
    refine ⟨2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 2, ?_⟩
    rw [hϖ_eq]
    dsimp [P, Q]
    ring
  have hdvd_U3 : ϖ ∣ lucasU P Q 3 := by
    have hU2 : lucasU P Q 2 = 1 + 2 * Polynomial.X := by simp [lucasU_add_two, P]
    have hU3 : lucasU P Q 3 = P * lucasU P Q 2 - Q * lucasU P Q 1 := lucasU_add_two P Q 1
    rw [hU2, lucasU_one] at hU3
    refine ⟨2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1, ?_⟩
    rw [hU3, hϖ_eq]
    dsimp [P, Q]
    ring
  have hrank_ne : lucasIdealRank P Q (Ideal.span ({ϖ} : Set ℤ[X])) ≠ 6 := by
    have hle : lucasIdealRank P Q (Ideal.span ({ϖ} : Set ℤ[X])) ≤ 3 :=
      lucasIdealRank_le_of_span_le (k := 3) (by omega)
        (Ideal.span_singleton_le_span_singleton.mpr hdvd_U3)
    intro heq
    rw [heq] at hle
    exact absurd hle (by decide)
  exact ⟨P, Q, ϖ, hP0, hQ0, Or.inl hPdeg, hreg, hϖ, by simp [ϖ],
    by rw [ringChar.eq_zero]; decide, hdvd_Q6, hrank_ne⟩

end LemmaQnUn

/-! ### Primitive prime divisors via positive degree of `lucasCyclotomic` -/

section PrimitivePrimeDivisorSection

open Polynomial

section PrimitivePrimeDivisorDegree

/-- Characterization of primitive prime divisors via `lucasCyclotomic`: for a regular Lucas
sequence `(P, Q)` over `A[X]` (`A` a UFD), an irreducible `ϖ : A[X]` with `0 < ϖ.natDegree`, and
`n : ℕ` with `¬ ringChar A ∣ n`, `ϖ` is a primitive prime divisor of `lucasU P Q n` if and only if
`ϖ ∣ lucasCyclotomic P Q n`. -/
theorem isPrimitivePrimeDivisor_iff_dvd_lucasCyclotomic
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    {ϖ : A[X]} (hϖ : Irreducible ϖ) (hdeg : 0 < ϖ.natDegree)
    {n : ℕ} (hpn : ¬ ringChar A ∣ n) :
    IsPrimitivePrimeDivisor P Q n ϖ ↔ ϖ ∣ lucasCyclotomic P Q n := by
  rw [isPrimitivePrimeDivisor_iff_lucasIdealRank_eq,
    dvd_lucasCyclotomic_iff_lucasIdealRank_eq hreg hϖ hdeg hpn]
  exact ⟨fun h ↦ h.2.2, fun h ↦ ⟨hϖ, hdeg, h⟩⟩

/-- Existence of a primitive prime divisor of `lucasU P Q n` for all `n : ℕ` with
`¬ ringChar A ∣ n` (which implies `1 ≤ n`, including `n = 1` where neither side holds):
over `A[X]` (`A` a UFD), for a regular Lucas sequence `(P, Q)` and `¬ ringChar A ∣ n`,
`lucasU P Q n` admits a primitive prime divisor if and only if
`0 < (lucasCyclotomic P Q n).natDegree`. -/
theorem exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic_of_not_dvd
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    {n : ℕ} (hpn : ¬ ringChar A ∣ n) :
    (∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q n ϖ) ↔
      0 < (lucasCyclotomic P Q n).natDegree := by
  constructor
  · rintro ⟨ϖ, hϖ⟩
    have hϖ_irr : Irreducible ϖ := hϖ.irreducible
    have hϖ_deg : 0 < ϖ.natDegree := hϖ.pos_natDegree
    have hdvd : ϖ ∣ lucasCyclotomic P Q n :=
      (isPrimitivePrimeDivisor_iff_dvd_lucasCyclotomic hreg hϖ_irr hϖ_deg hpn).mp hϖ
    have hQ0 : lucasCyclotomic P Q n ≠ 0 :=
      lucasCyclotomic_ne_zero hreg.not_isDegenerate n
    exact lt_of_lt_of_le hϖ_deg (natDegree_le_of_dvd hdvd hQ0)
  · intro hdeg
    obtain ⟨ϖ, hϖ_irr, hϖ_deg, hdvd⟩ := exists_pos_natDegree_irreducible_dvd_of_pos_natDegree hdeg
    exact ⟨ϖ, (isPrimitivePrimeDivisor_iff_dvd_lucasCyclotomic hreg hϖ_irr hϖ_deg hpn).mpr hdvd⟩

/-- Existence of a primitive prime divisor of `lucasU P Q n` (`n ≥ 2`, `¬ ringChar A ∣ n`): over
`A[X]` (`A` a UFD), for a regular Lucas sequence `(P, Q)`, `2 ≤ n`, and `¬ ringChar A ∣ n`,
`lucasU P Q n` admits a primitive prime divisor if and only if
`0 < (lucasCyclotomic P Q n).natDegree`. -/
theorem exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic
    {A : Type*} [CommRing A] [IsDomain A] [UniqueFactorizationMonoid A]
    {P Q : A[X]} (hreg : IsRegularLucas P Q)
    {n : ℕ} (hn : 2 ≤ n) (hpn : ¬ ringChar A ∣ n) :
    (∃ ϖ : A[X], IsPrimitivePrimeDivisor P Q n ϖ) ↔
      0 < (lucasCyclotomic P Q n).natDegree := by
  rcases Nat.lt_or_ge n 2 with hlt | _
  · exact absurd hlt (not_lt_of_ge hn)
  · exact exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic_of_not_dvd hreg hpn

end PrimitivePrimeDivisorDegree

end PrimitivePrimeDivisorSection

/-! ### Concrete benchmarks over `ℤ[X]` and `(ZMod 5)[X]` -/

section Benchmarks

open LinearRecurrence Polynomial

private theorem irreducible_X_sq_add_two_of_forall_sq_add_two_ne_zero
    {A : Type*} [CommRing A] [IsDomain A] (h : ∀ r : A, r ^ 2 + 2 ≠ 0) :
    Irreducible (Polynomial.X ^ 2 + 2 : A[X]) := by
  let f : A[X] := Polynomial.X ^ 2 + 2
  have hf_monic : f.Monic := by
    dsimp [f]
    rw [show (2 : A[X]) = Polynomial.C 2 from rfl]
    exact Polynomial.monic_X_pow_add_C 2 two_ne_zero
  have hf_deg : f.natDegree = 2 := by
    dsimp [f]
    rw [show (2 : A[X]) = Polynomial.C 2 from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt (by simp), Polynomial.natDegree_X_pow]
  refine ⟨fun hunit ↦ ?_, fun a b hab ↦ ?_⟩
  · have hd0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
    rw [hf_deg] at hd0
    omega
  · have ha0 : a ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hab
      exact hf_monic.ne_zero hab
    have hb0 : b ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at hab
      exact hf_monic.ne_zero hab
    have hdeg_sum : a.natDegree + b.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, hf_deg]
    have hlead : a.leadingCoeff * b.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hab, hf_monic.leadingCoeff]
    have hua : IsUnit a.leadingCoeff := IsUnit.of_mul_eq_one _ hlead
    have hub : IsUnit b.leadingCoeff := IsUnit.of_mul_eq_one_right _ hlead
    rcases Nat.eq_zero_or_pos a.natDegree with ha_deg | ha_pos
    · left
      rw [Polynomial.eq_C_of_natDegree_eq_zero ha_deg]
      exact Polynomial.isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, ha_deg] using hua)
    · rcases Nat.eq_zero_or_pos b.natDegree with hb_deg | hb_pos
      · right
        rw [Polynomial.eq_C_of_natDegree_eq_zero hb_deg]
        exact Polynomial.isUnit_C.mpr (by simpa [Polynomial.leadingCoeff, hb_deg] using hub)
      · have ha1 : a.natDegree = 1 := by omega
        obtain ⟨ua, hua_eq⟩ := hua
        let r : A := -(a.coeff 0) * ((ua⁻¹ : Aˣ) : A)
        have ha_lin :
            a = Polynomial.C a.leadingCoeff * Polynomial.X + Polynomial.C (a.coeff 0) := by
          rw [Polynomial.leadingCoeff, ha1]
          exact Polynomial.eq_X_add_C_of_natDegree_le_one ha1.le
        have har : a.eval r = 0 := by
          rw [ha_lin]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_X, ← hua_eq]
          calc
            (ua : A) * (-(a.coeff 0) * ((ua⁻¹ : Aˣ) : A)) + a.coeff 0
              = -(a.coeff 0) * ((ua : A) * ((ua⁻¹ : Aˣ) : A)) + a.coeff 0 := by ring
            _ = -(a.coeff 0) * 1 + a.coeff 0 := by rw [Units.mul_inv]
            _ = 0 := by ring
        have hfr : (Polynomial.X ^ 2 + 2 : A[X]).eval r = 0 := by
          have hab' : (Polynomial.X ^ 2 + 2 : A[X]) = a * b := hab
          rw [hab', Polynomial.eval_mul, har, zero_mul]
        have hsq : r ^ 2 + 2 = 0 := by simpa using hfr
        exact absurd hsq (h r)

/-- Positive benchmark over `ℤ[X]` at `(X, -1)` and `n = 4`: `Δ`-regularity, existence of a
primitive prime divisor, and explicit verification for `ϖ = X ^ 2 + 2`. -/
example :
    let P : ℤ[X] := Polynomial.X
    let Q : ℤ[X] := -1
    let ϖ : ℤ[X] := Polynomial.X ^ 2 + 2
    IsDeltaRegularLucas P Q ∧
      (∃ ϖ' : ℤ[X], IsPrimitivePrimeDivisor P Q 4 ϖ') ∧
      IsPrimitivePrimeDivisor P Q 4 ϖ ∧
      lucasIdealRank P Q (Ideal.span ({ϖ} : Set ℤ[X])) = 4 := by
  let P : ℤ[X] := Polynomial.X
  let Q : ℤ[X] := -1
  let ϖ : ℤ[X] := Polynomial.X ^ 2 + 2
  have hcop : Ideal.span ({P} : Set ℤ[X]) ⊔ Ideal.span ({Q} : Set ℤ[X]) = ⊤ :=
    (ideal_span_sup_eq_top_iff_isCoprime P Q).mpr isCoprime_one_right.neg_right
  have hdreg : IsDeltaRegularLucas P Q :=
    isDeltaRegularLucas_of_span_sup_eq_top_of_pos_natDegree Polynomial.X_ne_zero
      (neg_ne_zero.mpr one_ne_zero) hcop (Or.inl (by simp [P]))
  have hQ4 : lucasCyclotomic P Q 4 = ϖ := by
    rw [lucasCyclotomic_four]
    dsimp [P, Q, ϖ]
    ring
  have hQ4_deg : 0 < (lucasCyclotomic P Q 4).natDegree := by
    rw [hQ4]
    dsimp [ϖ]
    rw [show (2 : ℤ[X]) = Polynomial.C 2 from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hex : ∃ ϖ' : ℤ[X], IsPrimitivePrimeDivisor P Q 4 ϖ' :=
    (exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic hdreg.isRegular
      (by decide : 2 ≤ 4) (by rw [ringChar.eq_zero]; decide)).mpr hQ4_deg
  have hϖ_irr : Irreducible ϖ :=
    irreducible_X_sq_add_two_of_forall_sq_add_two_ne_zero (fun r ↦ by nlinarith)
  have hϖ_deg : 0 < ϖ.natDegree := by rw [← hQ4]; exact hQ4_deg
  have hppd : IsPrimitivePrimeDivisor P Q 4 ϖ :=
    (isPrimitivePrimeDivisor_iff_dvd_lucasCyclotomic hdreg.isRegular hϖ_irr hϖ_deg
      (by rw [ringChar.eq_zero]; decide)).mpr (by rw [hQ4])
  have hrank : lucasIdealRank P Q (Ideal.span ({ϖ} : Set ℤ[X])) = 4 :=
    (dvd_lucasCyclotomic_iff_lucasIdealRank_eq hdreg.isRegular hϖ_irr hϖ_deg
      (by rw [ringChar.eq_zero]; decide)).mp (by rw [hQ4])
  exact ⟨hdreg, hex, hppd, hrank⟩

/-- Positive benchmark over `(ZMod 5)[X]` at `(X, -1)` and `n = 4`: `Δ`-regularity, existence of
a primitive prime divisor, explicit verification for `ϖ = X ^ 2 + 2`, and vanishing multiplicity for
`X` (whose rank is `2 ≠ 4`). -/
example :
    let P : (ZMod 5)[X] := Polynomial.X
    let Q : (ZMod 5)[X] := -1
    let ϖ : (ZMod 5)[X] := Polynomial.X ^ 2 + 2
    IsDeltaRegularLucas P Q ∧
      (∃ ϖ' : (ZMod 5)[X], IsPrimitivePrimeDivisor P Q 4 ϖ') ∧
      IsPrimitivePrimeDivisor P Q 4 ϖ ∧
      lucasIdealRank P Q (Ideal.span ({ϖ} : Set (ZMod 5)[X])) = 4 ∧
      ¬ Polynomial.X ∣ lucasCyclotomic P Q 4 ∧
      multiplicity Polynomial.X (lucasCyclotomic P Q 4) = 0 := by
  have h5prime : Fact (Nat.Prime 5) := ⟨by decide⟩
  let P : (ZMod 5)[X] := Polynomial.X
  let Q : (ZMod 5)[X] := -1
  let ϖ : (ZMod 5)[X] := Polynomial.X ^ 2 + 2
  have hcop : Ideal.span ({P} : Set (ZMod 5)[X]) ⊔ Ideal.span ({Q} : Set (ZMod 5)[X]) = ⊤ :=
    (ideal_span_sup_eq_top_iff_isCoprime P Q).mpr isCoprime_one_right.neg_right
  have hdreg : IsDeltaRegularLucas P Q :=
    isDeltaRegularLucas_of_span_sup_eq_top_of_pos_natDegree Polynomial.X_ne_zero
      (neg_ne_zero.mpr one_ne_zero) hcop (Or.inl (by simp [P]))
  have hchar : ringChar (ZMod 5) = 5 := ringChar.eq_iff.mpr inferInstance
  have hp5 : ¬ ringChar (ZMod 5) ∣ 4 := by rw [hchar]; decide
  have hQ4 : lucasCyclotomic P Q 4 = ϖ := by
    rw [lucasCyclotomic_four]
    dsimp [P, Q, ϖ]
    ring
  have hQ4_deg : 0 < (lucasCyclotomic P Q 4).natDegree := by
    rw [hQ4]
    dsimp [ϖ]
    rw [show (2 : (ZMod 5)[X]) = Polynomial.C 2 from rfl,
      Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hex : ∃ ϖ' : (ZMod 5)[X], IsPrimitivePrimeDivisor P Q 4 ϖ' :=
    (exists_isPrimitivePrimeDivisor_iff_pos_natDegree_lucasCyclotomic hdreg.isRegular
      (by decide : 2 ≤ 4) hp5).mpr hQ4_deg
  have hϖ_irr : Irreducible ϖ :=
    irreducible_X_sq_add_two_of_forall_sq_add_two_ne_zero (fun r ↦ by revert r; decide)
  have hϖ_deg : 0 < ϖ.natDegree := by rw [← hQ4]; exact hQ4_deg
  have hppd : IsPrimitivePrimeDivisor P Q 4 ϖ :=
    (isPrimitivePrimeDivisor_iff_dvd_lucasCyclotomic hdreg.isRegular hϖ_irr hϖ_deg hp5).mpr
      (by rw [hQ4])
  have hrank : lucasIdealRank P Q (Ideal.span ({ϖ} : Set (ZMod 5)[X])) = 4 :=
    (dvd_lucasCyclotomic_iff_lucasIdealRank_eq hdreg.isRegular hϖ_irr hϖ_deg hp5).mp
      (by rw [hQ4])
  have hrank_X : lucasIdealRank P Q (Ideal.span ({Polynomial.X} : Set (ZMod 5)[X])) = 2 := by
    refine (lucasIdealRank_span_singleton_eq_natCast_iff P Q Polynomial.X 2).mpr
      ⟨by decide, ?_, fun k hk1 hk2 hdvd ↦ ?_⟩
    · simp [lucasU_add_two, P]
    · have hk : k = 1 := by omega
      subst hk
      rw [lucasU_one] at hdvd
      exact Polynomial.irreducible_X.not_isUnit (isUnit_of_dvd_one hdvd)
  have hnot_dvd_X : ¬ Polynomial.X ∣ lucasCyclotomic P Q 4 := by
    rw [dvd_lucasCyclotomic_iff_lucasIdealRank_eq hdreg.isRegular Polynomial.irreducible_X
      (by simp) hp5, hrank_X]
    decide
  have hchar_poly : ringChar (ZMod 5)[X] = 5 := ringChar.eq_iff.mpr inferInstance
  have hmult_X : multiplicity Polynomial.X (lucasCyclotomic P Q 4) = 0 := by
    rw [multiplicity_lucasCyclotomic_eq_ite_rank_of_pos_ringChar hdreg.isRegular
      (by rw [hchar_poly]; decide) Polynomial.irreducible_X (by decide)
      (by rw [hchar_poly]; decide), hrank_X]
    simp
  exact ⟨hdreg, hex, hppd, hrank, hnot_dvd_X, hmult_X⟩

/-- Degenerate boundary check at `n = 1` over `ℤ[X]`: neither side of the primitive-divisor degree
equivalence holds at `n = 1`. -/
example :
    let P : ℤ[X] := Polynomial.X
    let Q : ℤ[X] := -1
    (¬ ∃ ϖ : ℤ[X], IsPrimitivePrimeDivisor P Q 1 ϖ) ∧
      ¬ 0 < (lucasCyclotomic P Q 1).natDegree := by
  let P : ℤ[X] := Polynomial.X
  let Q : ℤ[X] := -1
  refine ⟨not_exists_isPrimitivePrimeDivisor_one P Q, ?_⟩
  rw [lucasCyclotomic_one, Polynomial.natDegree_one]
  exact lt_irrefl 0

end Benchmarks

end Papers.arxiv_2410_04957
