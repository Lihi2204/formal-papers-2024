module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anuj Jakhar, Ravi Kalwaniya, Prabhakar
   Yadav, "A Study of monogenity of Binomial Composition", arXiv:2402.10131,
   https://arxiv.org/abs/2402.10131v1, DOI: https://doi.org/10.4064/aa250406-17-6. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10131.MainTheorem

import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Applications of Monogenicity of Binomial Compositions

This module formalizes all applications and examples from Section 1 of *A Study of monogenity of
Binomial Composition* by Anuj Jakhar, Ravi Kalwaniya, and Prabhakar Yadav (`arXiv:2402.10131v1`),
under standard Lean axioms, together with counterexamples and sharp repairs for the `m = 1`
boundary in Corollaries `\ref{newcor}` and `\ref{cor:1.3}` and for clause (ii) in Corollary
`\ref{cor:1.2}`.

## Main declarations

- `Papers.arxiv_2402_10131.isMonogenicPoly_X_pow_sub_C_iff`: Jhorar–Khanduja's monogenicity
  criterion (`Theorem \ref{binom}`) for an irreducible binomial `x^n - b` (`n ≥ 2`).
- `Papers.arxiv_2402_10131.isMonogenicPoly_binomial_comp_iff_of_radical_mn_dvd`,
  `Papers.arxiv_2402_10131.isMonogenicPoly_X_sub_C_pow_sub_C_iff_of_radical_n_dvd`:
  monogenicity criteria when `rad(m * n) ∣ rad(a)` (`Corollary \ref{newcor}`, separated into
  `m ≥ 2` and `m = 1`).
- `Papers.arxiv_2402_10131.isMonogenicPoly_binomial_comp_iff_of_radical_m_dvd`: monogenicity
  criterion when `rad(m) ∣ rad(a * n)` (`Corollary \ref{cor:1.2}`, with repaired clause (ii)).
- `Papers.arxiv_2402_10131.isMonogenicPoly_both_iff`: simultaneous monogenicity of
  `f(x) = x^n - a` and `F(x) = (x^m - b)^n - a` (`Corollary \ref{cor:1.3}`, for `m ≥ 2`, `n ≥ 2`).
- `Papers.arxiv_2402_10131.irreducible_prime_example_poly`,
  `Papers.arxiv_2402_10131.natAbs_discr_prime_example_poly`,
  `Papers.arxiv_2402_10131.isMonogenicPoly_prime_example_iff`,
  `Papers.arxiv_2402_10131.isMonogenicPoly_prime_example_two`,
  `Papers.arxiv_2402_10131.isMonogenicPoly_prime_example_three`,
  `Papers.arxiv_2402_10131.isMonogenicPoly_prime_example_five`,
  `Papers.arxiv_2402_10131.not_isMonogenicPoly_prime_example_eleven`,
  `Papers.arxiv_2402_10131.not_isMonogenicPoly_prime_example_twenty_nine`: general theory and
  explicit evaluations for the prime family `F_p(x) = (x^p - 2p)^p - p` (Example 1.7).
- `Papers.arxiv_2402_10131.cor_newcor_m_one_counterexample`,
  `Papers.arxiv_2402_10131.cor_1_2_clause_ii_counterexample`: compiling counterexamples on
  irreducible binomial compositions for the `m = 1` boundary and Corollary `\ref{cor:1.2}`(ii).

## Source correspondence

- `main.tex`:
  - Section 1: Theorem `\label{binom}` (lines 321–327), Corollary `\label{newcor}`
    (lines 359–361), Corollary `\label{cor:1.2}` (lines 372–379), Corollary `\label{cor:1.3}`
    (lines 381–388), and Example (lines 401–405).

## Formalization Notes

- **Corollaries `\ref{newcor}` and `\ref{cor:1.3}` at `m = 1`**:
  when `m = 1`, `F(x) = (x - b)^n - a` is a translate of `x^n - a`, and the factor
  `((-b)^n - a)^(m - 1)` in `D_F` has exponent `0`.
  For `F(x) = (x - 10)^2 - 2` (`m = 1`, `n = 2`, `a = 2`, `b = 10`), `F(x)` is Eisenstein at `2`
  and monogenic, `rad(1 * 2) ∣ rad(2)`, yet `(-10)^2 - 2 = 98 = 2 * 7^2` is not square-free.
  `isMonogenicPoly_binomial_comp_iff_of_radical_mn_dvd` and `isMonogenicPoly_both_iff` require
  `2 ≤ m`, while `isMonogenicPoly_X_sub_C_pow_sub_C_iff_of_radical_n_dvd` states the exact `m = 1`
  equivalence.
- **Corollary `\ref{cor:1.2}`(ii)**: the source writes "when `p ∤ a`, then `p^2 ∤ (a^p - a)`"
  without requiring `p ∣ n`. For `F(x) = (x^2 - 2)^2 - 10` (`m = 2`, `n = 2`, `a = 10`, `b = 2`),
  `F(x)` is Eisenstein at `2`, `rad(2) ∣ rad(10 * 2)`, and `F(x)` is monogenic, yet `p = 3`
  divides `D_F = -2^11 * 3 * 5^2` with `3 ∤ 10` and `3^2 ∣ 10^3 - 10 = 990`.
  `isMonogenicPoly_binomial_comp_iff_of_radical_m_dvd` restricts clause (ii) to `p ∤ a` and `p ∣ n`.
-/

public section

open Polynomial NumberField
open scoped NumberField

namespace Papers.arxiv_2402_10131

/-! ### Auxiliary Squarefree and Eisenstein Helpers -/

section Helpers

private lemma squarefree_int_iff_forall_prime_not_sq_dvd {x : ℤ} :
    Squarefree x ↔ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 2 ∣ x := by
  rw [← Int.squarefree_natAbs, Nat.squarefree_iff_prime_squarefree]
  refine forall_congr' fun p => ?_
  rw [Nat.prime_iff, sq, ← Nat.cast_mul, Int.ofNat_dvd_left]

private lemma monic_binomial_comp {a b : ℤ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((X ^ m - C b) ^ n - C a : ℤ[X]).Monic := by
  have hg : (X ^ m - C b : ℤ[X]).Monic := monic_X_pow_sub_C b (by omega)
  have hgn : ((X ^ m - C b : ℤ[X]) ^ n).Monic := hg.pow n
  have hlt : (C a : ℤ[X]).degree < ((X ^ m - C b : ℤ[X]) ^ n).degree := by
    rw [degree_eq_natDegree hgn.ne_zero, hg.natDegree_pow n, natDegree_X_pow_sub_C]
    exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (by nlinarith))
  exact hgn.sub_of_left hlt

private lemma natDegree_binomial_comp {a b : ℤ} {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((X ^ m - C b) ^ n - C a : ℤ[X]).natDegree = m * n := by
  have hg : (X ^ m - C b : ℤ[X]).Monic := monic_X_pow_sub_C b (by omega)
  have hgn : ((X ^ m - C b : ℤ[X]) ^ n).Monic := hg.pow n
  have hgn_deg : ((X ^ m - C b : ℤ[X]) ^ n).natDegree = m * n := by
    rw [hg.natDegree_pow n, natDegree_X_pow_sub_C, mul_comm]
  have hlt : (C a : ℤ[X]).degree < ((X ^ m - C b : ℤ[X]) ^ n).degree := by
    rw [degree_eq_natDegree hgn.ne_zero, hgn_deg]
    exact lt_of_le_of_lt degree_C_le (Nat.cast_pos.mpr (by nlinarith))
  change ((X ^ m - C b) ^ n - C a : ℤ[X]).natDegree = m * n
  rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt (by simpa using hlt), hgn_deg]

private lemma irreducible_rat_of_eisenstein {f : ℤ[X]} (hm : f.Monic) (hdeg : 1 ≤ f.natDegree)
    {q : ℕ} (hq : q.Prime)
    (hfq : ∀ d < f.natDegree, (q : ℤ) ∣ f.coeff d)
    (h0 : ¬ (q : ℤ) ^ 2 ∣ f.coeff 0) :
    Irreducible (f.map (algebraMap ℤ ℚ)) := by
  rw [← hm.irreducible_iff_irreducible_map_fraction_map (K := ℚ)]
  have hP : (Ideal.span ({(q : ℤ)} : Set ℤ)).IsPrime :=
    (Ideal.span_singleton_prime (Nat.cast_ne_zero.mpr hq.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hq)
  refine Polynomial.irreducible_of_eisenstein_criterion hP ?_ ?_ ?_ ?_ hm.isPrimitive
  · rw [Ideal.mem_span_singleton, hm.leadingCoeff]
    exact (Nat.prime_iff_prime_int.mp hq).not_dvd_one
  · intro d hd
    rw [degree_eq_natDegree hm.ne_zero] at hd
    rw [Ideal.mem_span_singleton]
    exact hfq d (WithBot.coe_lt_coe.mp hd)
  · rw [degree_eq_natDegree hm.ne_zero]
    exact WithBot.coe_lt_coe.mpr hdeg
  · rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
    exact h0

end Helpers

/-! ### Theorem 1.1: Monogenicity of Irreducible Binomials -/

section BinomialTheorem

/-- **Theorem `\label{binom}` (Jhorar–Khanduja 2016).**
An irreducible binomial `x^n - b ∈ ℤ[x]` (`n ≥ 2`) is monogenic if and only if `b` is square-free
and `p^2 ∤ (b^p - b)` for every prime `p` dividing `n`. -/
theorem isMonogenicPoly_X_pow_sub_C_iff {b : ℤ} {n : ℕ} (hn : 2 ≤ n)
    (hirr : Irreducible ((X ^ n - C b : ℤ[X]).map (algebraMap ℤ ℚ))) :
    IsMonogenicPoly (X ^ n - C b) ↔
      Squarefree b ∧ ∀ p : ℕ, p.Prime → p ∣ n → ¬ (p : ℤ) ^ 2 ∣ (b ^ p - b) := by
  have hcomp_eq : ((X ^ 1 - C (0 : ℤ)) ^ n - C b : ℤ[X]) = X ^ n - C b := by
    simp
  have hirr_comp : Irreducible (((X ^ 1 - C (0 : ℤ)) ^ n - C b : ℤ[X]).map (algebraMap ℤ ℚ)) := by
    rwa [hcomp_eq]
  rw [← hcomp_eq, isMonogenicPoly_binomial_comp_iff (by norm_num) hn hirr_comp,
    squarefree_int_iff_forall_prime_not_sq_dvd]
  constructor
  · intro hall
    refine ⟨fun p hp hpb_sq => ?_, fun p hp hpn => ?_⟩
    · have hpb : (p : ℤ) ∣ b := dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hpb_sq
      have hp_discr : (p : ℤ) ∣ (((X ^ 1 - C (0 : ℤ)) ^ n - C b : ℤ[X]).discr) := by
        rw [discr_binomial_comp b 0 (by norm_num) (by omega : 1 ≤ n)]
        exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow hpb (by omega : 1 * (n - 1) ≠ 0)) _) _
      exact (hall p hp hp_discr).1 hpb hpb_sq
    · by_cases hpb : (p : ℤ) ∣ b
      · have hnsq_b : ¬ (p : ℤ) ^ 2 ∣ b := by
          have hp_discr : (p : ℤ) ∣ (((X ^ 1 - C (0 : ℤ)) ^ n - C b : ℤ[X]).discr) := by
            rw [discr_binomial_comp b 0 (by norm_num) (by omega : 1 ≤ n)]
            exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (dvd_pow hpb (by omega : 1 * (n - 1) ≠ 0)) _) _
          exact (hall p hp hp_discr).1 hpb
        intro hsq
        have hp_bp : (p : ℤ) ^ 2 ∣ b ^ p :=
          dvd_trans (pow_dvd_pow (p : ℤ) hp.two_le) (pow_dvd_pow_of_dvd hpb p)
        exact hnsq_b (by simpa using dvd_sub hp_bp hsq)
      · have hp_discr : (p : ℤ) ∣ (((X ^ 1 - C (0 : ℤ)) ^ n - C b : ℤ[X]).discr) := by
          rw [discr_binomial_comp b 0 (by norm_num) (by omega : 1 ≤ n)]
          have hp_n : (p : ℤ) ∣ ((1 : ℤ) * (n : ℤ)) := by
            simpa using Int.ofNat_dvd.mpr hpn
          exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
            (dvd_mul_of_dvd_right (dvd_pow hp_n (by omega : 1 * n ≠ 0)) _) _) _
        obtain ⟨k, s', hn_eq, hps'⟩ := exists_prime_pow_mul_not_dvd hp (by omega : n ≠ 0)
        have hk1 : 1 ≤ k := by
          by_contra hk0
          have hk0' : k = 0 := by omega
          rw [hk0', pow_zero, one_mul] at hn_eq
          exact hps' (hn_eq ▸ hpn)
        obtain ⟨Q, hQ, hcop⟩ :=
          (hall p hp hp_discr).2.1 hpb (dvd_zero _) 0 k 1 s' (by simp) hn_eq (by simpa using hps')
        have hrem_eq : caseIiRemainder p 0 k 1 s' b 0 = C (b ^ (p ^ k) - b) := by
          rw [caseIiRemainder_def]
          simp
        rw [hrem_eq] at hQ
        let _ : Fact p.Prime := ⟨hp⟩
        have hpk_dvd : (p : ℤ) ∣ b ^ (p ^ k) - b := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          rw [ZMod.pow_card_pow, sub_self]
        obtain ⟨q, hq⟩ := hpk_dvd
        have hQ_eq : Q = C q := by
          apply mul_left_cancel₀ (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero))
          rw [hQ, hq, map_mul]
        have hq_ndvd : ¬ (p : ℤ) ∣ q := by
          intro hpq
          have hq_z : Int.castRingHom (ZMod p) q = 0 :=
            (ZMod.intCast_zmod_eq_zero_iff_dvd q p).mpr hpq
          have hq_mod : Q.map (Int.castRingHom (ZMod p)) = 0 := by
            rw [hQ_eq, Polynomial.map_C, hq_z, C_0]
          rw [hq_mod, isCoprime_zero_right] at hcop
          have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
          have hs'_pos : 1 ≤ s' := Nat.pos_of_ne_zero fun h0 => hps' (by simp [h0])
          have hdeg_s' : ((X ^ (1 * s') - C b : ℤ[X]).map (Int.castRingHom (ZMod p))).natDegree =
              s' := by
            rw [one_mul, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
              natDegree_X_pow_sub_C]
          omega
        have hnsq_pk : ¬ (p : ℤ) ^ 2 ∣ (b ^ (p ^ k) - b) := by
          rw [hq, sq]
          exact fun hd => hq_ndvd ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hd)
        rwa [sq_dvd_pow_prime_pow_sub_self_iff hp hpb hk1] at hnsq_pk
  · rintro ⟨hsf, hwieferich⟩ p hp hp_discr
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine ⟨fun _ => hsf p hp, fun hpb _ j k s s' hm_eq hn_eq hpss' => ?_,
      fun hnab => absurd (dvd_mul_of_dvd_right (dvd_zero _) b) hnab,
      fun hnabn => absurd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_zero _) b) _) hnabn,
      fun hnabmn => absurd (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_zero _) b) _) _) hnabmn⟩
    have hj0 : j = 0 := by
      by_contra hj
      have hp_dvd_1 : p ∣ 1 := hm_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p hj) s
      exact hp.not_dvd_one hp_dvd_1
    have hs1 : s = 1 := by
      rw [hj0, pow_zero, one_mul] at hm_eq
      exact hm_eq.symm
    subst hj0 hs1
    have hps' : ¬ p ∣ s' := by simpa using hpss'
    have hk1 : 1 ≤ k := by
      by_contra hk0
      have hk0' : k = 0 := by omega
      rw [hk0', pow_zero, one_mul] at hn_eq
      have hd := hp_discr
      rw [discr_binomial_comp b 0 (by norm_num) (by omega : 1 ≤ n)] at hd
      have hp_n : ¬ (p : ℤ) ∣ (n : ℤ) := by
        rw [hn_eq]
        exact fun h => hps' (Int.ofNat_dvd.mp h)
      rcases hp_int.dvd_or_dvd hd with h1 | h2
      · rcases hp_int.dvd_or_dvd h1 with h2' | h3'
        · rcases hp_int.dvd_or_dvd h2' with hsign | h1n
          · exact hp_int.not_isUnit (isUnit_of_dvd_unit hsign (isUnit_neg_one.pow _))
          · exact hp_n (by simpa using hp_int.dvd_of_dvd_pow h1n)
        · exact hpb (hp_int.dvd_of_dvd_pow h3')
      · simp only [neg_zero, zero_pow (by omega : n ≠ 0), tsub_self, pow_zero] at h2
        exact hp_int.not_dvd_one h2
    have hpn : p ∣ n := hn_eq ▸ dvd_mul_of_dvd_left (dvd_pow_self p (by omega : k ≠ 0)) s'
    have hnsq_pk : ¬ (p : ℤ) ^ 2 ∣ (b ^ (p ^ k) - b) := by
      rw [sq_dvd_pow_prime_pow_sub_self_iff hp hpb hk1]
      exact hwieferich p hp hpn
    let _ : Fact p.Prime := ⟨hp⟩
    have hpk_dvd : (p : ℤ) ∣ b ^ (p ^ k) - b := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.pow_card_pow, sub_self]
    obtain ⟨q, hq⟩ := hpk_dvd
    refine ⟨C q, ?_, ?_⟩
    · rw [caseIiRemainder_def]
      simp [hq, map_mul]
    · have hq_ndvd : ¬ (p : ℤ) ∣ q := by
        intro hpq
        apply hnsq_pk
        rw [hq, sq]
        exact mul_dvd_mul_left (p : ℤ) hpq
      have hq_ne : Int.castRingHom (ZMod p) q ≠ 0 := by
        change (q : ZMod p) ≠ 0
        rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
      refine ⟨0, C ((Int.castRingHom (ZMod p) q)⁻¹), ?_⟩
      rw [zero_mul, zero_add, Polynomial.map_C, ← map_mul, inv_mul_cancel₀ hq_ne, map_one]

end BinomialTheorem

/-! ### Corollary 1.3: Case `rad(m * n) ∣ rad(a)` -/

section CorollaryNewcor

/-- **Corollary `\label{newcor}` (`m ≥ 2`, `n ≥ 2`).**
Let `F(x) = (x^m - b)^n - a ∈ ℤ[x]` be irreducible over `ℚ` with `m ≥ 2` and `n ≥ 2`. Assume that
`rad(m * n)` divides `rad(a)`. Then `F(x)` is monogenic if and only if both `a` and `(-b)^n - a`
are square-free. -/
theorem isMonogenicPoly_binomial_comp_iff_of_radical_mn_dvd {a b : ℤ} {m n : ℕ}
    (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hirr : Irreducible (((X ^ m - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)))
    (hrad : UniqueFactorizationMonoid.radical ((m : ℤ) * (n : ℤ)) ∣
      UniqueFactorizationMonoid.radical a) :
    IsMonogenicPoly ((X ^ m - C b) ^ n - C a) ↔ Squarefree a ∧ Squarefree ((-b) ^ n - a) := by
  have ha_ne : a ≠ 0 := a_ne_zero_of_irreducible_binomial_comp (by omega) hn hirr
  have hc_ne : (-b) ^ n - a ≠ 0 := const_ne_zero_of_irreducible_binomial_comp (by omega) hn hirr
  have hmn_ne : (m : ℤ) * (n : ℤ) ≠ 0 := by positivity
  have hprime_imp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m : ℤ) * (n : ℤ) → (p : ℤ) ∣ a :=
    (radical_dvd_iff_forall_prime_dvd hmn_ne ha_ne).mp hrad
  have hmn1 : m * (n - 1) ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  have hm1 : m - 1 ≠ 0 := by omega
  rw [isMonogenicPoly_binomial_comp_iff (by omega) hn hirr,
    squarefree_int_iff_forall_prime_not_sq_dvd,
    squarefree_int_iff_forall_prime_not_sq_dvd]
  constructor
  · intro hall
    refine ⟨fun p hp hpa_sq => ?_, fun p hp hpc_sq => ?_⟩
    · have hpa : (p : ℤ) ∣ a := dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hpa_sq
      have hp_discr : (p : ℤ) ∣ (((X ^ m - C b) ^ n - C a : ℤ[X]).discr) := by
        rw [discr_binomial_comp a b (by omega) (by omega : 1 ≤ n)]
        exact dvd_mul_of_dvd_left
          (dvd_mul_of_dvd_right (dvd_pow hpa hmn1) _) _
      exact (hall p hp hp_discr).1 hpa hpa_sq
    · have hpc : (p : ℤ) ∣ (-b) ^ n - a := dvd_trans (dvd_pow_self (p : ℤ) two_ne_zero) hpc_sq
      by_cases hpa : (p : ℤ) ∣ a
      · have hnsq_a : ¬ (p : ℤ) ^ 2 ∣ a := by
          have hp_discr : (p : ℤ) ∣ (((X ^ m - C b) ^ n - C a : ℤ[X]).discr) := by
            rw [discr_binomial_comp a b (by omega) (by omega : 1 ≤ n)]
            exact dvd_mul_of_dvd_left
              (dvd_mul_of_dvd_right (dvd_pow hpa hmn1) _) _
          exact (hall p hp hp_discr).1 hpa
        have hpb_pow : (p : ℤ) ∣ (-b) ^ n := by
          simpa using dvd_add hpc hpa
        have hpb : (p : ℤ) ∣ b :=
          dvd_neg.mp ((Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hpb_pow)
        have hsq_b_pow : (p : ℤ) ^ 2 ∣ (-b) ^ n :=
          dvd_trans (pow_dvd_pow (p : ℤ) hn) (pow_dvd_pow_of_dvd (dvd_neg.mpr hpb) n)
        exact hnsq_a (by simpa using dvd_sub hsq_b_pow hpc_sq)
      · have hp_mn : ¬ (p : ℤ) ∣ (m : ℤ) * (n : ℤ) := fun hmn => hpa (hprime_imp p hp hmn)
        have hp_b : ¬ (p : ℤ) ∣ b := fun hpb => by
          have hpb_pow : (p : ℤ) ∣ (-b) ^ n := dvd_pow (dvd_neg.mpr hpb) (by omega : n ≠ 0)
          exact hpa (by simpa using dvd_sub hpb_pow hpc)
        have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
        have hp_abmn : ¬ (p : ℤ) ∣ a * b * (m : ℤ) * (n : ℤ) := by
          intro h
          rw [mul_assoc (a * b)] at h
          rcases hp_int.dvd_or_dvd h with hab | hmn
          · exact (hp_int.dvd_or_dvd hab).elim hpa hp_b
          · exact hp_mn hmn
        have hp_discr : (p : ℤ) ∣ (((X ^ m - C b) ^ n - C a : ℤ[X]).discr) := by
          rw [discr_binomial_comp a b (by omega) (by omega : 1 ≤ n)]
          exact dvd_mul_of_dvd_right (dvd_pow hpc hm1) _
        exact (hall p hp hp_discr).2.2.2.2 hp_abmn hpc_sq
  · rintro ⟨hsf_a, hsf_c⟩ p hp hp_discr
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine ⟨fun _ => hsf_a p hp,
      fun hpa hpb => ?_,
      fun hpab hpn => absurd (hprime_imp p hp (dvd_mul_of_dvd_right hpn (m : ℤ)))
        (fun hpa => hpab (dvd_mul_of_dvd_left hpa b)),
      fun hpabn hpm => absurd (hprime_imp p hp (dvd_mul_of_dvd_left hpm (n : ℤ)))
        (fun hpa => hpabn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa b) (n : ℤ))),
      fun hpabmn => ?_⟩
    · exfalso
      have hp_not_const : ¬ (p : ℤ) ∣ (-b) ^ n - a := by
        intro hpc
        have hpb_pow : (p : ℤ) ∣ (-b) ^ n := dvd_pow (dvd_neg.mpr hpb) (by omega : n ≠ 0)
        exact hpa (by simpa using dvd_sub hpb_pow hpc)
      have hd := hp_discr
      rw [discr_binomial_comp a b (by omega) (by omega : 1 ≤ n)] at hd
      rcases hp_int.dvd_or_dvd hd with h1 | h2
      · rcases hp_int.dvd_or_dvd h1 with h2' | h3'
        · rcases hp_int.dvd_or_dvd h2' with hsign | hmn_pow
          · exact hp_int.not_isUnit (isUnit_of_dvd_unit hsign (isUnit_neg_one.pow _))
          · exact hpa (hprime_imp p hp (hp_int.dvd_of_dvd_pow hmn_pow))
        · exact hpa (hp_int.dvd_of_dvd_pow h3')
      · exact hp_not_const (hp_int.dvd_of_dvd_pow h2)
    · have hp_a : ¬ (p : ℤ) ∣ a := fun h => hpabmn (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) (m : ℤ)) (n : ℤ))
      have hp_mn : ¬ (p : ℤ) ∣ (m : ℤ) * (n : ℤ) := fun h => hpabmn (by
        rw [mul_assoc (a * b)]
        exact dvd_mul_of_dvd_right h (a * b))
      have hd := hp_discr
      rw [discr_binomial_comp a b (by omega) (by omega : 1 ≤ n)] at hd
      rcases hp_int.dvd_or_dvd hd with h1 | h2
      · rcases hp_int.dvd_or_dvd h1 with h2' | h3'
        · rcases hp_int.dvd_or_dvd h2' with hsign | hmn_pow
          · exact False.elim (hp_int.not_isUnit (isUnit_of_dvd_unit hsign (isUnit_neg_one.pow _)))
          · exact False.elim (hp_mn (hp_int.dvd_of_dvd_pow hmn_pow))
        · exact False.elim (hp_a (hp_int.dvd_of_dvd_pow h3'))
      · exact hsf_c p hp

/-- **Corollary `\label{newcor}` (`m = 1` boundary).**
When `m = 1` and `rad(n) ∣ rad(a)`, an irreducible polynomial `(x - b)^n - a ∈ ℤ[x]` (`n ≥ 2`)
is monogenic if and only if `a` is square-free (with no square-freeness requirement on
`(-b)^n - a`). -/
theorem isMonogenicPoly_X_sub_C_pow_sub_C_iff_of_radical_n_dvd {a b : ℤ} {n : ℕ} (hn : 2 ≤ n)
    (hirr : Irreducible (((X - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)))
    (hrad : UniqueFactorizationMonoid.radical (n : ℤ) ∣ UniqueFactorizationMonoid.radical a) :
    IsMonogenicPoly ((X - C b) ^ n - C a) ↔ Squarefree a := by
  have hirr_comp : Irreducible (((X ^ 1 - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)) := by
    simpa using hirr
  have ha_ne : a ≠ 0 := a_ne_zero_of_irreducible_binomial_comp (by norm_num) hn hirr_comp
  have hn_ne : (n : ℤ) ≠ 0 := by positivity
  have hprime_imp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (n : ℤ) → (p : ℤ) ∣ a :=
    (radical_dvd_iff_forall_prime_dvd hn_ne ha_ne).mp hrad
  have hirr_bin : Irreducible ((X ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)) :=
    irreducible_X_pow_sub_C_of_comp (by norm_num) hirr_comp
  have hmonic_bin : (X ^ n - C a : ℤ[X]).Monic := monic_X_pow_sub_C a (by omega)
  have hmonic_sh : ((X - C b) ^ n - C a : ℤ[X]).Monic := by
    simpa using monic_binomial_comp (a := a) (b := b) (m := 1) (n := n) (by norm_num) (by omega)
  let _ : Fact (Irreducible ((X ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ))) := ⟨hirr_bin⟩
  let _ : Fact (Irreducible (((X - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ))) := ⟨hirr⟩
  let K₁ := AdjoinRoot ((X ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ))
  let K₂ := AdjoinRoot (((X - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ))
  let θ₁ := adjoinRootPrimitiveElement hmonic_bin hirr_bin
  let θ₂ := adjoinRootPrimitiveElement hmonic_sh hirr
  have hmin₁ : minpoly ℤ θ₁.1 = X ^ n - C a :=
    minpoly_adjoinRootPrimitiveElement hmonic_bin hirr_bin
  have hmin₂ : minpoly ℤ θ₂.1 = (X - C b) ^ n - C a :=
    minpoly_adjoinRootPrimitiveElement hmonic_sh hirr
  have hdiscr_eq : (minpoly ℤ θ₁.1).discr = (minpoly ℤ θ₂.1).discr := by
    rw [hmin₁, hmin₂]
    have h1 : (X ^ n - C a : ℤ[X]) = (X ^ 1 - C (0 : ℤ)) ^ n - C a := by simp
    have h2 : ((X - C b) ^ n - C a : ℤ[X]) = (X ^ 1 - C b) ^ n - C a := by simp
    rw [h1, h2, discr_binomial_comp a 0 (by norm_num) (by omega : 1 ≤ n),
      discr_binomial_comp a b (by norm_num) (by omega : 1 ≤ n)]
    simp
  have halg_equiv : Nonempty (K₁ ≃ₐ[ℚ] K₂) := by
    let α₁ : K₁ := AdjoinRoot.root _
    let α₂ : K₂ := AdjoinRoot.root _
    let q₁ : ℚ[X] := (X ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)
    let q₂ : ℚ[X] := ((X - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)
    have hα₁ : α₁ ^ n - algebraMap ℚ K₁ (a : ℚ) = 0 := by
      have h1 : q₁.eval₂ (algebraMap ℚ K₁) α₁ = α₁ ^ n - algebraMap ℚ K₁ (a : ℚ) := by
        simp only [q₁, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          eval₂_sub, eval₂_pow, eval₂_X]
        rw [Polynomial.map_C, eval₂_C]
        rfl
      exact h1.symm.trans (AdjoinRoot.eval₂_root q₁)
    have hα₂ : (α₂ - algebraMap ℚ K₂ (b : ℚ)) ^ n - algebraMap ℚ K₂ (a : ℚ) = 0 := by
      have h1 : q₂.eval₂ (algebraMap ℚ K₂) α₂ =
          (α₂ - algebraMap ℚ K₂ (b : ℚ)) ^ n - algebraMap ℚ K₂ (a : ℚ) := by
        simp only [q₂, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          eval₂_sub, eval₂_pow, eval₂_X]
        rw [Polynomial.map_C, eval₂_C, Polynomial.map_C, eval₂_C]
        rfl
      exact h1.symm.trans (AdjoinRoot.eval₂_root q₂)
    let φ : K₁ →ₐ[ℚ] K₂ :=
      AdjoinRoot.liftAlgHom q₁ (Algebra.ofId ℚ K₂) (α₂ - algebraMap ℚ K₂ (b : ℚ)) (by
        have h1 : q₁.eval₂ (Algebra.ofId ℚ K₂) (α₂ - algebraMap ℚ K₂ (b : ℚ)) =
            (α₂ - algebraMap ℚ K₂ (b : ℚ)) ^ n - algebraMap ℚ K₂ (a : ℚ) := by
          simp only [q₁, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            eval₂_sub, eval₂_pow, eval₂_X]
          rw [Polynomial.map_C, eval₂_C]
          rfl
        exact h1.trans hα₂)
    let ψ : K₂ →ₐ[ℚ] K₁ :=
      AdjoinRoot.liftAlgHom q₂ (Algebra.ofId ℚ K₁) (α₁ + algebraMap ℚ K₁ (b : ℚ)) (by
        have h1 : q₂.eval₂ (Algebra.ofId ℚ K₁) (α₁ + algebraMap ℚ K₁ (b : ℚ)) =
            (α₁ + algebraMap ℚ K₁ (b : ℚ) - algebraMap ℚ K₁ (b : ℚ)) ^ n -
              algebraMap ℚ K₁ (a : ℚ) := by
          simp only [q₂, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
            eval₂_sub, eval₂_pow, eval₂_X]
          rw [Polynomial.map_C, eval₂_C, Polynomial.map_C, eval₂_C]
          rfl
        rw [h1]
        simpa using hα₁)
    have hφ : φ α₁ = α₂ - algebraMap ℚ K₂ (b : ℚ) := AdjoinRoot.liftAlgHom_root _ _ _ _
    have hψ : ψ α₂ = α₁ + algebraMap ℚ K₁ (b : ℚ) := AdjoinRoot.liftAlgHom_root _ _ _ _
    refine ⟨AlgEquiv.ofAlgHom φ ψ (AdjoinRoot.algHom_ext ?_) (AdjoinRoot.algHom_ext ?_)⟩
    · change φ (ψ α₂) = α₂
      rw [hψ, map_add, AlgHom.commutes, hφ]
      ring
    · change ψ (φ α₁) = α₁
      rw [hφ, map_sub, AlgHom.commutes, hψ]
      ring
  obtain ⟨e⟩ := halg_equiv
  have hK_discr : NumberField.discr K₁ = NumberField.discr K₂ :=
    NumberField.discr_eq_discr_of_algEquiv K₁ e
  have hmono_iff : IsMonogenicPoly ((X - C b) ^ n - C a) ↔ IsMonogenicPoly (X ^ n - C a) := by
    rw [isMonogenicPoly_iff_adjoinRoot hmonic_sh hirr,
      isMonogenicPoly_iff_adjoinRoot hmonic_bin hirr_bin,
      adjoin_eq_top_iff_discr_eq θ₂, adjoin_eq_top_iff_discr_eq θ₁, hdiscr_eq, hK_discr]
  rw [hmono_iff, isMonogenicPoly_X_pow_sub_C_iff hn hirr_bin]
  refine ⟨fun h => h.1, fun hsf => ⟨hsf, fun p hp hpn => ?_⟩⟩
  have hpa : (p : ℤ) ∣ a := hprime_imp p hp (Int.ofNat_dvd.mpr hpn)
  have hnsq_a : ¬ (p : ℤ) ^ 2 ∣ a :=
    squarefree_int_iff_forall_prime_not_sq_dvd.mp hsf p hp
  have hp_ap : (p : ℤ) ^ 2 ∣ a ^ p :=
    dvd_trans (pow_dvd_pow (p : ℤ) hp.two_le) (pow_dvd_pow_of_dvd hpa p)
  exact fun hsq => hnsq_a (by simpa using dvd_sub hp_ap hsq)

/-- **Counterexample to Corollary `\ref{newcor}` and Corollary `\ref{cor:1.3}` at `m = 1`.**
For `F(x) = (x - 10)^2 - 2` (`m = 1`, `n = 2`, `a = 2`, `b = 10`), `F(x)` is irreducible over `ℚ`
and monogenic and `rad(1 * 2) ∣ rad(2)`, yet `(-10)^2 - 2 = 98 = 2 * 7^2` is not square-free. -/
theorem cor_newcor_m_one_counterexample :
    Irreducible (((X - C 10) ^ 2 - C 2 : ℤ[X]).map (algebraMap ℤ ℚ)) ∧
    UniqueFactorizationMonoid.radical ((1 : ℤ) * (2 : ℤ)) ∣
      UniqueFactorizationMonoid.radical (2 : ℤ) ∧
    IsMonogenicPoly ((X - C 10) ^ 2 - C 2) ∧
    ¬ Squarefree ((-10 : ℤ) ^ 2 - 2) := by
  have hirr : Irreducible (((X - C 10) ^ 2 - C 2 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
    have hm : ((X - C 10) ^ 2 - C 2 : ℤ[X]).Monic := by
      simpa using monic_binomial_comp (a := 2) (b := 10) (m := 1) (n := 2)
        (by norm_num) (by norm_num)
    have hdeg : 1 ≤ ((X - C 10) ^ 2 - C 2 : ℤ[X]).natDegree := by
      have hd := natDegree_binomial_comp (a := 2) (b := 10) (m := 1) (n := 2)
        (by norm_num) (by norm_num)
      simp only [pow_one, one_mul] at hd
      omega
    refine irreducible_rat_of_eisenstein hm hdeg (by decide : Nat.Prime 2) (fun d hd => ?_) ?_
    · have hdeg2 : ((X - C 10) ^ 2 - C 2 : ℤ[X]).natDegree = 2 := by
        have hd := natDegree_binomial_comp (a := 2) (b := 10) (m := 1) (n := 2)
          (by norm_num) (by norm_num)
        simpa using hd
      rw [hdeg2] at hd
      have hexp : ((X - C 10) ^ 2 - C 2 : ℤ[X]) = X ^ 2 - C 20 * X + C 98 := by
        simp only [map_ofNat]
        ring
      rw [hexp]
      interval_cases d <;>
        simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C,
          Nat.reduceEqDiff, ↓reduceIte] <;>
        norm_num
    · simp only [coeff_zero_eq_eval_zero, eval_pow, eval_sub, eval_X, eval_C]
      norm_num
  have hrad : UniqueFactorizationMonoid.radical ((1 : ℤ) * (2 : ℤ)) ∣
      UniqueFactorizationMonoid.radical (2 : ℤ) := by
    simp
  have hsf2 : Squarefree (2 : ℤ) :=
    Int.squarefree_natAbs.mp (by decide : Nat.Prime 2).squarefree
  refine ⟨hirr, hrad,
    (isMonogenicPoly_X_sub_C_pow_sub_C_iff_of_radical_n_dvd (by norm_num) hirr (by simp)).mpr
      hsf2, ?_⟩
  intro hsf98
  have hdvd : (7 : ℤ) * 7 ∣ (-10 : ℤ) ^ 2 - 2 := by norm_num
  exact (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 7)).not_isUnit (hsf98 7 hdvd)

end CorollaryNewcor

/-! ### Corollaries 1.5 and 1.6 -/

section CorollariesOneTwoAndThree

/-- **Corollary `\label{cor:1.2}` (repaired in clause (ii)).**
Let `F(x) = (x^m - b)^n - a ∈ ℤ[x]` be irreducible over `ℚ` with `m ≥ 1` and `n ≥ 2`, and assume
`rad(m)` divides `rad(a * n)`. Then `F(x)` is monogenic if and only if each prime `p` dividing
`D_F` satisfies:
- (i) when `p ∣ a`, `p^2 ∤ a`;
- (ii) when `p ∤ a` and `p ∣ n`, `p^2 ∤ (a^p - a)`;
- (iii) when `p ∤ a * b * m * n`, `p^2 ∤ ((-b)^n - a)`. -/
theorem isMonogenicPoly_binomial_comp_iff_of_radical_m_dvd {a b : ℤ} {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hirr : Irreducible (((X ^ m - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)))
    (hrad : UniqueFactorizationMonoid.radical (m : ℤ) ∣
      UniqueFactorizationMonoid.radical (a * (n : ℤ))) :
    IsMonogenicPoly ((X ^ m - C b) ^ n - C a) ↔
      ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (((X ^ m - C b) ^ n - C a : ℤ[X]).discr) →
        ((p : ℤ) ∣ a → ¬ (p : ℤ) ^ 2 ∣ a) ∧
        (¬ (p : ℤ) ∣ a → (p : ℤ) ∣ (n : ℤ) → ¬ (p : ℤ) ^ 2 ∣ (a ^ p - a)) ∧
        (¬ (p : ℤ) ∣ a * b * (m : ℤ) * (n : ℤ) → ¬ (p : ℤ) ^ 2 ∣ ((-b) ^ n - a)) := by
  have ha_ne : a ≠ 0 := a_ne_zero_of_irreducible_binomial_comp hm hn hirr
  have hm_ne : (m : ℤ) ≠ 0 := by positivity
  have han_ne : a * (n : ℤ) ≠ 0 := mul_ne_zero ha_ne (by positivity)
  have hprime_imp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m : ℤ) → (p : ℤ) ∣ a * (n : ℤ) :=
    (radical_dvd_iff_forall_prime_dvd hm_ne han_ne).mp hrad
  rw [isMonogenicPoly_binomial_comp_iff hm hn hirr]
  refine forall_congr' fun p => forall_congr' fun hp => forall_congr' fun hp_discr => ?_
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  constructor
  · intro h5
    refine ⟨h5.1, fun hpa hpn => ?_, h5.2.2.2.2⟩
    by_cases hpb : (p : ℤ) ∣ b
    · obtain ⟨j, s, hm_eq, hps⟩ := exists_prime_pow_mul_not_dvd hp (by omega : m ≠ 0)
      obtain ⟨k, s', hn_eq, hps'⟩ := exists_prime_pow_mul_not_dvd hp (by omega : n ≠ 0)
      have hpss' : ¬ p ∣ s * s' := fun hd => (hp.prime.dvd_or_dvd hd).elim hps hps'
      obtain ⟨Q, hQ, hcop⟩ := h5.2.1 hpa hpb j k s s' hm_eq hn_eq hpss'
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', pow_zero, one_mul] at hn_eq
        exact hps' (hn_eq ▸ Int.ofNat_dvd.mp hpn)
      have hjk1 : 1 ≤ j + k := by omega
      let _ : Fact p.Prime := ⟨hp⟩
      have hpk_dvd : (p : ℤ) ∣ a ^ (p ^ (j + k)) - a := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.pow_card_pow, sub_self]
      obtain ⟨qa, hqa⟩ := hpk_dvd
      obtain ⟨qb, hqb⟩ := hpb
      have hrem_eq : caseIiRemainder p j k s s' a b =
          C (p : ℤ) * (C qa - C (((p ^ k * s' : ℕ) : ℤ) * qb) *
            (X ^ (p ^ j * s) - C b) ^ (p ^ k * s' - 1)) := by
        rw [caseIiRemainder_def, hqa, hqb]
        simp only [map_mul, mul_sub]
        ring
      have hQ_eq : Q = C qa - C (((p ^ k * s' : ℕ) : ℤ) * qb) *
          (X ^ (p ^ j * s) - C b) ^ (p ^ k * s' - 1) :=
        mul_left_cancel₀ (C_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.ne_zero)) (hQ.trans hrem_eq)
      have hpn_nat : (p : ℤ) ∣ ((p ^ k * s' : ℕ) : ℤ) := by
        rw [← hn_eq]
        exact hpn
      have hpn_z : Int.castRingHom (ZMod p) ((p ^ k * s' : ℕ) : ℤ) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpn_nat
      have hQ_mod : Q.map (Int.castRingHom (ZMod p)) = C (Int.castRingHom (ZMod p) qa) := by
        rw [hQ_eq, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
          map_mul, hpn_z, zero_mul, C_0, zero_mul, sub_zero]
      have hqa_ndvd : ¬ (p : ℤ) ∣ qa := by
        intro hpqa
        have hqa_z : Int.castRingHom (ZMod p) qa = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd qa p).mpr hpqa
        have hQ_zero : Q.map (Int.castRingHom (ZMod p)) = 0 := by
          rw [hQ_mod, hqa_z, C_0]
        rw [hQ_zero, isCoprime_zero_right] at hcop
        have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hcop
        have hs_pos : 1 ≤ s := Nat.pos_of_ne_zero fun h0 => hps (by simp [h0])
        have hs'_pos : 1 ≤ s' := Nat.pos_of_ne_zero fun h0 => hps' (by simp [h0])
        have hdeg_ss' : ((X ^ (s * s') - C a : ℤ[X]).map (Int.castRingHom (ZMod p))).natDegree =
            s * s' := by
          rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C,
            natDegree_X_pow_sub_C]
        have hpos : 1 ≤ s * s' := Nat.mul_pos hs_pos hs'_pos
        omega
      have hnsq_jk : ¬ (p : ℤ) ^ 2 ∣ (a ^ (p ^ (j + k)) - a) := by
        rw [hqa, sq]
        exact fun hd => hqa_ndvd ((mul_dvd_mul_iff_left (Nat.cast_ne_zero.mpr hp.ne_zero)).mp hd)
      rwa [sq_dvd_pow_prime_pow_sub_self_iff hp hpa hjk1] at hnsq_jk
    · obtain ⟨k, s', hn_eq, hps'⟩ := exists_prime_pow_mul_not_dvd hp (by omega : n ≠ 0)
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', pow_zero, one_mul] at hn_eq
        exact hps' (hn_eq ▸ Int.ofNat_dvd.mp hpn)
      have hpab : ¬ (p : ℤ) ∣ a * b := fun h => (hp_int.dvd_or_dvd h).elim hpa hpb
      have hnsq_k := h5.2.2.1 hpab hpn k s' hn_eq hps'
      rwa [sq_dvd_pow_prime_pow_sub_self_iff hp hpa hk1] at hnsq_k
  · intro h3
    refine ⟨h3.1, fun hpa hpb j k s s' hm_eq hn_eq hpss' => ?_,
      fun hpab hpn k s' hn_eq hps' => ?_,
      fun hpabn hpm => ?_, h3.2.2⟩
    · have hp_not_const : ¬ (p : ℤ) ∣ (-b) ^ n - a := by
        intro hpc
        have hpb_pow : (p : ℤ) ∣ (-b) ^ n := dvd_pow (dvd_neg.mpr hpb) (by omega : n ≠ 0)
        exact hpa (by simpa using dvd_sub hpb_pow hpc)
      have hp_mn : (p : ℤ) ∣ ((m : ℤ) * (n : ℤ)) := by
        have hd := hp_discr
        rw [discr_binomial_comp a b hm (by omega : 1 ≤ n)] at hd
        rcases hp_int.dvd_or_dvd hd with h1 | h2
        · rcases hp_int.dvd_or_dvd h1 with h2' | h3'
          · rcases hp_int.dvd_or_dvd h2' with hsign | hmn_pow
            · exact False.elim (hp_int.not_isUnit (isUnit_of_dvd_unit hsign (isUnit_neg_one.pow _)))
            · exact hp_int.dvd_of_dvd_pow hmn_pow
          · exact False.elim (hpa (hp_int.dvd_of_dvd_pow h3'))
        · exact False.elim (hp_not_const (hp_int.dvd_of_dvd_pow h2))
      have hpn : (p : ℤ) ∣ (n : ℤ) := by
        rcases hp_int.dvd_or_dvd hp_mn with hpm | hpn
        · exact (hp_int.dvd_or_dvd (hprime_imp p hp hpm)).resolve_left hpa
        · exact hpn
      have hjk1 : 1 ≤ j + k := by
        by_contra hjk0
        have hj0 : j = 0 := by omega
        have hk0 : k = 0 := by omega
        rw [hj0, pow_zero, one_mul] at hm_eq
        rw [hk0, pow_zero, one_mul] at hn_eq
        apply hpss'
        rw [← hm_eq, ← hn_eq]
        exact Int.ofNat_dvd.mp (by simpa using hp_mn)
      have hnsq_jk : ¬ (p : ℤ) ^ 2 ∣ (a ^ (p ^ (j + k)) - a) := by
        rw [sq_dvd_pow_prime_pow_sub_self_iff hp hpa hjk1]
        exact h3.2.1 hpa hpn
      let _ : Fact p.Prime := ⟨hp⟩
      have hpk_dvd : (p : ℤ) ∣ a ^ (p ^ (j + k)) - a := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
        push_cast
        rw [ZMod.pow_card_pow, sub_self]
      obtain ⟨qa, hqa⟩ := hpk_dvd
      obtain ⟨qb, hqb⟩ := hpb
      have hpn_nat : (p : ℤ) ∣ ((p ^ k * s' : ℕ) : ℤ) := by
        rw [← hn_eq]
        exact hpn
      have hpn_z : Int.castRingHom (ZMod p) ((p ^ k * s' : ℕ) : ℤ) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hpn_nat
      let Q : ℤ[X] := C qa - C (((p ^ k * s' : ℕ) : ℤ) * qb) *
        (X ^ (p ^ j * s) - C b) ^ (p ^ k * s' - 1)
      refine ⟨Q, ?_, ?_⟩
      · dsimp [Q]
        rw [caseIiRemainder_def, hqa, hqb]
        push_cast
        simp only [map_mul, mul_sub]
        ring
      · have hQ_mod : Q.map (Int.castRingHom (ZMod p)) = C (Int.castRingHom (ZMod p) qa) := by
          dsimp [Q]
          have hpn_z' :
              Int.castRingHom (ZMod p) ((p : ℤ) ^ k * (s' : ℤ)) = 0 := by
            simpa using hpn_z
          rw [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C,
            map_mul, hpn_z', zero_mul, C_0, zero_mul, sub_zero]
          rfl
        have hqa_ndvd : ¬ (p : ℤ) ∣ qa := by
          intro hpqa
          apply hnsq_jk
          rw [hqa, sq]
          exact mul_dvd_mul_left (p : ℤ) hpqa
        have hqa_ne : Int.castRingHom (ZMod p) qa ≠ 0 := by
          change (qa : ZMod p) ≠ 0
          rwa [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
        rw [hQ_mod]
        refine ⟨0, C ((Int.castRingHom (ZMod p) qa)⁻¹), ?_⟩
        rw [zero_mul, zero_add, ← map_mul, inv_mul_cancel₀ hqa_ne, map_one]
    · have hpa : ¬ (p : ℤ) ∣ a := fun h => hpab (dvd_mul_of_dvd_left h b)
      have hk1 : 1 ≤ k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        rw [hk0', pow_zero, one_mul] at hn_eq
        exact hps' (hn_eq ▸ Int.ofNat_dvd.mp hpn)
      rw [sq_dvd_pow_prime_pow_sub_self_iff hp hpa hk1]
      exact h3.2.1 hpa hpn
    · exfalso
      rcases hp_int.dvd_or_dvd (hprime_imp p hp hpm) with hpa | hpn
      · exact hpabn (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa b) (n : ℤ))
      · exact hpabn (dvd_mul_of_dvd_right hpn (a * b))

/-- **Counterexample to unguarded Corollary `\ref{cor:1.2}`(ii).**
For `F(x) = (x^2 - 2)^2 - 10` (`m = 2`, `n = 2`, `a = 10`, `b = 2`), `F(x)` is Eisenstein at `2`
and monogenic and `rad(2) ∣ rad(10 * 2)`, yet `p = 3` divides `D_F` with `3 ∤ 10` and
`3^2 ∣ (10^3 - 10) = 990`. -/
theorem cor_1_2_clause_ii_counterexample :
    Irreducible (((X ^ 2 - C 2) ^ 2 - C 10 : ℤ[X]).map (algebraMap ℤ ℚ)) ∧
    UniqueFactorizationMonoid.radical (2 : ℤ) ∣
      UniqueFactorizationMonoid.radical ((10 : ℤ) * (2 : ℤ)) ∧
    IsMonogenicPoly ((X ^ 2 - C 2) ^ 2 - C 10) ∧
    (3 : ℤ) ∣ (((X ^ 2 - C 2) ^ 2 - C 10 : ℤ[X]).discr) ∧
    ¬ (3 : ℤ) ∣ (10 : ℤ) ∧
    (3 : ℤ) ^ 2 ∣ ((10 : ℤ) ^ 3 - 10) := by
  have hirr : Irreducible (((X ^ 2 - C 2) ^ 2 - C 10 : ℤ[X]).map (algebraMap ℤ ℚ)) := by
    have hm : ((X ^ 2 - C 2) ^ 2 - C 10 : ℤ[X]).Monic :=
      monic_binomial_comp (a := 10) (b := 2) (m := 2) (n := 2) (by norm_num) (by norm_num)
    have hdeg : 1 ≤ ((X ^ 2 - C 2) ^ 2 - C 10 : ℤ[X]).natDegree := by
      rw [natDegree_binomial_comp (a := 10) (b := 2) (m := 2) (n := 2) (by norm_num) (by norm_num)]
      norm_num
    refine irreducible_rat_of_eisenstein hm hdeg (by decide : Nat.Prime 2) (fun d hd => ?_) ?_
    · rw [natDegree_binomial_comp (a := 10) (b := 2) (m := 2) (n := 2)
        (by norm_num) (by norm_num)] at hd
      have hexp : ((X ^ 2 - C 2) ^ 2 - C 10 : ℤ[X]) =
          X ^ 4 - C 4 * X ^ 2 - C 6 := by
        simp only [map_ofNat]
        ring
      rw [hexp]
      interval_cases d <;>
        simp only [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_C, Nat.reduceEqDiff, ↓reduceIte] <;>
        norm_num
    · simp only [coeff_zero_eq_eval_zero, eval_pow, eval_sub, eval_X, eval_C]
      norm_num
  have hrad : UniqueFactorizationMonoid.radical (2 : ℤ) ∣
      UniqueFactorizationMonoid.radical ((10 : ℤ) * (2 : ℤ)) := by
    rw [radical_dvd_iff_forall_prime_dvd (by norm_num) (by norm_num)]
    intro p hp hp2
    exact dvd_mul_of_dvd_right hp2 10
  have hmono : IsMonogenicPoly ((X ^ 2 - C 2) ^ 2 - C 10) := by
    rw [isMonogenicPoly_binomial_comp_iff_of_radical_m_dvd (by norm_num) (by norm_num) hirr hrad]
    intro p hp hp_discr
    have hdiscr_val : (((X ^ 2 - C 2) ^ 2 - C 10 : ℤ[X]).discr) = -(2 ^ 11 * 3 * 5 ^ 2) := by
      rw [discr_binomial_comp 10 2 (by norm_num) (by norm_num)]
      norm_num
    rw [hdiscr_val, dvd_neg] at hp_discr
    have hp_mem : p = 2 ∨ p = 3 ∨ p = 5 := by
      have hd_nat : p ∣ 2 ^ 11 * 3 * 5 ^ 2 := Int.ofNat_dvd.mp hp_discr
      rcases hp.prime.dvd_or_dvd hd_nat with h1 | h5
      · rcases hp.prime.dvd_or_dvd h1 with h2 | h3
        · left
          exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.prime.dvd_of_dvd_pow h2)
        · right; left
          exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp h3
      · right; right
        exact (Nat.prime_dvd_prime_iff_eq hp (by decide)).mp (hp.prime.dvd_of_dvd_pow h5)
    rcases hp_mem with rfl | rfl | rfl
    · refine ⟨fun _ => by push_cast; norm_num, fun _ _ => by push_cast; norm_num,
        fun _ => by push_cast; norm_num⟩
    · refine ⟨fun _ => by push_cast; norm_num, fun _ h => by push_cast at h,
        fun _ => by push_cast; norm_num⟩
    · refine ⟨fun _ => by push_cast; norm_num, fun _ h => by push_cast at h,
        fun _ => by push_cast; norm_num⟩
  refine ⟨hirr, hrad, hmono, ?_, by norm_num, by norm_num⟩
  rw [discr_binomial_comp 10 2 (by norm_num) (by norm_num)]
  norm_num

/-- **Corollary `\label{cor:1.3}` (`m ≥ 2`, `n ≥ 2`).**
Let `f(x) = x^n - a` and `F(x) = (x^m - b)^n - a ∈ ℤ[x]` be irreducible over `ℚ` with `m ≥ 2`,
`n ≥ 2`, and `rad(m) ∣ rad(a * n)`. Then both `f(x)` and `F(x)` are monogenic if and only if:
- (i) `a` is square-free;
- (ii) `p^2 ∤ (a^p - a)` for all primes `p` dividing `n`;
- (iii) `p^2 ∤ ((-b)^n - a)` for all primes `p` dividing `(-b)^n - a` with `p ∤ a * b * n`. -/
theorem isMonogenicPoly_both_iff {a b : ℤ} {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hirr_f : Irreducible ((X ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)))
    (hirr_F : Irreducible (((X ^ m - C b) ^ n - C a : ℤ[X]).map (algebraMap ℤ ℚ)))
    (hrad : UniqueFactorizationMonoid.radical (m : ℤ) ∣
      UniqueFactorizationMonoid.radical (a * (n : ℤ))) :
    IsMonogenicPoly (X ^ n - C a) ∧ IsMonogenicPoly ((X ^ m - C b) ^ n - C a) ↔
      Squarefree a ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ (n : ℤ) → ¬ (p : ℤ) ^ 2 ∣ (a ^ p - a)) ∧
      (∀ p : ℕ, p.Prime → (p : ℤ) ∣ ((-b) ^ n - a) → ¬ (p : ℤ) ∣ a * b * (n : ℤ) →
        ¬ (p : ℤ) ^ 2 ∣ ((-b) ^ n - a)) := by
  have ha_ne : a ≠ 0 := a_ne_zero_of_irreducible_binomial_comp (by omega) hn hirr_F
  have hm_ne : (m : ℤ) ≠ 0 := by positivity
  have han_ne : a * (n : ℤ) ≠ 0 := mul_ne_zero ha_ne (by positivity)
  have hprime_imp : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (m : ℤ) → (p : ℤ) ∣ a * (n : ℤ) :=
    (radical_dvd_iff_forall_prime_dvd hm_ne han_ne).mp hrad
  rw [isMonogenicPoly_X_pow_sub_C_iff hn hirr_f,
    isMonogenicPoly_binomial_comp_iff_of_radical_m_dvd (by omega) hn hirr_F hrad]
  constructor
  · rintro ⟨⟨hsf, hwieferich⟩, hF⟩
    refine ⟨hsf, fun p hp hpn => hwieferich p hp (Int.ofNat_dvd.mp hpn),
      fun p hp hpc hpabn => ?_⟩
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpm : ¬ (p : ℤ) ∣ (m : ℤ) := fun hpm => hpabn (by
      rcases hp_int.dvd_or_dvd (hprime_imp p hp hpm) with hpa | hpn
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hpa b) (n : ℤ)
      · exact dvd_mul_of_dvd_right hpn (a * b))
    have hp_abmn : ¬ (p : ℤ) ∣ a * b * (m : ℤ) * (n : ℤ) := by
      intro h
      have heq : a * b * (m : ℤ) * (n : ℤ) = (a * b * (n : ℤ)) * (m : ℤ) := by ring
      rw [heq] at h
      exact (hp_int.dvd_or_dvd h).elim hpabn hpm
    have hp_discr : (p : ℤ) ∣ (((X ^ m - C b) ^ n - C a : ℤ[X]).discr) := by
      rw [discr_binomial_comp a b (by omega) (by omega : 1 ≤ n)]
      exact dvd_mul_of_dvd_right (dvd_pow hpc (by omega : m - 1 ≠ 0)) _
    exact (hF p hp hp_discr).2.2 hp_abmn
  · rintro ⟨hsf, hwieferich, hconst⟩
    refine ⟨⟨hsf, fun p hp hpn => hwieferich p hp (Int.ofNat_dvd.mpr hpn)⟩,
      fun p hp hp_discr => ?_⟩
    have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    refine ⟨fun _ => squarefree_int_iff_forall_prime_not_sq_dvd.mp hsf p hp,
      fun _ hpn => hwieferich p hp hpn,
      fun hpabmn => ?_⟩
    have hp_a : ¬ (p : ℤ) ∣ a := fun h => hpabmn (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h b) (m : ℤ)) (n : ℤ))
    have hp_mn : ¬ (p : ℤ) ∣ (m : ℤ) * (n : ℤ) := fun h => hpabmn (by
      rw [mul_assoc (a * b)]
      exact dvd_mul_of_dvd_right h (a * b))
    have hp_abn : ¬ (p : ℤ) ∣ a * b * (n : ℤ) := fun h => hpabmn (by
      have heq : a * b * (m : ℤ) * (n : ℤ) = (a * b * (n : ℤ)) * (m : ℤ) := by ring
      rw [heq]
      exact dvd_mul_of_dvd_left h (m : ℤ))
    have hd := hp_discr
    rw [discr_binomial_comp a b (by omega) (by omega : 1 ≤ n)] at hd
    rcases hp_int.dvd_or_dvd hd with h1 | h2
    · rcases hp_int.dvd_or_dvd h1 with h2' | h3'
      · rcases hp_int.dvd_or_dvd h2' with hsign | hmn_pow
        · exact False.elim (hp_int.not_isUnit (isUnit_of_dvd_unit hsign (isUnit_neg_one.pow _)))
        · exact False.elim (hp_mn (hp_int.dvd_of_dvd_pow hmn_pow))
      · exact False.elim (hp_a (hp_int.dvd_of_dvd_pow h3'))
    · exact hconst p hp (hp_int.dvd_of_dvd_pow h2) hp_abn

end CorollariesOneTwoAndThree

/-! ### Example 1.7: The Prime Family `F_p(x) = (x^p - 2p)^p - p` -/

section PrimeExample

/-- For every prime `p`, the polynomial `F_p(x) = (x^p - 2p)^p - p` is irreducible over `ℚ`. -/
theorem irreducible_prime_example_poly {p : ℕ} (hp : p.Prime) :
    Irreducible (((X ^ p - C (2 * (p : ℤ))) ^ p - C (p : ℤ) : ℤ[X]).map (algebraMap ℤ ℚ)) := by
  have hm : ((X ^ p - C (2 * (p : ℤ))) ^ p - C (p : ℤ) : ℤ[X]).Monic :=
    monic_binomial_comp hp.pos hp.pos
  have hdeg : 1 ≤ ((X ^ p - C (2 * (p : ℤ))) ^ p - C (p : ℤ) : ℤ[X]).natDegree := by
    rw [natDegree_binomial_comp hp.pos hp.pos]
    exact Nat.mul_pos hp.pos hp.pos
  refine irreducible_rat_of_eisenstein hm hdeg hp (fun d hd => ?_) ?_
  · rw [natDegree_binomial_comp hp.pos hp.pos] at hd
    let _ : Fact p.Prime := ⟨hp⟩
    let φ := Int.castRingHom (ZMod p)
    have hmap : (((X ^ p - C (2 * (p : ℤ))) ^ p - C (p : ℤ) : ℤ[X]).map φ) =
        (X : (ZMod p)[X]) ^ (p * p) := by
      simp [φ, pow_mul]
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hcoeff : ((((X ^ p - C (2 * (p : ℤ))) ^ p - C (p : ℤ) : ℤ[X]).map φ).coeff d) =
        (((X ^ p - C (2 * (p : ℤ))) ^ p - C (p : ℤ) : ℤ[X]).coeff d : ZMod p) :=
      coeff_map φ d
    rw [← hcoeff, hmap, coeff_X_pow]
    simp [hd.ne]
  · simp only [coeff_zero_eq_eval_zero, eval_pow, eval_sub, eval_X, eval_C,
      zero_pow hp.ne_zero, zero_sub]
    intro hsq
    have hneg : -(2 * (p : ℤ)) = -2 * (p : ℤ) := by ring
    rw [hneg] at hsq
    have hp2 : (p : ℤ) ^ 2 ∣ (-2 * (p : ℤ)) ^ p := by
      have hp_split : (p : ℤ) ^ p = (p : ℤ) ^ 2 * (p : ℤ) ^ (p - 2) := by
        have hp2_le : 2 ≤ p := hp.two_le
        rw [← pow_add]
        congr 1
        omega
      rw [mul_pow, hp_split]
      exact ⟨(-2 : ℤ) ^ p * (p : ℤ) ^ (p - 2), by ring⟩
    have hp_dvd_p : (p : ℤ) ^ 2 ∣ (p : ℤ) := by
      have hsub := dvd_sub hp2 hsq
      rwa [sub_sub_cancel] at hsub
    have hle := Int.le_of_dvd (Nat.cast_pos.mpr hp.pos) hp_dvd_p
    have hp2_gt : (p : ℤ) < (p : ℤ) ^ 2 := by
      have hp_gt1 : (1 : ℤ) < (p : ℤ) := by exact_mod_cast hp.one_lt
      nlinarith
    omega

/-- For every prime `p`, `|D_{F_p}| = p^(3p^2 - p) * ((-2p)^p - p)^(p - 1)`. -/
theorem natAbs_discr_prime_example_poly {p : ℕ} (hp : p.Prime) :
    (((X ^ p - C (2 * (p : ℤ))) ^ p - C (p : ℤ) : ℤ[X]).discr).natAbs =
      p ^ (3 * p ^ 2 - p) * (((-2 * (p : ℤ)) ^ p - (p : ℤ)) ^ (p - 1)).natAbs := by
  have hneg_eq : (-(2 * (p : ℤ))) ^ p - (p : ℤ) = (-2 * (p : ℤ)) ^ p - (p : ℤ) := by ring
  rw [discr_binomial_comp (p : ℤ) (2 * (p : ℤ)) hp.pos hp.pos, hneg_eq,
    Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow, Int.natAbs_neg,
    Int.natAbs_one, one_pow, one_mul, Int.natAbs_pow, Int.natAbs_pow, Int.natAbs_mul,
    Int.natAbs_natCast, mul_pow, ← pow_add, ← pow_add]
  congr 2
  have hp_le : p ≤ p ^ 2 := by nlinarith [hp.two_le]
  calc p * p + p * p + p * (p - 1) = p ^ 2 + (p ^ 2 + p * (p - 1)) := by ring
    _ = p ^ 2 + (p ^ 2 + (p * p - p * 1)) := by rw [Nat.mul_sub_left_distrib]
    _ = p ^ 2 + (p ^ 2 + (p ^ 2 - p)) := by rw [sq, mul_one]
    _ = 3 * p ^ 2 - p := by omega

/-- For every prime `p`, `F_p(x) = (x^p - 2p)^p - p` is monogenic if and only if `(-2p)^p - p` is
square-free (Example 1.7). -/
theorem isMonogenicPoly_prime_example_iff {p : ℕ} (hp : p.Prime) :
    IsMonogenicPoly ((X ^ p - C (2 * (p : ℤ))) ^ p - C (p : ℤ)) ↔
      Squarefree ((-2 * (p : ℤ)) ^ p - (p : ℤ)) := by
  have hp_pos : (0 : ℤ) < (p : ℤ) := Nat.cast_pos.mpr hp.pos
  have hrad : UniqueFactorizationMonoid.radical ((p : ℤ) * (p : ℤ)) ∣
      UniqueFactorizationMonoid.radical (p : ℤ) := by
    rw [radical_dvd_iff_forall_prime_dvd (by positivity) (by positivity)]
    intro q hq hqpp
    rw [← sq] at hqpp
    exact (Nat.prime_iff_prime_int.mp hq).dvd_of_dvd_pow hqpp
  rw [isMonogenicPoly_binomial_comp_iff_of_radical_mn_dvd hp.two_le hp.two_le
    (irreducible_prime_example_poly hp) hrad]
  have hsf_p : Squarefree (p : ℤ) := Int.squarefree_natAbs.mp hp.squarefree
  exact ⟨fun h => h.2, fun h => ⟨hsf_p, h⟩⟩

/-- For `p = 2`, `(x^2 - 4)^2 - 2` is monogenic (`(-4)^2 - 2 = 14` is square-free). -/
theorem isMonogenicPoly_prime_example_two :
    IsMonogenicPoly ((X ^ 2 - C 4) ^ 2 - C 2) := by
  have h := (isMonogenicPoly_prime_example_iff (by decide : Nat.Prime 2)).mpr ?_
  · simpa using h
  · rw [squarefree_int_iff_forall_prime_not_sq_dvd]
    intro q hq hqd
    have hle : q ^ 2 ≤ 14 := Nat.le_of_dvd (by norm_num) (Int.ofNat_dvd.mp (by simpa using hqd))
    have hq_le : q ≤ 3 := by nlinarith
    interval_cases q <;> first | exact absurd hq (by decide) | norm_num at hqd

/-- For `p = 3`, `(x^3 - 6)^3 - 3` is monogenic (`(-6)^3 - 3 = -219` is square-free). -/
theorem isMonogenicPoly_prime_example_three :
    IsMonogenicPoly ((X ^ 3 - C 6) ^ 3 - C 3) := by
  have h := (isMonogenicPoly_prime_example_iff (by decide : Nat.Prime 3)).mpr ?_
  · simpa using h
  · rw [squarefree_int_iff_forall_prime_not_sq_dvd]
    intro q hq hqd
    have hle : q ^ 2 ≤ 219 := Nat.le_of_dvd (by norm_num) (Int.ofNat_dvd.mp (by simpa using hqd))
    have hq_le : q ≤ 14 := by nlinarith
    interval_cases q <;> first | exact absurd hq (by decide) | norm_num at hqd

/-- For `p = 5`, `(x^5 - 10)^5 - 5` is monogenic (`(-10)^5 - 5 = -100005` is square-free). -/
theorem isMonogenicPoly_prime_example_five :
    IsMonogenicPoly ((X ^ 5 - C 10) ^ 5 - C 5) := by
  have h := (isMonogenicPoly_prime_example_iff (by decide : Nat.Prime 5)).mpr ?_
  · simpa using h
  · rw [squarefree_int_iff_forall_prime_not_sq_dvd]
    intro q hq hqd
    have hq_dvd : q ∣ 3 * 5 * 59 * 113 :=
      (Nat.dvd_trans (dvd_pow_self q two_ne_zero) (Int.ofNat_dvd.mp (by simpa using hqd)))
    rcases hq.prime.dvd_or_dvd hq_dvd with h1 | h113
    · rcases hq.prime.dvd_or_dvd h1 with h2 | h59
      · rcases hq.prime.dvd_or_dvd h2 with h3 | h5
        · have : q = 3 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h3
          subst this; norm_num at hqd
        · have : q = 5 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h5
          subst this; norm_num at hqd
      · have : q = 59 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h59
        subst this; norm_num at hqd
    · have : q = 113 := (Nat.prime_dvd_prime_iff_eq hq (by decide)).mp h113
      subst this; norm_num at hqd

/-- For `p = 11`, `(x^11 - 22)^11 - 11` is not monogenic (`9 ∣ (-22)^11 - 11`). -/
theorem not_isMonogenicPoly_prime_example_eleven :
    ¬ IsMonogenicPoly ((X ^ 11 - C 22) ^ 11 - C 11) := by
  intro hm
  have hsf := (isMonogenicPoly_prime_example_iff (by decide : Nat.Prime 11)).mp (by simpa using hm)
  exact (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).not_isUnit
    (hsf 3 (by norm_num))

/-- For `p = 29`, `(x^29 - 58)^29 - 29` is not monogenic (`9 ∣ (-58)^29 - 29`). -/
theorem not_isMonogenicPoly_prime_example_twenty_nine :
    ¬ IsMonogenicPoly ((X ^ 29 - C 58) ^ 29 - C 29) := by
  intro hm
  have hsf := (isMonogenicPoly_prime_example_iff (by decide : Nat.Prime 29)).mp (by simpa using hm)
  exact (Nat.prime_iff_prime_int.mp (by decide : Nat.Prime 3)).not_isUnit
    (hsf 3 (by norm_num))

end PrimeExample

end Papers.arxiv_2402_10131
