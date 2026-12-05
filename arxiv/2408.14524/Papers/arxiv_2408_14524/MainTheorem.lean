module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapas Chatterjee, Karishan Kumar, "On
   characterization of prime divisors of the index of a quadrinomial", arXiv:2408.14524,
   https://arxiv.org/abs/2408.14524. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_14524.Theorem12Case6
public import Papers.arxiv_2408_14524.Theorem12Cases1To5
import TauCeti.NumberTheory.NumberField.Index.Discriminant

/-!
# Main Characterization Theorem and Monogenicity Corollary for Quadrinomials

This module combines Cases (1)–(6) to establish the complete characterization of prime divisors
of the polynomial discriminant that do not divide the index $[\mathcal{O}_K : \mathbb{Z}[\theta]]$
for a monic quadrinomial $f(X) = X^n + a X^{n-1} + b X + c$ ($n > 4$, $n^2 = a k$,
$\gcd(a, k) = 1$), and deduces the necessary and sufficient criterion for monogenicity
$\mathcal{O}_K = \mathbb{Z}[\theta]$:

1. **Case (6) synthesis**: `prime_not_dvd_index_quadrinomial_case6`, unifying the three odd-prime
   subcases and two $p = 2$ subcases when $p \nmid abc$.
2. **Theorem 1.2**: `prime_not_dvd_index_quadrinomial_iff`, proving that for
   every prime $p \mid \mathrm{discr}(f)$, $p \nmid [\mathcal{O}_K : \mathbb{Z}[\theta]]$ if and
   only if `thm12Condition` holds.
3. **Corollary 1.3**: `adjoin_eq_top_quadrinomial_iff` and
   `adjoin_eq_top_quadrinomial_iff'`, proving that $\mathcal{O}_K = \mathbb{Z}[\theta]$ if and
   only if every prime dividing $\mathrm{discr}(f)$ satisfies `thm12Condition`.

## Main declarations

* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_case6`: combined Case (6)
  equivalence when $p \nmid abc$.
* `Papers.arxiv_2408_14524.prime_not_dvd_index_quadrinomial_iff`: Theorem 1.2.
* `Papers.arxiv_2408_14524.adjoin_eq_top_quadrinomial_iff`,
  `Papers.arxiv_2408_14524.adjoin_eq_top_quadrinomial_iff'`: Corollary 1.3.

## Source correspondence

* Theorem 1.2 (`\label{th1}`, lines 160–206; proof lines 308–463):
  `prime_not_dvd_index_quadrinomial_case6`, `prime_not_dvd_index_quadrinomial_iff`.
* Corollary 1.3 (`\label{C1}`, lines 209–212; proof lines 466–468):
  `adjoin_eq_top_quadrinomial_iff`, `adjoin_eq_top_quadrinomial_iff'`.

## Formalization Notes

* Incorporates the repaired Case (3) condition (omitting extraneous $p^2 \nmid (ab - c)$) and
  repaired Case (6)(I)(i)–(iii) conditions (exponent $p^{r_0}$ in $v_0$, multiplicity-$1$ factor
  in Case (6)(I)(i), and algebraic-closure root quantification in Cases (6)(I)(ii)–(iii)) from
  `Theorem12Conditions`.
* Corollary 1.3 (`\label{C1}`, line 210) refers to "conditions (1) to (8) of the Theorem (1.2)",
  meaning the six conditions (1)–(6) of Theorem 1.2.
-/

public section

open scoped NumberField
open Polynomial TauCeti.NumberField

namespace Papers.arxiv_2408_14524

/-- **Theorem 1.2, Case (6):** when `p ∤ abc` (`4 < n`), `p ∤ [𝓞 K : ℤ[θ]]` if and only if
`thm12Case6 n a b c p ((dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p)))`. -/
theorem prime_not_dvd_index_quadrinomial_case6 {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) {p : ℕ} [Fact p.Prime]
    (hpabc : ¬ (p : ℤ) ∣ (a * b * c)) :
    ¬ p ∣ θ.index ↔
      thm12Case6 n a b c p
        ((dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p))) := by
  have hp : p.Prime := Fact.out
  rw [thm12Case6_def]
  rcases hp.eq_two_or_odd' with rfl | hp_odd
  · simp only [Nat.not_odd_iff_even.mpr (by decide : Even 2), false_and, false_or, true_and]
    rcases Nat.even_or_odd n with hn_even | hn_odd
    · simp only [hn_even, Nat.not_odd_iff_even.mpr hn_even, true_and, false_and, or_false]
      exact prime_not_dvd_index_quadrinomial_case6_even_sub1 θ hn hmin hpabc hn_even
    · simp only [hn_odd, Nat.not_even_iff_odd.mpr hn_odd, true_and, false_and, false_or]
      exact prime_not_dvd_index_quadrinomial_case6_even_sub2 θ hn hmin hpabc hn_odd
  · have hp_ne2 : p ≠ 2 := by
      rcases hp_odd with ⟨m, rfl⟩
      omega
    simp only [hp_odd, hp_ne2, true_and, false_and, or_false]
    have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    by_cases hpn1 : (p : ℤ) ∣ ((n : ℤ) - 1)
    · have hpn : ¬ (p : ℤ) ∣ (n : ℤ) := by
        intro hpn
        have hdvd1 : (p : ℤ) ∣ 1 := by
          have hsub := dvd_sub hpn hpn1
          simpa using hsub
        exact hp_int.not_dvd_one hdvd1
      have hpnn1 : (p : ℤ) ∣ ((n : ℤ) * ((n : ℤ) - 1)) := dvd_mul_of_dvd_right hpn1 _
      simp only [hpn1, hpn, hpnn1, not_true_eq_false, true_and, false_and, or_false]
      exact prime_not_dvd_index_quadrinomial_case6_odd_sub1 θ hn hmin hp_odd hpabc hpn1
    · by_cases hpn : (p : ℤ) ∣ (n : ℤ)
      · have hpnn1 : (p : ℤ) ∣ ((n : ℤ) * ((n : ℤ) - 1)) := dvd_mul_of_dvd_left hpn _
        simp only [hpn1, hpn, hpnn1, not_true_eq_false, true_and, false_and, false_or, or_false]
        exact prime_not_dvd_index_quadrinomial_case6_odd_sub2 θ hn hmin hpabc hpn
      · have hpnn1 : ¬ (p : ℤ) ∣ ((n : ℤ) * ((n : ℤ) - 1)) := by
          rw [hp_int.dvd_mul]
          push Not
          exact ⟨hpn, hpn1⟩
        simp only [hpn1, hpn, hpnn1, not_false_eq_true, true_and, false_and, false_or]
        exact prime_not_dvd_index_quadrinomial_case6_odd_sub3 θ hn hmin hpabc hpnn1

/-- **Theorem 1.2.** Let `θ` be an integral primitive element of a number field
`K` with minimal polynomial `quadrinomial n a b c` (`4 < n`, `n^2 = a * k`, `gcd(a, k) = 1`).
A prime divisor `p` of `discr (quadrinomial n a b c)` does not divide `[𝓞 K : ℤ[θ]]` if and
only if `thm12Condition n a b c p ((dedekindCofactor (minpoly ℤ θ.1) p).map φp)`. -/
theorem prime_not_dvd_index_quadrinomial_iff {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n k : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) (hsq : (n : ℤ) ^ 2 = a * (k : ℤ))
    (hcop : Int.gcd a k = 1) {p : ℕ} [Fact p.Prime]
    (hpD : (p : ℤ) ∣ (quadrinomial n a b c).discr) :
    ¬ p ∣ θ.index ↔
      thm12Condition n a b c p
        ((dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p))) := by
  have hp : p.Prime := Fact.out
  have hp_int : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
  rw [thm12Condition_def]
  by_cases hpa : (p : ℤ) ∣ a
  · have hpab : (p : ℤ) ∣ (a * b) := dvd_mul_of_dvd_left hpa b
    have hpac : (p : ℤ) ∣ (a * c) := dvd_mul_of_dvd_left hpa c
    have hpabc : (p : ℤ) ∣ (a * b * c) := dvd_mul_of_dvd_left hpab c
    by_cases hpb : (p : ℤ) ∣ b
    · by_cases hpc : (p : ℤ) ∣ c
      · simp only [hpa, hpb, hpc, hpab, hpac, hpabc, not_true_eq_false, true_and, false_and,
          or_false]
        exact prime_not_dvd_index_quadrinomial_case1 θ hn hmin hpa hpb hpc
      · simp only [hpa, hpb, hpc, hpab, hpac, hpabc, not_true_eq_false, not_false_eq_true,
          true_and, false_and, false_or, or_false]
        exact prime_not_dvd_index_quadrinomial_case2 θ hn hmin hsq hcop hpa hpb hpc
    · exfalso
      exact not_dvd_discr_quadrinomial_of_dvd_of_not_dvd (by omega) hp hsq hpa hpb hpD
  · by_cases hpb : (p : ℤ) ∣ b
    · by_cases hpc : (p : ℤ) ∣ c
      · have hpab : (p : ℤ) ∣ (a * b) := dvd_mul_of_dvd_right hpb a
        have hpac : (p : ℤ) ∣ (a * c) := dvd_mul_of_dvd_right hpc a
        have hpabc : (p : ℤ) ∣ (a * b * c) := dvd_mul_of_dvd_right hpc (a * b)
        simp only [hpa, hpb, hpc, hpab, hpac, hpabc, not_false_eq_true, not_true_eq_false,
          true_and, false_and, false_or, or_false]
        exact prime_not_dvd_index_quadrinomial_case3 θ hn hmin hpa hpb hpc
      · have hpab : (p : ℤ) ∣ (a * b) := dvd_mul_of_dvd_right hpb a
        have hpac : ¬ (p : ℤ) ∣ (a * c) := by
          rw [hp_int.dvd_mul]
          push Not
          exact ⟨hpa, hpc⟩
        have hpabc : (p : ℤ) ∣ (a * b * c) := dvd_mul_of_dvd_left hpab c
        simp only [hpa, hpb, hpc, hpab, hpac, hpabc, not_false_eq_true, not_true_eq_false,
          true_and, false_and, false_or, or_false]
        exact prime_not_dvd_index_quadrinomial_case5 θ hn hmin hpac hpb
    · by_cases hpc : (p : ℤ) ∣ c
      · have hpab : ¬ (p : ℤ) ∣ (a * b) := by
          rw [hp_int.dvd_mul]
          push Not
          exact ⟨hpa, hpb⟩
        have hpac : (p : ℤ) ∣ (a * c) := dvd_mul_of_dvd_right hpc a
        have hpabc : (p : ℤ) ∣ (a * b * c) := dvd_mul_of_dvd_right hpc (a * b)
        simp only [hpa, hpb, hpc, hpab, hpac, hpabc, not_false_eq_true, not_true_eq_false,
          true_and, false_and, false_or, or_false]
        exact prime_not_dvd_index_quadrinomial_case4 θ hn hmin hpab hpc
      · have hpab : ¬ (p : ℤ) ∣ (a * b) := by
          rw [hp_int.dvd_mul]
          push Not
          exact ⟨hpa, hpb⟩
        have hpac : ¬ (p : ℤ) ∣ (a * c) := by
          rw [hp_int.dvd_mul]
          push Not
          exact ⟨hpa, hpc⟩
        have hpabc : ¬ (p : ℤ) ∣ (a * b * c) := by
          rw [hp_int.dvd_mul]
          push Not
          exact ⟨hpab, hpc⟩
        simp only [hpa, hpb, hpc, hpab, hpac, hpabc, not_false_eq_true, true_and, false_and,
          false_or]
        exact prime_not_dvd_index_quadrinomial_case6 θ hn hmin hpabc

/-- **Corollary 1.3.** Under the hypotheses of Theorem 1.2 (`4 < n`,
`n^2 = a * k`, `gcd(a, k) = 1`, `minpoly ℤ θ.1 = quadrinomial n a b c`), the order `ℤ[θ]` equals
the full ring of algebraic integers `𝓞 K` if and only if every prime `p` dividing
`discr (quadrinomial n a b c)` satisfies `thm12Condition`. -/
theorem adjoin_eq_top_quadrinomial_iff {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n k : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) (hsq : (n : ℤ) ^ 2 = a * (k : ℤ))
    (hcop : Int.gcd a k = 1) :
    θ.adjoin = ⊤ ↔
      ∀ (p : ℕ) [Fact p.Prime], (p : ℤ) ∣ (quadrinomial n a b c).discr →
        thm12Condition n a b c p
          ((dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p))) := by
  rw [← θ.index_eq_one_iff]
  constructor
  · intro h1 p _ hpD
    refine (prime_not_dvd_index_quadrinomial_iff θ hn hmin hsq hcop hpD).mp ?_
    rw [h1]
    exact (Fact.out : p.Prime).not_dvd_one
  · intro hall
    by_contra hne1
    obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne1
    let _ : Fact p.Prime := ⟨hp⟩
    have hpD : (p : ℤ) ∣ (quadrinomial n a b c).discr := by
      rw [← hmin, θ.discr_minpoly_eq_index_sq_mul_discr, sq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr hpdvd) _) _
    exact (prime_not_dvd_index_quadrinomial_iff θ hn hmin hsq hcop hpD).mpr
      (hall p hpD) hpdvd

/-- Explicit-prime variant of **Corollary 1.3**: `θ.adjoin = ⊤` if and only if
every prime `p` dividing `discr (quadrinomial n a b c)` satisfies `thm12Condition`. -/
theorem adjoin_eq_top_quadrinomial_iff' {K : Type*} [Field K] [NumberField K]
    (θ : IntegralPrimitiveElement K) {n k : ℕ} (hn : 4 < n) {a b c : ℤ}
    (hmin : minpoly ℤ θ.1 = quadrinomial n a b c) (hsq : (n : ℤ) ^ 2 = a * (k : ℤ))
    (hcop : Int.gcd a k = 1) :
    θ.adjoin = ⊤ ↔
      ∀ (p : ℕ) (hp : p.Prime), (p : ℤ) ∣ (quadrinomial n a b c).discr →
        let _ : Fact p.Prime := ⟨hp⟩
        thm12Condition n a b c p
          ((dedekindCofactor (minpoly ℤ θ.1) p).map (Int.castRingHom (ZMod p))) := by
  rw [adjoin_eq_top_quadrinomial_iff θ hn hmin hsq hcop]
  exact ⟨fun h p hp hpD ↦ @h p ⟨hp⟩ hpD, fun h p _ hpD ↦ h p Fact.out hpD⟩

end Papers.arxiv_2408_14524
