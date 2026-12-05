module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Cera Da Conceição, "Multinomial
   Catalan Numbers and Lucas Analogues", arXiv:2410.04857 (v1), https://arxiv.org/abs/2410.04857
   (J. Integer Sequences 26 (2023) Article 23.9.7). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2410_04857.TableCIntegrality

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Low-Order Multi-Catalan Classification (`l ∈ {2, 3, 4}`)

This module formalizes cases (1)–(3) of Theorem 27 (`\label{TheTHM}`, `main.tex` lines 978–1017)
of Joaquim Cera Da Conceição, *"Multinomial Catalan Numbers and Lucas Analogues"*
(`arXiv:2410.04857v1`), under standard Lean axioms. For $l \in \{2, 3, 4\}$, every
$\Delta$-regular Lucas sequence $U(P, Q)$ with $C_{U,l}$ multi-Catalan is classified via
valuations at prime ranks $\rho_U(p) \le l$ ($p \in \{2, 3\}$), incorporating the additional
$l = 4$ families $U(\pm 2, 3)$ and $U(\pm 2, 5)$ omitted in the paper.

## Main declarations

- `Papers.arxiv_2410_04857.isMultiCatalan_two_iff`: classification of $2$-multi-Catalan
  $\Delta$-regular Lucas sequences (`IsTableCMultiCatalan 2 P Q`).
- `Papers.arxiv_2410_04857.isMultiCatalan_three_iff`: classification of $3$-multi-Catalan
  $\Delta$-regular Lucas sequences (`IsTableCMultiCatalan 3 P Q`).
- `Papers.arxiv_2410_04857.isMultiCatalan_four_iff`: sharp classification of $4$-multi-Catalan
  $\Delta$-regular Lucas sequences (`IsTableCMultiCatalan 4 P Q ∨ P.natAbs = 2 ∧ (Q = 3 ∨ Q = 5)`).

## Source correspondence

- `\label{TheTHM}` case (3) ($l = 2$, `main.tex` lines 1012–1017): `isMultiCatalan_two_iff`.
- `\label{TheTHM}` case (2) ($l = 3$, `main.tex` lines 997–1010): `isMultiCatalan_three_iff`.
- `\label{TheTHM}` case (1) ($l = 4$, `main.tex` lines 979–995): `isMultiCatalan_four_iff`.

## Formalization Notes

- In `arXiv:2410.04857v1` (`main.tex` lines 991–995 and Table 3 `\label{TableC}`, line 1150), case
  (1) ($l = 4$) deduces $P^2 - 2 Q \in \{\pm 1, \pm 3\}$ from $3$-adic valuation constraints on
  $U_4 = P(P^2 - 2 Q)$ after restricting to $P \in \{\pm 1, \pm 2\}$. When $P = \pm 2$ and $Q$ is
  odd, $2 \mid P^2 - 2 Q$ permits $P^2 - 2 Q \in \{\pm 2, \pm 6\}$, yielding the valid
  $\Delta$-regular multi-Catalan pairs $U(\pm 2, 3)$ and $U(\pm 2, 5)$ (`isMultiCatalan_four_iff`).
-/

public section

namespace Papers.arxiv_2410_04857

private lemma coprime_natAbs_of_not_dvd {p : ℕ} {Q : ℤ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) :
    Nat.Coprime p Q.natAbs :=
  hp.coprime_iff_not_dvd.mpr fun h ↦ hpQ (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))

private lemma not_dvd_both_of_isCoprime {P Q : ℤ} (hcop : IsCoprime P Q) {p : ℕ} (hp : p.Prime)
    (hP : (p : ℤ) ∣ P) (hQ : (p : ℤ) ∣ Q) : False :=
  hp.not_dvd_one (Int.natCast_dvd_natCast.mp (hcop.isUnit_of_dvd' hP hQ).dvd)

private lemma two_le_lucasRank_of_not_dvd {P Q : ℤ} {p : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) : 2 ≤ lucasRank P Q p := by
  have hcop := coprime_natAbs_of_not_dvd hp hpQ
  have hpos := lucasRank_pos P hp.one_lt.le hcop
  by_contra! hlt
  have hd := dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop
  rw [show lucasRank P Q p = 1 by omega, lucasSeqInt_one] at hd
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)

private lemma sum_Icc_two (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 2, f i = f 1 + f 2 := by
  rw [show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide]; simp

private lemma sum_Icc_three (f : ℕ → ℕ) : ∑ i ∈ Finset.Icc 1 3, f i = f 1 + f 2 + f 3 := by
  rw [show Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) by decide]; simp [add_assoc]

private lemma sum_Icc_four (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 4, f i = f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]; simp [add_assoc]

private lemma pv_nat_eq {p k e : ℕ} (h : p.Prime ∧ k ≠ 0 ∧ p ^ e ∣ k ∧ ¬ p ^ (e + 1) ∣ k) :
    padicValNat p k = e := by
  obtain ⟨hp, hk, hd, hnd⟩ := h; have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def]
  have h1 : e ≤ multiplicity p k := (multiplicity_dvd_iff_le hk).mp hd
  have h2 : ¬ e + 1 ≤ multiplicity p k := fun hge ↦ hnd ((multiplicity_dvd_iff_le hk).mpr hge)
  omega

private lemma pv_small :
    (padicValNat 2 1 = 0 ∧ padicValNat 2 2 = 1 ∧ padicValNat 2 3 = 0 ∧
      padicValNat 2 4 = 2 ∧ padicValNat 2 5 = 0 ∧ padicValNat 2 6 = 1) ∧
    (padicValNat 3 1 = 0 ∧ padicValNat 3 2 = 0 ∧ padicValNat 3 3 = 1 ∧
      padicValNat 3 4 = 0 ∧ padicValNat 3 5 = 0 ∧ padicValNat 3 6 = 1) :=
  ⟨⟨pv_nat_eq (by decide), pv_nat_eq (by decide), pv_nat_eq (by decide), pv_nat_eq (by decide),
    pv_nat_eq (by decide), pv_nat_eq (by decide)⟩,
   ⟨pv_nat_eq (by decide), pv_nat_eq (by decide), pv_nat_eq (by decide), pv_nat_eq (by decide),
    pv_nat_eq (by decide), pv_nat_eq (by decide)⟩⟩

private lemma padicValInt_eq_of_pow_dvd {p a : ℕ} {x : ℤ} (hp : p.Prime) (hx : x ≠ 0)
    (hd : (p : ℤ) ^ a ∣ x) (hnd : ¬ (p : ℤ) ^ (a + 1) ∣ x) : padicValInt p x = a := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : a ≤ padicValInt p x := ((padicValInt_dvd_iff a x).mp hd).resolve_left hx
  have h2 : ¬ a + 1 ≤ padicValInt p x := fun h ↦
    hnd ((padicValInt_dvd_iff (a + 1) x).mpr (Or.inr h))
  omega

private lemma padicValInt_eq_one_of_dvd_not_sq {p : ℕ} {x : ℤ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ x) (hnsq : ¬ (p : ℤ) ^ 2 ∣ x) : padicValInt p x = 1 :=
  padicValInt_eq_of_pow_dvd hp (fun h0 ↦ hnsq (h0 ▸ dvd_zero _)) (by simpa using hdvd) hnsq

private lemma natAbs_eq_two_pow_mul_three_pow {x : ℤ} (hx : x ≠ 0)
    (hpr : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → p = 2 ∨ p = 3) :
    x.natAbs = 2 ^ padicValInt 2 x * 3 ^ padicValInt 3 x := by
  set m := x.natAbs
  have hm0 : m ≠ 0 := Int.natAbs_ne_zero.mpr hx
  set a := multiplicity 2 m; set m1 := m.divMaxPow 2
  have hm_eq : 2 ^ a * m1 = m := Nat.pow_multiplicity_mul_divMaxPow 2 m
  have hm1_ne : m1 ≠ 0 := fun h ↦ hm0 (by rw [← hm_eq, h, mul_zero])
  have hm1_odd : ¬ 2 ∣ m1 := Nat.not_dvd_divMaxPow (by decide) hm0
  set b := multiplicity 3 m1; set u := m1.divMaxPow 3
  have hm1_eq : 3 ^ b * u = m1 := Nat.pow_multiplicity_mul_divMaxPow 3 m1
  have hu_nd3 : ¬ 3 ∣ u := Nat.not_dvd_divMaxPow (by decide) hm1_ne
  have hu1 : u = 1 := by
    by_contra hne1
    have hpr_u : u.minFac.Prime := Nat.minFac_prime hne1
    have hd_u : u.minFac ∣ u := Nat.minFac_dvd u
    have hd_m1 : u.minFac ∣ m1 := dvd_trans hd_u ⟨3 ^ b, by rw [← hm1_eq, mul_comm]⟩
    have hd_m : u.minFac ∣ m := dvd_trans hd_m1 ⟨2 ^ a, by rw [← hm_eq, mul_comm]⟩
    have hd_x : (u.minFac : ℤ) ∣ x := Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr hd_m)
    rcases hpr u.minFac hpr_u hd_x with h2 | h3
    · exact hm1_odd (h2 ▸ hd_m1)
    · exact hu_nd3 (h3 ▸ hd_u)
  have hm_ab : m = 2 ^ a * 3 ^ b := by rw [← hm_eq, ← hm1_eq, hu1, mul_one]
  have hva : padicValInt 2 x = a :=
    padicValInt_eq_of_pow_dvd Nat.prime_two hx
      (Int.dvd_natAbs.mp ⟨(3 ^ b : ℕ), by exact_mod_cast hm_ab⟩) fun h ↦ by
        have hd : 2 ^ (a + 1) ∣ 2 ^ a * 3 ^ b :=
          hm_ab ▸ Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
        rw [pow_succ, mul_dvd_mul_iff_left (pos_iff_ne_zero.mp (by positivity))] at hd
        exact absurd (Nat.prime_two.dvd_of_dvd_pow hd) (by decide)
  have hvb : padicValInt 3 x = b :=
    padicValInt_eq_of_pow_dvd Nat.prime_three hx
      (Int.dvd_natAbs.mp ⟨(2 ^ a : ℕ), by exact_mod_cast hm_ab.trans (mul_comm _ _)⟩) fun h ↦ by
        have hd : 3 ^ (b + 1) ∣ 3 ^ b * 2 ^ a := by
          rw [mul_comm]; exact hm_ab ▸ Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
        rw [pow_succ, mul_dvd_mul_iff_left (pos_iff_ne_zero.mp (by positivity))] at hd
        exact absurd (Nat.prime_three.dvd_of_dvd_pow hd) (by decide)
  rw [hva, hvb, hm_ab]

private lemma isMultiCatalan_two_aux {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q)
    (hP : 0 < P) (hmc : IsMultiCatalan P Q 2) :
    (P = 1 ∧ Q ≠ 1) ∨ (P = 2 ∧ ¬ (2 : ℤ) ∣ Q ∧ Q ≠ 1) := by
  have hnd := hU.1.1; have hcop := hU.1.2
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have h4_bound : ∀ Q' : ℤ, LucasSequence.IsDeltaRegular P Q' → IsMultiCatalan P Q' 2 →
      ¬ (2 : ℤ) ∣ Q' → ¬ (4 : ℤ) ∣ P := by
    intro Q' hU' hmc' h2Q' h4
    have h2P : (2 : ℤ) ∣ P := dvd_trans (by decide : (2 : ℤ) ∣ 4) h4
    have hrank2 : lucasRank P Q' 2 = 2 := lucasRank_eq_two_of_dvd_P hp2 h2P h2Q'
    obtain ⟨j, hj2, hval⟩ := exists_ge_two_val_le_of_rank_eq hU'.1.1 hmc' hp2 h2Q' hrank2
    have h1 := pv_binom_lam1_pos hU'.1.1 hp2 h2Q' (j := j) (i := 1) (by omega) le_rfl
      (by rw [hrank2]; decide)
    have h2 := pv_binom_lam1_pos hU'.1.1 hp2 h2Q' (j := j) (i := 2) (by omega) (by decide)
      (by rw [hrank2]; decide)
    dsimp only at h1 h2; rw [hrank2] at h1 h2; rw [sum_Icc_two] at hval
    rw [lucasDyadicDelta_of_dvd_P Q' 2 h2P, lucasSeqInt_two] at hval h1 h2
    obtain ⟨⟨p21, p22, _⟩, _⟩ := pv_small
    simp only [p21, p22, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hval h1 h2
    have : Fact (Nat.Prime 2) := ⟨hp2⟩
    have hv2 : 2 ≤ padicValInt 2 P :=
      ((padicValInt_dvd_iff 2 P).mp (by simpa using h4)).resolve_left hU'.1.1.1
    omega
  by_cases h2Q : (2 : ℤ) ∣ Q
  · have h2P : ¬ (2 : ℤ) ∣ P := fun h ↦ not_dvd_both_of_isCoprime hcop hp2 h h2Q
    have hP1 : P = 1 := by
      by_contra hne1
      have hmin_pr : P.natAbs.minFac.Prime := Nat.minFac_prime (by omega)
      have hd_P : (P.natAbs.minFac : ℤ) ∣ P :=
        Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr (Nat.minFac_dvd _))
      have hne2 : P.natAbs.minFac ≠ 2 := fun h2 ↦ by
        rw [h2] at hd_P; exact h2P (by simpa using hd_P)
      have hpQ : ¬ (P.natAbs.minFac : ℤ) ∣ Q := fun hQ ↦
        not_dvd_both_of_isCoprime hcop hmin_pr hd_P hQ
      have := hmin_pr.two_le
      exact not_isMultiCatalan_of_rank_le_min hnd hmin_pr hne2 hpQ
        (by rw [lucasRank_eq_two_of_dvd_P hmin_pr hd_P hpQ])
        (by rw [lucasRank_eq_two_of_dvd_P hmin_pr hd_P hpQ]; omega) hmc
    subst hP1
    exact Or.inl ⟨rfl, fun h1 ↦ by subst h1; omega⟩
  · have hQ1 : Q ≠ 1 := by
      intro h1; subst h1
      have hd := hU.2
      by_cases hP1 : P = 1
      · subst hP1; exact LucasSequence.not_isNonDegenerate_one_one hnd
      · by_cases hP2 : P = 2
        · subst hP2; simp at hd
        · have hP_pow2 : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P → p = 2 := fun p hp hdP ↦ by
            by_contra hp2'
            have hp1 : ¬ (p : ℤ) ∣ 1 := fun h ↦ hp.not_dvd_one (Int.natCast_dvd_natCast.mp h)
            have := hp.two_le
            exact not_isMultiCatalan_of_rank_le_min hnd hp hp2' hp1
              (by rw [lucasRank_eq_two_of_dvd_P hp hdP hp1])
              (by rw [lucasRank_eq_two_of_dvd_P hp hdP hp1]; omega) hmc
          have hP_ab :=
            natAbs_eq_two_pow_mul_three_pow hnd.1 fun p hp hd' ↦ Or.inl (hP_pow2 p hp hd')
          have hb0 : padicValInt 3 P = 0 :=
            padicValInt.eq_zero_of_not_dvd fun h ↦ absurd (hP_pow2 3 hp3 h) (by decide)
          have ha2 : ¬ 2 ≤ padicValInt 2 P := fun ha2 ↦ by
            have : Fact (Nat.Prime 2) := ⟨hp2⟩
            exact h4_bound 1 hU hmc (by decide) ((padicValInt_dvd_iff 2 P).mpr (Or.inr ha2))
          rw [hb0, pow_zero, mul_one] at hP_ab
          rcases (by omega : padicValInt 2 P = 0 ∨ padicValInt 2 P = 1) with h | h <;>
            rw [h] at hP_ab <;> omega
    have hP_primes : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P → p = 2 := fun p hp hdP ↦ by
      by_contra hp2'
      have hpQ : ¬ (p : ℤ) ∣ Q := fun hQ ↦ not_dvd_both_of_isCoprime hcop hp hdP hQ
      have := hp.two_le
      exact not_isMultiCatalan_of_rank_le_min hnd hp hp2' hpQ
        (by rw [lucasRank_eq_two_of_dvd_P hp hdP hpQ])
        (by rw [lucasRank_eq_two_of_dvd_P hp hdP hpQ]; omega) hmc
    have hP_ab := natAbs_eq_two_pow_mul_three_pow hnd.1 fun p hp hd ↦ Or.inl (hP_primes p hp hd)
    have hb0 : padicValInt 3 P = 0 :=
      padicValInt.eq_zero_of_not_dvd fun h ↦ absurd (hP_primes 3 hp3 h) (by decide)
    have ha_le1 : padicValInt 2 P ≤ 1 := by
      by_contra! ha2
      have : Fact (Nat.Prime 2) := ⟨hp2⟩
      exact h4_bound Q hU hmc h2Q ((padicValInt_dvd_iff 2 P).mpr (Or.inr ha2))
    rw [hb0, pow_zero, mul_one] at hP_ab
    rcases (by omega : padicValInt 2 P = 0 ∨ padicValInt 2 P = 1) with h | h <;>
      rw [h] at hP_ab
    · exact Or.inl ⟨by omega, hQ1⟩
    · exact Or.inr ⟨by omega, h2Q, hQ1⟩

/-- Classification of $2$-multi-Catalan $\Delta$-regular Lucas sequences. -/
theorem isMultiCatalan_two_iff {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q) :
    IsMultiCatalan P Q 2 ↔ IsTableCMultiCatalan 2 P Q := by
  refine ⟨fun hmc ↦ ?_, fun hC ↦ isMultiCatalan_of_isTableCMultiCatalan hU (by decide) hC⟩
  rw [isTableCMultiCatalan_iff, isTableCMultiCatalanPos_two]
  rcases lt_trichotomy P 0 with hneg | rfl | hgt
  · have hU' := LucasSequence.isDeltaRegular_neg_left.mpr hU
    rcases isMultiCatalan_two_aux hU' (by omega) ((isMultiCatalan_neg_left hU.1.1 2).mpr hmc) with
        ⟨hP, hQ⟩ | ⟨hP, h2Q, hQ⟩ <;> [left; right] <;> refine ⟨by omega, ?_⟩
    · exact hQ
    · exact ⟨h2Q, hQ⟩
  · exact absurd rfl hU.1.1.1
  · rcases isMultiCatalan_two_aux hU hgt hmc with ⟨rfl, hQ⟩ | ⟨rfl, h2Q, hQ⟩ <;>
        [left; right] <;> refine ⟨by omega, ?_⟩
    · exact hQ
    · exact ⟨h2Q, hQ⟩

private lemma isMultiCatalan_three_aux {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q)
    (hP : 0 < P) (hmc : IsMultiCatalan P Q 3) : IsTableCMultiCatalanPos 3 P Q := by
  have hnd := hU.1.1; have hcop := hU.1.2
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hU2_primes : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P → p = 2 ∨ p = 3 := fun p hp hdP ↦ by
    by_contra hp23
    have hp_gt3 : 3 < p := by have := hp.two_le; omega
    have hpQ : ¬ (p : ℤ) ∣ Q := fun hQ ↦ not_dvd_both_of_isCoprime hcop hp hdP hQ
    exact not_isMultiCatalan_of_rank_le_min hnd hp (by omega) hpQ
      (by rw [lucasRank_eq_two_of_dvd_P hp hdP hpQ]; omega)
      (by rw [lucasRank_eq_two_of_dvd_P hp hdP hpQ]; omega) hmc
  have hU3_primes : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P ^ 2 - Q → p = 2 ∨ p = 3 := fun p hp hdU3 ↦ by
    by_contra hp23
    have hp_gt3 : 3 < p := by have := hp.two_le; omega
    have hpQ : ¬ (p : ℤ) ∣ Q := fun hQ ↦
      (exists_pos_dvd_lucasSeqInt_iff hU.1 hp).mp ⟨3, by decide, by rwa [lucasSeqInt_three]⟩ hQ
    have hpP : ¬ (p : ℤ) ∣ P := fun hP' ↦ by
      have hQ : (p : ℤ) ∣ Q := by
        have h := dvd_sub (dvd_pow hP' two_ne_zero) hdU3; rwa [sub_sub_cancel] at h
      exact hpQ hQ
    have hrank : lucasRank P Q p = 3 := lucasRank_eq_three_of_dvd_U3 hp hpQ hpP hdU3
    exact not_isMultiCatalan_of_rank_le_min hnd hp (by omega) hpQ (by omega) (by omega) hmc
  have hU2_pow_bound : ∀ p : ℕ, p.Prime → p = 2 ∨ p = 3 → (p : ℤ) ∣ P →
      padicValInt p P ≤ 1 := fun p hp hp23 hdP ↦ by
    by_contra! hv2
    have hpQ : ¬ (p : ℤ) ∣ Q := fun hQ ↦ not_dvd_both_of_isCoprime hcop hp hdP hQ
    have hrank2 : lucasRank P Q p = 2 := lucasRank_eq_two_of_dvd_P hp hdP hpQ
    obtain ⟨j, hj2, hval⟩ := exists_ge_two_val_le_of_rank_eq hnd hmc hp hpQ hrank2
    have h1 := pv_binom_lam1_pos hnd hp hpQ (j := j) (i := 1) (by omega) le_rfl
      (by rw [hrank2]; decide)
    have h2 := pv_binom_lam1_pos hnd hp hpQ (j := j) (i := 2) (by omega) (by decide)
      (by rw [hrank2]; decide)
    have h3 := pv_binom_lam1_pos hnd hp hpQ (j := j) (i := 3) (by omega) (by decide)
      (by rw [hrank2]; decide)
    dsimp only at h1 h2 h3; rw [hrank2] at h1 h2 h3; rw [sum_Icc_three] at hval
    obtain ⟨⟨p21, p22, p23, _⟩, ⟨p31, p32, p33, _⟩⟩ := pv_small
    rcases hp23 with rfl | rfl
    · rw [lucasDyadicDelta_of_dvd_P Q 2 hdP, lucasSeqInt_two] at hval h1 h2 h3
      simp only [p21, p22, p23, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hval h1 h2 h3; omega
    · rw [lucasDyadicDelta_of_ne_two P Q (by decide : (3 : ℕ) ≠ 2), lucasSeqInt_two]
        at hval h1 h2 h3
      simp only [p31, p32, p33, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hval h1 h2 h3; omega
  have hU3_pow_bound : ∀ p : ℕ, p.Prime → p = 2 ∨ p = 3 → ¬ (p : ℤ) ∣ P →
      (p : ℤ) ∣ P ^ 2 - Q → padicValInt p (P ^ 2 - Q) ≤ 1 := fun p hp hp23 hpP hdU3 ↦ by
    by_contra! hv2
    have hpQ : ¬ (p : ℤ) ∣ Q := fun hQ ↦
      (exists_pos_dvd_lucasSeqInt_iff hU.1 hp).mp ⟨3, by decide, by rwa [lucasSeqInt_three]⟩ hQ
    have hrank3 : lucasRank P Q p = 3 := lucasRank_eq_three_of_dvd_U3 hp hpQ hpP hdU3
    obtain ⟨j, hj2, hval⟩ := exists_ge_two_val_le_of_rank_eq hnd hmc hp hpQ hrank3
    have h1 := pv_binom_lam1_pos hnd hp hpQ (j := j) (i := 1) (by omega) le_rfl
      (by rw [hrank3]; decide)
    have h2 := pv_binom_lam1_pos hnd hp hpQ (j := j) (i := 2) (by omega) (by decide)
      (by rw [hrank3]; decide)
    have h3 := pv_binom_lam1_pos hnd hp hpQ (j := j) (i := 3) (by omega) (by decide)
      (by rw [hrank3]; decide)
    dsimp only at h1 h2 h3; rw [hrank3] at h1 h2 h3; rw [sum_Icc_three] at hval
    obtain ⟨⟨p21, p22, p23, _⟩, ⟨p31, p32, p33, _⟩⟩ := pv_small
    rcases hp23 with rfl | rfl
    · simp only [p21, p22, p23, Nat.reduceEqDiff, ↓reduceIte, add_zero, lucasSeqInt_three]
        at hval h1 h2 h3
      omega
    · rw [lucasDyadicDelta_of_ne_two P Q (by decide : (3 : ℕ) ≠ 2), lucasSeqInt_three]
        at hval h1 h2 h3
      simp only [p31, p32, p33, Nat.reduceEqDiff, ↓reduceIte, add_zero] at hval h1 h2 h3; omega
  have hP_ab := natAbs_eq_two_pow_mul_three_pow hnd.1 hU2_primes
  have haP : padicValInt 2 P ≤ 1 := by
    by_cases h2 : (2 : ℤ) ∣ P
    · exact hU2_pow_bound 2 hp2 (Or.inl rfl) h2
    · rw [padicValInt.eq_zero_of_not_dvd h2]; exact Nat.zero_le _
  have hbP : padicValInt 3 P ≤ 1 := by
    by_cases h3 : (3 : ℤ) ∣ P
    · exact hU2_pow_bound 3 hp3 (Or.inr rfl) h3
    · rw [padicValInt.eq_zero_of_not_dvd h3]; exact Nat.zero_le _
  have hP_cases : P = 1 ∨ P = 2 ∨ P = 3 ∨ P = 6 := by
    rcases (by omega : padicValInt 2 P = 0 ∨ padicValInt 2 P = 1) with ha | ha <;>
      rcases (by omega : padicValInt 3 P = 0 ∨ padicValInt 3 P = 1) with hb | hb <;>
      rw [ha, hb] at hP_ab <;> simp only [pow_zero, pow_one, mul_one, one_mul] at hP_ab <;> omega
  have hU3_ab := natAbs_eq_two_pow_mul_three_pow (by
    rw [← lucasSeqInt_three]; exact hnd.2.2 3 (by decide)) hU3_primes
  have hU3_dvd6 : (P ^ 2 - Q).natAbs ∣ 6 := by
    have haU3 : padicValInt 2 (P ^ 2 - Q) ≤ 1 := by
      by_cases h2 : (2 : ℤ) ∣ P ^ 2 - Q
      · by_cases h2P : (2 : ℤ) ∣ P
        · exfalso; have hQ : (2 : ℤ) ∣ Q := by
            have h := dvd_sub (dvd_pow h2P two_ne_zero) h2; rwa [sub_sub_cancel] at h
          exact not_dvd_both_of_isCoprime hcop hp2 h2P hQ
        · exact hU3_pow_bound 2 hp2 (Or.inl rfl) h2P h2
      · rw [padicValInt.eq_zero_of_not_dvd h2]; exact Nat.zero_le _
    have hbU3 : padicValInt 3 (P ^ 2 - Q) ≤ 1 := by
      by_cases h3 : (3 : ℤ) ∣ P ^ 2 - Q
      · by_cases h3P : (3 : ℤ) ∣ P
        · exfalso; have hQ : (3 : ℤ) ∣ Q := by
            have h := dvd_sub (dvd_pow h3P two_ne_zero) h3; rwa [sub_sub_cancel] at h
          exact not_dvd_both_of_isCoprime hcop hp3 h3P hQ
        · exact hU3_pow_bound 3 hp3 (Or.inr rfl) h3P h3
      · rw [padicValInt.eq_zero_of_not_dvd h3]; exact Nat.zero_le _
    rw [hU3_ab]
    have h2 : 2 ^ padicValInt 2 (P ^ 2 - Q) ∣ 2 := by
      rcases (by omega : padicValInt 2 (P ^ 2 - Q) = 0 ∨ padicValInt 2 (P ^ 2 - Q) = 1)
        with h | h <;> rw [h] <;> decide
    have h3 : 3 ^ padicValInt 3 (P ^ 2 - Q) ∣ 3 := by
      rcases (by omega : padicValInt 3 (P ^ 2 - Q) = 0 ∨ padicValInt 3 (P ^ 2 - Q) = 1)
        with h | h <;> rw [h] <;> decide
    exact mul_dvd_mul h2 h3
  have hU3_cases : P ^ 2 - Q = 1 ∨ P ^ 2 - Q = -1 ∨ P ^ 2 - Q = 2 ∨ P ^ 2 - Q = -2 ∨
      P ^ 2 - Q = 3 ∨ P ^ 2 - Q = -3 ∨ P ^ 2 - Q = 6 ∨ P ^ 2 - Q = -6 := by
    have hle6 : (P ^ 2 - Q).natAbs ≤ 6 := Nat.le_of_dvd (by decide) hU3_dvd6
    have hdvd : (P ^ 2 - Q).natAbs = 1 ∨ (P ^ 2 - Q).natAbs = 2 ∨
        (P ^ 2 - Q).natAbs = 3 ∨ (P ^ 2 - Q).natAbs = 6 := by
      have : (P ^ 2 - Q).natAbs ∣ 6 := hU3_dvd6
      interval_cases (P ^ 2 - Q).natAbs <;>
        first | (simp; done) | exact absurd this (by decide)
    omega
  rw [isTableCMultiCatalanPos_three]
  rcases hP_cases with rfl | rfl | rfl | rfl
  · rcases hU3_cases with h | h | h | h | h | h | h | h
    · exfalso; exact hnd.2.1 (by omega)
    · have hQ : Q = 2 := by omega
      subst hQ; decide
    · have hQ : Q = -1 := by omega
      subst hQ; decide
    · have hQ : Q = 3 := by omega
      subst hQ; decide
    · have hQ : Q = -2 := by omega
      subst hQ; decide
    · have hQ : Q = 4 := by omega
      subst hQ; decide
    · have hQ : Q = -5 := by omega
      subst hQ; decide
    · have hQ : Q = 7 := by omega
      subst hQ; decide
  · rcases hU3_cases with h | h | h | h | h | h | h | h
    · have hQ : Q = 3 := by omega
      subst hQ; decide
    · have hQ : Q = 5 := by omega
      subst hQ; decide
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp2 (by decide) (by omega)
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp2 (by decide) (by omega)
    · exfalso; exact hU.2 (by omega)
    · have hQ : Q = 7 := by omega
      subst hQ; decide
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp2 (by decide) (by omega)
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp2 (by decide) (by omega)
  · rcases hU3_cases with h | h | h | h | h | h | h | h
    · have hQ : Q = 8 := by omega
      subst hQ; decide
    · have hQ : Q = 10 := by omega
      subst hQ; decide
    · have hQ : Q = 7 := by omega
      subst hQ; decide
    · have hQ : Q = 11 := by omega
      subst hQ; decide
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp3 (by decide) (by omega)
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp3 (by decide) (by omega)
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp3 (by decide) (by omega)
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp3 (by decide) (by omega)
  · rcases hU3_cases with h | h | h | h | h | h | h | h
    · have hQ : Q = 35 := by omega
      subst hQ; decide
    · have hQ : Q = 37 := by omega
      subst hQ; decide
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp2 (by decide) (by omega)
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp2 (by decide) (by omega)
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp3 (by decide) (by omega)
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp3 (by decide) (by omega)
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp2 (by decide) (by omega)
    · exfalso; exact not_dvd_both_of_isCoprime hcop hp2 (by decide) (by omega)

/-- Classification of $3$-multi-Catalan $\Delta$-regular Lucas sequences. -/
theorem isMultiCatalan_three_iff {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q) :
    IsMultiCatalan P Q 3 ↔ IsTableCMultiCatalan 3 P Q := by
  refine ⟨fun hmc ↦ ?_, fun hC ↦ isMultiCatalan_of_isTableCMultiCatalan hU (by decide) hC⟩
  rw [isTableCMultiCatalan_iff]
  rcases lt_trichotomy P 0 with hneg | rfl | hgt
  · have hU' := LucasSequence.isDeltaRegular_neg_left.mpr hU
    have h := isMultiCatalan_three_aux hU' (by omega) ((isMultiCatalan_neg_left hU.1.1 3).mpr hmc)
    rwa [show (P.natAbs : ℤ) = -P by omega]
  · exact absurd rfl hU.1.1.1
  · have h := isMultiCatalan_three_aux hU hgt hmc
    rwa [Int.natAbs_of_nonneg hgt.le]

private lemma isMultiCatalan_four_aux {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q)
    (hP : 0 < P) (hmc : IsMultiCatalan P Q 4) :
    (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) ∨ (P = 2 ∧ Q = 3) ∨ (P = 2 ∧ Q = 5) := by
  have hnd := hU.1.1; have hcop := hU.1.2
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hno_p' : ∀ p : ℕ, p.Prime → 3 < p → ¬ (p : ℤ) ∣ Q → lucasRank P Q p ≤ 4 → False :=
    fun p hp hp3' hpQ hρ4 ↦ by
      have h5 : 5 ≤ p := by
        have h4 : p ≠ 4 := fun h ↦ absurd (h ▸ hp) (by decide)
        omega
      have h2ρ := two_le_lucasRank_of_not_dvd (P := P) hp hpQ
      exact not_isMultiCatalan_of_rank_le_min hnd hp (by omega) hpQ hρ4 (by omega) hmc
  have hU2_primes : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P → p = 2 := fun p hp hdP ↦ by
    by_contra hp2'
    have hpQ : ¬ (p : ℤ) ∣ Q := fun hQ ↦ not_dvd_both_of_isCoprime hcop hp hdP hQ
    have hrank2 : lucasRank P Q p = 2 := lucasRank_eq_two_of_dvd_P hp hdP hpQ
    rcases (by have := hp.two_le; omega : p = 3 ∨ 3 < p) with rfl | hp3'
    · obtain ⟨j, hj2, hval⟩ := exists_ge_two_val_le_of_rank_eq hnd hmc hp3 hpQ hrank2
      have hbi (i : ℕ) (hi1 : 1 ≤ i) (hi3 : i < 2 * lucasRank P Q 3) :=
        pv_binom_lam1_pos hnd hp3 hpQ (j := j) (i := i) (by omega) hi1 hi3
      have h1 := hbi 1 le_rfl (by rw [hrank2]; decide)
      have h2 := hbi 2 (by decide) (by rw [hrank2]; decide)
      have h3 := hbi 3 (by decide) (by rw [hrank2]; decide)
      have h4 := pv_binom_lam1_two_rank hnd hp3 hpQ (j := j) (by omega)
      dsimp only at h1 h2 h3 h4; rw [hrank2] at h1 h2 h3 h4; rw [sum_Icc_four] at hval
      have hdel3 := lucasDyadicDelta_of_ne_two P Q (by decide : (3 : ℕ) ≠ 2)
      obtain ⟨_, ⟨p31, p32, p33, p34, _⟩⟩ := pv_small
      simp only [hdel3, p31, p32, p33, p34, show (2 : ℕ) < 3 by decide, ↓reduceIte,
        Nat.reduceMul, Nat.reduceEqDiff, add_zero] at hval h1 h2 h3 h4
      have hv_pos : 1 ≤ padicValInt 3 (lucasSeqInt P Q 2) := by
        rw [lucasSeqInt_two]; have : Fact (Nat.Prime 3) := ⟨hp3⟩
        exact ((padicValInt_dvd_iff 1 P).mp (by simpa using hdP)).resolve_left hnd.1
      omega
    · exact hno_p' p hp hp3' hpQ (by omega)
  have h2_bound : (2 : ℤ) ∣ P → padicValInt 2 P ≤ 1 := fun h2P ↦ by
    by_contra! hv2
    have h2Q : ¬ (2 : ℤ) ∣ Q := fun hQ ↦ not_dvd_both_of_isCoprime hcop hp2 h2P hQ
    have hrank2 : lucasRank P Q 2 = 2 := lucasRank_eq_two_of_dvd_P hp2 h2P h2Q
    obtain ⟨j, hj2, hval⟩ := exists_ge_two_val_le_of_rank_eq hnd hmc hp2 h2Q hrank2
    have hbi (i : ℕ) (hi1 : 1 ≤ i) (hi3 : i < 2 * lucasRank P Q 2) :=
      pv_binom_lam1_pos hnd hp2 h2Q (j := j) (i := i) (by omega) hi1 hi3
    have h1 := hbi 1 le_rfl (by rw [hrank2]; decide)
    have h2 := hbi 2 (by decide) (by rw [hrank2]; decide)
    have h3 := hbi 3 (by decide) (by rw [hrank2]; decide)
    have h4 := pv_binom_lam1_two_rank hnd hp2 h2Q (j := j) (by omega)
    dsimp only at h1 h2 h3 h4; rw [hrank2] at h1 h2 h3 h4; rw [sum_Icc_four] at hval
    rw [lucasDyadicDelta_of_dvd_P Q 2 h2P, lucasSeqInt_two] at hval h1 h2 h3
    obtain ⟨⟨p21, p22, p23, p24, _⟩, _⟩ := pv_small
    simp only [p21, p22, p23, p24, show ¬ 2 < (2 : ℕ) by decide, show 1 < j by omega,
      ↓reduceIte, Nat.reduceMul, Nat.reduceEqDiff, add_zero] at hval h1 h2 h3 h4
    omega
  have hP_ab := natAbs_eq_two_pow_mul_three_pow hnd.1 fun p hp hd ↦ Or.inl (hU2_primes p hp hd)
  have hb0 : padicValInt 3 P = 0 :=
    padicValInt.eq_zero_of_not_dvd fun h ↦ absurd (hU2_primes 3 hp3 h) (by decide)
  have ha1 : padicValInt 2 P ≤ 1 := by
    by_cases h2P : (2 : ℤ) ∣ P
    · exact h2_bound h2P
    · rw [padicValInt.eq_zero_of_not_dvd h2P]; exact Nat.zero_le _
  rw [hb0, pow_zero, mul_one] at hP_ab
  have hP12 : P = 1 ∨ P = 2 := by
    rcases (by omega : padicValInt 2 P = 0 ∨ padicValInt 2 P = 1) with h | h <;>
      rw [h] at hP_ab <;> simp only [pow_zero, pow_one] at hP_ab <;> omega
  have hU3_no5 : ¬ (5 : ℤ) ∣ P ^ 2 - Q := fun h5 ↦ by
    have h5Q : ¬ (5 : ℤ) ∣ Q := fun hQ ↦
      (exists_pos_dvd_lucasSeqInt_iff hU.1 (by decide)).mp
        ⟨3, by decide, by rwa [lucasSeqInt_three]⟩ hQ
    have h5P : ¬ (5 : ℤ) ∣ P := fun _ ↦ by rcases hP12 with rfl | rfl <;> omega
    exact hno_p' 5 (by decide) (by decide) h5Q
      (by rw [lucasRank_eq_three_of_dvd_U3 (by decide) h5Q h5P h5]; decide)
  have hU4_primes : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ P ^ 2 - 2 * Q → p = 2 ∨ p = 3 :=
    fun p hp hd4 ↦ by
      by_contra hp23
      have hp_gt3 : 3 < p := by have := hp.two_le; omega
      have hpQ : ¬ (p : ℤ) ∣ Q := fun hQ ↦
        (exists_pos_dvd_lucasSeqInt_iff hU.1 hp).mp ⟨4, by decide, by
          rw [LucasSequence.lucasSeqInt_four]; exact dvd_mul_of_dvd_right hd4 P⟩ hQ
      have hrank_le4 : lucasRank P Q p ≤ 4 :=
        lucasRank_le_of_dvd hp.one_lt.le (coprime_natAbs_of_not_dvd hp hpQ) (by decide) (by
          rw [LucasSequence.lucasSeqInt_four]; exact dvd_mul_of_dvd_right hd4 P)
      exact hno_p' p hp hp_gt3 hpQ hrank_le4
  have h9_ndvd_U4 : ¬ (9 : ℤ) ∣ P ^ 2 - 2 * Q := fun h9 ↦ by
    have h3 : (3 : ℤ) ∣ P ^ 2 - 2 * Q := dvd_trans (by decide : (3 : ℤ) ∣ 9) h9
    have h3Q : ¬ (3 : ℤ) ∣ Q := fun hQ ↦
      (exists_pos_dvd_lucasSeqInt_iff hU.1 hp3).mp ⟨4, by decide, by
        rw [LucasSequence.lucasSeqInt_four]; exact dvd_mul_of_dvd_right h3 P⟩ hQ
    have h3P : ¬ (3 : ℤ) ∣ P := fun _ ↦ by rcases hP12 with rfl | rfl <;> omega
    have hrank3 : lucasRank P Q 3 = 4 := by
      refine lucasRank_eq_of_first_dvd hp3 h3Q (by decide) ?_ fun k hk ↦ ?_
      · rw [← lucasSeqInt_eq_lucasPairFast_fst, LucasSequence.lucasSeqInt_four]
        exact dvd_mul_of_dvd_right h3 P
      · rw [← lucasSeqInt_eq_lucasPairFast_fst]
        obtain ⟨hk1, hk4⟩ := Finset.mem_Ico.mp hk
        interval_cases k
        · rw [lucasSeqInt_one]; exact fun h ↦ hp3.not_dvd_one (Int.natCast_dvd_natCast.mp h)
        · rw [lucasSeqInt_two]; exact h3P
        · rw [lucasSeqInt_three]; intro h3U3
          have h3U34 := dvd_sub h3 h3U3
          rw [show P ^ 2 - 2 * Q - (P ^ 2 - Q) = -Q by ring, dvd_neg] at h3U34
          exact h3Q h3U34
    obtain ⟨j, hj2, hval⟩ := exists_ge_two_val_le_of_rank_eq hnd hmc hp3 h3Q hrank3
    have hbi (i : ℕ) (hi1 : 1 ≤ i) (hi7 : i < 2 * lucasRank P Q 3) :=
      pv_binom_lam1_pos hnd hp3 h3Q (j := j) (i := i) (by omega) hi1 hi7
    have h1 := hbi 1 le_rfl (by rw [hrank3]; decide)
    have h2 := hbi 2 (by decide) (by rw [hrank3]; decide)
    have h3' := hbi 3 (by decide) (by rw [hrank3]; decide)
    have h4 := hbi 4 (by decide) (by rw [hrank3]; decide)
    dsimp only at h1 h2 h3' h4; rw [hrank3] at h1 h2 h3' h4; rw [sum_Icc_four] at hval
    have hdel3 := lucasDyadicDelta_of_ne_two P Q (by decide : (3 : ℕ) ≠ 2)
    obtain ⟨_, ⟨p31, p32, p33, p34, _⟩⟩ := pv_small
    simp only [hdel3, p31, p32, p33, p34, Nat.reduceEqDiff, ↓reduceIte, add_zero]
      at hval h1 h2 h3' h4
    have hvU4_ge2 : 2 ≤ padicValInt 3 (lucasSeqInt P Q 4) := by
      rw [LucasSequence.lucasSeqInt_four]; have : Fact (Nat.Prime 3) := ⟨hp3⟩
      exact ((padicValInt_dvd_iff 2 (P * (P ^ 2 - 2 * Q))).mp
        (dvd_mul_of_dvd_right h9 P)).resolve_left (by
          rw [← LucasSequence.lucasSeqInt_four]; exact hnd.2.2 4 (by decide))
    omega
  have hU4_ne0 : P ^ 2 - 2 * Q ≠ 0 := fun h0 ↦ by
    have h := hnd.2.2 4 (by decide)
    rw [LucasSequence.lucasSeqInt_four, h0, mul_zero] at h; exact h rfl
  have hU4_ab := natAbs_eq_two_pow_mul_three_pow hU4_ne0 hU4_primes
  have hbU4 : padicValInt 3 (P ^ 2 - 2 * Q) ≤ 1 := by
    by_contra! hb2
    have : Fact (Nat.Prime 3) := ⟨hp3⟩
    exact h9_ndvd_U4 ((padicValInt_dvd_iff 2 (P ^ 2 - 2 * Q)).mpr (Or.inr hb2))
  rcases hP12 with rfl | rfl
  · have ha0 : padicValInt 2 (1 ^ 2 - 2 * Q) = 0 := padicValInt.eq_zero_of_not_dvd (by omega)
    rw [ha0, pow_zero, one_mul] at hU4_ab
    rcases (by omega : padicValInt 3 (1 ^ 2 - 2 * Q) = 0 ∨
        padicValInt 3 (1 ^ 2 - 2 * Q) = 1) with hb | hb <;> rw [hb] at hU4_ab
    · simp only [pow_zero] at hU4_ab
      rcases (by omega : Q = 0 ∨ Q = 1) with rfl | rfl
      · exact absurd rfl hnd.2.1
      · exact absurd (LucasSequence.not_isNonDegenerate_one_one) (fun h ↦ h hnd)
    · simp only [pow_one] at hU4_ab
      rcases (by omega : Q = -1 ∨ Q = 2) with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · have h2_ndvd_Q : ¬ (2 : ℤ) ∣ Q := fun hQ ↦ not_dvd_both_of_isCoprime hcop hp2 (by decide) hQ
    have haU4 : padicValInt 2 (2 ^ 2 - 2 * Q) = 1 :=
      padicValInt_eq_one_of_dvd_not_sq hp2 (by omega) (by omega)
    rw [haU4, pow_one] at hU4_ab
    rcases (by omega : padicValInt 3 (2 ^ 2 - 2 * Q) = 0 ∨
        padicValInt 3 (2 ^ 2 - 2 * Q) = 1) with hb | hb <;> rw [hb] at hU4_ab
    · simp only [pow_zero, mul_one] at hU4_ab
      rcases (by omega : Q = 1 ∨ Q = 3) with rfl | rfl
      · exfalso; exact hU.2 (by decide)
      · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · simp only [pow_one] at hU4_ab
      rcases (by omega : Q = -1 ∨ Q = 5) with rfl | rfl
      · exfalso; exact hU3_no5 (by decide)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))

/-- Sharp classification of $4$-multi-Catalan $\Delta$-regular Lucas sequences (corrected beyond
the two Table C entries $(1, -1)$ and $(1, 2)$ to include $(\pm 2, 3)$ and $(\pm 2, 5)$). -/
theorem isMultiCatalan_four_iff {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q) :
    IsMultiCatalan P Q 4 ↔
      IsTableCMultiCatalan 4 P Q ∨ (P.natAbs = 2 ∧ (Q = 3 ∨ Q = 5)) := by
  refine ⟨fun hmc ↦ ?_, fun h ↦ ?_⟩
  · rcases lt_trichotomy P 0 with hneg | rfl | hgt
    · have hU' := LucasSequence.isDeltaRegular_neg_left.mpr hU
      have h := isMultiCatalan_four_aux hU' (by omega) ((isMultiCatalan_neg_left hU.1.1 4).mpr hmc)
      rw [isTableCMultiCatalan_iff, isTableCMultiCatalanPos_four]
      rcases h with ⟨hP, rfl⟩ | ⟨hP, rfl⟩ | ⟨hP, rfl⟩ | ⟨hP, rfl⟩ <;>
        [left; left; right; right] <;> omega
    · exact absurd rfl hU.1.1.1
    · have h := isMultiCatalan_four_aux hU hgt hmc
      rw [isTableCMultiCatalan_iff, isTableCMultiCatalanPos_four]
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        [left; left; right; right] <;> decide
  · rcases h with hC | ⟨hP, hQ⟩
    · exact isMultiCatalan_of_isTableCMultiCatalan hU (by decide) hC
    · rw [isMultiCatalan_iff]
      refine Set.Finite.subset (s := ({1, 3} : Set ℕ)) (by simp) fun n hn ↦ ?_
      have h' := (lucasnomialCatalan_four_two_three_five_int_iff hP hQ n).not.mp hn.2
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

end Papers.arxiv_2410_04857
