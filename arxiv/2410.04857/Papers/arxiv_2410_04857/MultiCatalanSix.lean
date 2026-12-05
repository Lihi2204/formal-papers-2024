module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Cera Da Conceição, "Multinomial
   Catalan Numbers and Lucas Analogues", arXiv:2410.04857 (v1), https://arxiv.org/abs/2410.04857
   (J. Integer Sequences 26 (2023) Article 23.9.7). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.NumberTheory.LehmerSequence.BiluHanrotVoutierExt
public import Papers.arxiv_2410_04857.TableCIntegrality

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Classification of 6-Multi-Catalan Lucas Sequences

This module formalizes Lemma 26 (`\label{l=6}`, `main.tex` lines 910–966) of Joaquim Cera Da
Conceição, *"Multinomial Catalan Numbers and Lucas Analogues"* (`arXiv:2410.04857v1`): the sole
$\Delta$-regular Lucas sequences $U(P, Q)$ for which $C_{U,6}(n)$ is multi-Catalan are
$(|P|, Q) \in \{(1, -1), (1, 2)\}$. The proof uses the elementary $6$-defective classification
(`LucasSequence.IsDeltaRegular.isDefective_six_iff`) under standard Lean axioms together with the
$n = 5$ sporadic defective classification (`LucasSequence.biluHanrotVoutier_defective`) when
$\rho_U(5) = 6$.

## Main declarations

- `Papers.arxiv_2410_04857.isMultiCatalan_six_iff_pos`: positive-$P$ classification of
  $6$-multi-Catalan $\Delta$-regular Lucas sequences.
- `Papers.arxiv_2410_04857.isMultiCatalan_six_iff`: sign-invariant classification
  `IsMultiCatalan P Q 6 ↔ P.natAbs = 1 ∧ (Q = -1 ∨ Q = 2)`.
- `Papers.arxiv_2410_04857.lucasnomialCatalan_six_all_except_iff`: exact integrality
  characterization at $l = 6$ for all $n \ge 1$ outside $(|P|, Q, n) = (1, -1, 5)$.

## Source correspondence

- `\label{l=6}` (`main.tex` lines 910–966): `isMultiCatalan_six_iff_pos`,
  `isMultiCatalan_six_iff`, `lucasnomialCatalan_six_all_except_iff`.

## Formalization Notes

None.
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

private lemma sum_Icc_six (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 6, f i = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]; simp [add_assoc]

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
      padicValNat 3 4 = 0 ∧ padicValNat 3 5 = 0 ∧ padicValNat 3 6 = 1) ∧
    (padicValNat 5 1 = 0 ∧ padicValNat 5 2 = 0 ∧ padicValNat 5 3 = 0 ∧
      padicValNat 5 4 = 0 ∧ padicValNat 5 5 = 1 ∧ padicValNat 5 6 = 0) :=
  ⟨⟨pv_nat_eq (by decide), pv_nat_eq (by decide), pv_nat_eq (by decide), pv_nat_eq (by decide),
    pv_nat_eq (by decide), pv_nat_eq (by decide)⟩,
   ⟨pv_nat_eq (by decide), pv_nat_eq (by decide), pv_nat_eq (by decide), pv_nat_eq (by decide),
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

private lemma isMultiCatalan_six_aux {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q)
    (hP : 0 < P) (hmc : IsMultiCatalan P Q 6) : (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) := by
  have hnd := hU.1.1; have hcop := hU.1.2
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hp5 : Nat.Prime 5 := by decide
  have hdef_or : LucasSequence.IsDefective P Q 6 ∨
      (lucasRank P Q 5 = 6 ∧ LucasSequence.IsDefective P Q 5) := by
    by_cases h5 : lucasRank P Q 5 = 6
    · exact Or.inr ⟨h5, isDefective_pred_of_isMultiCatalan hU (by decide) hmc (by decide)
        (by decide) h5⟩
    · exact Or.inl (isDefective_of_isMultiCatalan hU (by decide) hmc (Or.inr h5))
  rcases hdef_or with hdef6 | ⟨hrank5, hdef5⟩
  · have h30 : lucasRank P Q 5 ≠ 3 := by
      intro hr5
      by_cases h5Q : (5 : ℤ) ∣ Q
      · rw [lucasRank_eq_zero_of_dvd_Q hp5 h5Q] at hr5; cases hr5
      · obtain ⟨j, hj2, hval⟩ := exists_ge_two_val_le_of_rank_eq hnd hmc hp5 h5Q hr5
        have hbi (i : ℕ) (hi1 : 1 ≤ i) (hi5 : i < 2 * lucasRank P Q 5) :=
          pv_binom_lam1_pos hnd hp5 h5Q (j := j) (i := i) (by omega) hi1 hi5
        have h1 := hbi 1 le_rfl (by rw [hr5]; decide)
        have h2 := hbi 2 (by decide) (by rw [hr5]; decide)
        have h3 := hbi 3 (by decide) (by rw [hr5]; decide)
        have h4 := hbi 4 (by decide) (by rw [hr5]; decide)
        have h5 := hbi 5 (by decide) (by rw [hr5]; decide)
        have h6 := pv_binom_lam1_two_rank hnd hp5 h5Q (j := j) (by omega)
        dsimp only at h1 h2 h3 h4 h5 h6
        rw [hr5] at h1 h2 h3 h4 h5 h6; rw [sum_Icc_six] at hval
        have hdel5 := lucasDyadicDelta_of_ne_two P Q (by decide : (5 : ℕ) ≠ 2)
        have hU3_pos : 1 ≤ padicValInt 5 (lucasSeqInt P Q 3) := by
          have hd : (5 : ℤ) ∣ lucasSeqInt P Q 3 := by
            rw [← hr5]; exact dvd_lucasSeqInt_lucasRank P hp5.one_lt.le
              (coprime_natAbs_of_not_dvd hp5 h5Q)
          have : Fact (Nat.Prime 5) := ⟨hp5⟩
          exact ((padicValInt_dvd_iff 1 (lucasSeqInt P Q 3)).mp (by simpa using hd)).resolve_left
            (hnd.2.2 3 (by decide))
        obtain ⟨_, _, p51, p52, p53, p54, p55, p56⟩ := pv_small
        simp only [hdel5, p51, p52, p53, p54, p55, p56, show (2 : ℕ) < 5 by decide, ↓reduceIte,
          Nat.reduceMul, Nat.reduceEqDiff, add_zero] at hval h1 h2 h3 h4 h5 h6
        omega
    have hU3_primes : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ lucasSeqInt P Q 3 → p = 2 ∨ p = 3 := by
      intro p hp hd
      by_cases hpQ : (p : ℤ) ∣ Q
      · exact False.elim ((exists_pos_dvd_lucasSeqInt_iff hU.1 hp).mp ⟨3, by decide, hd⟩ hpQ)
      · have hrank_dvd : lucasRank P Q p ∣ 3 := (dvd_lucasSeqInt_iff_lucasRank_dvd hp hpQ 3).mp hd
        have h2ρ := two_le_lucasRank_of_not_dvd (P := P) hp hpQ
        have hrank3 : lucasRank P Q p = 3 := by
          rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hrank_dvd with h1 | h3
          · omega
          · exact h3
        rcases lt_or_ge 6 p with hp6 | hp_le6
        · exact False.elim (not_isMultiCatalan_of_rank_le_min hnd hp (by omega) hpQ
            (by omega) (by omega) hmc)
        · have hp_cases : p = 2 ∨ p = 3 ∨ p = 5 := by
            interval_cases p <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) |
              exact Or.inr (Or.inr rfl) | exact absurd hp (by decide)
          rcases hp_cases with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr rfl
          · exact False.elim (h30 hrank3)
    have hU3_eq : (lucasSeqInt P Q 3).natAbs =
        2 ^ padicValInt 2 (lucasSeqInt P Q 3) * 3 ^ padicValInt 3 (lucasSeqInt P Q 3) :=
      natAbs_eq_two_pow_mul_three_pow (hnd.2.2 3 (by decide)) hU3_primes
    set a := padicValInt 2 (lucasSeqInt P Q 3)
    set b := padicValInt 3 (lucasSeqInt P Q 3)
    have hb_le1 : b ≤ 1 := by
      by_contra! hb2
      have h3U3 : (3 : ℤ) ∣ P ^ 2 - Q := by
        rw [← lucasSeqInt_three]; have : Fact (Nat.Prime 3) := ⟨hp3⟩
        exact dvd_trans (by decide : (3 : ℤ) ∣ 3 ^ 2)
          ((padicValInt_dvd_iff 2 (lucasSeqInt P Q 3)).mpr (Or.inr hb2))
      have h3Q : ¬ (3 : ℤ) ∣ Q := fun hQ ↦
        (exists_pos_dvd_lucasSeqInt_iff hU.1 hp3).mp
          ⟨3, by decide, by rwa [lucasSeqInt_three]⟩ hQ
      have h3P : ¬ (3 : ℤ) ∣ P := fun hP' ↦ by
        have hQ : (3 : ℤ) ∣ Q := by
          have h := dvd_sub (dvd_pow hP' two_ne_zero) h3U3; rwa [sub_sub_cancel] at h
        exact h3Q hQ
      have hrank3 : lucasRank P Q 3 = 3 := lucasRank_eq_three_of_dvd_U3 hp3 h3Q h3P h3U3
      obtain ⟨j, hj2, hval⟩ := exists_ge_two_val_le_of_rank_eq hnd hmc hp3 h3Q hrank3
      have hbi (i : ℕ) (hi1 : 1 ≤ i) (hi5 : i < 2 * lucasRank P Q 3) :=
        pv_binom_lam1_pos hnd hp3 h3Q (j := j) (i := i) (by omega) hi1 hi5
      have h1 := hbi 1 le_rfl (by rw [hrank3]; decide)
      have h2 := hbi 2 (by decide) (by rw [hrank3]; decide)
      have h3 := hbi 3 (by decide) (by rw [hrank3]; decide)
      have h4 := hbi 4 (by decide) (by rw [hrank3]; decide)
      have h5 := hbi 5 (by decide) (by rw [hrank3]; decide)
      have h6 := pv_binom_lam1_two_rank hnd hp3 h3Q (j := j) (by omega)
      dsimp only at h1 h2 h3 h4 h5 h6; rw [hrank3] at h1 h2 h3 h4 h5 h6; rw [sum_Icc_six] at hval
      have hdel3 := lucasDyadicDelta_of_ne_two P Q (by decide : (3 : ℕ) ≠ 2)
      obtain ⟨_, ⟨p31, p32, p33, p34, p35, p36⟩, _⟩ := pv_small
      simp only [hdel3, p31, p32, p33, p34, p35, p36, show (2 : ℕ) < 3 by decide, ↓reduceIte,
        Nat.reduceMul, Nat.reduceEqDiff, add_zero] at hval h1 h2 h3 h4 h5 h6
      omega
    have hb_cases : b = 0 ∨ b = 1 := by omega
    have ha_ge1_bound : ∀ i : ℕ, 1 ≤ i → ¬ (2 : ℤ) ∣ P → ¬ (2 : ℤ) ∣ Q →
        lucasDyadicDelta P Q 2 = i - 1 → 1 ≤ a → a = 1 ∧ (i = 1 ∨ i = 2) := by
      intro i hi1 h2P h2Q hdel_eq ha1
      have hrank2 : lucasRank P Q 2 = 3 := lucasRank_two_of_not_dvd_P h2P h2Q
      obtain ⟨j, hj2, hval⟩ := exists_ge_two_val_le_of_rank_eq hnd hmc hp2 h2Q hrank2
      have hbi (k : ℕ) (hk1 : 1 ≤ k) (hk5 : k < 2 * lucasRank P Q 2) :=
        pv_binom_lam1_pos hnd hp2 h2Q (j := j) (i := k) (by omega) hk1 hk5
      have h1 := hbi 1 le_rfl (by rw [hrank2]; decide)
      have h2 := hbi 2 (by decide) (by rw [hrank2]; decide)
      have h3 := hbi 3 (by decide) (by rw [hrank2]; decide)
      have h4 := hbi 4 (by decide) (by rw [hrank2]; decide)
      have h5 := hbi 5 (by decide) (by rw [hrank2]; decide)
      have h6 := pv_binom_lam1_two_rank hnd hp2 h2Q (j := j) (by omega)
      dsimp only at h1 h2 h3 h4 h5 h6; rw [hrank2] at h1 h2 h3 h4 h5 h6; rw [sum_Icc_six] at hval
      obtain ⟨⟨p21, p22, p23, p24, p25, p26⟩, _, _⟩ := pv_small
      simp only [hdel_eq, p21, p22, p23, p24, p25, p26, show ¬ 2 < (2 : ℕ) by decide,
        show 1 < j by omega, ↓reduceIte, Nat.reduceMul, Nat.reduceEqDiff, add_zero]
        at hval h1 h2 h3 h4 h5 h6
      exact ⟨by omega, by omega⟩
    rcases LucasSequence.isDefectiveTableParam_six.mp ((hU.isDefective_six_iff hP).mp hdef6) with
        ⟨hP4, h3P, h3Q⟩ | ⟨h3P, h3Q⟩ | ⟨hPmod, i, hi1, h3Q, hne11⟩ | ⟨hPmod, i, hi1, h3Q⟩
    · have ha0 : a = 0 := padicValInt.eq_zero_of_not_dvd fun h ↦ by
        have h2U3 : (2 : ℤ) ∣ lucasSeqInt P Q 3 := h
        rw [lucasSeqInt_three] at h2U3; omega
      rw [ha0, pow_zero, one_mul, lucasSeqInt_three] at hU3_eq
      rcases hb_cases with hb | hb <;> rw [hb] at hU3_eq <;> simp only [pow_zero, pow_one] at hU3_eq
      · have : P ^ 2 ≤ 2 := by omega
        nlinarith
      · have : P ^ 2 ≤ 4 := by omega
        nlinarith
    · have ha0 : a = 0 := padicValInt.eq_zero_of_not_dvd fun h ↦ by
        have h2 : (2 : ℤ) ∣ 3 * lucasSeqInt P Q 3 := dvd_mul_of_dvd_right h 3
        rw [lucasSeqInt_three] at h2; rcases h3Q with hq | hq <;> omega
      have hb0 : b = 0 := padicValInt.eq_zero_of_not_dvd fun h ↦ by
        have h9 : (9 : ℤ) ∣ 3 * lucasSeqInt P Q 3 := by
          rw [show (9 : ℤ) = 3 * 3 by rfl]; exact mul_dvd_mul_left 3 h
        rw [lucasSeqInt_three] at h9
        obtain ⟨k, rfl⟩ := h3P
        have h9P2 : (9 : ℤ) ∣ (3 * k) ^ 2 := ⟨k ^ 2, by ring⟩
        rcases h3Q with hq | hq <;> omega
      simp only [ha0, hb0, pow_zero, mul_one, lucasSeqInt_three] at hU3_eq
      obtain ⟨k, rfl⟩ := h3P
      have hk1 : 1 ≤ k := by omega
      rcases Int.natAbs_eq ((3 * k) ^ 2 - Q) with h1 | h1 <;> rw [hU3_eq] at h1 <;>
        (norm_num at h1; rcases h3Q with hq | hq <;> nlinarith)
    · have h2P : ¬ (2 : ℤ) ∣ P := by omega
      have h2p : (2 : ℤ) ∣ (-2 : ℤ) ^ i := by
        obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hi1
        rw [pow_add, pow_one]; exact ⟨-((-2 : ℤ) ^ k), by ring⟩
      have h2Q : ¬ (2 : ℤ) ∣ Q := fun hQ ↦ by
        have h2P2 : (2 : ℤ) ∣ P ^ 2 := by
          rw [show P ^ 2 = 3 * Q + (-2 : ℤ) ^ i by linarith]
          exact dvd_add (dvd_mul_of_dvd_right hQ 3) h2p
        exact h2P ((Nat.prime_iff_prime_int.mp hp2).dvd_of_dvd_pow h2P2)
      have ha1 : 1 ≤ a := by
        rw [show a = padicValInt 2 (P ^ 2 - Q) by rw [← lucasSeqInt_three]]
        have h2U3 : (2 : ℤ) ∣ P ^ 2 - Q := by
          have h2P2Q : (2 : ℤ) ∣ P ^ 2 - (-2 : ℤ) ^ i - 3 * Q + 2 * Q := by
            rw [show P ^ 2 - (-2 : ℤ) ^ i - 3 * Q = 0 by linarith, zero_add]
            exact dvd_mul_right 2 Q
          have h2eq : P ^ 2 - Q = (P ^ 2 - (-2 : ℤ) ^ i - 3 * Q + 2 * Q) + (-2 : ℤ) ^ i := by ring
          exact h2eq ▸ dvd_add h2P2Q h2p
        have : Fact (Nat.Prime 2) := ⟨hp2⟩
        exact ((padicValInt_dvd_iff 1 (P ^ 2 - Q)).mp (by simpa using h2U3)).resolve_left
          (by rw [← lucasSeqInt_three]; exact hnd.2.2 3 (by decide))
      have hdel_eq : lucasDyadicDelta P Q 2 = i - 1 := by
        rw [lucasDyadicDelta_two_of_not_dvd_P Q h2P]
        have hdiv : (P ^ 2 - 3 * Q) / 2 = -((-2 : ℤ) ^ (i - 1)) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi1
          rw [hk, Nat.add_sub_cancel_right]
          have hpow : (-2 : ℤ) ^ (k + 1) = (-2) ^ k * (-2) := pow_succ _ _
          have hmul : P ^ 2 - 3 * Q = -((-2 : ℤ) ^ k) * 2 := by
            rw [hk, hpow] at h3Q; linarith
          rw [hmul, Int.mul_ediv_cancel _ (by decide)]
        rw [hdiv]
        refine padicValInt_eq_of_pow_dvd hp2 (neg_ne_zero.mpr (by positivity))
          ⟨-((-1 : ℤ) ^ (i - 1)), by rw [mul_neg, ← mul_pow]; ring⟩ fun h ↦ by
            have hd2 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
            rw [Int.natAbs_neg, Int.natAbs_pow, show ((-2 : ℤ).natAbs) = 2 from rfl] at hd2
            exact absurd (Nat.le_of_dvd (by positivity) hd2)
              (not_le.mpr (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _)))
      obtain ⟨ha_eq1, hi_cases⟩ := ha_ge1_bound i hi1 h2P h2Q hdel_eq ha1
      rw [ha_eq1, pow_one, lucasSeqInt_three] at hU3_eq
      have hU3_int : ((P ^ 2 - Q).natAbs : ℤ) = 2 * (3 : ℤ) ^ b := by exact_mod_cast hU3_eq
      rcases hi_cases with rfl | rfl
      · exfalso
        have hpow_3 : (3 : ℤ) ^ (b + 1) = (3 : ℤ) ^ b * 3 := pow_succ _ _
        have hP2_eq : P ^ 2 = 1 - 3 ^ (b + 1) ∨ P ^ 2 = 1 + 3 ^ (b + 1) := by
          rcases Int.natAbs_eq (P ^ 2 - Q) with h | h <;> rw [hU3_int] at h <;>
            [right; left] <;> linarith
        rcases hb_cases with hb | hb <;> rw [hb] at hP2_eq
        · norm_num at hP2_eq
          rcases hP2_eq with h | h
          · nlinarith
          · have hP2 : P = 2 := by nlinarith
            subst hP2; omega
        · norm_num at hP2_eq
          rcases hP2_eq with h | h
          · nlinarith
          · rcases (by omega : P ≤ 3 ∨ 4 ≤ P) with hle | hgt
            · interval_cases P <;> norm_num at h
            · nlinarith
      · have hpow_3 : (3 : ℤ) ^ (b + 1) = (3 : ℤ) ^ b * 3 := pow_succ _ _
        have hP2_eq : P ^ 2 = -2 - 3 ^ (b + 1) ∨ P ^ 2 = -2 + 3 ^ (b + 1) := by
          rcases Int.natAbs_eq (P ^ 2 - Q) with h | h <;> rw [hU3_int] at h <;>
            [right; left] <;> linarith
        rcases hb_cases with hb | hb <;> rw [hb] at hP2_eq
        · norm_num at hP2_eq
          rcases hP2_eq with h | h
          · nlinarith
          · rcases h with rfl | rfl
            · exact Or.inl ⟨rfl, by omega⟩
            · omega
        · norm_num at hP2_eq
          rcases hP2_eq with h | h
          · nlinarith
          · rcases (by omega : P ≤ 3 ∨ 4 ≤ P) with hle | hgt
            · interval_cases P <;> norm_num at h
            · nlinarith
    · have hb0 : b = 0 := padicValInt.eq_zero_of_not_dvd fun h ↦ by
        have h9 : (9 : ℤ) ∣ 3 * lucasSeqInt P Q 3 := by
          rw [show (9 : ℤ) = 3 * 3 by rfl]; exact mul_dvd_mul_left 3 h
        rw [lucasSeqInt_three] at h9
        obtain ⟨k, hk⟩ : (3 : ℤ) ∣ P := by omega
        have h9P2 : (9 : ℤ) ∣ P ^ 2 := ⟨k ^ 2, by rw [hk]; ring⟩
        have h3_2i : (3 : ℤ) ∣ (2 : ℤ) ^ i := by
          have : (9 : ℤ) ∣ 3 * (2 : ℤ) ^ i := by rcases h3Q with hq | hq <;> omega
          exact (mul_dvd_mul_iff_left (by decide : (3 : ℤ) ≠ 0)).mp this
        exact absurd ((Nat.prime_iff_prime_int.mp hp3).dvd_of_dvd_pow h3_2i) (by decide)
      rw [hb0, pow_zero, mul_one] at hU3_eq
      have h2P : ¬ (2 : ℤ) ∣ P := by omega
      have h2p : (2 : ℤ) ∣ (2 : ℤ) ^ i := dvd_pow_self 2 (by omega)
      have h2Q : ¬ (2 : ℤ) ∣ Q := fun hQ ↦ by
        have h2P2 : (2 : ℤ) ∣ P ^ 2 := by
          rcases h3Q with hq | hq
          · rw [show P ^ 2 = 3 * Q - 3 * (2 : ℤ) ^ i by linarith]
            exact dvd_sub (dvd_mul_of_dvd_right hQ 3) (dvd_mul_of_dvd_right h2p 3)
          · rw [show P ^ 2 = 3 * Q + 3 * (2 : ℤ) ^ i by linarith]
            exact dvd_add (dvd_mul_of_dvd_right hQ 3) (dvd_mul_of_dvd_right h2p 3)
        exact h2P ((Nat.prime_iff_prime_int.mp hp2).dvd_of_dvd_pow h2P2)
      have ha1 : 1 ≤ a := by
        rw [show a = padicValInt 2 (P ^ 2 - Q) by rw [← lucasSeqInt_three]]
        have h2U3 : (2 : ℤ) ∣ P ^ 2 - Q := by
          rcases h3Q with hq | hq
          · have h2eq : P ^ 2 - Q = 2 * Q - 3 * (2 : ℤ) ^ i := by linarith
            exact h2eq ▸ dvd_sub (dvd_mul_right 2 Q) (dvd_mul_of_dvd_right h2p 3)
          · have h2eq : P ^ 2 - Q = 2 * Q + 3 * (2 : ℤ) ^ i := by linarith
            exact h2eq ▸ dvd_add (dvd_mul_right 2 Q) (dvd_mul_of_dvd_right h2p 3)
        have : Fact (Nat.Prime 2) := ⟨hp2⟩
        exact ((padicValInt_dvd_iff 1 (P ^ 2 - Q)).mp (by simpa using h2U3)).resolve_left
          (by rw [← lucasSeqInt_three]; exact hnd.2.2 3 (by decide))
      have hdel_eq : lucasDyadicDelta P Q 2 = i - 1 := by
        rw [lucasDyadicDelta_two_of_not_dvd_P Q h2P]
        have hdiv : (P ^ 2 - 3 * Q) / 2 = -(3 * (2 : ℤ) ^ (i - 1)) ∨
            (P ^ 2 - 3 * Q) / 2 = 3 * (2 : ℤ) ^ (i - 1) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hi1
          rw [hk, Nat.add_sub_cancel_right]
          have hpow : (2 : ℤ) ^ (k + 1) = 2 ^ k * 2 := pow_succ _ _
          rcases h3Q with hq | hq
          · left; rw [hk, hpow] at hq
            have hmul : P ^ 2 - 3 * Q = -(3 * (2 : ℤ) ^ k) * 2 := by linarith
            rw [hmul, Int.mul_ediv_cancel _ (by decide)]
          · right; rw [hk, hpow] at hq
            have hmul : P ^ 2 - 3 * Q = (3 * (2 : ℤ) ^ k) * 2 := by linarith
            rw [hmul, Int.mul_ediv_cancel _ (by decide)]
        rcases hdiv with hdiv | hdiv <;> rw [hdiv] <;>
          refine padicValInt_eq_of_pow_dvd hp2 (by first | positivity |
            exact neg_ne_zero.mpr (by positivity)) ?_ fun h ↦ ?_
        · exact ⟨-3, by ring⟩
        · have hd2 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
          rw [Int.natAbs_neg, Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl,
            Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl,
            pow_succ, mul_comm 3 (2 ^ (i - 1)),
            mul_dvd_mul_iff_left (pos_iff_ne_zero.mp (by positivity))] at hd2
          exact absurd hd2 (by decide)
        · exact ⟨3, by ring⟩
        · have hd2 := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
          rw [Int.natAbs_mul, show (3 : ℤ).natAbs = 3 from rfl,
            Int.natAbs_pow, show (2 : ℤ).natAbs = 2 from rfl,
            pow_succ, mul_comm 3 (2 ^ (i - 1)),
            mul_dvd_mul_iff_left (pos_iff_ne_zero.mp (by positivity))] at hd2
          exact absurd hd2 (by decide)
      obtain ⟨ha_eq1, hi_cases⟩ := ha_ge1_bound i hi1 h2P h2Q hdel_eq ha1
      rw [ha_eq1, pow_one, lucasSeqInt_three] at hU3_eq
      have hU3_int : ((P ^ 2 - Q).natAbs : ℤ) = 2 := by exact_mod_cast hU3_eq
      rcases hi_cases with rfl | rfl
      · exfalso
        rcases h3Q with hq | hq <;> norm_num at hq <;>
          (rcases Int.natAbs_eq (P ^ 2 - Q) with h | h <;> rw [hU3_int] at h <;> omega)
      · rcases h3Q with hq | hq <;> norm_num at hq
        · have hP2 : P ^ 2 = 9 ∨ P ^ 2 = 3 := by
            rcases Int.natAbs_eq (P ^ 2 - Q) with h | h <;> rw [hU3_int] at h <;>
              [left; right] <;> omega
          rcases hP2 with h9 | h3
          · have hP3 : P = 3 := by nlinarith
            subst hP3
            have hQ7 : Q = 7 := by omega
            subst hQ7
            exact False.elim
              (not_isMultiCatalan_by_witness hnd 59 5 6 (by decide) (by decide) hmc)
          · rcases (by omega : P ≤ 1 ∨ 2 ≤ P) with hle | hgt
            · interval_cases P; norm_num at h3
            · nlinarith
        · exfalso
          rcases Int.natAbs_eq (P ^ 2 - Q) with h | h <;> rw [hU3_int] at h <;>
            · have hP2_neg : P ^ 2 < 0 := by omega
              nlinarith
  · have hspor := LucasSequence.biluHanrotVoutier_defective hU (by decide) (by decide) hdef5
    rw [Int.natAbs_of_nonneg hP.le] at hspor
    rcases LucasSequence.isSporadicDefective_five.mp hspor with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩ |
        ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩ | ⟨hP', hQ'⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
    all_goals
      exfalso
      first
      | (have h5Q : (5 : ℤ) ∣ Q := by rw [hQ']; decide
         exact absurd (lucasRank_eq_zero_of_dvd_Q hp5 h5Q ▸ hrank5) (by decide))
      | (have h5Q : ¬ (5 : ℤ) ∣ Q := by rw [hQ']; decide
         have hd := dvd_lucasSeqInt_lucasRank P (by decide) (coprime_natAbs_of_not_dvd hp5 h5Q)
         rw [hrank5, lucasSeqInt_eq_lucasPairFast_fst, hP', hQ'] at hd
         exact absurd hd (by decide))

/-- Positive-$P$ classification of $6$-multi-Catalan $\Delta$-regular Lucas sequences: for $P > 0$,
`IsMultiCatalan P Q 6` holds if and only if $(P, Q) \in \{(1, -1), (1, 2)\}$. -/
theorem isMultiCatalan_six_iff_pos {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q)
    (hP : 0 < P) :
    IsMultiCatalan P Q 6 ↔ (P = 1 ∧ Q = -1) ∨ (P = 1 ∧ Q = 2) :=
  ⟨isMultiCatalan_six_aux hU hP, fun h ↦ isMultiCatalan_of_isTableCMultiCatalan hU (by decide)
    ((isTableCMultiCatalan_of_pos hP).mpr (isTableCMultiCatalanPos_six.mpr h))⟩

/-- Classification of all $6$-multi-Catalan $\Delta$-regular Lucas sequences:
`IsMultiCatalan P Q 6` holds if and only if $|P| = 1$ and $Q \in \{-1, 2\}$. -/
theorem isMultiCatalan_six_iff {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q) :
    IsMultiCatalan P Q 6 ↔ P.natAbs = 1 ∧ (Q = -1 ∨ Q = 2) := by
  have hpos : ∀ {P' : ℤ}, LucasSequence.IsDeltaRegular P' Q → 0 < P' →
      (IsMultiCatalan P' Q 6 ↔ P'.natAbs = 1 ∧ (Q = -1 ∨ Q = 2)) := fun hU' hP' ↦ by
    rw [isMultiCatalan_six_iff_pos hU' hP']; omega
  rcases lt_trichotomy P 0 with hneg | rfl | hgt
  · have hU' := LucasSequence.isDeltaRegular_neg_left.mpr hU
    rw [← isMultiCatalan_neg_left hU.1.1 6, hpos hU' (by omega), Int.natAbs_neg]
  · exact absurd rfl hU.1.1.1
  · exact hpos hU hgt

/-- Integrality characterization at $l = 6$: for every $\Delta$-regular Lucas sequence $U(P, Q)$,
$C_{U,6}(n)$ is integral for all $n \ge 1$ except $(|P|, Q, n) = (1, -1, 5)$ if and only if
$|P| = 1$ and $Q \in \{-1, 2\}$. -/
theorem lucasnomialCatalan_six_all_except_iff {P Q : ℤ}
    (hU : LucasSequence.IsDeltaRegular P Q) :
    (∀ n : ℕ, 1 ≤ n → ¬ (P.natAbs = 1 ∧ Q = -1 ∧ n = 5) →
      ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q 6 n) ↔
      P.natAbs = 1 ∧ (Q = -1 ∨ Q = 2) := by
  refine ⟨fun h ↦ (isMultiCatalan_six_iff hU).mp ?_, fun h n _ hne ↦ ?_⟩
  · rw [isMultiCatalan_iff]
    refine Set.Finite.subset (s := ({5} : Set ℕ)) (by simp) fun n hn ↦ ?_
    rw [Set.mem_singleton_iff]
    by_contra hn5
    exact hn.2 (h n hn.1 fun ⟨_, _, h5⟩ ↦ hn5 h5)
  · have hC : IsTableCMultiCatalan 6 P Q := by
      rw [isTableCMultiCatalan_iff, isTableCMultiCatalanPos_six]
      rcases h with ⟨hP, rfl | rfl⟩ <;> [left; right] <;> exact ⟨by omega, rfl⟩
    rw [lucasnomialCatalan_int_iff_not_isTableCException hU (by decide) hC n,
      isTableCException_iff]
    rintro (⟨hpr, _, _⟩ | ⟨hpr, _, _⟩ | ⟨hP1, hQ1, _, hn5⟩)
    · exact absurd hpr (by decide)
    · exact absurd hpr (by decide)
    · exact hne ⟨hP1, hQ1, hn5⟩

end Papers.arxiv_2410_04857
