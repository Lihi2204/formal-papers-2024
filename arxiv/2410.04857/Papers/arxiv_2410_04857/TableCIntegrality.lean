module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Cera Da Conceição, "Multinomial
   Catalan Numbers and Lucas Analogues", arXiv:2410.04857 (v1), https://arxiv.org/abs/2410.04857
   (J. Integer Sequences 26 (2023) Article 23.9.7). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2410_04857.DyadicMultiCatalan

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Integrality and Exception Characterization for Table C Multi-Catalan Pairs

This module formalizes Lemma 25 (`\label{exceptions}`, `main.tex` lines 848–907) of Joaquim Cera
Da Conceição, *"Multinomial Catalan Numbers and Lucas Analogues"* (`arXiv:2410.04857v1`), under
standard Lean axioms: for every $\Delta$-regular Lucas sequence $U(P, Q)$ and $l \ge 2$ in Table C
(`IsTableCMultiCatalan l P Q`), $C_{U,l}(n)$ is an integer if and only if
`¬ IsTableCException l P Q n`, so $C_{U,l}(n) \in \mathbb{Z}$ for all $n \ge l$ and $U$ is
$l$-multi-Catalan.

## Main declarations

- `Papers.arxiv_2410_04857.lucasnomialCatalan_int_iff_not_isTableCException`: Lemma 25 exact
  integrality vs exception characterization for all `IsTableCMultiCatalan l P Q` pairs.
- `Papers.arxiv_2410_04857.lucasnomialCatalan_int_of_ge`: integrality for all $n \ge l$.
- `Papers.arxiv_2410_04857.isMultiCatalan_of_isTableCMultiCatalan`: every Table C pair is
  multi-Catalan.
-/

public section

namespace Papers.arxiv_2410_04857

private lemma coprime_natAbs_of_not_dvd {p : ℕ} {Q : ℤ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q) :
    Nat.Coprime p Q.natAbs :=
  hp.coprime_iff_not_dvd.mpr fun h ↦ hpQ (Int.dvd_natAbs.mp (Int.natCast_dvd_natCast.mpr h))

private lemma two_le_lucasRank_of_not_dvd {P Q : ℤ} {p : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) : 2 ≤ lucasRank P Q p := by
  have hcop := coprime_natAbs_of_not_dvd hp hpQ
  have hpos := lucasRank_pos P hp.one_lt.le hcop
  by_contra! hlt
  have hd := dvd_lucasSeqInt_lucasRank P hp.one_lt.le hcop
  rw [show lucasRank P Q p = 1 by omega, lucasSeqInt_one] at hd
  exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)

private lemma lucasRank_prime_ne_one (P Q : ℤ) {p : ℕ} (hp : p.Prime) :
    lucasRank P Q p ≠ 1 := by
  by_cases hpQ : (p : ℤ) ∣ Q
  · rw [lucasRank_eq_zero_of_dvd_Q hp hpQ]; decide
  · have := two_le_lucasRank_of_not_dvd (P := P) hp hpQ; omega

private lemma padicValInt_eq_one_of_dvd_not_sq {p : ℕ} {x : ℤ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ x) (hnsq : ¬ (p : ℤ) ^ 2 ∣ x) : padicValInt p x = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hx : x ≠ 0 := fun h0 ↦ hnsq (h0 ▸ dvd_zero _)
  have h1 : 1 ≤ padicValInt p x :=
    ((padicValInt_dvd_iff 1 x).mp (by simpa only [pow_one] using hdvd)).resolve_left hx
  have h2 : ¬ 2 ≤ padicValInt p x := fun hge ↦
    hnsq ((padicValInt_dvd_iff 2 x).mpr (Or.inr hge))
  omega

private lemma not_dvd_both_of_isCoprime {P Q : ℤ} (hcop : IsCoprime P Q) {p : ℕ} (hp : p.Prime)
    (hP : (p : ℤ) ∣ P) (hQ : (p : ℤ) ∣ Q) : False :=
  hp.not_dvd_one (Int.natCast_dvd_natCast.mp (hcop.isUnit_of_dvd' hP hQ).dvd)

private lemma not_dvd_den_of_lemma24_rank {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p l n : ℕ} (hp : p.Prime) (hpQ : ¬ (p : ℤ) ∣ Q)
    (hρ_ge : p - 1 ≤ lucasRank P Q p)
    (hval : padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) = 1)
    (hl_lo : max (lucasRank P Q p) p ≤ l) (hl_hi : l < 2 * lucasRank P Q p)
    (hexc : ¬ (n = lucasRank P Q p - 1 ∧
      ((lucasRank P Q p = p ∧ l = p) ∨ (lucasRank P Q p = p - 1 ∧ l = p)))) :
    ¬ p ∣ (lucasnomialCatalan P Q l n).den := by
  by_cases hdvd_n : (p : ℤ) ∣ lucasSeqInt P Q (n + 1)
  · obtain ⟨lam, j, hlam, hp_lam, rfl⟩ := exists_param_of_dvd_lucasSeqInt hp hpQ hdvd_n
    exact not_dvd_den_lucasnomialCatalan_of_pred_prime_le_rank hU hp hpQ hρ_ge hval hl_lo hl_hi
      hlam hp_lam hexc
  · rw [not_dvd_den_lucasnomialCatalan_iff hU hp]
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValInt.eq_zero_of_not_dvd hdvd_n, mul_zero]; exact Nat.zero_le _

private lemma tableC_three_pos_int_iff {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q)
    (hprod : (∏ k ∈ Finset.Icc 2 3, (lucasPairFast P Q k).1) ∣ (210 : ℤ) ^ 4)
    (hno57 : ¬ (5 : ℤ) ∣ (∏ k ∈ Finset.Icc 2 3, (lucasPairFast P Q k).1) ∧
      ¬ (7 : ℤ) ∣ (∏ k ∈ Finset.Icc 2 3, (lucasPairFast P Q k).1))
    (hn4P : ¬ (4 : ℤ) ∣ P) (hn4U3 : ¬ (4 : ℤ) ∣ (P ^ 2 - Q))
    (hn9P : ¬ (9 : ℤ) ∣ P) (hn9U3 : ¬ (9 : ℤ) ∣ (P ^ 2 - Q)) (n : ℕ) :
    (∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q 3 n) ↔ ¬ IsTableCException 3 P Q n := by
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hp3 : Nat.Prime 3 := Nat.prime_three
  refine ⟨fun hint hexc ↦ ?_, fun hne ↦ ?_⟩
  · rcases isTableCException_iff.mp hexc with ⟨_, hdisc, rfl⟩ | ⟨_, hrank3, rfl⟩ | ⟨_, _, h36, _⟩
    · have h3Q : ¬ (3 : ℤ) ∣ Q := fun hQ ↦ by
        have hP2 : (3 : ℤ) ∣ P ^ 2 := by
          have h := dvd_add hdisc (dvd_mul_of_dvd_right hQ 4); rwa [sub_add_cancel] at h
        exact not_dvd_both_of_isCoprime hU.1.2 hp3
          ((Nat.prime_iff_prime_int.mp hp3).dvd_of_dvd_pow hP2) hQ
      have h3U3 : (3 : ℤ) ∣ P ^ 2 - Q := by
        have h := dvd_add hdisc (dvd_mul_right 3 Q)
        rwa [show P ^ 2 - 4 * Q + 3 * Q = P ^ 2 - Q by ring] at h
      have h3P : ¬ (3 : ℤ) ∣ P := fun hP ↦ by
        have hQ : (3 : ℤ) ∣ Q := by
          have h := dvd_sub (dvd_pow hP two_ne_zero) h3U3; rwa [sub_sub_cancel] at h
        exact not_dvd_both_of_isCoprime hU.1.2 hp3 hP hQ
      have hrank : lucasRank P Q 3 = 3 := lucasRank_eq_three_of_dvd_U3 hp3 h3Q h3P h3U3
      have hv : padicValInt 3 (lucasSeqInt P Q (lucasRank P Q 3)) = 1 := by
        rw [hrank, lucasSeqInt_three]; exact padicValInt_eq_one_of_dvd_not_sq hp3 h3U3 hn9U3
      have hnot := lucasnomialCatalan_rank_sub_one_not_int_of_exception hU.1.1 hp3 h3Q hv
        (Or.inl ⟨hrank, rfl⟩)
      rw [hrank] at hnot; exact hnot hint
    · have h3Q : ¬ (3 : ℤ) ∣ Q := fun hQ ↦ by
        rw [lucasRank_eq_zero_of_dvd_Q hp3 hQ] at hrank3; cases hrank3
      have h3P : (3 : ℤ) ∣ P := by
        have hd := dvd_lucasSeqInt_lucasRank P hp3.one_lt.le (coprime_natAbs_of_not_dvd hp3 h3Q)
        rwa [hrank3, lucasSeqInt_two] at hd
      have hv : padicValInt 3 (lucasSeqInt P Q (lucasRank P Q 3)) = 1 := by
        rw [hrank3, lucasSeqInt_two]; exact padicValInt_eq_one_of_dvd_not_sq hp3 h3P hn9P
      have hnot := lucasnomialCatalan_rank_sub_one_not_int_of_exception hU.1.1 hp3 h3Q hv
        (Or.inr ⟨hrank3, rfl⟩)
      rw [hrank3] at hnot; exact hnot hint
    · cases h36
  · have h23_eq : ∏ k ∈ Finset.Icc 2 3, (lucasPairFast P Q k).1 = P * (P ^ 2 - Q) := by
      rw [show Finset.Icc 2 3 = ({2, 3} : Finset ℕ) by decide, Finset.prod_pair (by decide),
        ← lucasSeqInt_eq_lucasPairFast_fst, ← lucasSeqInt_eq_lucasPairFast_fst,
        lucasSeqInt_two, lucasSeqInt_three]
    refine int_of_2357 hU hprod (fun hpQ hd ↦ ?_) (fun hpQ hd ↦ ?_)
      (fun _ hd ↦ absurd hd hno57.1) (fun _ hd ↦ absurd hd hno57.2)
    · rw [h23_eq] at hd
      rcases (Nat.prime_iff_prime_int.mp hp2).dvd_or_dvd hd with h2P | h2U3
      · have hrank : lucasRank P Q 2 = 2 := lucasRank_eq_two_of_dvd_P hp2 h2P hpQ
        have hv : padicValInt 2 (lucasSeqInt P Q (lucasRank P Q 2)) = 1 := by
          rw [hrank, lucasSeqInt_two]; exact padicValInt_eq_one_of_dvd_not_sq hp2 h2P hn4P
        exact not_dvd_den_of_lemma24_rank hU.1.1 hp2 hpQ (by omega) hv (by omega)
          (by omega) (by omega)
      · have h2P : ¬ (2 : ℤ) ∣ P := fun hP ↦ by
          have hQ : (2 : ℤ) ∣ Q := by
            have h := dvd_sub (dvd_pow hP two_ne_zero) h2U3; rwa [sub_sub_cancel] at h
          exact not_dvd_both_of_isCoprime hU.1.2 hp2 hP hQ
        have hrank : lucasRank P Q 2 = 3 := lucasRank_two_of_not_dvd_P h2P hpQ
        have hv : padicValInt 2 (lucasSeqInt P Q (lucasRank P Q 2)) = 1 := by
          rw [hrank, lucasSeqInt_three]; exact padicValInt_eq_one_of_dvd_not_sq hp2 h2U3 hn4U3
        exact not_dvd_den_of_lemma24_rank hU.1.1 hp2 hpQ (by omega) hv (by omega)
          (by omega) (by omega)
    · rw [h23_eq] at hd
      rcases (Nat.prime_iff_prime_int.mp hp3).dvd_or_dvd hd with h3P | h3U3
      · have hrank : lucasRank P Q 3 = 2 := lucasRank_eq_two_of_dvd_P hp3 h3P hpQ
        have hv : padicValInt 3 (lucasSeqInt P Q (lucasRank P Q 3)) = 1 := by
          rw [hrank, lucasSeqInt_two]; exact padicValInt_eq_one_of_dvd_not_sq hp3 h3P hn9P
        have hn1 : n ≠ 1 := fun hn_eq ↦ hne (isTableCException_iff.mpr (Or.inr (Or.inl
          ⟨hp3, hrank, hn_eq⟩)))
        exact not_dvd_den_of_lemma24_rank hU.1.1 hp3 hpQ (by omega) hv (by omega)
          (by omega) (by omega)
      · have h3P : ¬ (3 : ℤ) ∣ P := fun hP ↦ by
          have hQ : (3 : ℤ) ∣ Q := by
            have h := dvd_sub (dvd_pow hP two_ne_zero) h3U3; rwa [sub_sub_cancel] at h
          exact not_dvd_both_of_isCoprime hU.1.2 hp3 hP hQ
        have hrank : lucasRank P Q 3 = 3 := lucasRank_eq_three_of_dvd_U3 hp3 hpQ h3P h3U3
        have hv : padicValInt 3 (lucasSeqInt P Q (lucasRank P Q 3)) = 1 := by
          rw [hrank, lucasSeqInt_three]; exact padicValInt_eq_one_of_dvd_not_sq hp3 h3U3 hn9U3
        have hdisc : (3 : ℤ) ∣ P ^ 2 - 4 * Q := by
          have h := dvd_sub h3U3 (dvd_mul_right 3 Q)
          rwa [show P ^ 2 - Q - 3 * Q = P ^ 2 - 4 * Q by ring] at h
        have hn2 : n ≠ 2 := fun hn_eq ↦ hne (isTableCException_iff.mpr (Or.inl
          ⟨hp3, hdisc, hn_eq⟩))
        exact not_dvd_den_of_lemma24_rank hU.1.1 hp3 hpQ (by omega) hv (by omega)
          (by omega) (by omega)

/-- For every $\Delta$-regular Lucas sequence $U(P, Q)$, integer $l \ge 2$ satisfying
`IsTableCMultiCatalan l P Q`, and $n \in \mathbb{N}$, $C_{U,l}(n)$ is an integer if and only if
`¬ IsTableCException l P Q n`. -/
theorem lucasnomialCatalan_int_iff_not_isTableCException {P Q : ℤ} {l : ℕ}
    (hU : LucasSequence.IsDeltaRegular P Q) (hl : 2 ≤ l) (hC : IsTableCMultiCatalan l P Q)
    (n : ℕ) :
    (∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n) ↔ ¬ IsTableCException l P Q n := by
  suffices hpos : ∀ {P Q : ℤ}, LucasSequence.IsDeltaRegular P Q → 0 < P →
      IsTableCMultiCatalanPos l P Q →
      ((∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n) ↔ ¬ IsTableCException l P Q n) by
    rcases lt_trichotomy P 0 with hneg | rfl | hgt
    · have hU' : LucasSequence.IsDeltaRegular (-P) Q := LucasSequence.isDeltaRegular_neg_left.mpr hU
      have hC' : IsTableCMultiCatalanPos l (-P) Q :=
        (isTableCMultiCatalan_of_pos (by omega)).mp ((isTableCMultiCatalan_neg_left l P Q).mpr hC)
      rw [← exists_int_cast_eq_lucasnomialCatalan_neg_left hU.1.1,
        ← isTableCException_neg_left l P Q n]
      exact hpos hU' (by omega) hC'
    · exact absurd rfl hU.1.1.1
    · exact hpos hU hgt ((isTableCMultiCatalan_of_pos hgt).mp hC)
  clear hU hC P Q
  intro P Q hU hP hC
  rcases isTableCMultiCatalanPos_iff.mp hC with
      ⟨rfl, h2⟩ | ⟨rfl, h3⟩ | ⟨rfl, h4⟩ | ⟨rfl, h5⟩ | ⟨rfl, h6⟩ | ⟨rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl⟩
  · rcases h2 with ⟨rfl, _⟩ | ⟨rfl, h2Q, _⟩
    · have hno_exc : ¬ IsTableCException 2 1 Q n := by
        rw [isTableCException_iff]
        rintro (⟨_, hd, _⟩ | ⟨_, hr, _⟩ | ⟨_, _, h26, _⟩)
        · exact (show ¬ (2 : ℤ) ∣ 1 ^ 2 - 4 * Q by omega) hd
        · exact lucasRank_prime_ne_one 1 Q Nat.prime_two hr
        · cases h26
      simp only [hno_exc, not_false_eq_true, iff_true,
        exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den]
      intro p hp
      by_cases hpQ : (p : ℤ) ∣ Q
      · exact not_dvd_den_of_dvd_Q hU.1 hp hpQ 2 n
      · refine not_dvd_den_lucasnomialCatalan_of_lt_lucasRank hU.1.1 hp hpQ ?_ n
        have h2ρ := two_le_lucasRank_of_not_dvd (P := 1) hp hpQ
        by_contra! hle
        have hd := dvd_lucasSeqInt_lucasRank 1 hp.one_lt.le (coprime_natAbs_of_not_dvd hp hpQ)
        rw [show lucasRank 1 Q p = 2 by omega, lucasSeqInt_two] at hd
        exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hd)
    · have hexc_iff : IsTableCException 2 2 Q n ↔ n = 1 := by
        rw [isTableCException_iff]
        refine ⟨?_, fun hn1 ↦ Or.inl ⟨Nat.prime_two, ⟨2 - 2 * Q, by ring⟩, hn1⟩⟩
        rintro (⟨_, _, rfl⟩ | ⟨_, hr, _⟩ | ⟨_, _, h26, _⟩)
        · rfl
        · exact absurd hr (lucasRank_prime_ne_one 2 Q Nat.prime_two)
        · cases h26
      rw [hexc_iff]
      have hrank2 : lucasRank 2 Q 2 = 2 := lucasRank_eq_two_of_dvd_P Nat.prime_two dvd_rfl h2Q
      have hv2 : padicValInt 2 (lucasSeqInt 2 Q (lucasRank 2 Q 2)) = 1 := by
        rw [hrank2, lucasSeqInt_two]
        exact padicValInt_eq_one_of_dvd_not_sq Nat.prime_two dvd_rfl (by decide)
      refine ⟨fun hint hn1 ↦ ?_, fun hn1 ↦ ?_⟩
      · subst hn1
        have hnot := lucasnomialCatalan_rank_sub_one_not_int_of_exception hU.1.1 Nat.prime_two
          h2Q hv2 (Or.inl ⟨hrank2, rfl⟩)
        rw [hrank2] at hnot; exact hnot hint
      · rw [exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den]
        intro p hp
        by_cases hpQ : (p : ℤ) ∣ Q
        · exact not_dvd_den_of_dvd_Q hU.1 hp hpQ 2 n
        · by_cases hp_eq2 : p = 2
          · subst hp_eq2
            exact not_dvd_den_of_lemma24_rank hU.1.1 Nat.prime_two h2Q (by omega) hv2
              (by omega) (by omega) (by omega)
          · refine not_dvd_den_lucasnomialCatalan_of_lt_lucasRank hU.1.1 hp hpQ ?_ n
            have h2ρ := two_le_lucasRank_of_not_dvd (P := 2) hp hpQ
            by_contra! hle
            have hd := dvd_lucasSeqInt_lucasRank 2 hp.one_lt.le (coprime_natAbs_of_not_dvd hp hpQ)
            rw [show lucasRank 2 Q p = 2 by omega, lucasSeqInt_two] at hd
            exact hp_eq2 ((Nat.dvd_prime Nat.prime_two).mp (Int.natCast_dvd_natCast.mp hd)
              |>.resolve_left hp.ne_one)
  · rcases h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact tableC_three_pos_int_iff hU (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) n
  · have hno_exc : ¬ IsTableCException 4 P Q n := by
      rw [isTableCException_iff]
      rintro (⟨hpr, _, _⟩ | ⟨hpr, _, _⟩ | ⟨_, _, h46, _⟩)
      · exact absurd hpr (by decide)
      · exact absurd hpr (by decide)
      · cases h46
    simp only [hno_exc, not_false_eq_true, iff_true]
    rcases h4 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact int_of_2357 hU (by decide)
        (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 3) (by decide) (by omega))
        (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 4) (by decide) (by omega))
        (fun _ h ↦ absurd h (by decide)) (fun _ h ↦ absurd h (by decide))
    · exact int_of_2357 hU (by decide) (fun h _ ↦ absurd (by decide) h)
        (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 4) (by decide) (by omega))
        (fun _ h ↦ absurd h (by decide)) (fun _ h ↦ absurd h (by decide))
  · rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hrank5 : lucasRank 1 (-1) 5 = 5 := lucasRank_fib_and_pell.2.1
      have hexc_iff : IsTableCException 5 1 (-1) n ↔ n = 4 := by
        rw [isTableCException_iff, hrank5]
        refine ⟨?_, fun hn4 ↦ Or.inl ⟨by decide, by decide, hn4⟩⟩
        rintro (⟨_, _, rfl⟩ | ⟨_, h54, _⟩ | ⟨_, _, h56, _⟩) <;> [rfl; cases h54; cases h56]
      rw [hexc_iff]
      refine ⟨fun hint hn4 ↦ not_int_at_exc_by_lemma24 hU.1.1 (p := 5) (ρ := 5) (by decide) hn4
          (Or.inl ⟨rfl, rfl⟩) hint,
        fun hn4 ↦ int_of_2357 hU (by decide)
          (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 3) (by decide) (by omega))
          (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 4) (by decide) (by omega))
          (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 5) (by decide) (by omega))
          (fun _ h ↦ absurd h (by decide))⟩
    · have hrank5 : lucasRank 1 2 5 = 6 :=
        lucasRank_eq_of_first_dvd (by decide) (by decide) (by decide) (by decide) (by decide)
      have hno_exc : ¬ IsTableCException 5 1 2 n := by
        rw [isTableCException_iff, hrank5]
        rintro (⟨_, hd, _⟩ | ⟨_, h64, _⟩ | ⟨_, _, h56, _⟩) <;>
          [exact absurd hd (by decide); cases h64; cases h56]
      simp only [hno_exc, not_false_eq_true, iff_true]
      exact int_of_2357 hU (by decide) (fun h _ ↦ absurd (by decide) h)
        (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 4) (by decide) (by omega))
        (fun _ h ↦ absurd h (by decide)) (fun _ h ↦ absurd h (by decide))
    · have hrank5 : lucasRank 1 3 5 = 4 :=
        lucasRank_eq_of_first_dvd (by decide) (by decide) (by decide) (by decide) (by decide)
      have hexc_iff : IsTableCException 5 1 3 n ↔ n = 3 := by
        rw [isTableCException_iff, hrank5]
        refine ⟨?_, fun hn3 ↦ Or.inr (Or.inl ⟨by decide, rfl, hn3⟩)⟩
        rintro (⟨_, hd, _⟩ | ⟨_, _, rfl⟩ | ⟨_, _, h56, _⟩) <;>
          [exact absurd hd (by decide); rfl; cases h56]
      rw [hexc_iff]
      refine ⟨fun hint hn3 ↦ not_int_at_exc_by_lemma24 hU.1.1 (p := 5) (ρ := 4) (by decide) hn3
          (Or.inr ⟨rfl, rfl⟩) hint,
        fun hn3 ↦ int_of_2357 hU (by decide)
          (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 3) (by decide) (by omega))
          (fun h _ ↦ absurd (by decide) h)
          (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 4) (by decide) (by omega))
          (fun _ h ↦ absurd h (by decide))⟩
  · rcases h6 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hexc_iff : IsTableCException 6 1 (-1) n ↔ n = 5 := by
        rw [isTableCException_iff]
        refine ⟨?_, fun hn5 ↦ Or.inr (Or.inr ⟨rfl, rfl, rfl, hn5⟩)⟩
        rintro (⟨hpr, _, _⟩ | ⟨hpr, _, _⟩ | ⟨_, _, _, rfl⟩) <;>
          [exact absurd hpr (by decide); exact absurd hpr (by decide); rfl]
      rw [hexc_iff]
      refine ⟨fun hint ↦ (fib_six_two_den n).mp
          ((exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den 1 (-1) 6 n).mp hint 2
            Nat.prime_two),
        fun hn5 ↦ int_of_2357 hU (by decide) (fun _ _ ↦ (fib_six_two_den n).mpr hn5)
          (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 4) (by decide) (by omega))
          (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 5) (by decide) (by omega))
          (fun _ h ↦ absurd h (by decide))⟩
    · have hno_exc : ¬ IsTableCException 6 1 2 n := by
        rw [isTableCException_iff]
        rintro (⟨hpr, _, _⟩ | ⟨hpr, _, _⟩ | ⟨_, h2m1, _, _⟩) <;>
          [exact absurd hpr (by decide); exact absurd hpr (by decide); cases h2m1]
      simp only [hno_exc, not_false_eq_true, iff_true]
      exact int_of_2357 hU (by decide) (fun h _ ↦ absurd (by decide) h)
        (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 4) (by decide) (by omega))
        (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 6) (by decide) (by omega))
        (fun _ h ↦ absurd h (by decide))
  · have hrank7 : lucasRank 1 2 7 = 7 :=
      lucasRank_eq_of_first_dvd (by decide) (by decide) (by decide) (by decide) (by decide)
    have hexc_iff : IsTableCException 7 1 2 n ↔ n = 6 := by
      rw [isTableCException_iff, hrank7]
      refine ⟨?_, fun hn6 ↦ Or.inl ⟨by decide, by decide, hn6⟩⟩
      rintro (⟨_, _, rfl⟩ | ⟨_, h76, _⟩ | ⟨_, _, h76, _⟩) <;> [rfl; cases h76; cases h76]
    rw [hexc_iff]
    refine ⟨fun hint hn6 ↦ not_int_at_exc_by_lemma24 hU.1.1 (p := 7) (ρ := 7) (by decide) hn6
        (Or.inl ⟨rfl, rfl⟩) hint,
      fun hn6 ↦ int_of_2357 hU (by decide) (fun h _ ↦ absurd (by decide) h)
        (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 4) (by decide) (by omega))
        (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 6) (by decide) (by omega))
        (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 7) (by decide) (by omega))⟩
  · have hno_exc : ¬ IsTableCException 8 1 2 n := by
      rw [isTableCException_iff]
      rintro (⟨hpr, _, _⟩ | ⟨hpr, _, _⟩ | ⟨_, _, h86, _⟩) <;>
        [exact absurd hpr (by decide); exact absurd hpr (by decide); cases h86]
    simp only [hno_exc, not_false_eq_true, iff_true]
    exact int_of_2357 hU (by decide) (fun h _ ↦ absurd (by decide) h)
      (fun _ _ ↦ one_two_eight_three_den n)
      (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 6) (by decide) (by omega))
      (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 7) (by decide) (by omega))

/-- For every $\Delta$-regular Lucas sequence $U(P, Q)$ and $l \ge 2$ satisfying
`IsTableCMultiCatalan l P Q`, $C_{U,l}(n)$ is an integer for every $n \ge l$. -/
theorem lucasnomialCatalan_int_of_ge {P Q : ℤ} {l n : ℕ}
    (hU : LucasSequence.IsDeltaRegular P Q) (hl : 2 ≤ l) (hC : IsTableCMultiCatalan l P Q)
    (hln : l ≤ n) :
    ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n := by
  rw [lucasnomialCatalan_int_iff_not_isTableCException hU hl hC n, isTableCException_iff]
  rintro (⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, rfl, rfl⟩) <;> omega

/-- Every $\Delta$-regular Lucas sequence $U(P, Q)$ with $l \ge 2$ satisfying
`IsTableCMultiCatalan l P Q` is multi-Catalan. -/
theorem isMultiCatalan_of_isTableCMultiCatalan {P Q : ℤ} {l : ℕ}
    (hU : LucasSequence.IsDeltaRegular P Q) (hl : 2 ≤ l) (hC : IsTableCMultiCatalan l P Q) :
    IsMultiCatalan P Q l := by
  rw [isMultiCatalan_iff]
  refine Set.Finite.subset (Set.finite_Iio l) fun n hn ↦ ?_
  rw [Set.mem_Iio]
  by_contra! hge
  exact hn.2 (lucasnomialCatalan_int_of_ge hU hl hC hge)

end Papers.arxiv_2410_04857
