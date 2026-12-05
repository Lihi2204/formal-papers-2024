module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joaquim Cera Da Conceição, "Multinomial
   Catalan Numbers and Lucas Analogues", arXiv:2410.04857 (v1), https://arxiv.org/abs/2410.04857
   (J. Integer Sequences 26 (2023) Article 23.9.7). Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2410_04857.TableCMultiCatalan

import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Dyadic `l = 2ρ` Exceptions and Omitted `l = 4` Multi-Catalan Pairs

This module proves the prime-denominator bounds for the $l = 2\rho$ cases lying outside Lemma 24:
$(U(1, -1), l = 6, p = 2)$, $(U(1, 2), l = 8, p = 3)$, and $(U(\pm 2, Q), l = 4, p = 2)$ for odd
$Q$. In particular, it establishes that the $\Delta$-regular
Lucas sequences $U(\pm 2, 3)$ and $U(\pm 2, 5)$ satisfy $C_{U,4}(n) \in \mathbb{Z}$ for all
$n \notin \{1, 3\}$ and are therefore multi-Catalan at $l = 4$ despite being omitted from
Theorem 27(1) and Table C (`\label{TheTHM}`, `main.tex` lines 991–995, line 1150)
of Joaquim Cera Da Conceição, *"Multinomial Catalan Numbers and Lucas Analogues"*
(`arXiv:2410.04857v1`).

## Main declarations

- `Papers.arxiv_2410_04857.not_dvd_den_of_dvd_Q`,
  `Papers.arxiv_2410_04857.not_dvd_den_by_lemma24`,
  `Papers.arxiv_2410_04857.not_int_at_exc_by_lemma24`,
  `Papers.arxiv_2410_04857.prime_mem_2357_of_rank_le`,
  `Papers.arxiv_2410_04857.int_of_2357`: shared Lemma 24 denominator and $\{2, 3, 5, 7\}$-factor
  reduction lemmas for Table C and $l = 4$ integrality proofs.
- `Papers.arxiv_2410_04857.fib_six_two_den`,
  `Papers.arxiv_2410_04857.one_two_eight_three_den`: $2$-adic denominator criterion for
  $C_{F,6}(n)$ and $3$-adic denominator-freeness of $C_{U(1,2),8}(n)$.
- `Papers.arxiv_2410_04857.lucasnomialCatalan_four_two_three_five_int_iff`,
  `Papers.arxiv_2410_04857.isMultiCatalan_two_three_four`,
  `Papers.arxiv_2410_04857.isMultiCatalan_two_five_four`,
  `Papers.arxiv_2410_04857.theorem27_four_counterexample`: integrality at $n \notin \{1, 3\}$
  and multi-Catalan witnesses for $U(\pm 2, 3)$ and $U(\pm 2, 5)$ at $l = 4$.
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

private lemma padicValInt_eq_one_of_dvd_not_sq {p : ℕ} {x : ℤ} (hp : p.Prime)
    (hdvd : (p : ℤ) ∣ x) (hnsq : ¬ (p : ℤ) ^ 2 ∣ x) : padicValInt p x = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hx : x ≠ 0 := fun h0 ↦ hnsq (h0 ▸ dvd_zero _)
  have h1 : 1 ≤ padicValInt p x :=
    ((padicValInt_dvd_iff 1 x).mp (by simpa only [pow_one] using hdvd)).resolve_left hx
  have h2 : ¬ 2 ≤ padicValInt p x := fun hge ↦
    hnsq ((padicValInt_dvd_iff 2 x).mpr (Or.inr hge))
  omega

private lemma one_le_multiplicity_of_dvd {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) (hd : p ∣ a) :
    1 ≤ padicValNat p a := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le ha, pow_one]
  exact hd

private lemma two_le_padicValNat_two_of_four_dvd {a : ℕ} (ha : a ≠ 0) (hd : 4 ∣ a) :
    2 ≤ padicValNat 2 a := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Nat.padicValNat_def, ← multiplicity_dvd_iff_le ha]
  exact hd

private lemma padicValInt_eq_of_pow_dvd {p a : ℕ} {x : ℤ} (hp : p.Prime) (hx : x ≠ 0)
    (hd : (p : ℤ) ^ a ∣ x) (hnd : ¬ (p : ℤ) ^ (a + 1) ∣ x) : padicValInt p x = a := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : a ≤ padicValInt p x := ((padicValInt_dvd_iff a x).mp hd).resolve_left hx
  have h2 : ¬ a + 1 ≤ padicValInt p x := fun h ↦
    hnd ((padicValInt_dvd_iff (a + 1) x).mpr (Or.inr h))
  omega

private lemma sum_Icc_four (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 4, f i = f 1 + f 2 + f 3 + f 4 := by
  rw [show Finset.Icc 1 4 = ({1, 2, 3, 4} : Finset ℕ) by decide]; simp [add_assoc]

private lemma sum_Icc_six (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 6, f i = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 := by
  rw [show Finset.Icc 1 6 = ({1, 2, 3, 4, 5, 6} : Finset ℕ) by decide]; simp [add_assoc]

private lemma sum_Icc_eight (f : ℕ → ℕ) :
    ∑ i ∈ Finset.Icc 1 8, f i = f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 := by
  rw [show Finset.Icc 1 8 = ({1, 2, 3, 4, 5, 6, 7, 8} : Finset ℕ) by decide]; simp [add_assoc]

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

private lemma one_le_baseCarries_two_self {a : ℕ} (ha : 1 ≤ a) : 1 ≤ baseCarries 2 a a := by
  rw [baseCarries_of_two_le (by decide)]
  set k := Nat.log 2 a
  have hpow_le : 2 ^ k ≤ a := Nat.pow_log_le_self 2 (by omega)
  have hlt_pow : a < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) a
  have h2pow_le : 2 ^ (k + 1) ≤ a + a := by rw [pow_succ]; omega
  refine Finset.card_pos.mpr ⟨k + 1, Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr
    ⟨by omega, Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) h2pow_le)⟩, ?_⟩⟩
  rw [Nat.mod_eq_of_lt hlt_pow]; exact h2pow_le

private lemma two_le_baseCarries_two_sub_one_three_mul {lam : ℕ} (hlam : 5 ≤ lam)
    (hmod : lam % 4 = 1) : 2 ≤ baseCarries 2 (lam - 1) (3 * lam - 1) := by
  set a := lam - 1; set b := 3 * lam - 1
  have ha_ne : a ≠ 0 := by omega
  set s := multiplicity 2 a; set m := a.divMaxPow 2
  have hs_ge2 : 2 ≤ s := (multiplicity_dvd_iff_le ha_ne).mp (by omega)
  have ha_eq : 2 ^ s * m = a := Nat.pow_multiplicity_mul_divMaxPow 2 a
  have hm_pos : 1 ≤ m := Nat.pos_of_ne_zero fun h0 ↦ ha_ne (by rw [← ha_eq, h0, mul_zero])
  have hm_odd : ¬ 2 ∣ m := Nat.not_dvd_divMaxPow (by decide) ha_ne
  have h2s_ge4 : 4 ≤ 2 ^ s := Nat.pow_le_pow_right (by decide : 0 < 2) hs_ge2
  have hb_eq : b = 3 * m * 2 ^ s + 2 := by rw [show b = 3 * a + 2 by omega, ← ha_eq]; ring
  have hpow_le : 2 ^ (s + 2) ≤ a + b := by
    rw [show a + b = 4 * m * 2 ^ s + 2 by rw [← ha_eq, hb_eq]; ring,
      show s + 2 = s + 1 + 1 from rfl, pow_succ, pow_succ]; nlinarith
  have hlog : s + 2 ≤ Nat.log 2 (a + b) := Nat.le_log_of_pow_le (by decide) hpow_le
  rw [baseCarries_of_two_le (by decide)]
  set S := (Finset.Ico 1 (Nat.log 2 (a + b) + 1)).filter (fun i ↦ 2 ^ i ≤ a % 2 ^ i + b % 2 ^ i)
  have hs1 : s + 1 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_Ico]; refine ⟨⟨by omega, by omega⟩, ?_⟩
    have ha_mod : a % 2 ^ (s + 1) = 2 ^ s := by
      rw [← ha_eq, show m = 2 * (m / 2) + 1 by omega,
        show 2 ^ s * (2 * (m / 2) + 1) = 2 ^ s + 2 ^ (s + 1) * (m / 2) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
    have hb_mod : b % 2 ^ (s + 1) = 2 ^ s + 2 := by
      rw [hb_eq, show 3 * m = 2 * ((3 * m) / 2) + 1 by omega,
        show (2 * (3 * m / 2) + 1) * 2 ^ s + 2 = (2 ^ s + 2) + 2 ^ (s + 1) * (3 * m / 2) by ring,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ]; omega)]
    rw [ha_mod, hb_mod, pow_succ]; omega
  have hs2 : s + 2 ∈ S := by
    rw [Finset.mem_filter, Finset.mem_Ico]; refine ⟨⟨by omega, by omega⟩, ?_⟩
    set r := m % 4
    have hr : r = 1 ∨ r = 3 := by omega
    have ha_mod : a % 2 ^ (s + 2) = r * 2 ^ s := by
      rw [← ha_eq, show m = 4 * (m / 4) + r by omega,
        show 2 ^ s * (4 * (m / 4) + r) = r * 2 ^ s + 2 ^ (s + 2) * (m / 4) by ring,
        Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (by
          rw [pow_succ, pow_succ]
          rcases hr with hr1 | hr3
          · rw [hr1]; omega
          · rw [hr3]; omega)]
    have hb_mod : b % 2 ^ (s + 2) = (4 - r) * 2 ^ s + 2 := by
      rcases hr with hr1 | hr3
      · rw [hb_eq, show m = 4 * (m / 4) + 1 by omega, hr1,
          show 3 * (4 * (m / 4) + 1) * 2 ^ s + 2 =
            ((4 - 1) * 2 ^ s + 2) + 2 ^ (s + 2) * (3 * (m / 4)) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ, pow_succ]; omega)]
      · rw [hb_eq, show m = 4 * (m / 4) + 3 by omega, hr3,
          show 3 * (4 * (m / 4) + 3) * 2 ^ s + 2 =
            ((4 - 3) * 2 ^ s + 2) + 2 ^ (s + 2) * (3 * (m / 4) + 2) by ring,
          Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by rw [pow_succ, pow_succ]; omega)]
    rw [ha_mod, hb_mod, pow_succ, pow_succ]
    rcases hr with hr1 | hr3
    · rw [hr1]; omega
    · rw [hr3]; omega
  have hcard : ({s + 1, s + 2} : Finset ℕ).card = 2 := Finset.card_pair (by omega)
  refine hcard ▸ Finset.card_le_card fun x hx ↦ ?_
  rcases Finset.mem_insert.mp hx with rfl | hx'
  · exact hs1
  · exact (Finset.mem_singleton.mp hx') ▸ hs2

/-- Any prime `p ∣ Q` of a regular Lucas sequence never divides `(lucasnomialCatalan P Q l n).den`.
-/
theorem not_dvd_den_of_dvd_Q {P Q : ℤ} (hU : LucasSequence.IsRegular P Q) {p : ℕ}
    (hp : p.Prime) (hpQ : (p : ℤ) ∣ Q) (l n : ℕ) :
    ¬ p ∣ (lucasnomialCatalan P Q l n).den := by
  rw [not_dvd_den_lucasnomialCatalan_iff hU.1 hp]
  have hndvd : ¬ (p : ℤ) ∣ lucasSeqInt P Q (n + 1) := fun hd ↦
    (exists_pos_dvd_lucasSeqInt_iff hU hp).mp ⟨n + 1, Nat.succ_pos n, hd⟩ hpQ
  have : Fact p.Prime := ⟨hp⟩
  rw [padicValInt.eq_zero_of_not_dvd hndvd, mul_zero]
  exact Nat.zero_le _

/-- Certified Lemma 24 denominator-freeness at prime `p` with `p - 1 ≤ ρ` and `v_p(U_ρ) = 1`. -/
theorem not_dvd_den_by_lemma24 {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p ρ l n : ℕ}
    (hcert : p.Prime ∧ ¬ (p : ℤ) ∣ Q ∧ 1 ≤ ρ ∧ (p : ℤ) ∣ (lucasPairFast P Q ρ).1 ∧
      ¬ (p : ℤ) ^ 2 ∣ (lucasPairFast P Q ρ).1 ∧
      (∀ k ∈ Finset.Ico 1 ρ, ¬ (p : ℤ) ∣ (lucasPairFast P Q k).1) ∧
      p - 1 ≤ ρ ∧ max ρ p ≤ l ∧ l < 2 * ρ)
    (hexc : ¬ (n = ρ - 1 ∧ ((ρ = p ∧ l = p) ∨ (ρ = p - 1 ∧ l = p)))) :
    ¬ p ∣ (lucasnomialCatalan P Q l n).den := by
  obtain ⟨hp, hpQ, hρ1, hdvd, hnsq, hmin, hρ_ge, hl_lo, hl_hi⟩ := hcert
  have hrank : lucasRank P Q p = ρ := lucasRank_eq_of_first_dvd hp hpQ hρ1 hdvd hmin
  have hval : padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) = 1 := by
    rw [hrank, lucasSeqInt_eq_lucasPairFast_fst]
    exact padicValInt_eq_one_of_dvd_not_sq hp hdvd hnsq
  by_cases hdvd_n : (p : ℤ) ∣ lucasSeqInt P Q (n + 1)
  · obtain ⟨lam, j, hlam, hp_lam, rfl⟩ := exists_param_of_dvd_lucasSeqInt hp hpQ hdvd_n
    exact not_dvd_den_lucasnomialCatalan_of_pred_prime_le_rank hU hp hpQ (hrank ▸ hρ_ge) hval
      (hrank ▸ hl_lo) (hrank ▸ hl_hi) hlam hp_lam (hrank.symm ▸ hexc)
  · rw [not_dvd_den_lucasnomialCatalan_iff hU hp]
    have : Fact p.Prime := ⟨hp⟩
    rw [padicValInt.eq_zero_of_not_dvd hdvd_n, mul_zero]
    exact Nat.zero_le _

/-- Certified non-integrality at the Lemma 24 exceptional index `n = ρ - 1`. -/
theorem not_int_at_exc_by_lemma24 {P Q : ℤ} (hU : LucasSequence.IsNonDegenerate P Q)
    {p ρ l n : ℕ}
    (hcert : p.Prime ∧ ¬ (p : ℤ) ∣ Q ∧ 1 ≤ ρ ∧ (p : ℤ) ∣ (lucasPairFast P Q ρ).1 ∧
      ¬ (p : ℤ) ^ 2 ∣ (lucasPairFast P Q ρ).1 ∧
      (∀ k ∈ Finset.Ico 1 ρ, ¬ (p : ℤ) ∣ (lucasPairFast P Q k).1))
    (hn : n = ρ - 1) (hexc : (ρ = p ∧ l = p) ∨ (ρ = p - 1 ∧ l = p)) :
    ¬ ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n := by
  obtain ⟨hp, hpQ, hρ1, hdvd, hnsq, hmin⟩ := hcert
  have hrank : lucasRank P Q p = ρ := lucasRank_eq_of_first_dvd hp hpQ hρ1 hdvd hmin
  have hval : padicValInt p (lucasSeqInt P Q (lucasRank P Q p)) = 1 := by
    rw [hrank, lucasSeqInt_eq_lucasPairFast_fst]
    exact padicValInt_eq_one_of_dvd_not_sq hp hdvd hnsq
  rw [hn, ← hrank]
  exact lucasnomialCatalan_rank_sub_one_not_int_of_exception hU hp hpQ hval (hrank.symm ▸ hexc)

/-- Restricts primes with `lucasRank P Q p ≤ l` to `{2, 3, 5, 7}` when
`∏ k ∈ Icc 2 l, U_k ∣ 210 ^ 4`. -/
theorem prime_mem_2357_of_rank_le {P Q : ℤ} {p l : ℕ} (hp : p.Prime)
    (hpQ : ¬ (p : ℤ) ∣ Q) (hρ_le : lucasRank P Q p ≤ l)
    (hprod : (∏ k ∈ Finset.Icc 2 l, (lucasPairFast P Q k).1) ∣ (210 : ℤ) ^ 4) :
    ((p : ℤ) ∣ ∏ k ∈ Finset.Icc 2 l, (lucasPairFast P Q k).1) ∧
      (p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7) := by
  have h2ρ : 2 ≤ lucasRank P Q p := two_le_lucasRank_of_not_dvd hp hpQ
  have hmem : lucasRank P Q p ∈ Finset.Icc 2 l := Finset.mem_Icc.mpr ⟨h2ρ, hρ_le⟩
  have hd_term : (p : ℤ) ∣ (lucasPairFast P Q (lucasRank P Q p)).1 := by
    rw [← lucasSeqInt_eq_lucasPairFast_fst]
    exact dvd_lucasSeqInt_lucasRank P hp.one_lt.le (coprime_natAbs_of_not_dvd hp hpQ)
  have hd_prod : (p : ℤ) ∣ ∏ k ∈ Finset.Icc 2 l, (lucasPairFast P Q k).1 :=
    dvd_trans hd_term (Finset.dvd_prod_of_mem _ hmem)
  have hd210_int : (p : ℤ) ∣ 210 :=
    (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow (dvd_trans hd_prod hprod)
  have hd210 : p ∣ 2 * (3 * (5 * 7)) := Int.natCast_dvd_natCast.mp hd210_int
  refine ⟨hd_prod, ?_⟩
  rcases hp.dvd_mul.mp hd210 with h2 | h105
  · exact Or.inl ((Nat.dvd_prime Nat.prime_two).mp h2 |>.resolve_left hp.ne_one)
  · rcases hp.dvd_mul.mp h105 with h3 | h35
    · exact Or.inr (Or.inl ((Nat.dvd_prime Nat.prime_three).mp h3 |>.resolve_left hp.ne_one))
    · rcases hp.dvd_mul.mp h35 with h5 | h7
      · exact Or.inr (Or.inr (Or.inl
          ((Nat.dvd_prime (by decide)).mp h5 |>.resolve_left hp.ne_one)))
      · exact Or.inr (Or.inr (Or.inr
          ((Nat.dvd_prime (by decide)).mp h7 |>.resolve_left hp.ne_one)))

/-- Integrality reduction for `lucasnomialCatalan P Q l n` when all prime factors of
`∏ k ∈ Icc 2 l, U_k` lie in `{2, 3, 5, 7}`. -/
theorem int_of_2357 {P Q : ℤ} (hU : LucasSequence.IsDeltaRegular P Q) {l n : ℕ}
    (hprod : (∏ k ∈ Finset.Icc 2 l, (lucasPairFast P Q k).1) ∣ (210 : ℤ) ^ 4)
    (h2 : ¬ (2 : ℤ) ∣ Q → (2 : ℤ) ∣ ∏ k ∈ Finset.Icc 2 l, (lucasPairFast P Q k).1 →
      ¬ 2 ∣ (lucasnomialCatalan P Q l n).den)
    (h3 : ¬ (3 : ℤ) ∣ Q → (3 : ℤ) ∣ ∏ k ∈ Finset.Icc 2 l, (lucasPairFast P Q k).1 →
      ¬ 3 ∣ (lucasnomialCatalan P Q l n).den)
    (h5 : ¬ (5 : ℤ) ∣ Q → (5 : ℤ) ∣ ∏ k ∈ Finset.Icc 2 l, (lucasPairFast P Q k).1 →
      ¬ 5 ∣ (lucasnomialCatalan P Q l n).den)
    (h7 : ¬ (7 : ℤ) ∣ Q → (7 : ℤ) ∣ ∏ k ∈ Finset.Icc 2 l, (lucasPairFast P Q k).1 →
      ¬ 7 ∣ (lucasnomialCatalan P Q l n).den) :
    ∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q l n := by
  rw [exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den]
  intro p hp
  by_cases hpQ : (p : ℤ) ∣ Q
  · exact not_dvd_den_of_dvd_Q hU.1 hp hpQ l n
  · rcases lt_or_ge l (lucasRank P Q p) with hgt | hle
    · exact not_dvd_den_lucasnomialCatalan_of_lt_lucasRank hU.1.1 hp hpQ hgt n
    · obtain ⟨hd, hm⟩ := prime_mem_2357_of_rank_le hp hpQ hle hprod
      rcases hm with rfl | rfl | rfl | rfl
      · exact h2 hpQ hd
      · exact h3 hpQ hd
      · exact h5 hpQ hd
      · exact h7 hpQ hd

/-- For the Fibonacci sequence $U(1, -1)$ at $l = 6$, $2 \nmid \mathrm{den}(C_{F,6}(n))$ holds if
and only if $n \ne 5$. -/
theorem fib_six_two_den (n : ℕ) :
    ¬ 2 ∣ (lucasnomialCatalan 1 (-1) 6 n).den ↔ n ≠ 5 := by
  have hfib : LucasSequence.IsDeltaRegular 1 (-1) := LucasSequence.isDeltaRegular_fib
  have hnd : LucasSequence.IsNonDegenerate 1 (-1) := hfib.1.1
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hpQ : ¬ (2 : ℤ) ∣ -1 := by decide
  have hrank : lucasRank 1 (-1) 2 = 3 := lucasRank_fib_and_pell.1
  have hvU3 : padicValInt 2 (lucasSeqInt 1 (-1) 3) = 1 := by
    rw [lucasSeqInt_three]; exact padicValInt_eq_one_of_dvd_not_sq hp2 (by decide) (by decide)
  have hdel : lucasDyadicDelta 1 (-1) 2 = 1 := by
    rw [lucasDyadicDelta_two_of_not_dvd_P (-1) (by decide)]
    exact padicValInt_eq_one_of_dvd_not_sq hp2 (by decide) (by decide)
  suffices hmain : ∀ n : ℕ, (n = 5 → 2 ∣ (lucasnomialCatalan 1 (-1) 6 n).den) ∧
      (n ≠ 5 → ¬ 2 ∣ (lucasnomialCatalan 1 (-1) 6 n).den) by
    exact ⟨fun h h5 ↦ h ((hmain n).1 h5), (hmain n).2⟩
  intro n
  refine ⟨?_, ?_⟩
  · rintro rfl
    by_contra hndvd
    rw [not_dvd_den_lucasnomialCatalan_iff hnd hp2, padicValInt_centralLucasMultinomInt hnd hp2,
      sum_Icc_six] at hndvd
    have hden_v : padicValInt 2 (lucasSeqInt 1 (-1) 6) = 3 := by
      have hv := padicValInt_lucasSeqInt_param hnd hp2 hpQ (lam := 1) le_rfl (by decide) 1
      dsimp only at hv; rw [hrank, hvU3, lucasDyadicDeltaAt_of_pos _ _ _ (by decide), hdel] at hv
      exact hv
    have hpbi (i : ℕ) (hi1 : 1 ≤ i) (hi5 : i < 2 * lucasRank 1 (-1) 2) :=
      pv_binom_lam1_pos hnd hp2 hpQ (j := 1) (i := i) (by decide) hi1 hi5
    have h1 := hpbi 1 le_rfl (by rw [hrank]; decide)
    have h2 := hpbi 2 (by decide) (by rw [hrank]; decide)
    have h3 := hpbi 3 (by decide) (by rw [hrank]; decide)
    have h4 := hpbi 4 (by decide) (by rw [hrank]; decide)
    have h5 := hpbi 5 (by decide) (by rw [hrank]; decide)
    have h6 := pv_binom_lam1_two_rank hnd hp2 hpQ (j := 1) (by decide)
    dsimp only at h1 h2 h3 h4 h5 h6
    rw [hrank] at h1 h2 h3 h4 h5 h6
    obtain ⟨⟨pv1, pv2, pv3, pv4, pv5, _⟩, _⟩ := pv_small
    rw [hden_v] at hndvd
    simp only [hdel, hvU3, pv1, pv2, pv3, pv4, pv5, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceSub, Nat.reducePow, Nat.reduceLT, Nat.reduceEqDiff] at h1 h2 h3 h4 h5 h6 hndvd
    omega
  · intro hne5
    rw [not_dvd_den_lucasnomialCatalan_iff hnd hp2]
    by_cases hdvd : (2 : ℤ) ∣ lucasSeqInt 1 (-1) (n + 1)
    · obtain ⟨lam, j, hlam, h2_lam, rfl⟩ := exists_param_of_dvd_lucasSeqInt hp2 hpQ hdvd
      rw [padicValInt_lucasSeqInt_param hnd hp2 hpQ hlam h2_lam j,
        padicValInt_centralLucasMultinomInt hnd hp2, sum_Icc_six]
      rw [hrank] at hne5 ⊢
      rw [hvU3]
      simp only [Nat.reduceAdd]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · rw [lucasDyadicDeltaAt_zero]
        have hl1 := le_padicValInt_lucasBinomInt_le_rank hnd hp2 hpQ (lam := lam) (j := 0)
          (i := 1) hlam h2_lam le_rfl (by rw [hrank]; decide)
        have hl2 := le_padicValInt_lucasBinomInt_le_rank hnd hp2 hpQ (lam := lam) (j := 0)
          (i := 2) hlam h2_lam (by decide) (by rw [hrank]; decide)
        have hl4 := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hnd hp2 hpQ (lam := lam)
          (j := 0) (i := 4) hlam h2_lam (by rw [hrank]; decide) (by rw [hrank]; decide)
        have hl5 := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hnd hp2 hpQ (lam := lam)
          (j := 0) (i := 5) hlam h2_lam (by rw [hrank]; decide) (by rw [hrank]; decide)
        dsimp only at hl1 hl2 hl4 hl5
        rw [hrank, hvU3, lucasDyadicDeltaAt_zero] at hl1 hl2 hl4 hl5
        have hpv_3l : 1 ≤ padicValNat 2 (lam * 3 - 1) :=
          one_le_multiplicity_of_dvd hp2 (by omega) (by omega)
        have hpv_6l : 1 ≤ padicValNat 2 (lam * 6 - 1 - 1) :=
          one_le_multiplicity_of_dvd hp2 (by omega) (by omega)
        simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, or_true] at hl1 hl2 hl4 hl5
        omega
      · rw [lucasDyadicDeltaAt_of_pos _ _ _ hj, hdel]
        have hl1 := le_padicValInt_lucasBinomInt_le_rank hnd hp2 hpQ (lam := lam) (j := j)
          (i := 1) hlam h2_lam le_rfl (by rw [hrank]; decide)
        have hl2 := le_padicValInt_lucasBinomInt_le_rank hnd hp2 hpQ (lam := lam) (j := j)
          (i := 2) hlam h2_lam (by decide) (by rw [hrank]; decide)
        have hl3 := le_padicValInt_lucasBinomInt_le_rank hnd hp2 hpQ (lam := lam) (j := j)
          (i := 3) hlam h2_lam (by decide) (by rw [hrank])
        have hl4 := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hnd hp2 hpQ (lam := lam)
          (j := j) (i := 4) hlam h2_lam (by rw [hrank]; decide) (by rw [hrank]; decide)
        have hl5 := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hnd hp2 hpQ (lam := lam)
          (j := j) (i := 5) hlam h2_lam (by rw [hrank]; decide) (by rw [hrank]; decide)
        have hl6 := padicValInt_lucasBinomInt_eq_two_rank hnd hp2 hpQ (lam := lam) (j := j)
          hlam h2_lam
        dsimp only at hl1 hl2 hl3 hl4 hl5 hl6
        rw [hrank, hvU3, lucasDyadicDeltaAt_of_pos _ _ _ hj, hdel] at hl1 hl2 hl3 hl4 hl5
        rw [hrank] at hl6
        have hpv35 : 3 ≤ padicValNat 2 (lam * 3 - 1) + padicValNat 2 (lam * 5 - 1) := by
          rcases (by omega : lam % 4 = 1 ∨ lam % 4 = 3) with hm4 | hm4
          · have h_a := one_le_multiplicity_of_dvd hp2 (by omega) (show 2 ∣ lam * 3 - 1 by omega)
            have h_b := two_le_padicValNat_two_of_four_dvd (by omega)
              (show 4 ∣ lam * 5 - 1 by omega)
            omega
          · have h_a := two_le_padicValNat_two_of_four_dvd (by omega)
              (show 4 ∣ lam * 3 - 1 by omega)
            have h_b := one_le_multiplicity_of_dvd hp2 (by omega) (show 2 ∣ lam * 5 - 1 by omega)
            omega
        simp only [hj, hj.ne', Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, ↓reduceIte,
          true_or, Nat.sub_zero] at hl1 hl2 hl3 hl4 hl5 hl6
        rcases lt_or_eq_of_le (show 1 ≤ j by omega) with hj2 | rfl
        · have hpv7 : 1 ≤ padicValNat 2 (lam * 7 - 1) :=
            one_le_multiplicity_of_dvd hp2 (by omega) (by omega)
          simp only [hj2, ↓reduceIte] at hl6
          omega
        · have hlam_ge3 : 3 ≤ lam := by
            by_contra hlt3
            have hlam1 : lam = 1 := by omega
            exact hne5 (by rw [hlam1]; decide)
          have hc1 : 1 ≤ baseCarries 2 (lam - 1) (lam * 1 - 1) := by
            rw [mul_one]; exact one_le_baseCarries_two_self (by omega)
          omega
    · have : Fact (Nat.Prime 2) := ⟨hp2⟩
      rw [padicValInt.eq_zero_of_not_dvd hdvd, mul_zero]
      exact Nat.zero_le _

/-- For $U(1, 2)$ at $l = 8$, $3 \nmid \mathrm{den}(C_{U(1,2),8}(n))$ holds for every $n$. -/
theorem one_two_eight_three_den (n : ℕ) :
    ¬ 3 ∣ (lucasnomialCatalan 1 2 8 n).den := by
  have h12 : LucasSequence.IsDeltaRegular 1 2 :=
    LucasSequence.isDeltaRegular_of_one_lt_natAbs_Q (by decide)
      (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide)
  have hnd : LucasSequence.IsNonDegenerate 1 2 := h12.1.1
  have hp3 : Nat.Prime 3 := Nat.prime_three
  have hpQ : ¬ (3 : ℤ) ∣ 2 := by decide
  have hrank : lucasRank 1 2 3 = 4 :=
    lucasRank_eq_of_first_dvd hp3 hpQ (by decide) (by decide) (by decide)
  have hvU4 : padicValInt 3 (lucasSeqInt 1 2 4) = 1 := by
    rw [LucasSequence.lucasSeqInt_four]
    exact padicValInt_eq_one_of_dvd_not_sq hp3 (by decide) (by decide)
  rw [not_dvd_den_lucasnomialCatalan_iff hnd hp3]
  by_cases hdvd : (3 : ℤ) ∣ lucasSeqInt 1 2 (n + 1)
  · obtain ⟨lam, j, hlam, h3_lam, rfl⟩ := exists_param_of_dvd_lucasSeqInt hp3 hpQ hdvd
    rw [padicValInt_lucasSeqInt_param hnd hp3 hpQ hlam h3_lam j,
      padicValInt_centralLucasMultinomInt hnd hp3,
      lucasDyadicDeltaAt_of_ne_two 1 2 (by decide) j, add_zero, sum_Icc_eight, hrank, hvU4]
    simp only [Nat.reduceAdd]
    have hl1 := le_padicValInt_lucasBinomInt_le_rank hnd hp3 hpQ (lam := lam) (j := j) (i := 1)
      hlam h3_lam le_rfl (by rw [hrank]; decide)
    have hl2 := le_padicValInt_lucasBinomInt_le_rank hnd hp3 hpQ (lam := lam) (j := j) (i := 2)
      hlam h3_lam (by decide) (by rw [hrank]; decide)
    have hl3 := le_padicValInt_lucasBinomInt_le_rank hnd hp3 hpQ (lam := lam) (j := j) (i := 3)
      hlam h3_lam (by decide) (by rw [hrank]; decide)
    have hl4 := le_padicValInt_lucasBinomInt_le_rank hnd hp3 hpQ (lam := lam) (j := j) (i := 4)
      hlam h3_lam (by decide) (by rw [hrank])
    have hl5 := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hnd hp3 hpQ (lam := lam)
      (j := j) (i := 5) hlam h3_lam (by rw [hrank]; decide) (by rw [hrank]; decide)
    have hl6 := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hnd hp3 hpQ (lam := lam)
      (j := j) (i := 6) hlam h3_lam (by rw [hrank]; decide) (by rw [hrank]; decide)
    have hl7 := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hnd hp3 hpQ (lam := lam)
      (j := j) (i := 7) hlam h3_lam (by rw [hrank]; decide) (by rw [hrank]; decide)
    have hl8 := padicValInt_lucasBinomInt_eq_two_rank hnd hp3 hpQ (lam := lam) (j := j)
      hlam h3_lam
    dsimp only at hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8
    rw [hrank, hvU4, lucasDyadicDeltaAt_of_ne_two 1 2 (by decide) j] at hl1 hl2 hl3 hl4 hl5 hl6 hl7
    rw [hrank] at hl8
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, ↓reduceIte, or_true, or_false]
      at hl1 hl2 hl3 hl4 hl5 hl6 hl7 hl8
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp only [↓reduceIte] at hl5 hl6 hl7
      rcases (by omega : lam % 3 = 1 ∨ lam % 3 = 2) with hm3 | hm3
      · have ha := one_le_multiplicity_of_dvd hp3 (by omega) (show 3 ∣ lam * 4 - 1 by omega)
        have hb := one_le_multiplicity_of_dvd hp3 (by omega) (show 3 ∣ lam * 8 - 1 - 1 by omega)
        omega
      · have ha := one_le_multiplicity_of_dvd hp3 (by omega) (show 3 ∣ lam * 2 - 1 by omega)
        have hb := one_le_multiplicity_of_dvd hp3 (by omega) (show 3 ∣ lam * 7 - 1 - 1 by omega)
        omega
    · simp only [hj, hj.ne', ↓reduceIte, Nat.sub_zero] at hl4 hl5 hl6 hl7 hl8
      rcases (by omega : lam % 3 = 1 ∨ lam % 3 = 2) with hm3 | hm3
      · have ha := one_le_multiplicity_of_dvd hp3 (by omega) (show 3 ∣ lam * 4 - 1 by omega)
        have hb := one_le_multiplicity_of_dvd hp3 (by omega) (show 3 ∣ lam * 7 - 1 by omega)
        omega
      · have ha := one_le_multiplicity_of_dvd hp3 (by omega) (show 3 ∣ lam * 2 - 1 by omega)
        have hb := one_le_multiplicity_of_dvd hp3 (by omega) (show 3 ∣ lam * 8 - 1 by omega)
        omega
  · have : Fact (Nat.Prime 3) := ⟨hp3⟩
    rw [padicValInt.eq_zero_of_not_dvd hdvd, mul_zero]
    exact Nat.zero_le _

private lemma two_odd_four_two_den {Q : ℤ} (hU : LucasSequence.IsDeltaRegular 2 Q)
    (h2Q : ¬ (2 : ℤ) ∣ Q) (n : ℕ) :
    ¬ 2 ∣ (lucasnomialCatalan 2 Q 4 n).den ↔ n ≠ 1 ∧ n ≠ 3 := by
  have hnd : LucasSequence.IsNonDegenerate 2 Q := hU.1.1
  have hp2 : Nat.Prime 2 := Nat.prime_two
  have hrank : lucasRank 2 Q 2 = 2 := lucasRank_eq_two_of_dvd_P hp2 dvd_rfl h2Q
  have hvU2 : padicValInt 2 (lucasSeqInt 2 Q 2) = 1 := by
    rw [lucasSeqInt_two]; exact padicValInt_eq_one_of_dvd_not_sq hp2 dvd_rfl (by decide)
  have hdel : lucasDyadicDelta 2 Q 2 = 0 := lucasDyadicDelta_of_dvd_P Q 2 dvd_rfl
  have hdelAt : ∀ j, lucasDyadicDeltaAt 2 Q 2 j = 0 := fun j ↦
    lucasDyadicDeltaAt_of_dvd_P Q 2 j dvd_rfl
  suffices hmain : (2 ∣ (lucasnomialCatalan 2 Q 4 1).den) ∧
      (2 ∣ (lucasnomialCatalan 2 Q 4 3).den) ∧
      (∀ n : ℕ, n ≠ 1 → n ≠ 3 → ¬ 2 ∣ (lucasnomialCatalan 2 Q 4 n).den) by
    refine ⟨fun h ↦ ⟨fun h1 ↦ h (h1 ▸ hmain.1), fun h3 ↦ h (h3 ▸ hmain.2.1)⟩,
      fun ⟨h1, h3⟩ ↦ hmain.2.2 n h1 h3⟩
  refine ⟨?_, ?_, ?_⟩
  · by_contra hndvd
    rw [not_dvd_den_lucasnomialCatalan_iff hnd hp2, hvU2,
      padicValInt_centralLucasMultinomInt hnd hp2, sum_Icc_four] at hndvd
    have h1 := padicValInt_lucasBinomInt_le_rank hnd hp2 h2Q (lam := 1) (j := 0) (i := 1)
      le_rfl (by decide) le_rfl (by rw [hrank]; decide)
    have h2 := padicValInt_lucasBinomInt_le_rank hnd hp2 h2Q (lam := 1) (j := 0) (i := 2)
      le_rfl (by decide) (by decide) (by rw [hrank])
    have h3 := padicValInt_lucasBinomInt_gt_rank_lt_two_rank hnd hp2 h2Q (lam := 1) (j := 0)
      (i := 3) le_rfl (by decide) (by rw [hrank]; decide) (by rw [hrank]; decide)
    have h4 := padicValInt_lucasBinomInt_eq_two_rank hnd hp2 h2Q (lam := 1) (j := 0)
      le_rfl (by decide)
    dsimp only at h1 h2 h3 h4
    rw [hrank, hdel, hvU2] at h1 h2 h3
    rw [hrank] at h4
    obtain ⟨⟨pv1, pv2, _, _, _, _⟩, _⟩ := pv_small
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reducePow, Nat.reduceLT,
      false_or, true_and, false_and, or_self, ↓reduceIte,
      baseCarries_zero_left, pv1, pv2] at h1 h2 h3 h4 hndvd
    omega
  · by_contra hndvd
    rw [not_dvd_den_lucasnomialCatalan_iff hnd hp2,
      padicValInt_centralLucasMultinomInt hnd hp2, sum_Icc_four] at hndvd
    have hv4 : padicValInt 2 (lucasSeqInt 2 Q 4) = 2 := by
      have hv := padicValInt_lucasSeqInt_param hnd hp2 h2Q (lam := 1) le_rfl (by decide) 1
      dsimp only at hv; rw [hrank, hvU2, hdelAt] at hv; exact hv
    have hpbi (i : ℕ) (hi1 : 1 ≤ i) (hi3 : i < 2 * lucasRank 2 Q 2) :=
      pv_binom_lam1_pos hnd hp2 h2Q (j := 1) (i := i) (by decide) hi1 hi3
    have h1 := hpbi 1 le_rfl (by rw [hrank]; decide)
    have h2 := hpbi 2 (by decide) (by rw [hrank]; decide)
    have h3 := hpbi 3 (by decide) (by rw [hrank]; decide)
    have h4 := pv_binom_lam1_two_rank hnd hp2 h2Q (j := 1) (by decide)
    dsimp only at h1 h2 h3 h4
    rw [hrank] at h1 h2 h3 h4
    obtain ⟨⟨pv1, pv2, pv3, _, _, _⟩, _⟩ := pv_small
    rw [hv4] at hndvd
    simp only [hdel, hvU2, pv1, pv2, pv3, ↓reduceIte, Nat.reduceAdd, Nat.reduceMul,
      Nat.reduceSub, Nat.reducePow, Nat.reduceLT, Nat.reduceEqDiff] at h1 h2 h3 h4 hndvd
    omega
  · intro n hn1 hn3
    rw [not_dvd_den_lucasnomialCatalan_iff hnd hp2]
    by_cases hdvd : (2 : ℤ) ∣ lucasSeqInt 2 Q (n + 1)
    · obtain ⟨lam, j, hlam, h2_lam, rfl⟩ := exists_param_of_dvd_lucasSeqInt hp2 h2Q hdvd
      rw [padicValInt_lucasSeqInt_param hnd hp2 h2Q hlam h2_lam j, hdelAt, add_zero,
        padicValInt_centralLucasMultinomInt hnd hp2, sum_Icc_four]
      rw [hrank] at hn1 hn3 ⊢
      rw [hvU2]
      simp only [Nat.reduceAdd]
      rcases Nat.eq_zero_or_pos j with rfl | hj
      · have hlam3 : 3 ≤ lam := by omega
        have hl1 := le_padicValInt_lucasBinomInt_le_rank hnd hp2 h2Q (lam := lam) (j := 0)
          (i := 1) hlam h2_lam le_rfl (by rw [hrank]; decide)
        have hl3 := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hnd hp2 h2Q (lam := lam)
          (j := 0) (i := 3) hlam h2_lam (by rw [hrank]; decide) (by rw [hrank]; decide)
        dsimp only at hl1 hl3
        rw [hrank, hvU2, hdelAt] at hl1 hl3
        have hc1 : 1 ≤ baseCarries 2 (lam - 1) (lam * 1 - 1) := by
          rw [mul_one]; exact one_le_baseCarries_two_self (by omega)
        have hpv4 : 1 ≤ padicValNat 2 (lam * 4 - 1 - 1) :=
          one_le_multiplicity_of_dvd hp2 (by omega) (by omega)
        simp only [Nat.reduceAdd, Nat.reduceLT, ↓reduceIte, or_true] at hl1 hl3
        omega
      · have hl1 := le_padicValInt_lucasBinomInt_le_rank hnd hp2 h2Q (lam := lam) (j := j)
          (i := 1) hlam h2_lam le_rfl (by rw [hrank]; decide)
        have hl2 := le_padicValInt_lucasBinomInt_le_rank hnd hp2 h2Q (lam := lam) (j := j)
          (i := 2) hlam h2_lam (by decide) (by rw [hrank])
        have hl3 := le_padicValInt_lucasBinomInt_gt_rank_lt_two_rank hnd hp2 h2Q (lam := lam)
          (j := j) (i := 3) hlam h2_lam (by rw [hrank]; decide) (by rw [hrank]; decide)
        have hl4 := padicValInt_lucasBinomInt_eq_two_rank hnd hp2 h2Q (lam := lam) (j := j)
          hlam h2_lam
        dsimp only at hl1 hl2 hl3 hl4
        rw [hrank, hvU2, hdelAt] at hl1 hl2 hl3
        rw [hrank] at hl4
        simp only [hj, hj.ne', Nat.reduceAdd, Nat.reduceMul, Nat.reduceLT, ↓reduceIte,
          true_or, Nat.sub_zero] at hl1 hl2 hl3 hl4
        rcases lt_or_eq_of_le (show 1 ≤ j by omega) with hj2 | rfl
        · simp only [hj2, ↓reduceIte] at hl4
          have hpv35 : 3 ≤ padicValNat 2 (lam * 3 - 1) + padicValNat 2 (lam * 5 - 1) := by
            rcases (by omega : lam % 4 = 1 ∨ lam % 4 = 3) with hm4 | hm4
            · have ha := one_le_multiplicity_of_dvd hp2 (by omega) (show 2 ∣ lam * 3 - 1 by omega)
              have hb := two_le_padicValNat_two_of_four_dvd (by omega)
                (show 4 ∣ lam * 5 - 1 by omega)
              omega
            · have ha := two_le_padicValNat_two_of_four_dvd (by omega)
                (show 4 ∣ lam * 3 - 1 by omega)
              have hb := one_le_multiplicity_of_dvd hp2 (by omega) (show 2 ∣ lam * 5 - 1 by omega)
              omega
          omega
        · have hlam3 : 3 ≤ lam := by omega
          simp only [Nat.lt_irrefl, ↓reduceIte] at hl4
          have hc1 : 1 ≤ baseCarries 2 (lam - 1) (lam * 1 - 1) := by
            rw [mul_one]; exact one_le_baseCarries_two_self (by omega)
          rcases (by omega : lam % 4 = 1 ∨ lam % 4 = 3) with hm4 | hm4
          · have hlam5 : 5 ≤ lam := by omega
            have hc3 : 2 ≤ baseCarries 2 (lam - 1) (lam * 3 - 1) := by
              rw [mul_comm lam 3]; exact two_le_baseCarries_two_sub_one_three_mul hlam5 hm4
            have hpv3 : 1 ≤ padicValNat 2 (lam * 3 - 1) :=
              one_le_multiplicity_of_dvd hp2 (by omega) (by omega)
            omega
          · have hpv3 : 2 ≤ padicValNat 2 (lam * 3 - 1) :=
              two_le_padicValNat_two_of_four_dvd (by omega) (show 4 ∣ lam * 3 - 1 by omega)
            omega
    · have : Fact (Nat.Prime 2) := ⟨hp2⟩
      rw [padicValInt.eq_zero_of_not_dvd hdvd, mul_zero]
      exact Nat.zero_le _

/-- For the $\Delta$-regular Lucas pairs $U(\pm 2, 3)$ and $U(\pm 2, 5)$, the $4$-Lucasnomial
Catalan number $C_{U,4}(n)$ is an integer if and only if $n \notin \{1, 3\}$. -/
theorem lucasnomialCatalan_four_two_three_five_int_iff {P Q : ℤ} (hP : P.natAbs = 2)
    (hQ : Q = 3 ∨ Q = 5) (n : ℕ) :
    (∃ z : ℤ, (z : ℚ) = lucasnomialCatalan P Q 4 n) ↔ n ≠ 1 ∧ n ≠ 3 := by
  suffices hpos : ∀ Q : ℤ, (Q = 3 ∨ Q = 5) →
      ((∃ z : ℤ, (z : ℚ) = lucasnomialCatalan 2 Q 4 n) ↔ n ≠ 1 ∧ n ≠ 3) by
    rcases (by omega : P = 2 ∨ P = -2) with rfl | rfl
    · exact hpos Q hQ
    · have hU : LucasSequence.IsDeltaRegular 2 Q := by
        rcases hQ with rfl | rfl <;>
          exact LucasSequence.isDeltaRegular_of_one_lt_natAbs_Q (by decide)
            (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide)
      rw [show (-2 : ℤ) = -(2 : ℤ) from rfl,
        exists_int_cast_eq_lucasnomialCatalan_neg_left hU.1.1]
      exact hpos Q hQ
  intro Q hQ'
  rcases hQ' with rfl | rfl
  · have hU : LucasSequence.IsDeltaRegular 2 3 :=
      LucasSequence.isDeltaRegular_of_one_lt_natAbs_Q (by decide)
        (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide)
    refine ⟨fun hint ↦ (two_odd_four_two_den hU (by decide) n).mp
      ((exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den 2 3 4 n).mp hint 2 Nat.prime_two),
      fun hn ↦ int_of_2357 hU (by decide)
        (fun _ _ ↦ (two_odd_four_two_den hU (by decide) n).mpr hn)
        (fun h _ ↦ absurd (by decide) h) (fun _ h ↦ absurd h (by decide))
        (fun _ h ↦ absurd h (by decide))⟩
  · have hU : LucasSequence.IsDeltaRegular 2 5 :=
      LucasSequence.isDeltaRegular_of_one_lt_natAbs_Q (by decide)
        (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide)
    refine ⟨fun hint ↦ (two_odd_four_two_den hU (by decide) n).mp
      ((exists_int_cast_eq_lucasnomialCatalan_iff_not_dvd_den 2 5 4 n).mp hint 2 Nat.prime_two),
      fun hn ↦ int_of_2357 hU (by decide)
        (fun _ _ ↦ (two_odd_four_two_den hU (by decide) n).mpr hn)
        (fun _ _ ↦ not_dvd_den_by_lemma24 hU.1.1 (ρ := 4) (by decide) (by omega))
        (fun h _ ↦ absurd (by decide) h) (fun _ h ↦ absurd h (by decide))⟩

/-- The $\Delta$-regular Lucas sequence $U(2, 3)$ is multi-Catalan at $l = 4$. -/
theorem isMultiCatalan_two_three_four : IsMultiCatalan 2 3 4 := by
  rw [isMultiCatalan_iff]
  refine Set.Finite.subset (s := ({1, 3} : Set ℕ)) (by simp) fun n hn ↦ ?_
  have h := (lucasnomialCatalan_four_two_three_five_int_iff (P := 2) (Q := 3) rfl
    (Or.inl rfl) n).not.mp hn.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- The $\Delta$-regular Lucas sequence $U(2, 5)$ is multi-Catalan at $l = 4$. -/
theorem isMultiCatalan_two_five_four : IsMultiCatalan 2 5 4 := by
  rw [isMultiCatalan_iff]
  refine Set.Finite.subset (s := ({1, 3} : Set ℕ)) (by simp) fun n hn ↦ ?_
  have h := (lucasnomialCatalan_four_two_three_five_int_iff (P := 2) (Q := 5) rfl
    (Or.inr rfl) n).not.mp hn.2
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; omega

/-- Both $U(2, 3)$ and $U(2, 5)$ are $\Delta$-regular Lucas sequences with $P > 0$ that are
multi-Catalan at $l = 4$ while absent from `IsTableCMultiCatalan 4`. -/
theorem theorem27_four_counterexample :
    LucasSequence.IsDeltaRegular 2 3 ∧ (0 : ℤ) < 2 ∧ IsMultiCatalan 2 3 4 ∧
      ¬ IsTableCMultiCatalan 4 2 3 ∧
    LucasSequence.IsDeltaRegular 2 5 ∧ IsMultiCatalan 2 5 4 ∧
      ¬ IsTableCMultiCatalan 4 2 5 :=
  ⟨LucasSequence.isDeltaRegular_of_one_lt_natAbs_Q (by decide)
      (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide),
    by decide, isMultiCatalan_two_three_four, by simp,
    LucasSequence.isDeltaRegular_of_one_lt_natAbs_Q (by decide)
      (Int.isCoprime_iff_nat_coprime.mpr (by decide)) (by decide),
    isMultiCatalan_two_five_four, by simp⟩

end Papers.arxiv_2410_04857
